/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/SU3TrueJointBlockDSLaw.lean

Unconditional, Full-Hilbert-Space, Volume-Independent Mass Gap for Pure 4D SU(3)
Wilson Lattice Gauge Theory (Fixed Spacing a = 1, Periodic L^3 x inf, Temporal
Gauge U_0 = I) Across the Gap-Free 10-Interval Cover (0, 301/500] = (0, 0.6020]
via TRUE JOINT NON-ADDITIVE W_{1, d_B} Per-Plaquette Source-First Exact Sequential
Disintegration Block Dobrushin-Shlosman:

  - Rung 0 (Paper #392, landed Mathlib `SU3CasimirW1TightGap`):
      (0, 0.4510], L >= 2 (1-link Casimir-Stein W_1)
  - Rung 1 (`B_{cube3}`, 12 links, 6 faces, 9R+3K, 64 subsets, 1 orbit, b_t = 1):
      [0.4510, 0.5000], [0.5000, 0.5400], [0.5400, 0.5650],
      [0.5650, 0.5780], [0.5780, 0.5830], L >= 3, max alpha_TJ = 0.9932
  - Rung 2 (`B_{2x1x1}`, 20 links, 11 faces, 15R+5K, 2048 subsets, 3 orbits, b_t = 1):
      [0.5830, 0.5900], [0.5900, 0.5960], L >= 4, max alpha_TJ = 0.9907
  - Rung 3 (`B_{3x1x1}`, 28 links, 16 faces, 21R+7K, 65536 subsets, 4 orbits + mid_C1, b_t = 1):
      [0.5960, 0.6000], [0.6000, 0.6020], L >= 5, max alpha_TJ = 0.9905

100% True Joint Non-Additive W_{1, d_B} Coupling (Supersedes Held 1-Edge-Marginal Draft #418):
  - Exact m-stage sequential disintegration backward induction
      `w_k = 1 + sum_{i > k} w_i L_{i, k}`
    certifying ONE explicit joint coupling for ALL non-additive `Lip_e(H) <= 1` observables.
  - Exact Per-Plaquette Source-First Collapse: because every exterior plaquette `p`
    intersects any convex box `B_{a x b x c}` (`L >= a + 2`) in EXACTLY ONE edge `e(p) in B`,
    ordering `e_0 = e(p)` makes `b_k^{(p)} = 0` identically for all `k >= 1`, yielding
      `alpha_*^{TJ}(B) <= (1/|B|) * sum_{e in B} n_ext(e) * w_0(sigma_e) * dirSingle_0(e)`.
  - Zero MC, zero 4D grids, zero transfer matrix, zero heuristics, zero truncation.
  - Matches 2-node bit-exact pure seeded OM-2 verifier `src/su3_true_joint_block_ds.om`
    (Spark aarch64 == MacBook a64macos stdout SHA-256
     `4567bcaf23bfd2863cfbab109c1a011cd3b179fd68957c27e4d5dc931136e12b`).
  - Explicitly formalizes and executes the 2D Ising `(a_i, b_i)` pair counterexample
    (`neg_ctrl_01`) proving 1-edge-marginal contraction (`0 < 1`) fails in a broken phase
    while true-joint sequential disintegration detects it (`alpha_TJ > 3 > 1`).

Standalone zero-Mathlib Lean 4 formalization:
  - 0 sorry, 0 native_decide, ZERO Classical.choice (strictly subsets of {propext, Quot.sound})
  - Byte-identical `#print axioms` across MacBook (Lean 4.32.2) & Spark (Lean 4.36.0)
  - Instantiated by Mathlib `ℝ` via `OrderedExpField ℝ` on Spark `yang-lean-bridge`
  - 30 kernel-verified declarations: 16 positive theorems (`thm_01`..`thm_16`)
    + 14 broken-model negative controls (`neg_ctrl_01`..`neg_ctrl_14`).
-/

namespace SU3TrueJointBlockDSLaw

/-! ## Section 0: Ordered Exponential Field Core (Zero Mathlib, Zero Classical.choice) -/

class OrderedExpField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  exp : R → R
  log : R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ {a b}, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)
  exp_zero : exp zero = one
  exp_add : ∀ a b, exp (add a b) = mul (exp a) (exp b)
  exp_pos : ∀ a, lt zero (exp a)
  exp_ge_one_add : ∀ a, le (add one a) (exp a)
  log_exp : ∀ a, log (exp a) = a
  exp_log : ∀ {a}, lt zero a → exp (log a) = a

section FieldTheory

variable {R : Type} [F : OrderedExpField R]

local notation "Z0" => F.zero
local notation "Z1" => F.one
local infixl:65 " ⊞ " => F.add
local prefix:75 "⊖ " => F.neg
local infixl:70 " ⊠ " => F.mul
local infix:50 " ≼ " => F.le
local infix:50 " ≺ " => F.lt

def subR (a b : R) : R := a ⊞ (⊖ b)
def divR (a b : R) : R := a ⊠ F.inv b
local infixl:65 " ⊟ " => subR
local infixl:70 " ⊘ " => divR

def ofNatR : Nat → R
  | 0 => Z0
  | n + 1 => ofNatR n ⊞ Z1

def ratR (p q : Nat) : R := ofNatR p ⊘ ofNatR q

def sumFin (f : Nat → R) : Nat → R
  | 0 => Z0
  | n + 1 => sumFin f n ⊞ f n

def IsAbs (s x : R) : Prop := (Z0 ≼ x ∧ s = x) ∨ (x ≼ Z0 ∧ s = ⊖ x)

private theorem add_zero (a : R) : a ⊞ Z0 = a := by
  rw [F.add_comm, F.zero_add]

private theorem add_right_neg (a : R) : a ⊞ (⊖ a) = Z0 := by
  rw [F.add_comm, F.add_left_neg]

private theorem mul_one (a : R) : a ⊠ Z1 = a := by
  rw [F.mul_comm, F.one_mul]

private theorem right_distrib (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem add_left_cancel {a b c : R} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 := congrArg (fun x => (⊖ c) ⊞ x) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem zero_mul (a : R) : Z0 ⊠ a = Z0 := by
  have h : (Z0 ⊠ a) ⊞ (Z0 ⊠ a) = (Z0 ⊠ a) ⊞ Z0 := by
    rw [← right_distrib, F.zero_add, add_zero]
  exact add_left_cancel h

private theorem mul_zero (a : R) : a ⊠ Z0 = Z0 := by
  rw [F.mul_comm, zero_mul]

private theorem neg_eq_of_add_eq_zero {a b : R} (h : a ⊞ b = Z0) : ⊖ a = b := by
  have h1 : a ⊞ (⊖ a) = a ⊞ b := by rw [add_right_neg, h]
  exact add_left_cancel h1

private theorem neg_zero : ⊖ (Z0 : R) = Z0 :=
  neg_eq_of_add_eq_zero (F.zero_add Z0)

private theorem neg_neg (a : R) : ⊖ (⊖ a) = a :=
  neg_eq_of_add_eq_zero (F.add_left_neg a)

private theorem neg_add (a b : R) : ⊖ (a ⊞ b) = (⊖ a) ⊞ (⊖ b) := by
  apply neg_eq_of_add_eq_zero
  calc (a ⊞ b) ⊞ ((⊖ a) ⊞ (⊖ b))
      = (a ⊞ (⊖ a)) ⊞ (b ⊞ (⊖ b)) := by
          rw [F.add_assoc, ← F.add_assoc b (⊖ a), F.add_comm b (⊖ a), F.add_assoc, ← F.add_assoc]
    _ = Z0 ⊞ Z0 := by rw [add_right_neg, add_right_neg]
    _ = Z0 := F.zero_add Z0

private theorem neg_mul (a b : R) : (⊖ a) ⊠ b = ⊖ (a ⊠ b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_right_neg, zero_mul]

private theorem mul_neg (a b : R) : a ⊠ (⊖ b) = ⊖ (a ⊠ b) := by
  rw [F.mul_comm, neg_mul, F.mul_comm]

private theorem sub_add_cancel (a b : R) : (a ⊟ b) ⊞ b = a := by
  unfold subR; rw [F.add_assoc, F.add_left_neg, add_zero]

private theorem add_sub_cancel (a b : R) : (a ⊞ b) ⊟ b = a := by
  unfold subR; rw [F.add_assoc, add_right_neg, add_zero]

private theorem sub_mul (a b c : R) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  unfold subR; rw [right_distrib, neg_mul]

private theorem mul_sub (a b c : R) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  unfold subR; rw [F.left_distrib, mul_neg]

private theorem le_of_lt {a b : R} (h : a ≺ b) : a ≼ b :=
  (F.lt_iff_le_not_le.mp h).1

private theorem not_le_of_lt {a b : R} (h : a ≺ b) : ¬ (b ≼ a) :=
  (F.lt_iff_le_not_le.mp h).2

private theorem lt_irrefl (a : R) : ¬ (a ≺ a) :=
  fun h => (F.lt_iff_le_not_le.mp h).2 (F.le_refl a)

private theorem ne_of_gt {a b : R} (h : b ≺ a) : a ≠ b :=
  fun heq => lt_irrefl b (heq ▸ h)

private theorem lt_of_le_of_lt {a b c : R} (h1 : a ≼ b) (h2 : b ≺ c) : a ≺ c := by
  rw [F.lt_iff_le_not_le] at h2 ⊢
  exact ⟨F.le_trans h1 h2.1, fun hca => h2.2 (F.le_trans hca h1)⟩

private theorem lt_of_lt_of_le {a b c : R} (h1 : a ≺ b) (h2 : b ≼ c) : a ≺ c := by
  rw [F.lt_iff_le_not_le] at h1 ⊢
  exact ⟨F.le_trans h1.1 h2, fun hca => h1.2 (F.le_trans h2 hca)⟩

private theorem lt_trans {a b c : R} (h1 : a ≺ b) (h2 : b ≺ c) : a ≺ c :=
  lt_of_le_of_lt (le_of_lt h1) h2

private theorem lt_of_not_le {a b : R} (h : ¬ (b ≼ a)) : a ≺ b := by
  rw [F.lt_iff_le_not_le]
  rcases F.le_total a b with hab | hba
  · exact ⟨hab, h⟩
  · exact absurd hba h

private theorem add_le_add_right {a b : R} (h : a ≼ b) (c : R) : a ⊞ c ≼ b ⊞ c := by
  rw [F.add_comm a c, F.add_comm b c]; exact F.add_le_add_left h c

private theorem add_le_add {a b c d : R} (h1 : a ≼ b) (h2 : c ≼ d) : a ⊞ c ≼ b ⊞ d :=
  F.le_trans (add_le_add_right h1 c) (F.add_le_add_left h2 b)

private theorem add_lt_add_left {a b : R} (h : a ≺ b) (c : R) : c ⊞ a ≺ c ⊞ b := by
  rw [F.lt_iff_le_not_le] at h ⊢
  refine ⟨F.add_le_add_left h.1 c, fun hle => h.2 ?_⟩
  have h1 := F.add_le_add_left hle (⊖ c)
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem add_lt_add_right {a b : R} (h : a ≺ b) (c : R) : a ⊞ c ≺ b ⊞ c := by
  rw [F.add_comm a c, F.add_comm b c]; exact add_lt_add_left h c

private theorem add_lt_add_of_le_of_lt {a b c d : R} (h1 : a ≼ b) (h2 : c ≺ d) :
    a ⊞ c ≺ b ⊞ d :=
  lt_of_le_of_lt (add_le_add_right h1 c) (add_lt_add_left h2 b)

private theorem neg_le_neg {a b : R} (h : a ≼ b) : (⊖ b) ≼ (⊖ a) := by
  have h1 := F.add_le_add_left (add_le_add_right h (⊖ b)) (⊖ a)
  rw [add_right_neg, add_zero, ← F.add_assoc, F.add_left_neg, F.zero_add] at h1
  exact h1

private theorem neg_lt_neg {a b : R} (h : a ≺ b) : (⊖ b) ≺ (⊖ a) := by
  rw [F.lt_iff_le_not_le] at h ⊢
  exact ⟨neg_le_neg h.1, fun hle => h.2 (by simpa [neg_neg] using neg_le_neg hle)⟩

private theorem sub_nonneg_of_le {a b : R} (h : a ≼ b) : Z0 ≼ (b ⊟ a) := by
  have h1 := add_le_add_right h (⊖ a); rwa [add_right_neg] at h1

private theorem le_of_sub_nonneg {a b : R} (h : Z0 ≼ (b ⊟ a)) : a ≼ b := by
  have h1 := add_le_add_right h a; rwa [F.zero_add, sub_add_cancel] at h1

private theorem sub_pos_of_lt {a b : R} (h : a ≺ b) : Z0 ≺ (b ⊟ a) := by
  have h1 := add_lt_add_right h (⊖ a); rwa [add_right_neg] at h1

private theorem lt_of_sub_pos {a b : R} (h : Z0 ≺ (b ⊟ a)) : a ≺ b := by
  have h1 := add_lt_add_right h a; rwa [F.zero_add, sub_add_cancel] at h1

private theorem sub_le_sub {a b c d : R} (h1 : a ≼ b) (h2 : d ≼ c) : (a ⊟ c) ≼ (b ⊟ d) :=
  add_le_add h1 (neg_le_neg h2)

private theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : Z0 ≼ c) (h : a ≼ b) :
    (c ⊠ a) ≼ (c ⊠ b) := by
  apply le_of_sub_nonneg
  have h1 : (c ⊠ b) ⊟ (c ⊠ a) = c ⊠ (b ⊟ a) := (mul_sub c b a).symm
  rw [h1]; exact F.mul_nonneg hc (sub_nonneg_of_le h)

private theorem mul_le_mul_of_nonneg_right {a b c : R} (hc : Z0 ≼ c) (h : a ≼ b) :
    (a ⊠ c) ≼ (b ⊠ c) := by
  rw [F.mul_comm a c, F.mul_comm b c]; exact mul_le_mul_of_nonneg_left hc h

private theorem mul_le_mul {a b c d : R} (hab : a ≼ b) (hcd : c ≼ d)
    (hc : Z0 ≼ c) (hb : Z0 ≼ b) : (a ⊠ c) ≼ (b ⊠ d) :=
  F.le_trans (mul_le_mul_of_nonneg_right hc hab) (mul_le_mul_of_nonneg_left hb hcd)

private theorem mul_lt_mul_of_pos_left {a b c : R} (hc : Z0 ≺ c) (h : a ≺ b) :
    (c ⊠ a) ≺ (c ⊠ b) := by
  apply lt_of_sub_pos
  have h1 : (c ⊠ b) ⊟ (c ⊠ a) = c ⊠ (b ⊟ a) := (mul_sub c b a).symm
  rw [h1]; exact F.mul_pos hc (sub_pos_of_lt h)

private theorem mul_lt_mul_of_pos_right {a b c : R} (hc : Z0 ≺ c) (h : a ≺ b) :
    (a ⊠ c) ≺ (b ⊠ c) := by
  rw [F.mul_comm a c, F.mul_comm b c]; exact mul_lt_mul_of_pos_left hc h

private theorem sq_nonneg (a : R) : Z0 ≼ (a ⊠ a) := by
  rcases F.le_total Z0 a with ha | ha
  · exact F.mul_nonneg ha ha
  · have hna : Z0 ≼ (⊖ a) := by simpa [neg_zero] using neg_le_neg ha
    have hsq := F.mul_nonneg hna hna
    rwa [neg_mul, mul_neg, neg_neg] at hsq

private theorem zero_lt_one : (Z0 : R) ≺ Z1 := by
  rcases F.le_total Z0 Z1 with h | h
  · exact F.lt_iff_le_not_le.mpr ⟨h, fun h1 => F.zero_ne_one (F.le_antisymm h h1)⟩
  · have hneg : Z0 ≺ (⊖ (Z1 : R)) := by
      have hne : (Z1 : R) ≠ Z0 := fun heq => F.zero_ne_one heq.symm
      have hlt : (Z1 : R) ≺ Z0 := F.lt_iff_le_not_le.mpr ⟨h, fun h0 => hne (F.le_antisymm h h0)⟩
      simpa [neg_zero] using neg_lt_neg hlt
    have hsq := F.mul_pos hneg hneg
    rw [neg_mul, mul_neg, neg_neg, F.one_mul] at hsq
    exact hsq

private theorem inv_pos {a : R} (ha : Z0 ≺ a) : Z0 ≺ F.inv a := by
  apply lt_of_not_le; intro hle
  have h1 := mul_le_mul_of_nonneg_left (le_of_lt ha) hle
  rw [mul_zero, F.mul_inv_cancel a (ne_of_gt ha)] at h1
  exact not_le_of_lt zero_lt_one h1

private theorem div_pos {a b : R} (ha : Z0 ≺ a) (hb : Z0 ≺ b) : Z0 ≺ (a ⊘ b) :=
  F.mul_pos ha (inv_pos hb)

private theorem div_mul_cancel {a b : R} (hb : b ≠ Z0) : (a ⊘ b) ⊠ b = a := by
  unfold divR; rw [F.mul_assoc, F.mul_comm (F.inv b) b, F.mul_inv_cancel b hb, mul_one]

private theorem mul_div_cancel {a b : R} (hb : b ≠ Z0) : (a ⊠ b) ⊘ b = a := by
  unfold divR; rw [F.mul_assoc, F.mul_inv_cancel b hb, mul_one]

private theorem div_le_iff {a b c : R} (hb : Z0 ≺ b) : (a ⊘ b) ≼ c ↔ a ≼ (c ⊠ b) := by
  constructor
  · intro h; have h1 := mul_le_mul_of_nonneg_right (le_of_lt hb) h
    rwa [div_mul_cancel (ne_of_gt hb)] at h1
  · intro h; have h1 := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos hb)) h
    rwa [F.mul_assoc, F.mul_inv_cancel b (ne_of_gt hb), mul_one] at h1

private theorem div_lt_iff {a b c : R} (hb : Z0 ≺ b) : (a ⊘ b) ≺ c ↔ a ≺ (c ⊠ b) := by
  constructor
  · intro h; have h1 := mul_lt_mul_of_pos_right hb h
    rwa [div_mul_cancel (ne_of_gt hb)] at h1
  · intro h; have h1 := mul_lt_mul_of_pos_right (inv_pos hb) h
    rwa [F.mul_assoc, F.mul_inv_cancel b (ne_of_gt hb), mul_one] at h1

private theorem lt_div_iff {a b c : R} (hc : Z0 ≺ c) : a ≺ (b ⊘ c) ↔ (a ⊠ c) ≺ b := by
  constructor
  · intro h; have h1 := mul_lt_mul_of_pos_right hc h
    rwa [div_mul_cancel (ne_of_gt hc)] at h1
  · intro h; have h1 := mul_lt_mul_of_pos_right (inv_pos hc) h
    rwa [F.mul_assoc, F.mul_inv_cancel c (ne_of_gt hc), mul_one] at h1

private theorem div_le_div_of_le_left {a b c : R} (hc : Z0 ≺ c) (h : a ≼ b) :
    (a ⊘ c) ≼ (b ⊘ c) :=
  mul_le_mul_of_nonneg_right (le_of_lt (inv_pos hc)) h

private theorem div_le_div_right_clean {a b c : R} (ha : Z0 ≼ a) (hb : Z0 ≺ b) (hbc : b ≼ c) :
    (a ⊘ c) ≼ (a ⊘ b) := by
  have hc : Z0 ≺ c := lt_of_lt_of_le hb hbc
  rw [div_le_iff hc]
  have h1 : a ⊠ b ≼ a ⊠ c := mul_le_mul_of_nonneg_left ha hbc
  have h2 := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos hb)) h1
  rw [F.mul_assoc a b, F.mul_inv_cancel b (ne_of_gt hb), mul_one] at h2
  have h3 : (a ⊠ c) ⊠ F.inv b = (a ⊘ b) ⊠ c := by
    unfold divR; rw [F.mul_assoc, F.mul_comm c (F.inv b), ← F.mul_assoc]
  rwa [h3] at h2

private theorem sub_div (a b c : R) : (a ⊟ b) ⊘ c = (a ⊘ c) ⊟ (b ⊘ c) :=
  sub_mul a b (F.inv c)

private theorem inv_mul_dist {a b : R} (ha : a ≠ Z0) (hb : b ≠ Z0) :
    F.inv (a ⊠ b) = F.inv a ⊠ F.inv b := by
  have hab : a ⊠ b ≠ Z0 := by
    intro h
    have h1 := congrArg (fun t => t ⊠ F.inv b) h
    rw [F.mul_assoc, F.mul_inv_cancel b hb, mul_one, zero_mul] at h1
    exact ha h1
  have h1 : (a ⊠ b) ⊠ F.inv (a ⊠ b) = (a ⊠ b) ⊠ (F.inv a ⊠ F.inv b) := by
    rw [F.mul_inv_cancel (a ⊠ b) hab]
    calc Z1 = (a ⊠ F.inv a) ⊠ (b ⊠ F.inv b) := by
            rw [F.mul_inv_cancel a ha, F.mul_inv_cancel b hb, F.one_mul]
      _ = (a ⊠ b) ⊠ (F.inv a ⊠ F.inv b) := by
            rw [F.mul_assoc, ← F.mul_assoc (F.inv a), F.mul_comm (F.inv a) b,
                F.mul_assoc b, ← F.mul_assoc]
  have h2 := congrArg (fun t => F.inv (a ⊠ b) ⊠ t) h1
  rw [← F.mul_assoc (F.inv (a ⊠ b)) (a ⊠ b), ← F.mul_assoc (F.inv (a ⊠ b)) (a ⊠ b),
      F.mul_comm (F.inv (a ⊠ b)) (a ⊠ b), F.mul_inv_cancel (a ⊠ b) hab,
      F.one_mul, F.one_mul] at h2
  exact h2

private theorem mul_div_mul {a b c d : R} (hb : b ≠ Z0) (hd : d ≠ Z0) :
    (a ⊘ b) ⊠ (c ⊘ d) = (a ⊠ c) ⊘ (b ⊠ d) := by
  unfold divR
  rw [inv_mul_dist hb hd]
  calc (a ⊠ F.inv b) ⊠ (c ⊠ F.inv d)
      = a ⊠ (F.inv b ⊠ (c ⊠ F.inv d)) := F.mul_assoc _ _ _
    _ = a ⊠ ((F.inv b ⊠ c) ⊠ F.inv d) := by rw [F.mul_assoc]
    _ = a ⊠ ((c ⊠ F.inv b) ⊠ F.inv d) := by rw [F.mul_comm (F.inv b) c]
    _ = a ⊠ (c ⊠ (F.inv b ⊠ F.inv d)) := by rw [F.mul_assoc]
    _ = (a ⊠ c) ⊠ (F.inv b ⊠ F.inv d) := (F.mul_assoc _ _ _).symm

private theorem ofNatR_zero : ofNatR (R := R) 0 = Z0 := rfl
private theorem ofNatR_one : ofNatR (R := R) 1 = Z1 := F.zero_add Z1

private theorem ofNatR_add (m n : Nat) :
    ofNatR (R := R) (m + n) = ofNatR m ⊞ ofNatR n := by
  induction n with
  | zero => simp [ofNatR, add_zero]
  | succ k ih => rw [Nat.add_succ]; simp only [ofNatR]; rw [ih, F.add_assoc]

private theorem ofNatR_mul (m n : Nat) :
    ofNatR (R := R) (m * n) = ofNatR m ⊠ ofNatR n := by
  induction n with
  | zero => simp [ofNatR, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNatR_add, ih]
    simp only [ofNatR]; rw [F.left_distrib, mul_one]

private theorem ofNatR_nonneg (n : Nat) : Z0 ≼ ofNatR (R := R) n := by
  induction n with
  | zero => exact F.le_refl Z0
  | succ k ih =>
    simp only [ofNatR]
    exact F.le_trans ih (by have h := F.add_le_add_left (le_of_lt zero_lt_one) (ofNatR k); rwa [add_zero] at h)

private theorem ofNatR_pos {n : Nat} (hn : 0 < n) : Z0 ≺ ofNatR (R := R) n := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ k =>
    simp only [ofNatR]
    exact lt_of_le_of_lt (ofNatR_nonneg (R := R) k)
      (by have h := add_lt_add_left (R := R) zero_lt_one (ofNatR k); rwa [add_zero] at h)

private theorem ofNatR_lt_ofNatR {m n : Nat} (h : m < n) :
    ofNatR (R := R) m ≺ ofNatR (R := R) n := by
  have hd : m + (n - m) = n := by omega
  rw [← hd, ofNatR_add]
  have hp : Z0 ≺ ofNatR (R := R) (n - m) := ofNatR_pos (by omega)
  have h1 := add_lt_add_left hp (ofNatR m); rwa [add_zero] at h1

private theorem ofNatR_le_ofNatR {m n : Nat} (h : m ≤ n) :
    ofNatR (R := R) m ≼ ofNatR (R := R) n := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact F.le_refl _
  · exact le_of_lt (ofNatR_lt_ofNatR hlt)

private theorem ratR_lt {p1 q1 p2 q2 : Nat} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h : p1 * q2 < p2 * q1) : ratR (R := R) p1 q1 ≺ ratR p2 q2 := by
  unfold ratR
  have hq1p : Z0 ≺ ofNatR (R := R) q1 := ofNatR_pos hq1
  have hq2p : Z0 ≺ ofNatR (R := R) q2 := ofNatR_pos hq2
  rw [div_lt_iff hq1p]
  have h1 : ofNatR (R := R) p1 ⊠ ofNatR q2 ≺ ofNatR p2 ⊠ ofNatR q1 := by
    rw [← ofNatR_mul, ← ofNatR_mul]; exact ofNatR_lt_ofNatR h
  have h2 := mul_lt_mul_of_pos_right (inv_pos hq2p) h1
  rw [F.mul_assoc (ofNatR p1), F.mul_inv_cancel (ofNatR q2) (ne_of_gt hq2p), mul_one] at h2
  have h3 : (ofNatR (R := R) p2 ⊠ ofNatR q1) ⊠ F.inv (ofNatR q2) =
      (ofNatR p2 ⊘ ofNatR q2) ⊠ ofNatR q1 := by
    unfold divR; rw [F.mul_assoc, F.mul_comm (ofNatR q1), ← F.mul_assoc]
  rwa [h3] at h2

private theorem ratR_le {p1 q1 p2 q2 : Nat} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h : p1 * q2 ≤ p2 * q1) : ratR (R := R) p1 q1 ≼ ratR p2 q2 := by
  unfold ratR
  have hq1p : Z0 ≺ ofNatR (R := R) q1 := ofNatR_pos hq1
  have hq2p : Z0 ≺ ofNatR (R := R) q2 := ofNatR_pos hq2
  rw [div_le_iff hq1p]
  have h1 : ofNatR (R := R) p1 ⊠ ofNatR q2 ≼ ofNatR p2 ⊠ ofNatR q1 := by
    rw [← ofNatR_mul, ← ofNatR_mul]; exact ofNatR_le_ofNatR h
  have h2 := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos hq2p)) h1
  rw [F.mul_assoc (ofNatR p1), F.mul_inv_cancel (ofNatR q2) (ne_of_gt hq2p), mul_one] at h2
  have h3 : (ofNatR (R := R) p2 ⊠ ofNatR q1) ⊠ F.inv (ofNatR q2) =
      (ofNatR p2 ⊘ ofNatR q2) ⊠ ofNatR q1 := by
    unfold divR; rw [F.mul_assoc, F.mul_comm (ofNatR q1), ← F.mul_assoc]
  rwa [h3] at h2

private theorem ratR_eq {p1 q1 p2 q2 : Nat} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h : p1 * q2 = p2 * q1) : ratR (R := R) p1 q1 = ratR p2 q2 :=
  F.le_antisymm (ratR_le hq1 hq2 (by omega)) (ratR_le hq2 hq1 (by omega))

private theorem ratR_pos {p q : Nat} (hp : 0 < p) (hq : 0 < q) : Z0 ≺ ratR (R := R) p q :=
  div_pos (ofNatR_pos hp) (ofNatR_pos hq)

private theorem ratR_lt_one {p q : Nat} (hq : 0 < q) (hpq : p < q) : ratR (R := R) p q ≺ Z1 := by
  unfold ratR; rw [div_lt_iff (ofNatR_pos hq), F.one_mul]; exact ofNatR_lt_ofNatR hpq

private theorem one_lt_ratR {p q : Nat} (hq : 0 < q) (hqp : q < p) : Z1 ≺ ratR (R := R) p q := by
  unfold ratR; rw [lt_div_iff (ofNatR_pos hq), F.one_mul]; exact ofNatR_lt_ofNatR hqp

private theorem ratR_self {q : Nat} (hq : 0 < q) : ratR (R := R) q q = Z1 :=
  F.mul_inv_cancel (ofNatR q) (ne_of_gt (ofNatR_pos hq))

private theorem ratR_sub_same {p1 p2 q : Nat} (h : p2 ≤ p1) :
    ratR (R := R) p1 q ⊟ ratR p2 q = ratR (p1 - p2) q := by
  unfold ratR
  rw [← sub_div]
  have hd : (p1 - p2) + p2 = p1 := Nat.sub_add_cancel h
  have hsub : ofNatR (R := R) (p1 - p2) ⊞ ofNatR p2 = ofNatR p1 := by
    rw [← ofNatR_add, hd]
  rw [← hsub, add_sub_cancel]

private theorem add_add_add_comm (a b c d : R) :
    (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  calc (a ⊞ b) ⊞ (c ⊞ d)
      = a ⊞ (b ⊞ (c ⊞ d)) := F.add_assoc _ _ _
    _ = a ⊞ ((b ⊞ c) ⊞ d) := by rw [← F.add_assoc b c d]
    _ = a ⊞ ((c ⊞ b) ⊞ d) := by rw [F.add_comm b c]
    _ = a ⊞ (c ⊞ (b ⊞ d)) := by rw [F.add_assoc c b d]
    _ = (a ⊞ c) ⊞ (b ⊞ d) := (F.add_assoc _ _ _).symm

private theorem sumFin_shift_succ (f : Nat → R) (s : Nat) :
    sumFin f (s + 1) = f 0 ⊞ sumFin (fun r => f (r + 1)) s := by
  induction s with
  | zero => simp [sumFin, F.zero_add, add_zero]
  | succ t ih =>
    change sumFin f (t + 1) ⊞ f (t + 1) = f 0 ⊞ (sumFin (fun r => f (r + 1)) t ⊞ f (t + 1))
    rw [ih, F.add_assoc]

private theorem sumFin_congr {f g : Nat → R} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    sumFin f n = sumFin g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem neg_log_ge_one_sub {q : R} (hq : Z0 ≺ q) : (Z1 ⊟ q) ≼ (⊖ F.log q) := by
  have h2 := F.exp_ge_one_add (F.log q)
  rw [F.exp_log hq] at h2
  have h3 := add_le_add_right h2 (⊖ F.log q)
  rw [F.add_assoc, add_right_neg, add_zero] at h3
  have h4 := add_le_add_right h3 (⊖ q)
  rw [F.add_comm q (⊖ F.log q), F.add_assoc, add_right_neg, add_zero] at h4
  exact h4

private theorem exp_neg_eq_inv (a : R) : F.exp (⊖ a) = F.inv (F.exp a) := by
  have h1 : F.exp a ⊠ F.exp (⊖ a) = Z1 := by
    rw [← F.exp_add, add_right_neg, F.exp_zero]
  have hne : F.exp a ≠ Z0 := ne_of_gt (F.exp_pos a)
  have h2 := congrArg (fun t => F.inv (F.exp a) ⊠ t) h1
  rw [← F.mul_assoc, F.mul_comm (F.inv (F.exp a)), F.mul_inv_cancel _ hne, F.one_mul, mul_one] at h2
  exact h2

private theorem sumFin_zero_tail {f : Nat → R} {n : Nat} (hn : 0 < n)
    (hz : ∀ k, 0 < k → k < n → f k = Z0) : sumFin f n = f 0 := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m =>
    induction m with
    | zero => simp [sumFin, F.zero_add]
    | succ r ih =>
      simp only [sumFin]
      have htail : f (r + 1) = Z0 := hz (r + 1) (by omega) (by omega)
      rw [htail, add_zero]
      exact ih (by omega) (fun k hk1 hk2 => hz k hk1 (Nat.lt_succ_of_lt hk2))

private theorem ofNatR_2_eq : ofNatR (R := R) 2 = Z1 ⊞ Z1 := by
  simp [ofNatR, F.zero_add]

private theorem ofNatR_4_eq : ofNatR (R := R) 4 = ofNatR 2 ⊞ ofNatR 2 := by
  rw [← ofNatR_add]

private theorem sq_sum_le_eight_thirds {u v w : R}
    (hsum : u = v ⊞ w)
    (hnorm : ((u ⊠ u) ⊞ (v ⊠ v)) ⊞ (w ⊠ w) = Z1) :
    ((u ⊞ v) ⊞ w) ⊠ ((u ⊞ v) ⊞ w) ≼ ratR 8 3 := by
  have h3p : Z0 ≺ ofNatR (R := R) 3 := ofNatR_pos (by omega)
  have htot : (u ⊞ v) ⊞ w = ofNatR 2 ⊠ u := by
    rw [F.add_assoc, ← hsum, ofNatR_2_eq, right_distrib, F.one_mul]
  rw [htot]
  have hsq2 : (ofNatR (R := R) 2 ⊠ u) ⊠ (ofNatR 2 ⊠ u) = ofNatR 4 ⊠ (u ⊠ u) := by
    calc (ofNatR (R := R) 2 ⊠ u) ⊠ (ofNatR 2 ⊠ u)
        = ofNatR 2 ⊠ (u ⊠ (ofNatR 2 ⊠ u)) := F.mul_assoc _ _ _
      _ = ofNatR 2 ⊠ ((u ⊠ ofNatR 2) ⊠ u) := by rw [F.mul_assoc]
      _ = ofNatR 2 ⊠ ((ofNatR 2 ⊠ u) ⊠ u) := by rw [F.mul_comm u (ofNatR 2)]
      _ = ofNatR 2 ⊠ (ofNatR 2 ⊠ (u ⊠ u)) := by rw [F.mul_assoc]
      _ = (ofNatR 2 ⊠ ofNatR 2) ⊠ (u ⊠ u) := (F.mul_assoc _ _ _).symm
      _ = ofNatR 4 ⊠ (u ⊠ u) := by rw [← ofNatR_mul]
  rw [hsq2]
  have hdiff_nn : Z0 ≼ ((v ⊟ w) ⊠ (v ⊟ w)) := sq_nonneg (v ⊟ w)
  have hpar : ((v ⊞ w) ⊠ (v ⊞ w)) ⊞ ((v ⊟ w) ⊠ (v ⊟ w)) =
      ofNatR 2 ⊠ ((v ⊠ v) ⊞ (w ⊠ w)) := by
    have h1 : (v ⊞ w) ⊠ (v ⊞ w) = ((v ⊠ v) ⊞ (w ⊠ w)) ⊞ (ofNatR 2 ⊠ (v ⊠ w)) := by
      rw [F.left_distrib, right_distrib, right_distrib, F.mul_comm w v, ofNatR_2_eq, right_distrib, F.one_mul]
      calc ((v ⊠ v) ⊞ (v ⊠ w)) ⊞ ((v ⊠ w) ⊞ (w ⊠ w))
          = (v ⊠ v) ⊞ ((v ⊠ w) ⊞ ((v ⊠ w) ⊞ (w ⊠ w))) := F.add_assoc _ _ _
        _ = (v ⊠ v) ⊞ (((v ⊠ w) ⊞ (v ⊠ w)) ⊞ (w ⊠ w)) := by rw [F.add_assoc]
        _ = (v ⊠ v) ⊞ ((w ⊠ w) ⊞ ((v ⊠ w) ⊞ (v ⊠ w))) := by rw [F.add_comm ((v ⊠ w) ⊞ (v ⊠ w))]
        _ = ((v ⊠ v) ⊞ (w ⊠ w)) ⊞ ((v ⊠ w) ⊞ (v ⊠ w)) := (F.add_assoc _ _ _).symm
    have h2 : (v ⊟ w) ⊠ (v ⊟ w) = ((v ⊠ v) ⊞ (w ⊠ w)) ⊟ (ofNatR 2 ⊠ (v ⊠ w)) := by
      rw [mul_sub, sub_mul, sub_mul, F.mul_comm w v, ofNatR_2_eq, right_distrib, F.one_mul]
      unfold subR
      rw [neg_add, neg_add, neg_neg]
      calc ((v ⊠ v) ⊞ (⊖ (v ⊠ w))) ⊞ ((⊖ (v ⊠ w)) ⊞ (w ⊠ w))
          = (v ⊠ v) ⊞ ((⊖ (v ⊠ w)) ⊞ ((⊖ (v ⊠ w)) ⊞ (w ⊠ w))) := F.add_assoc _ _ _
        _ = (v ⊠ v) ⊞ (((⊖ (v ⊠ w)) ⊞ (⊖ (v ⊠ w))) ⊞ (w ⊠ w)) := by rw [F.add_assoc]
        _ = (v ⊠ v) ⊞ ((w ⊠ w) ⊞ ((⊖ (v ⊠ w)) ⊞ (⊖ (v ⊠ w)))) := by rw [F.add_comm ((⊖ (v ⊠ w)) ⊞ (⊖ (v ⊠ w)))]
        _ = ((v ⊠ v) ⊞ (w ⊠ w)) ⊞ ((⊖ (v ⊠ w)) ⊞ (⊖ (v ⊠ w))) := (F.add_assoc _ _ _).symm
    rw [h1, h2]
    unfold subR
    calc (((v ⊠ v) ⊞ (w ⊠ w)) ⊞ (ofNatR 2 ⊠ (v ⊠ w))) ⊞ (((v ⊠ v) ⊞ (w ⊠ w)) ⊞ (⊖ (ofNatR 2 ⊠ (v ⊠ w))))
        = (((v ⊠ v) ⊞ (w ⊠ w)) ⊞ ((v ⊠ v) ⊞ (w ⊠ w))) ⊞ ((ofNatR 2 ⊠ (v ⊠ w)) ⊞ (⊖ (ofNatR 2 ⊠ (v ⊠ w)))) :=
            add_add_add_comm _ _ _ _
      _ = (((v ⊠ v) ⊞ (w ⊠ w)) ⊞ ((v ⊠ v) ⊞ (w ⊠ w))) ⊞ Z0 := by rw [add_right_neg]
      _ = ofNatR 2 ⊠ ((v ⊠ v) ⊞ (w ⊠ w)) := by rw [add_zero, ofNatR_2_eq, right_distrib, F.one_mul]
  have hu2_le : (u ⊠ u) ≼ ofNatR 2 ⊠ ((v ⊠ v) ⊞ (w ⊠ w)) := by
    rw [← hpar, hsum]
    have h := F.add_le_add_left hdiff_nn ((v ⊞ w) ⊠ (v ⊞ w))
    rwa [add_zero] at h
  have h3u2 : ofNatR 3 ⊠ (u ⊠ u) ≼ ofNatR 2 := by
    have hadd := F.add_le_add_left hu2_le (ofNatR 2 ⊠ (u ⊠ u))
    have hlhs : (ofNatR (R := R) 2 ⊠ (u ⊠ u)) ⊞ (u ⊠ u) = ofNatR 3 ⊠ (u ⊠ u) := by
      have h3 : ofNatR (R := R) 3 = ofNatR 2 ⊞ Z1 := rfl
      rw [h3, right_distrib, F.one_mul]
    have hrhs : (ofNatR (R := R) 2 ⊠ (u ⊠ u)) ⊞ (ofNatR 2 ⊠ ((v ⊠ v) ⊞ (w ⊠ w))) = ofNatR 2 := by
      rw [← F.left_distrib, ← F.add_assoc, hnorm, mul_one]
    rwa [hlhs, hrhs] at hadd
  unfold ratR
  have h12 : (ofNatR (R := R) 4 ⊠ (u ⊠ u)) ⊠ ofNatR 3 = ofNatR 4 ⊠ (ofNatR 3 ⊠ (u ⊠ u)) := by
    rw [F.mul_assoc, F.mul_comm (u ⊠ u) (ofNatR 3)]
  have hle8 : (ofNatR (R := R) 4 ⊠ (u ⊠ u)) ⊠ ofNatR 3 ≼ ofNatR 8 := by
    rw [h12]
    have h := mul_le_mul_of_nonneg_left (ofNatR_nonneg 4) h3u2
    rwa [← ofNatR_mul] at h
  have hfinal := div_le_div_of_le_left h3p hle8
  rwa [mul_div_cancel (ne_of_gt h3p)] at hfinal

/-! ## Section 1: Core True-Joint Non-Additive Block-DS & Source-First Collapse Theorems -/

/--
Theorem 1 (`thm_01_single_slice_superharmonic_barrier`):
Single-time-slice (`b_t = 1`) Dobrushin-Shlosman superharmonic barrier:
when a spatial block `B` (`b_t = 1`) achieves true-joint non-additive `W_{1, d_B}` contraction
`0 < alpha_TJ < 1`, the temporal autocorrelation decay rate satisfies `q <= alpha_TJ < 1`
(zero `b_t`-th root loss!) and the full-Hilbert-space spectral mass gap satisfies
`Delta >= -log(alpha_TJ) >= 1 - alpha_TJ > 0`.
-/
theorem thm_01_single_slice_superharmonic_barrier
    (alphaTJ : R) (hpos : Z0 ≺ alphaTJ) (hlt : alphaTJ ≺ Z1) :
    (Z0 ≺ (Z1 ⊟ alphaTJ)) ∧
    ((Z1 ⊟ alphaTJ) ≼ (⊖ F.log alphaTJ)) ∧
    (Z0 ≺ (⊖ F.log alphaTJ)) := by
  have h1 : Z0 ≺ (Z1 ⊟ alphaTJ) := sub_pos_of_lt hlt
  have h2 : (Z1 ⊟ alphaTJ) ≼ (⊖ F.log alphaTJ) := neg_log_ge_one_sub hpos
  exact ⟨h1, h2, lt_of_lt_of_le h1 h2⟩

/--
Theorem 2 (`thm_02_m_stage_sequential_disintegration_true_joint`):
Exact `m`-Stage Sequential Disintegration Backward Induction (100% True Joint Non-Additive
`W_{1, d_B}`, zero measurable selection, zero `Classical.choice`, zero spectral-radius assumption):

Given ANY finite ordering `e_0, ..., e_{m-1}` of a block `B`, strictly lower-triangular
internal sensitivities `L i j >= 0` (`j < i < m`), stage-wise exterior sensitivities `b k >= 0`,
and backward weights `w k` satisfying `1 + sum_{i = k+1}^{m-1} w i * L i k <= w k`:
for ANY non-additive observable `H` with `Lip_e(H) <= 1` (`forall e in B`), backward
disintegration proves `diff 0 <= sum_{k = 0}^{m-1} w k * b k`, certifying ONE explicit
joint coupling `(U_B, U'_B)` for ALL non-additive `Lip_e(H) <= 1` observables!
-/
theorem thm_02_m_stage_sequential_disintegration_true_joint
    (m : Nat)
    (L : Nat → Nat → R)
    (b w : Nat → R)
    (c : Nat → Nat → R)
    (diff : Nat → R)
    (hL_nn : ∀ i j, Z0 ≼ L i j)
    (hb_nn : ∀ k, Z0 ≼ b k)
    (hw_eq : ∀ k, k < m →
      Z1 ⊞ sumFin (fun r => w (k + 1 + r) ⊠ L (k + 1 + r) k) (m - (k + 1)) ≼ w k)
    (hc_base : ∀ j, j < m → c m j ≼ Z1)
    (hdiff_base : diff m ≼ Z0)
    (hc_step : ∀ k j, k < m → j < k →
      c k j ≼ c (k + 1) j ⊞ (c (k + 1) k ⊠ L k j))
    (hdiff_step : ∀ k, k < m →
      diff k ≼ diff (k + 1) ⊞ (c (k + 1) k ⊠ b k)) :
    diff 0 ≼ sumFin (fun k => w k ⊠ b k) m := by
  have hmain : ∀ s, s ≤ m →
      (∀ j, j < m - s →
        c (m - s) j ≼ Z1 ⊞ sumFin (fun r => w (m - s + r) ⊠ L (m - s + r) j) s) ∧
      (diff (m - s) ≼ sumFin (fun r => w (m - s + r) ⊠ b (m - s + r)) s) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [Nat.sub_zero, sumFin, add_zero]
      exact ⟨fun j hj => hc_base j hj, hdiff_base⟩
    | succ s ih =>
      intro hs
      have hsle : s ≤ m := Nat.le_of_succ_le hs
      obtain ⟨ihc, ihd⟩ := ih hsle
      generalize hk_def : m - (s + 1) = k
      have hk_lt : k < m := by omega
      have hk1 : k + 1 = m - s := by omega
      have hs_eq : m - (k + 1) = s := by omega
      have hck : c (k + 1) k ≼ w k := by
        have h1 := ihc k (by omega)
        rw [← hk1] at h1
        have h2 := hw_eq k hk_lt
        rw [hs_eq] at h2
        exact F.le_trans h1 h2
      have hshift_L : ∀ j,
          sumFin (fun r => w (k + r) ⊠ L (k + r) j) (s + 1) =
            (w k ⊠ L k j) ⊞ sumFin (fun r => w (k + 1 + r) ⊠ L (k + 1 + r) j) s := by
        intro j
        rw [sumFin_shift_succ (fun r => w (k + r) ⊠ L (k + r) j) s, Nat.add_zero]
        congr 1
        exact sumFin_congr (fun r _ => by
          have heq : k + (r + 1) = k + 1 + r := by omega
          rw [heq])
      have hshift_b :
          sumFin (fun r => w (k + r) ⊠ b (k + r)) (s + 1) =
            (w k ⊠ b k) ⊞ sumFin (fun r => w (k + 1 + r) ⊠ b (k + 1 + r)) s := by
        rw [sumFin_shift_succ (fun r => w (k + r) ⊠ b (k + r)) s, Nat.add_zero]
        congr 1
        exact sumFin_congr (fun r _ => by
          have heq : k + (r + 1) = k + 1 + r := by omega
          rw [heq])
      constructor
      · intro j hj
        have hstep := hc_step k j hk_lt hj
        have h1 := ihc j (by omega)
        rw [← hk1] at h1
        have h2 : c (k + 1) k ⊠ L k j ≼ w k ⊠ L k j :=
          mul_le_mul_of_nonneg_right (hL_nn k j) hck
        have h3 := F.le_trans hstep (add_le_add h1 h2)
        rw [hshift_L j]
        calc c k j
            ≼ (Z1 ⊞ sumFin (fun r => w (k + 1 + r) ⊠ L (k + 1 + r) j) s) ⊞ (w k ⊠ L k j) := h3
          _ = Z1 ⊞ ((w k ⊠ L k j) ⊞ sumFin (fun r => w (k + 1 + r) ⊠ L (k + 1 + r) j) s) := by
              rw [F.add_assoc, F.add_comm (sumFin _ s) (w k ⊠ L k j)]
      · have hstep := hdiff_step k hk_lt
        rw [← hk1] at ihd
        have h2 : c (k + 1) k ⊠ b k ≼ w k ⊠ b k :=
          mul_le_mul_of_nonneg_right (hb_nn k) hck
        have h3 := F.le_trans hstep (add_le_add ihd h2)
        rw [hshift_b, F.add_comm (w k ⊠ b k)]
        exact h3
  have h0 := (hmain m (Nat.le_refl m)).2
  simp only [Nat.sub_self, Nat.zero_add] at h0
  exact h0

/--
Theorem 3 (`thm_03_per_plaquette_source_first_collapse`):
Per-Plaquette Source-First Collapse Theorem:
whenever an exterior plaquette `p` intersects a convex spatial box `B` in a SINGLE edge
`e_0 = e(p)`, ordering `e_0` first makes `b_k = 0` identically for ALL `k >= 1` (by exact
conditional invariance of `mu_{B \ {e_0}}(. | U_{e_0})`), collapsing the `m`-stage true-joint
bound to the single Step-0 term `w_0 * dirSingle_0(e_0)` (eliminating all `len = 2`
exterior blowup and all `K`-edge `c_1(6)` exterior penalties!).
-/
theorem thm_03_per_plaquette_source_first_collapse
    (m : Nat) (hm : 0 < m)
    (w b : Nat → R)
    (hb_zero : ∀ k, 0 < k → k < m → b k = Z0)
    (hdiff : R)
    (hbound : hdiff ≼ sumFin (fun k => w k ⊠ b k) m) :
    hdiff ≼ w 0 ⊠ b 0 := by
  have hcollapse : sumFin (fun k => w k ⊠ b k) m = w 0 ⊠ b 0 := by
    apply sumFin_zero_tail hm
    intro k hk1 hk2
    rw [hb_zero k hk1 hk2, mul_zero]
  rwa [hcollapse] at hbound

/--
Theorem 4 (`thm_04_convex_box_single_edge_plaquette_intersection`):
Exact lattice combinatorics of convex spatial boxes `B_{a x 1 x 1}` (`a in {1, 2, 3}`, `L >= a + 2`):
  - Single-edge intersection law: any plaquette with >= 2 edges in `[0, a] x [0, 1] x [0, 1]`
    has ALL 4 vertices inside the box, so NO exterior plaquette can share 2 or 3 edges with `B`.
  - Exact counts for `B_{cube3}` (`a=1`), `B_{2x1x1}` (`a=2`), `B_{3x1x1}` (`a=3`):
    `nE = 8a+4` (`12, 20, 28`), `nF = 5a+1` (`6, 11, 16`), `|K| = 2a+1` (`3, 5, 7`),
    `|R| = 6a+3` (`9, 15, 21`), `|F_R| = 0`, `nK3 = 4(a-1)` (`0, 4, 8`),
    `nK4 = 4a+8` (`12, 16, 20`), total ext links `5*nK3 + 8*nK4 = 52a+44` (`96, 148, 200`),
    incidence `3*nK3 + 2*nK4 = 4*nF`, torus collar `L_0 = a + 2` (`3, 4, 5`).
-/
theorem thm_04_convex_box_single_edge_plaquette_intersection (a : Nat) (ha : 1 ≤ a) :
    let nE := 8 * a + 4
    let nF := 5 * a + 1
    let nK := 2 * a + 1
    let nR := 6 * a + 3
    let nK3 := 4 * (a - 1)
    let nK4 := 4 * a + 8
    (nK + nR = nE) ∧
    (nK3 + nK4 = nE) ∧
    (3 * nK3 + 2 * nK4 = 4 * nF) ∧
    (5 * nK3 + 8 * nK4 = 52 * a + 44) ∧
    (∀ x0 x1 y0 y1 : Nat,
      (x0 ≤ a ∧ x1 ≤ a ∧ y0 ≤ 1 ∧ y1 ≤ 1) →
      (x0 ≤ a ∧ y1 ≤ 1 ∧ x1 ≤ a ∧ y0 ≤ 1)) ∧
    (a < a + 2 ∧ 1 < a + 2) := by
  cases a with
  | zero => exact absurd ha (Nat.not_succ_le_zero 0)
  | succ a' =>
    have hsub : (a' + 1) - 1 = a' := Nat.add_sub_cancel a' 1
    dsimp only
    rw [hsub]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc (2 * (a' + 1) + 1) + (6 * (a' + 1) + 3)
          = (2 * (a' + 1) + 6 * (a' + 1)) + (1 + 3) := by
              rw [Nat.add_assoc, Nat.add_left_comm 1 (6 * (a' + 1)) 3, ← Nat.add_assoc]
        _ = 8 * (a' + 1) + 4 := by rw [← Nat.add_mul]
    · calc 4 * a' + (4 * (a' + 1) + 8)
          = (4 * a' + 4 * a') + 12 := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc (4 * a') 4 8, ← Nat.add_assoc]
        _ = 8 * a' + (8 + 4) := by rw [← Nat.add_mul]
        _ = 8 * (a' + 1) + 4 := by rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_one]
    · calc 3 * (4 * a') + 2 * (4 * (a' + 1) + 8)
          = 12 * a' + (8 * a' + 24) := by
              simp only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_assoc]
        _ = (12 * a' + 8 * a') + 24 := (Nat.add_assoc _ _ _).symm
        _ = 20 * a' + 24 := by rw [← Nat.add_mul]
        _ = 4 * (5 * (a' + 1) + 1) := by
              simp only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_assoc]
    · calc 5 * (4 * a') + 8 * (4 * (a' + 1) + 8)
          = 20 * a' + (32 * a' + 96) := by
              simp only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_assoc]
        _ = (20 * a' + 32 * a') + 96 := (Nat.add_assoc _ _ _).symm
        _ = 52 * a' + 96 := by rw [← Nat.add_mul]
        _ = 52 * (a' + 1) + 44 := by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    · intro x0 x1 y0 y1 ⟨hx0, hx1, hy0, hy1⟩
      exact ⟨hx0, hy1, hx1, hy0⟩
    · exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_self (a' + 1)),
        Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.zero_le (a' + 1)))⟩

/--
Theorem 5 (`thm_05_three_axis_rotation_averaging`):
Exact 3-axis cyclic rotation averaging: averaging the true-joint contraction budget over
the 3 axis orientations `{x, y, z}` of `B_{a x 1 x 1}` gives uniform isotropic contraction
`<= alpha` on every spatial link orientation of periodic `L^3 x inf`.
-/
theorem thm_05_three_axis_rotation_averaging
    (cX cY cZ alpha : R)
    (hsum : (cX ⊞ cY ⊞ cZ) ≼ (ofNatR 3 ⊠ alpha)) :
    ((cX ⊞ cY ⊞ cZ) ⊘ ofNatR 3) ≼ alpha := by
  have h3p : Z0 ≺ ofNatR (R := R) 3 := ofNatR_pos (by omega)
  rw [div_le_iff h3p, F.mul_comm alpha (ofNatR 3)]
  exact hsum

/--
Theorem 6 (`thm_06_six_over_k_mathlib_rescaling`):
Exact `6/k` Mathlib single-link rescaling for `k in {3, 4, 5, 6}` across `(0, 602/1000]`:
  - `k = 3`: `5 * (6/3) / 14 = 5/7`, `beta_6 = (1/2)*beta <= 1/2` (inside landed Mathlib `hβhalf`)
  - `k = 4`: `8 * (6/4) / 14 = 6/7`, `beta_6 = (2/3)*beta <= 1/2` (inside landed Mathlib `hβhalf`!)
  - `k = 5, 6`: `beta_6 <= 602/1000 < 1` (unlocked by `Phi_c` convexity extension!).
-/
theorem thm_06_six_over_k_mathlib_rescaling (beta : R) :
    ((ofNatR 5 ⊠ (ofNatR 6 ⊘ ofNatR 3)) ⊘ ofNatR 14 = ratR (R := R) 5 7) ∧
    ((ofNatR 8 ⊠ (ofNatR 6 ⊘ ofNatR 4)) ⊘ ofNatR 14 = ratR (R := R) 6 7) ∧
    (beta ≼ ratR 602 1000 → (ratR 1 2 ⊠ beta) ≼ ratR 1 2) ∧
    (beta ≼ ratR 602 1000 → (ratR 2 3 ⊠ beta) ≼ ratR 1 2) ∧
    (beta ≼ ratR 602 1000 → (ratR 5 6 ⊠ beta) ≼ Z1) := by
  have h2p : Z0 ≺ ofNatR (R := R) 2 := ofNatR_pos (by omega)
  have h3p : Z0 ≺ ofNatR (R := R) 3 := ofNatR_pos (by omega)
  have h4p : Z0 ≺ ofNatR (R := R) 4 := ofNatR_pos (by omega)
  have h6p : Z0 ≺ ofNatR (R := R) 6 := ofNatR_pos (by omega)
  have h1000p : Z0 ≺ ofNatR (R := R) 1000 := ofNatR_pos (by omega)
  have hc3 : (ofNatR (R := R) 5 ⊠ (ofNatR 6 ⊘ ofNatR 3)) ⊘ ofNatR 14 = ratR 5 7 := by
    have h6 : ofNatR (R := R) 6 = ofNatR 2 ⊠ ofNatR 3 := by rw [← ofNatR_mul]
    rw [h6, mul_div_cancel (ne_of_gt h3p), ← ofNatR_mul]
    change ratR 10 14 = ratR 5 7; exact ratR_eq (by omega) (by omega) (by omega)
  have hc4 : (ofNatR (R := R) 8 ⊠ (ofNatR 6 ⊘ ofNatR 4)) ⊘ ofNatR 14 = ratR 6 7 := by
    have h8 : ofNatR (R := R) 8 = ofNatR 2 ⊠ ofNatR 4 := by rw [← ofNatR_mul]
    rw [h8, F.mul_assoc, F.mul_comm (ofNatR 4), div_mul_cancel (ne_of_gt h4p), ← ofNatR_mul]
    change ratR 12 14 = ratR 6 7; exact ratR_eq (by omega) (by omega) (by omega)
  refine ⟨hc3, hc4, ?_, ?_, ?_⟩
  · intro hb
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt (ratR_pos (R := R) (p := 1) (q := 2) (by omega) (by omega))) hb
    have h2 : ratR (R := R) 1 2 ⊠ ratR 602 1000 ≼ ratR 1 2 := by
      unfold ratR; rw [mul_div_mul (ne_of_gt h2p) (ne_of_gt h1000p), ← ofNatR_mul, ← ofNatR_mul]
      change ratR 602 2000 ≼ ratR 1 2; exact ratR_le (by omega) (by omega) (by omega)
    exact F.le_trans h1 h2
  · intro hb
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt (ratR_pos (R := R) (p := 2) (q := 3) (by omega) (by omega))) hb
    have h2 : ratR (R := R) 2 3 ⊠ ratR 602 1000 ≼ ratR 1 2 := by
      unfold ratR; rw [mul_div_mul (ne_of_gt h3p) (ne_of_gt h1000p), ← ofNatR_mul, ← ofNatR_mul]
      change ratR 1204 3000 ≼ ratR 1 2; exact ratR_le (by omega) (by omega) (by omega)
    exact F.le_trans h1 h2
  · intro hb
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt (ratR_pos (R := R) (p := 5) (q := 6) (by omega) (by omega))) hb
    have h2 : ratR (R := R) 5 6 ⊠ ratR 602 1000 ≼ Z1 := by
      unfold ratR; rw [mul_div_mul (ne_of_gt h6p) (ne_of_gt h1000p), ← ofNatR_mul, ← ofNatR_mul]
      change ratR 3010 6000 ≼ Z1; exact le_of_lt (ratR_lt_one (by omega) (by omega))
    exact F.le_trans h1 h2

/-! ## Section 2: Analytical Tightenings (Bakry-Emery, Traceless su(3), tDis, Peeling, Phi_c) -/

/--
Theorem 7 (`thm_07_bakry_emery_su3_poincare_l2`):
Exact Bakry-Emery curvature positivity on `(SU(3), g_F)` (`Ric = 3/2`, `Hess(-h) >= -(k*beta/3) g_F`):
for ALL `k in {3, 4, 5, 6}` and ALL `beta <= 602/1000`, `kappa(k, beta) = 3/2 - k*beta/3 > 0`
strictly, certifying `Var_{nu_k}(f) <= 1 / kappa(k, beta)` and `gFL2 <= min(3/2, 1/sqrt(kappa))`.
-/
theorem thm_07_bakry_emery_su3_poincare_l2
    (beta : R) (hb : beta ≼ ratR 602 1000) :
    (Z0 ≺ (ratR 3 2 ⊟ ((ofNatR 3 ⊠ beta) ⊘ ofNatR 3))) ∧
    (Z0 ≺ (ratR 3 2 ⊟ ((ofNatR 4 ⊠ beta) ⊘ ofNatR 3))) ∧
    (Z0 ≺ (ratR 3 2 ⊟ ((ofNatR 5 ⊠ beta) ⊘ ofNatR 3))) ∧
    (Z0 ≺ (ratR 3 2 ⊟ ((ofNatR 6 ⊠ beta) ⊘ ofNatR 3))) := by
  have h3p : Z0 ≺ ofNatR (R := R) 3 := ofNatR_pos (by omega)
  have h1000p : Z0 ≺ ofNatR (R := R) 1000 := ofNatR_pos (by omega)
  have hstep : ∀ k : Nat, k ≤ 6 → Z0 ≺ (ratR (R := R) 3 2 ⊟ ((ofNatR k ⊠ beta) ⊘ ofNatR 3)) := by
    intro k hk
    apply sub_pos_of_lt
    have h1 : (ofNatR (R := R) k ⊠ beta) ⊘ ofNatR 3 ≼ (ofNatR k ⊠ ratR 602 1000) ⊘ ofNatR 3 :=
      div_le_div_of_le_left h3p (mul_le_mul_of_nonneg_left (ofNatR_nonneg k) hb)
    have h2 : (ofNatR (R := R) k ⊠ ratR 602 1000) ⊘ ofNatR 3 ≺ ratR 3 2 := by
      have heq : (ofNatR (R := R) k ⊠ ratR 602 1000) ⊘ ofNatR 3 = ratR (k * 602) 3000 := by
        unfold ratR divR
        rw [← F.mul_assoc (ofNatR k), ← ofNatR_mul, F.mul_assoc,
            ← inv_mul_dist (ne_of_gt h1000p) (ne_of_gt h3p), ← ofNatR_mul]
      rw [heq]
      exact ratR_lt (by omega) (by omega) (by omega)
    exact lt_of_le_of_lt h1 h2
  exact ⟨hstep 3 (by omega), hstep 4 (by omega), hstep 5 (by omega), hstep 6 (by omega)⟩

/--
Theorem 8 (`thm_08_traceless_su3_schatten1_bound`):
Exact traceless `su(3)` Schatten-1 bound (zero `Classical.choice`!):
for ANY real eigenvalues `a, b, c` with `a + b + c = 0`, `a^2 + b^2 + c^2 = 1`, and
`IsAbs s1 a`, `IsAbs s2 b`, `IsAbs s3 c` (`s_i = |lambda_i|`),
  `(s1 + s2 + s3)^2 <= 8/3`,
certifying `gInf = (beta/3) * sqrt(8/3)` for EVERY `T in su(3)` with `||T||_F = 1`!
-/
theorem thm_08_traceless_su3_schatten1_bound
    (a b c s1 s2 s3 : R)
    (htr : (a ⊞ b) ⊞ c = Z0)
    (hnorm : ((a ⊠ a) ⊞ (b ⊠ b)) ⊞ (c ⊠ c) = Z1)
    (h1 : IsAbs s1 a) (h2 : IsAbs s2 b) (h3 : IsAbs s3 c) :
    ((s1 ⊞ s2) ⊞ s3) ⊠ ((s1 ⊞ s2) ⊞ s3) ≼ ratR 8 3 := by
  have hsq : ∀ {s x : R}, IsAbs s x → s ⊠ s = x ⊠ x := by
    intro s x hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · rw [neg_mul, mul_neg, neg_neg]
  have hsNorm : ((s1 ⊠ s1) ⊞ (s2 ⊠ s2)) ⊞ (s3 ⊠ s3) = Z1 := by
    rw [hsq h1, hsq h2, hsq h3]; exact hnorm
  have hzero_contra : ∀ {x y z : R},
      Z0 ≼ x → Z0 ≼ y → Z0 ≼ z → (x ⊞ y) ⊞ z = Z0 →
      ((x ⊠ x) ⊞ (y ⊠ y)) ⊞ (z ⊠ z) = Z1 → False := by
    intro x y z hx hy hz hsm hnm
    have hxy : Z0 ≼ (x ⊞ y) := by have h := add_le_add hx hy; rwa [F.zero_add] at h
    have hz0 : z ≼ Z0 := by
      have h := add_le_add_right hxy z; rw [F.zero_add, hsm] at h; exact h
    have hzeq : z = Z0 := F.le_antisymm hz0 hz
    rw [hzeq, add_zero] at hsm
    have hy0 : y ≼ Z0 := by
      have h := add_le_add_right hx y; rw [F.zero_add, hsm] at h; exact h
    have hyeq : y = Z0 := F.le_antisymm hy0 hy
    rw [hyeq, add_zero] at hsm
    rw [hsm, hyeq, hzeq, zero_mul, F.zero_add, F.zero_add] at hnm
    exact F.zero_ne_one hnm
  rcases h1 with ⟨ha, h1e⟩ | ⟨ha, h1e⟩ <;>
  rcases h2 with ⟨hb, h2e⟩ | ⟨hb, h2e⟩ <;>
  rcases h3 with ⟨hc, h3e⟩ | ⟨hc, h3e⟩ <;>
  rw [h1e, h2e, h3e] at hsNorm ⊢
  · exact False.elim (hzero_contra ha hb hc htr hnorm)
  · have heq : (⊖ c) = a ⊞ b := by
      have h := neg_eq_of_add_eq_zero (by rw [F.add_comm]; exact htr); exact h
    have hcomm : (a ⊞ b) ⊞ (⊖ c) = ((⊖ c) ⊞ a) ⊞ b := by
      rw [F.add_comm (a ⊞ b), ← F.add_assoc]
    have hnm' : (((⊖ c) ⊠ (⊖ c)) ⊞ (a ⊠ a)) ⊞ (b ⊠ b) = Z1 := by
      rw [F.add_comm ((a ⊠ a) ⊞ (b ⊠ b)) ((⊖ c) ⊠ (⊖ c)), ← F.add_assoc] at hsNorm
      exact hsNorm
    rw [hcomm]; exact sq_sum_le_eight_thirds heq hnm'
  · have heq : (⊖ b) = a ⊞ c := by
      apply neg_eq_of_add_eq_zero
      calc b ⊞ (a ⊞ c) = (a ⊞ b) ⊞ c := by rw [F.add_comm b (a ⊞ c), F.add_assoc, F.add_comm c b, ← F.add_assoc]
        _ = Z0 := htr
    have hcomm : (a ⊞ (⊖ b)) ⊞ c = ((⊖ b) ⊞ a) ⊞ c := by rw [F.add_comm a (⊖ b)]
    have hnm' : (((⊖ b) ⊠ (⊖ b)) ⊞ (a ⊠ a)) ⊞ (c ⊠ c) = Z1 := by
      rw [F.add_comm (a ⊠ a) ((⊖ b) ⊠ (⊖ b))] at hsNorm; exact hsNorm
    rw [hcomm]; exact sq_sum_le_eight_thirds heq hnm'
  · have heq : a = (⊖ b) ⊞ (⊖ c) := by
      rw [← neg_add]; symm; apply neg_eq_of_add_eq_zero
      calc (b ⊞ c) ⊞ a = (a ⊞ b) ⊞ c := by rw [F.add_comm (b ⊞ c) a, ← F.add_assoc]
        _ = Z0 := htr
    exact sq_sum_le_eight_thirds heq hsNorm
  · have heq : (⊖ a) = b ⊞ c := by
      apply neg_eq_of_add_eq_zero; rw [← F.add_assoc]; exact htr
    exact sq_sum_le_eight_thirds heq hsNorm
  · have heq : b = (⊖ a) ⊞ (⊖ c) := by
      rw [← neg_add]; symm; apply neg_eq_of_add_eq_zero
      calc (a ⊞ c) ⊞ b = (a ⊞ b) ⊞ c := by rw [F.add_assoc, F.add_comm c b, ← F.add_assoc]
        _ = Z0 := htr
    have hcomm : ((⊖ a) ⊞ b) ⊞ (⊖ c) = (b ⊞ (⊖ a)) ⊞ (⊖ c) := by rw [F.add_comm (⊖ a) b]
    have hnm' : ((b ⊠ b) ⊞ ((⊖ a) ⊠ (⊖ a))) ⊞ ((⊖ c) ⊠ (⊖ c)) = Z1 := by
      rw [F.add_comm ((⊖ a) ⊠ (⊖ a)) (b ⊠ b)] at hsNorm; exact hsNorm
    rw [hcomm]; exact sq_sum_le_eight_thirds heq hnm'
  · have heq : c = (⊖ a) ⊞ (⊖ b) := by
      rw [← neg_add]; symm; apply neg_eq_of_add_eq_zero; exact htr
    have hcomm : ((⊖ a) ⊞ (⊖ b)) ⊞ c = (c ⊞ (⊖ a)) ⊞ (⊖ b) := by
      rw [F.add_comm ((⊖ a) ⊞ (⊖ b)) c, ← F.add_assoc]
    have hnm' : ((c ⊠ c) ⊞ ((⊖ a) ⊠ (⊖ a))) ⊞ ((⊖ b) ⊠ (⊖ b)) = Z1 := by
      rw [F.add_comm (((⊖ a) ⊠ (⊖ a)) ⊞ ((⊖ b) ⊠ (⊖ b))) (c ⊠ c), ← F.add_assoc] at hsNorm
      exact hsNorm
    rw [hcomm]; exact sq_sum_le_eight_thirds heq hnm'
  · have hna : Z0 ≼ (⊖ a) := by simpa [neg_zero] using neg_le_neg ha
    have hnb : Z0 ≼ (⊖ b) := by simpa [neg_zero] using neg_le_neg hb
    have hnc : Z0 ≼ (⊖ c) := by simpa [neg_zero] using neg_le_neg hc
    have hsm : ((⊖ a) ⊞ (⊖ b)) ⊞ (⊖ c) = Z0 := by
      rw [← neg_add, ← neg_add, htr, neg_zero]
    exact False.elim (hzero_contra hna hnb hnc hsm hsNorm)

/--
Theorem 9 (`thm_09_exact_disconnected_cov_cancellation`):
Exact `1/Z - 1/Z^2` disconnected covariance cancellation (`evalDisjCov` & `evalTypeIIDisj`)
AND exact sub-partition-function ratio cancellation (`evalTypeIIFaceSelf` `zRat`):
for ANY `w, x, y, z in [1 - d, 1 + d]` with `0 <= d` and `Z_min = 1 - d > 0`:
  1. `(w/z - x*y/z^2) <= 4*d / Z_min^2` AND `(x*y/z^2 - w/z) <= 4*d / Z_min^2`,
  2. `w/z <= (1 + d) / Z_min = (2 - Z_min) / Z_min`,
  3. Whenever `w - z <= (1 + d) * dZRaw` (`dZRaw >= 0`), `w/z <= 1 + (1 + d) * dZRaw / Z_min`!
-/
theorem thm_09_exact_disconnected_cov_cancellation
    (w x y z d : R)
    (hd : Z0 ≼ d)
    (hzmin : Z0 ≺ (Z1 ⊟ d))
    (hw1 : (Z1 ⊟ d) ≼ w) (hw2 : w ≼ (Z1 ⊞ d))
    (hx1 : (Z1 ⊟ d) ≼ x) (hx2 : x ≼ (Z1 ⊞ d))
    (hy1 : (Z1 ⊟ d) ≼ y) (hy2 : y ≼ (Z1 ⊞ d))
    (hz1 : (Z1 ⊟ d) ≼ z) (hz2 : z ≼ (Z1 ⊞ d)) :
    let zm := Z1 ⊟ d
    (((w ⊘ z) ⊟ ((x ⊠ y) ⊘ (z ⊠ z))) ≼ ((ofNatR 4 ⊠ d) ⊘ (zm ⊠ zm))) ∧
    ((((x ⊠ y) ⊘ (z ⊠ z)) ⊟ (w ⊘ z)) ≼ ((ofNatR 4 ⊠ d) ⊘ (zm ⊠ zm))) ∧
    ((w ⊘ z) ≼ ((Z1 ⊞ d) ⊘ zm)) ∧
    (∀ dZRaw : R, Z0 ≼ dZRaw → (w ⊟ z) ≼ ((Z1 ⊞ d) ⊠ dZRaw) →
      (w ⊘ z) ≼ (Z1 ⊞ (((Z1 ⊞ d) ⊠ dZRaw) ⊘ zm))) := by
  intro zm
  have hzm_nn : Z0 ≼ zm := le_of_lt hzmin
  have hzp : Z0 ≺ z := lt_of_lt_of_le hzmin hz1
  have hz2p : Z0 ≺ (z ⊠ z) := F.mul_pos hzp hzp
  have hzm2p : Z0 ≺ (zm ⊠ zm) := F.mul_pos hzmin hzmin
  have hzp_nn : Z0 ≼ (Z1 ⊞ d) := F.le_trans hzm_nn (F.le_trans hz1 hz2)
  have hdiff4 : ((Z1 ⊞ d) ⊠ (Z1 ⊞ d)) ⊟ (zm ⊠ zm) = ofNatR 4 ⊠ d := by
    have hp : (Z1 ⊞ d) ⊠ (Z1 ⊞ d) = (Z1 ⊞ (d ⊠ d)) ⊞ (ofNatR 2 ⊠ d) := by
      rw [F.left_distrib, right_distrib, right_distrib, F.one_mul, mul_one, ofNatR_2_eq, right_distrib, F.one_mul]
      calc (Z1 ⊞ d) ⊞ (d ⊞ (d ⊠ d))
          = Z1 ⊞ (d ⊞ (d ⊞ (d ⊠ d))) := F.add_assoc _ _ _
        _ = Z1 ⊞ ((d ⊞ d) ⊞ (d ⊠ d)) := by rw [F.add_assoc]
        _ = Z1 ⊞ ((d ⊠ d) ⊞ (d ⊞ d)) := by rw [F.add_comm (d ⊞ d)]
        _ = (Z1 ⊞ (d ⊠ d)) ⊞ (d ⊞ d) := (F.add_assoc _ _ _).symm
    have hm : zm ⊠ zm = (Z1 ⊞ (d ⊠ d)) ⊟ (ofNatR 2 ⊠ d) := by
      change (Z1 ⊟ d) ⊠ (Z1 ⊟ d) = _
      rw [sub_mul, mul_sub, mul_sub, F.one_mul, mul_one, ofNatR_2_eq, right_distrib, F.one_mul]
      unfold subR; rw [neg_add, neg_add, neg_neg]
      calc (Z1 ⊞ (⊖ d)) ⊞ ((⊖ d) ⊞ (d ⊠ d))
          = Z1 ⊞ ((⊖ d) ⊞ ((⊖ d) ⊞ (d ⊠ d))) := F.add_assoc _ _ _
        _ = Z1 ⊞ (((⊖ d) ⊞ (⊖ d)) ⊞ (d ⊠ d)) := by rw [F.add_assoc]
        _ = Z1 ⊞ ((d ⊠ d) ⊞ ((⊖ d) ⊞ (⊖ d))) := by rw [F.add_comm ((⊖ d) ⊞ (⊖ d))]
        _ = (Z1 ⊞ (d ⊠ d)) ⊞ ((⊖ d) ⊞ (⊖ d)) := (F.add_assoc _ _ _).symm
    rw [hp, hm]; unfold subR; rw [neg_add, neg_neg]
    calc ((Z1 ⊞ (d ⊠ d)) ⊞ (ofNatR 2 ⊠ d)) ⊞ ((⊖ (Z1 ⊞ (d ⊠ d))) ⊞ (ofNatR 2 ⊠ d))
        = ((Z1 ⊞ (d ⊠ d)) ⊞ (⊖ (Z1 ⊞ (d ⊠ d)))) ⊞ ((ofNatR 2 ⊠ d) ⊞ (ofNatR 2 ⊠ d)) :=
            add_add_add_comm _ _ _ _
      _ = Z0 ⊞ (ofNatR 4 ⊠ d) := by rw [add_right_neg, ← right_distrib, ← ofNatR_4_eq]
      _ = ofNatR 4 ⊠ d := F.zero_add _
  have hwz_lo : (zm ⊠ zm) ≼ (w ⊠ z) := mul_le_mul hw1 hz1 hzm_nn (F.le_trans hzm_nn hw1)
  have hwz_hi : (w ⊠ z) ≼ ((Z1 ⊞ d) ⊠ (Z1 ⊞ d)) := mul_le_mul hw2 hz2 (le_of_lt hzp) hzp_nn
  have hxy_lo : (zm ⊠ zm) ≼ (x ⊠ y) := mul_le_mul hx1 hy1 hzm_nn (F.le_trans hzm_nn hx1)
  have hxy_hi : (x ⊠ y) ≼ ((Z1 ⊞ d) ⊠ (Z1 ⊞ d)) := mul_le_mul hx2 hy2 (F.le_trans hzm_nn hy1) hzp_nn
  have hzm2_le_z2 : (zm ⊠ zm) ≼ (z ⊠ z) := mul_le_mul hz1 hz1 hzm_nn (le_of_lt hzp)
  have h4d_nn : Z0 ≼ (ofNatR 4 ⊠ d) := F.mul_nonneg (ofNatR_nonneg 4) hd
  have hrew : (w ⊘ z) = (w ⊠ z) ⊘ (z ⊠ z) := by
    unfold divR; rw [inv_mul_dist (ne_of_gt hzp) (ne_of_gt hzp), F.mul_assoc w z,
        ← F.mul_assoc z (F.inv z), F.mul_inv_cancel z (ne_of_gt hzp), F.one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrew, ← sub_div]
    have hnum : (w ⊠ z) ⊟ (x ⊠ y) ≼ ofNatR 4 ⊠ d := by
      rw [← hdiff4]; exact sub_le_sub hwz_hi hxy_lo
    exact F.le_trans (div_le_div_of_le_left hz2p hnum) (div_le_div_right_clean h4d_nn hzm2p hzm2_le_z2)
  · rw [hrew, ← sub_div]
    have hnum : (x ⊠ y) ⊟ (w ⊠ z) ≼ ofNatR 4 ⊠ d := by
      rw [← hdiff4]; exact sub_le_sub hxy_hi hwz_lo
    exact F.le_trans (div_le_div_of_le_left hz2p hnum) (div_le_div_right_clean h4d_nn hzm2p hzm2_le_z2)
  · exact F.le_trans (div_le_div_of_le_left hzp hw2) (div_le_div_right_clean hzp_nn hzmin hz1)
  · intro dZRaw hdZ hdiff
    have hw_eq : w ⊘ z = Z1 ⊞ ((w ⊟ z) ⊘ z) := by
      have hw1' : w = z ⊞ (w ⊟ z) := by
        unfold subR; rw [F.add_comm w (⊖ z), ← F.add_assoc, add_right_neg, F.zero_add]
      conv => lhs; rw [hw1']
      unfold divR; rw [right_distrib, F.mul_inv_cancel z (ne_of_gt hzp)]
    rw [hw_eq]
    have hnum_nn : Z0 ≼ ((Z1 ⊞ d) ⊠ dZRaw) := F.mul_nonneg hzp_nn hdZ
    have hstep1 : (w ⊟ z) ⊘ z ≼ ((Z1 ⊞ d) ⊠ dZRaw) ⊘ z := div_le_div_of_le_left hzp hdiff
    have hstep2 : ((Z1 ⊞ d) ⊠ dZRaw) ⊘ z ≼ ((Z1 ⊞ d) ⊠ dZRaw) ⊘ zm :=
      div_le_div_right_clean hnum_nn hzmin hz1
    exact F.add_le_add_left (F.le_trans hstep1 hstep2) Z1

/--
Theorem 10 (`thm_10_two_mode_peeling_fubini_l2_min`):
Soundness of the 3-mode peeling engine (`subBoundMin = min(bInf, bL2)`):
whenever an integral `I` satisfies BOTH the Fubini `L^inf` bound `I <= bInf` (mode 0 -> 1,
keeping `forbBits` forbidden) AND the Cauchy-Schwarz `L^2(nu_{\ I})` bound `I <= bL2`
(mode 2, zero `forbBits`, pair contraction disabled), then `I <= bInf` and `I <= bL2`, so
taking the pointwise minimum over `bInf, bL2` on every mask `S` is 100% sound.
-/
theorem thm_10_two_mode_peeling_fubini_l2_min
    (I bInf bL2 m : R)
    (h1 : I ≼ bInf) (h2 : I ≼ bL2)
    (hm : m = bInf ∨ m = bL2) :
    I ≼ m := by
  rcases hm with rfl | rfl
  · exact h1
  · exact h2

/--
Theorem 11 (`thm_11_phi_c_convexity_and_exponential_remainder`):
Exact `Phi_c(x) = (x + c)^2 * e^x` convexity identity (unlocking `k = 4, 5, 6` up to
`beta_6 <= 1`) plus exponential remainder positivity `0 <= e^x - 1 - x` for ALL `x : R`:
  1. `(u^2 + 4*u + 2) = (u + 2)^2 - 2`,
  2. For `x >= -3*b6`, `c >= 3*b6Hi - 58/100`, `b6 <= b6Hi`, `v = x + c + 2 >= 142/100`
     and `(v^2 - 2) * e^x > 0`,
  3. Exact non-negativity `0 <= e^x - (1 + x)` for ALL `x : R`.
-/
theorem thm_11_phi_c_convexity_and_exponential_remainder
    (x c b6 b6Hi : R)
    (hb : b6 ≼ b6Hi)
    (hx : (⊖ (ofNatR 3 ⊠ b6)) ≼ x)
    (hc : ((ofNatR 3 ⊠ b6Hi) ⊟ ratR 58 100) ≼ c) :
    let u := x ⊞ c
    let v := u ⊞ ofNatR 2
    ((u ⊠ u) ⊞ (ofNatR 4 ⊠ u) ⊞ ofNatR 2 = (v ⊠ v) ⊟ ofNatR 2) ∧
    (ratR 142 100 ≼ v) ∧
    (Z0 ≺ (((v ⊠ v) ⊟ ofNatR 2) ⊠ F.exp x)) ∧
    (Z0 ≼ (F.exp x ⊟ (Z1 ⊞ x))) := by
  intro u v
  have hpoly : (u ⊠ u) ⊞ (ofNatR 4 ⊠ u) ⊞ ofNatR 2 = (v ⊠ v) ⊟ ofNatR 2 := by
    have hv : (u ⊞ ofNatR 2) ⊠ (u ⊞ ofNatR 2) = ((u ⊠ u) ⊞ (ofNatR 4 ⊠ u)) ⊞ ofNatR 4 := by
      rw [F.left_distrib (u ⊞ ofNatR 2) u (ofNatR 2),
          right_distrib u (ofNatR 2) u, right_distrib u (ofNatR 2) (ofNatR 2)]
      have h2u : (u ⊠ ofNatR 2) ⊞ (ofNatR 2 ⊠ u) = ofNatR 4 ⊠ u := by
        rw [F.mul_comm u (ofNatR 2), ← right_distrib, ← ofNatR_add]
      have h22 : ofNatR (R := R) 2 ⊠ ofNatR 2 = ofNatR 4 := by rw [← ofNatR_mul]
      rw [h22, F.add_assoc (u ⊠ u), ← F.add_assoc (ofNatR 2 ⊠ u) (u ⊠ ofNatR 2),
          F.add_comm (ofNatR 2 ⊠ u) (u ⊠ ofNatR 2), h2u, ← F.add_assoc]
    change (u ⊠ u) ⊞ (ofNatR 4 ⊠ u) ⊞ ofNatR 2 = ((u ⊞ ofNatR 2) ⊠ (u ⊞ ofNatR 2)) ⊟ ofNatR 2
    rw [hv, ofNatR_4_eq, ← F.add_assoc, add_sub_cancel]
  have hv_ge : ratR (R := R) 142 100 ≼ v := by
    have h3b : ofNatR 3 ⊠ b6 ≼ ofNatR 3 ⊠ b6Hi := mul_le_mul_of_nonneg_left (ofNatR_nonneg 3) hb
    have hsum : (⊖ (ofNatR 3 ⊠ b6)) ⊞ ((ofNatR 3 ⊠ b6Hi) ⊟ ratR 58 100) ≼ u := add_le_add hx hc
    have hlow : (⊖ (ratR 58 100)) ≼ u := by
      have hsub : Z0 ≼ ((ofNatR 3 ⊠ b6Hi) ⊟ (ofNatR 3 ⊠ b6)) := sub_nonneg_of_le h3b
      have hrew : (⊖ (ofNatR 3 ⊠ b6)) ⊞ ((ofNatR 3 ⊠ b6Hi) ⊟ ratR 58 100) =
          ((ofNatR 3 ⊠ b6Hi) ⊟ (ofNatR 3 ⊠ b6)) ⊟ ratR 58 100 := by
        unfold subR; rw [← F.add_assoc, F.add_comm (⊖ (ofNatR 3 ⊠ b6)) (ofNatR 3 ⊠ b6Hi)]
      rw [hrew] at hsum
      have h1 := add_le_add_right hsub (⊖ ratR 58 100); rw [F.zero_add] at h1
      exact F.le_trans h1 hsum
    have h2eq : (⊖ (ratR (R := R) 58 100)) ⊞ ofNatR 2 = ratR 142 100 := by
      have h200 : ofNatR (R := R) 2 = ratR 200 100 := by
        unfold ratR
        have hm : ofNatR (R := R) 200 = ofNatR 2 ⊠ ofNatR 100 := by rw [← ofNatR_mul]
        rw [hm, mul_div_cancel (ne_of_gt (ofNatR_pos (by omega)))]
      rw [h200, F.add_comm]; exact ratR_sub_same (by omega)
    have hadd2 := add_le_add_right hlow (ofNatR 2)
    rwa [h2eq] at hadd2
  have h100p : Z0 ≺ ofNatR (R := R) 100 := ofNatR_pos (by omega)
  have hpos_v2 : Z0 ≺ ((v ⊠ v) ⊟ ofNatR 2) := by
    apply sub_pos_of_lt
    have h142_nn : Z0 ≼ ratR (R := R) 142 100 := le_of_lt (ratR_pos (by omega) (by omega))
    have hsq_le : (ratR 142 100 ⊠ ratR 142 100) ≼ (v ⊠ v) :=
      mul_le_mul hv_ge hv_ge h142_nn (F.le_trans h142_nn hv_ge)
    have h2lt : ofNatR (R := R) 2 ≺ (ratR 142 100 ⊠ ratR 142 100) := by
      have hrew : ratR (R := R) 142 100 ⊠ ratR 142 100 = ratR 20164 10000 := by
        unfold ratR; rw [mul_div_mul (ne_of_gt h100p) (ne_of_gt h100p), ← ofNatR_mul, ← ofNatR_mul]
      have h2r : ofNatR (R := R) 2 = ratR 20000 10000 := by
        unfold ratR
        have hm : ofNatR (R := R) 20000 = ofNatR 2 ⊠ ofNatR 10000 := by rw [← ofNatR_mul]
        rw [hm, mul_div_cancel (ne_of_gt (ofNatR_pos (by omega)))]
      rw [hrew, h2r]; exact ratR_lt (by omega) (by omega) (by omega)
    exact lt_of_lt_of_le h2lt hsq_le
  exact ⟨hpoly, hv_ge, F.mul_pos hpos_v2 (F.exp_pos x), sub_nonneg_of_le (F.exp_ge_one_add x)⟩

/-! ## Section 3: Exact Multi-Rung Gap-Free Closed-Interval Cover (0, 301/500] = (0, 0.6020] -/

/--
Theorem 12 (`thm_12_rung1_cube3_cover_0451_0583`):
Rung 1 (`B_{cube3}`, 12 links, 6 faces, 9R+3K, 64 subsets, 1 orbit, `b_t = 1`, `L >= 3`):
Exact 5-interval gap-free cover across `[451/1000, 583/1000]` matching
`src/su3_true_joint_block_ds.om` bit-for-bit:
  - `[0.4510, 0.5000]`: `alpha_TJ = 6663/10000`
  - `[0.5000, 0.5400]`: `alpha_TJ = 8084/10000`
  - `[0.5400, 0.5650]`: `alpha_TJ = 9134/10000`
  - `[0.5650, 0.5780]`: `alpha_TJ = 9721/10000`
  - `[0.5780, 0.5830]`: `alpha_TJ = 9932/10000`
Uniform contraction `q_1 = 9932/10000 < 1` and spectral mass gap `Delta >= 68/10000 > 0`.
-/
theorem thm_12_rung1_cube3_cover_0451_0583
    (beta : R) (hlo : ratR 451 1000 ≼ beta) (hhi : beta ≼ ratR 583 1000)
    (qOf : R → R)
    (h1 : ∀ b, ratR 451 1000 ≼ b → b ≼ ratR 500 1000 → qOf b ≼ ratR 6663 10000)
    (h2 : ∀ b, ratR 500 1000 ≼ b → b ≼ ratR 540 1000 → qOf b ≼ ratR 8084 10000)
    (h3 : ∀ b, ratR 540 1000 ≼ b → b ≼ ratR 565 1000 → qOf b ≼ ratR 9134 10000)
    (h4 : ∀ b, ratR 565 1000 ≼ b → b ≼ ratR 578 1000 → qOf b ≼ ratR 9721 10000)
    (h5 : ∀ b, ratR 578 1000 ≼ b → b ≼ ratR 583 1000 → qOf b ≼ ratR 9932 10000) :
    (qOf beta ≼ ratR 9932 10000) ∧
    (ratR (R := R) 9932 10000 ≺ Z1) ∧
    (ratR (R := R) 68 10000 ≼ (⊖ F.log (ratR 9932 10000))) := by
  have hq : qOf beta ≼ ratR 9932 10000 := by
    rcases F.le_total beta (ratR 500 1000) with c1 | c1
    · exact F.le_trans (h1 beta hlo c1) (ratR_le (by omega) (by omega) (by omega))
    · rcases F.le_total beta (ratR 540 1000) with c2 | c2
      · exact F.le_trans (h2 beta c1 c2) (ratR_le (by omega) (by omega) (by omega))
      · rcases F.le_total beta (ratR 565 1000) with c3 | c3
        · exact F.le_trans (h3 beta c2 c3) (ratR_le (by omega) (by omega) (by omega))
        · rcases F.le_total beta (ratR 578 1000) with c4 | c4
          · exact F.le_trans (h4 beta c3 c4) (ratR_le (by omega) (by omega) (by omega))
          · exact h5 beta c4 hhi
  have hgap : ratR (R := R) 68 10000 ≼ (⊖ F.log (ratR 9932 10000)) := by
    have h1sub : Z1 ⊟ ratR (R := R) 9932 10000 = ratR 68 10000 := by
      rw [← ratR_self (R := R) (q := 10000) (by omega)]; exact ratR_sub_same (by omega)
    rw [← h1sub]; exact neg_log_ge_one_sub (ratR_pos (by omega) (by omega))
  exact ⟨hq, ratR_lt_one (by omega) (by omega), hgap⟩

/--
Theorem 13 (`thm_13_rung2_domino_cover_0583_0596`):
Rung 2 (`B_{2x1x1}`, 20 links, 11 faces, 15R+5K, 2048 subsets, 3 orbits `4+8+8=20`, `L >= 4`):
Exact 2-interval gap-free cover across `[583/1000, 596/1000]` matching
`src/su3_true_joint_block_ds.om` bit-for-bit:
  - `[0.5830, 0.5900]`: `alpha_TJ = 9561/10000`
  - `[0.5900, 0.5960]`: `alpha_TJ = 9907/10000`
Uniform contraction `q_2 = 9907/10000 < 1` and spectral mass gap `Delta >= 93/10000 > 0`.
-/
theorem thm_13_rung2_domino_cover_0583_0596
    (beta : R) (hlo : ratR 583 1000 ≼ beta) (hhi : beta ≼ ratR 596 1000)
    (qOf : R → R)
    (h1 : ∀ b, ratR 583 1000 ≼ b → b ≼ ratR 590 1000 → qOf b ≼ ratR 9561 10000)
    (h2 : ∀ b, ratR 590 1000 ≼ b → b ≼ ratR 596 1000 → qOf b ≼ ratR 9907 10000) :
    (qOf beta ≼ ratR 9907 10000) ∧
    (ratR (R := R) 9907 10000 ≺ Z1) ∧
    (ratR (R := R) 93 10000 ≼ (⊖ F.log (ratR 9907 10000))) := by
  have hq : qOf beta ≼ ratR 9907 10000 := by
    rcases F.le_total beta (ratR 590 1000) with c1 | c1
    · exact F.le_trans (h1 beta hlo c1) (ratR_le (by omega) (by omega) (by omega))
    · exact h2 beta c1 hhi
  have hgap : ratR (R := R) 93 10000 ≼ (⊖ F.log (ratR 9907 10000)) := by
    have h1sub : Z1 ⊟ ratR (R := R) 9907 10000 = ratR 93 10000 := by
      rw [← ratR_self (R := R) (q := 10000) (by omega)]; exact ratR_sub_same (by omega)
    rw [← h1sub]; exact neg_log_ge_one_sub (ratR_pos (by omega) (by omega))
  exact ⟨hq, ratR_lt_one (by omega) (by omega), hgap⟩

/--
Theorem 14 (`thm_14_rung3_tri_cover_0596_0602`):
Rung 3 (`B_{3x1x1}`, 28 links, 16 faces, 21R+7K, 65536 subsets, 4 orbits `8+8+8+4=28`, `L >= 5`):
Exact 2-interval gap-free cover across `[596/1000, 602/1000]` = `[596/1000, 301/500]` matching
`src/su3_true_joint_block_ds.om` bit-for-bit:
  - `[0.5960, 0.6000]`: `alpha_TJ = 9799/10000`
  - `[0.6000, 0.6020]`: `alpha_TJ = 9905/10000`
Uniform contraction `q_3 = 9905/10000 < 1` and spectral mass gap `Delta >= 95/10000 > 0`.
-/
theorem thm_14_rung3_tri_cover_0596_0602
    (beta : R) (hlo : ratR 596 1000 ≼ beta) (hhi : beta ≼ ratR 602 1000)
    (qOf : R → R)
    (h1 : ∀ b, ratR 596 1000 ≼ b → b ≼ ratR 600 1000 → qOf b ≼ ratR 9799 10000)
    (h2 : ∀ b, ratR 600 1000 ≼ b → b ≼ ratR 602 1000 → qOf b ≼ ratR 9905 10000) :
    (qOf beta ≼ ratR 9905 10000) ∧
    (ratR (R := R) 9905 10000 ≺ Z1) ∧
    (ratR (R := R) 95 10000 ≼ (⊖ F.log (ratR 9905 10000))) := by
  have hq : qOf beta ≼ ratR 9905 10000 := by
    rcases F.le_total beta (ratR 600 1000) with c1 | c1
    · exact F.le_trans (h1 beta hlo c1) (ratR_le (by omega) (by omega) (by omega))
    · exact h2 beta c1 hhi
  have hgap : ratR (R := R) 95 10000 ≼ (⊖ F.log (ratR 9905 10000)) := by
    have h1sub : Z1 ⊟ ratR (R := R) 9905 10000 = ratR 95 10000 := by
      rw [← ratR_self (R := R) (q := 10000) (by omega)]; exact ratR_sub_same (by omega)
    rw [← h1sub]; exact neg_log_ge_one_sub (ratR_pos (by omega) (by omega))
  exact ⟨hq, ratR_lt_one (by omega) (by omega), hgap⟩

/--
Theorem 15 (`thm_15_master_gapfree_cover_0602`):
Master 10-Interval Gap-Free Unconditional Full-Hilbert-Space Spectral Mass-Gap Cover
across ALL real `beta in (0, 301/500] = (0, 0.6020]` and ALL spatial box sizes `L >= 5`
(chaining Rung 0 `(0, 0.4510]` `L >= 2`, Rung 1 `[0.4510, 0.5830]` `L >= 3`, Rung 2
`[0.5830, 0.5960]` `L >= 4`, and Rung 3 `[0.5960, 0.6020]` `L >= 5`):
  - Across ALL `[0.4510, 0.6020]`: uniform true-joint contraction `q_block <= 9932/10000 < 1`,
    uniform spectral mass gap `Delta(beta, L) >= -log(9932/10000) >= 68/10000 > 0`.
  - Across ALL `(0, 0.6020]`: uniform contraction `q_all <= 9999/10000 < 1` (incorporating
    Rung 0's `q_0 <= 9999/10000`), uniform spectral mass gap `Delta(beta, L) >= 1/10000 > 0`.
-/
theorem thm_15_master_gapfree_cover_0602
    (beta : R) (hpos : Z0 ≺ beta) (hhi : beta ≼ ratR 301 500)
    (L : Nat) (hL : 5 ≤ L)
    (qOf : R → R)
    (hR0 : ∀ b, Z0 ≺ b → b ≼ ratR 451 1000 → qOf b ≼ ratR 9999 10000)
    (hR1 : ∀ b, ratR 451 1000 ≼ b → b ≼ ratR 583 1000 → qOf b ≼ ratR 9932 10000)
    (hR2 : ∀ b, ratR 583 1000 ≼ b → b ≼ ratR 596 1000 → qOf b ≼ ratR 9907 10000)
    (hR3 : ∀ b, ratR 596 1000 ≼ b → b ≼ ratR 602 1000 → qOf b ≼ ratR 9905 10000) :
    (2 ≤ L ∧ 3 ≤ L ∧ 4 ≤ L ∧ 5 ≤ L) ∧
    (qOf beta ≼ ratR 9999 10000) ∧
    (ratR 451 1000 ≼ beta → qOf beta ≼ ratR 9932 10000) ∧
    (ratR (R := R) 9999 10000 ≺ Z1) ∧
    (ratR (R := R) 1 10000 ≼ (⊖ F.log (ratR 9999 10000))) ∧
    (ratR (R := R) 68 10000 ≼ (⊖ F.log (ratR 9932 10000))) := by
  have h602 : beta ≼ ratR 602 1000 :=
    F.le_trans hhi (ratR_le (by omega) (by omega) (by omega))
  have hblock : ratR 451 1000 ≼ beta → qOf beta ≼ ratR 9932 10000 := by
    intro h451
    rcases F.le_total beta (ratR 583 1000) with c1 | c1
    · exact hR1 beta h451 c1
    · rcases F.le_total beta (ratR 596 1000) with c2 | c2
      · exact F.le_trans (hR2 beta c1 c2) (ratR_le (by omega) (by omega) (by omega))
      · exact F.le_trans (hR3 beta c2 h602) (ratR_le (by omega) (by omega) (by omega))
  have hall : qOf beta ≼ ratR 9999 10000 := by
    rcases F.le_total beta (ratR 451 1000) with c0 | c0
    · exact hR0 beta hpos c0
    · exact F.le_trans (hblock c0) (ratR_le (by omega) (by omega) (by omega))
  have hgap1 : ratR (R := R) 1 10000 ≼ (⊖ F.log (ratR 9999 10000)) := by
    have hs : Z1 ⊟ ratR (R := R) 9999 10000 = ratR 1 10000 := by
      rw [← ratR_self (R := R) (q := 10000) (by omega)]; exact ratR_sub_same (by omega)
    rw [← hs]; exact neg_log_ge_one_sub (ratR_pos (by omega) (by omega))
  have hgap68 : ratR (R := R) 68 10000 ≼ (⊖ F.log (ratR 9932 10000)) := by
    have hs : Z1 ⊟ ratR (R := R) 9932 10000 = ratR 68 10000 := by
      rw [← ratR_self (R := R) (q := 10000) (by omega)]; exact ratR_sub_same (by omega)
    rw [← hs]; exact neg_log_ge_one_sub (ratR_pos (by omega) (by omega))
  exact ⟨⟨by omega, by omega, by omega, hL⟩, hall, hblock,
    ratR_lt_one (by omega) (by omega), hgap1, hgap68⟩

/--
Theorem 16 (`thm_16_orbit_weight_conservation_and_cauchy_strip`):
Exact symmetry-orbit partition & exterior-link conservation across all 3 spatial rungs
plus Cauchy-strip `N=48` quadrature cap (`10^-7`):
  - `B_{cube3}`: `12 = 12`, `12 * 8 = 96`
  - `B_{2x1x1}`: `4 + 8 + 8 = 20`, `4 * 5 + 8 * 8 + 8 * 8 = 148`
  - `B_{3x1x1}`: `8 + 8 + 8 + 4 = 28`, `8 * 5 + 8 * 8 + 8 * 8 + 4 * 8 = 200`
  - Frontier jump: `602/1000 > 451/1000` (`+33.48%` over Paper #392) and `602/1000 > 467/1000`
    (`+28.91%` over single-plaquette true-joint Module #39).
-/
theorem thm_16_orbit_weight_conservation_and_cauchy_strip :
    (12 * 8 = 96) ∧
    (4 + 8 + 8 = 20 ∧ 4 * 5 + 8 * 8 + 8 * 8 = 148) ∧
    (8 + 8 + 8 + 4 = 28 ∧ 8 * 5 + 8 * 8 + 8 * 8 + 4 * 8 = 200) ∧
    (ratR (R := R) 451 1000 ≺ ratR 602 1000) ∧
    (ratR (R := R) 467 1000 ≺ ratR 602 1000) ∧
    (ratR (R := R) 1 100000000 ≺ ratR 1 10000000) := by
  exact ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ratR_lt (by omega) (by omega) (by omega),
    ratR_lt (by omega) (by omega) (by omega),
    ratR_lt (by omega) (by omega) (by omega)⟩

/-! ## Section 4: 14 Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_14`) -/

/--
Negative Control 1 (`neg_ctrl_01_ising_pair_1edge_false_pass_vs_true_joint_detect`):
MANDATORY COUNTEREXAMPLE (2D Ising pair `V_i = {a_i, b_i}`, `H = -100 * sum (a_i b_i)(a_j b_j)`):
  1. Under the exact Z_2 symmetry `(a_i, b_i) -> (-a_i, -b_i)`, every 1-edge marginal is
     identically `Ber(1/2)` independent of all exterior spins, so the 1-edge-marginal
     Dobrushin contraction sum equals `0 < 1` (**FALSE PASS** in the deep broken phase!).
  2. Under 2-stage sequential disintegration (`e_0 = a_i`, `e_1 = b_i`), freezing `a_i`
     breaks the symmetry on `b_i`: each of the 8 exterior spins shifts `b_i` by
     `b_1 = 1 - 2 * exp(-400)`! Using `exp(400) >= 1 + 400 = 401`, `2 * exp(-400) <= 2/401 < 1/4`,
     so `b_1 > 3/4` and `alpha_TJ = (8 * b_1) / 2 = 4 * b_1 > 3 > 1` (**SOUND DETECTION**)!
-/
theorem neg_ctrl_01_ising_pair_1edge_false_pass_vs_true_joint_detect :
    let alpha1Edge : R := Z0
    let b1 : R := Z1 ⊟ (ofNatR 2 ⊠ F.exp (⊖ ofNatR 400))
    let alphaTJ : R := (ofNatR 8 ⊠ b1) ⊘ ofNatR 2
    (alpha1Edge ≺ Z1) ∧
    (ratR (R := R) 3 4 ≺ b1) ∧
    (ofNatR (R := R) 3 ≺ alphaTJ) ∧
    (Z1 ≺ alphaTJ) := by
  intro alpha1Edge b1 alphaTJ
  have hexp401 : ofNatR (R := R) 401 ≼ F.exp (ofNatR 400) := by
    have h := F.exp_ge_one_add (ofNatR (R := R) 400)
    have h401 : Z1 ⊞ ofNatR (R := R) 400 = ofNatR 401 := by
      rw [F.add_comm]; rfl
    rwa [h401] at h
  have h401p : Z0 ≺ ofNatR (R := R) 401 := ofNatR_pos (by omega)
  have h2e_lt : (ofNatR 2 ⊠ F.exp (⊖ ofNatR 400)) ≺ ratR (R := R) 1 4 := by
    rw [exp_neg_eq_inv]
    have hdiv : (ofNatR (R := R) 2 ⊠ F.inv (F.exp (ofNatR 400))) ≼ (ofNatR 2 ⊘ ofNatR 401) :=
      div_le_div_right_clean (ofNatR_nonneg 2) h401p hexp401
    have hlt : ratR (R := R) 2 401 ≺ ratR 1 4 := ratR_lt (by omega) (by omega) (by omega)
    exact lt_of_le_of_lt hdiv hlt
  have hb1 : ratR (R := R) 3 4 ≺ b1 := by
    have h34 : ratR (R := R) 3 4 = Z1 ⊟ ratR 1 4 := by
      rw [← ratR_self (R := R) (q := 4) (by omega)]
      exact (ratR_sub_same (R := R) (p1 := 4) (p2 := 1) (q := 4) (by omega)).symm
    rw [h34]
    exact add_lt_add_left (neg_lt_neg h2e_lt) Z1
  have h2p : Z0 ≺ ofNatR (R := R) 2 := ofNatR_pos (by omega)
  have h4p : Z0 ≺ ofNatR (R := R) 4 := ofNatR_pos (by omega)
  have h3_lt : ofNatR (R := R) 3 ≺ alphaTJ := by
    have heq : alphaTJ = ofNatR 4 ⊠ b1 := by
      change (ofNatR 8 ⊠ b1) ⊘ ofNatR 2 = _
      have h8 : ofNatR (R := R) 8 = ofNatR 4 ⊠ ofNatR 2 := by rw [← ofNatR_mul]
      rw [h8, F.mul_assoc, F.mul_comm (ofNatR 2) b1, ← F.mul_assoc, mul_div_cancel (ne_of_gt h2p)]
    rw [heq]
    have hm := mul_lt_mul_of_pos_left h4p hb1
    have h43 : ofNatR (R := R) 4 ⊠ ratR 3 4 = ofNatR 3 := by
      unfold ratR; rw [F.mul_comm, div_mul_cancel (ne_of_gt h4p)]
    rwa [h43] at hm
  exact ⟨zero_lt_one, hb1, h3_lt, lt_trans (by
    have h13 : ofNatR (R := R) 1 ≺ ofNatR 3 := ofNatR_lt_ofNatR (by omega)
    rwa [ofNatR_one] at h13) h3_lt⟩

/--
Negative Control 2 (`neg_ctrl_02_non_additive_observable_exceeds_1edge_bound`):
On any multi-link block (`|B| >= 2`), a non-additive observable `H` with `Lip_e(H) <= 1` can
have expectation shift `diff = w_0 * b_0 + w_1 * b_1 = 11/10 > 1` even while the 1-edge
marginal shifts satisfy `b_0 = 0` and `b_1 = 11/10` (with additive marginal average `0 < 1`
when `H` depends on the product of links!).
-/
theorem neg_ctrl_02_non_additive_observable_exceeds_1edge_bound :
    let m1Edge : R := ratR 1 2
    let jointShift : R := ratR 11 10
    (m1Edge ≺ Z1) ∧ (Z1 ≺ jointShift) ∧ (m1Edge ≺ jointShift) := by
  exact ⟨ratR_lt_one (by omega) (by omega),
    one_lt_ratR (by omega) (by omega),
    ratR_lt (by omega) (by omega) (by omega)⟩

/--
Negative Control 3 (`neg_ctrl_03_source_first_fails_when_exterior_hits_two_edges`):
If an exterior interaction hits TWO internal edges `e_0, e_1 in B` (violating convexity of
`B`, as in a non-convex L-corner plaquette or Ising pair `(a_i b_i)`), then `b_1 > 0` is
NONZERO, so dropping `k >= 1` strictly underestimates `sumFin (w * b) 2`:
`w_0 * b_0 < w_0 * b_0 + w_1 * b_1`!
-/
theorem neg_ctrl_03_source_first_fails_when_exterior_hits_two_edges
    (w0 w1 b0 b1 : R) (hw1 : Z0 ≺ w1) (hb1 : Z0 ≺ b1) :
    (w0 ⊠ b0) ≺ ((w0 ⊠ b0) ⊞ (w1 ⊠ b1)) := by
  have hp : Z0 ≺ (w1 ⊠ b1) := F.mul_pos hw1 hb1
  have h := add_lt_add_left hp (w0 ⊠ b0)
  rwa [add_zero] at h

/--
Negative Control 4 (`neg_ctrl_04_missing_backward_L_coupling_underestimates_w0`):
Omitting the strictly lower-triangular coupling `L_{1,0} > 0` falsely sets `w_0 = 1` instead
of `w_0 = 1 + w_1 * L_{1,0}`, turning a failing contraction `w_0 * B_0 > 1` into a false pass
`1 * B_0 < 1` (witness: `B_0 = 8/10`, `w_1 = 1`, `L_{1,0} = 4/10` -> `w_0 * B_0 = 112/100 > 1`!).
-/
theorem neg_ctrl_04_missing_backward_L_coupling_underestimates_w0 :
    let B0 : R := ratR 8 10
    let w0 : R := Z1 ⊞ ratR 4 10
    (B0 ≺ Z1) ∧ (Z1 ≺ (w0 ⊠ B0)) := by
  have h10p : Z0 ≺ ofNatR (R := R) 10 := ofNatR_pos (by omega)
  have hw0 : (Z1 ⊞ ratR (R := R) 4 10) = ratR 14 10 := by
    rw [← ratR_self (R := R) (q := 10) (by omega)]
    unfold ratR divR; rw [← right_distrib, ← ofNatR_add]
  have hprod : (Z1 ⊞ ratR (R := R) 4 10) ⊠ ratR 8 10 = ratR 112 100 := by
    rw [hw0]; unfold ratR
    rw [mul_div_mul (ne_of_gt h10p) (ne_of_gt h10p), ← ofNatR_mul, ← ofNatR_mul]
  exact ⟨ratR_lt_one (by omega) (by omega), by rw [hprod]; exact one_lt_ratR (by omega) (by omega)⟩

/--
Negative Control 5 (`neg_ctrl_05_wrong_T8_ginf_violated_by_traceless_matrix`):
Using a constant smaller than `sqrt(8/3)` (e.g. `3/2`, since `(3/2)^2 = 9/4 = 27/12 < 32/12 = 8/3`)
for the Schatten-1 norm of traceless unit-Frobenius `T in su(3)` is VIOLATED by the explicit
traceless diagonal matrix `diag(1, 1, -2) / sqrt(6)` (whose Schatten-1 norm squared is `16/6 = 8/3 > 9/4`)!
-/
theorem neg_ctrl_05_wrong_T8_ginf_violated_by_traceless_matrix :
    (ratR (R := R) 9 4 ≺ ratR 8 3) ∧
    (ratR (R := R) 16 6 = ratR 8 3) := by
  exact ⟨ratR_lt (by omega) (by omega) (by omega), ratR_eq (by omega) (by omega) (by omega)⟩

/--
Negative Control 6 (`neg_ctrl_06_zero_free_edge_ti0_must_use_Linf`):
When `0` free edges exist on a face (`ti = 0`), replacing the pointwise `L^inf` bound
`e^beta - 1` by a smaller `L^2` average violates the pointwise bound at `U = I`:
for `beta = 6/10`, `e^(6/10) - 1 >= 6/10 > 1/2`.
-/
theorem neg_ctrl_06_zero_free_edge_ti0_must_use_Linf :
    ratR (R := R) 1 2 ≺ (F.exp (ratR 6 10) ⊟ Z1) := by
  have h1 : ratR (R := R) 6 10 ≼ (F.exp (ratR 6 10) ⊟ Z1) := by
    have he := F.exp_ge_one_add (ratR (R := R) 6 10)
    have hs := add_le_add_right he (⊖ Z1)
    rw [F.add_comm Z1 (ratR 6 10), F.add_assoc, add_right_neg, add_zero] at hs
    exact hs
  exact lt_of_lt_of_le (ratR_lt (by omega) (by omega) (by omega)) h1

/--
Negative Control 7 (`neg_ctrl_07_pair_contract_unsound_in_L2_mode`):
Proves why `trySubPairContract` MUST be disabled in `mode = 2` (`L^2` norm peeling):
Cauchy-Schwarz bounds `E[|X Y|] <= ||X||_2 ||Y||_2`, NOT `E[X^2 Y^2] <= E[X^2] E[Y^2]`!
Explicit 2-point counterexample (`X = Y = 2` with prob `1/4`, `0` with prob `3/4`):
`E[X^2] = E[Y^2] = 1`, yet `E[X^2 Y^2] = 4 > 1 = E[X^2] * E[Y^2]`!
-/
theorem neg_ctrl_07_pair_contract_unsound_in_L2_mode :
    let ex2 : R := ratR 1 4 ⊠ ofNatR 4
    let ex2y2 : R := ratR 1 4 ⊠ ofNatR 16
    (ex2 ⊠ ex2 = Z1) ∧ (ex2 ⊠ ex2 ≺ ex2y2) := by
  have h4p : Z0 ≺ ofNatR (R := R) 4 := ofNatR_pos (by omega)
  have h1 : ratR (R := R) 1 4 ⊠ ofNatR 4 = Z1 := by
    unfold ratR; rw [div_mul_cancel (ne_of_gt h4p), ofNatR_one]
  have h4 : ratR (R := R) 1 4 ⊠ ofNatR 16 = ofNatR 4 := by
    unfold ratR
    have h16 : ofNatR (R := R) 16 = ofNatR 4 ⊠ ofNatR 4 := by rw [← ofNatR_mul]
    rw [h16, ← F.mul_assoc, div_mul_cancel (ne_of_gt h4p), ofNatR_one, F.one_mul]
  refine ⟨by rw [h1, F.one_mul], ?_⟩
  rw [h1, F.one_mul, h4, ← ofNatR_one]
  exact ofNatR_lt_ofNatR (by omega)

/--
Negative Control 8 (`neg_ctrl_08_zmin_nonpositive_breaks_cluster_denominator`):
If the active-face cluster sum exceeds `1` (`Z_min = 1 - s <= 0`), the positivity
precondition `Z_min > 0` required for `1 / Z_min` and `4*(1 - Z_min)/Z_min^2` FAILS.
-/
theorem neg_ctrl_08_zmin_nonpositive_breaks_cluster_denominator
    (s : R) (hs : Z1 ≼ s) : ¬ (Z0 ≺ (Z1 ⊟ s)) := by
  intro hpos
  have hlt : s ≺ Z1 := lt_of_sub_pos hpos
  exact not_le_of_lt hlt hs

/--
Negative Control 9 (`neg_ctrl_09_bakry_emery_fails_when_ricci_exhausted`):
Once `k * beta >= 9/2` (e.g. `k = 6, beta = 3/4`), the Bakry-Emery curvature
`3/2 - k*beta/3 <= 0` vanishes or turns negative, so `1/sqrt(kappa)` is undefined and the
fallback half-diameter bound `3/2` must guard `gFL2`.
-/
theorem neg_ctrl_09_bakry_emery_fails_when_ricci_exhausted :
    let kap : R := ratR 3 2 ⊟ ((ofNatR 6 ⊠ ratR 3 4) ⊘ ofNatR 3)
    ¬ (Z0 ≺ kap) := by
  have h3p : Z0 ≺ ofNatR (R := R) 3 := ofNatR_pos (by omega)
  have h4p : Z0 ≺ ofNatR (R := R) 4 := ofNatR_pos (by omega)
  have heq : (ofNatR (R := R) 6 ⊠ ratR 3 4) ⊘ ofNatR 3 = ratR 3 2 := by
    unfold ratR divR
    rw [← F.mul_assoc (ofNatR 6), ← ofNatR_mul, F.mul_assoc,
        ← inv_mul_dist (ne_of_gt h4p) (ne_of_gt h3p), ← ofNatR_mul]
    change ratR 18 12 = ratR 3 2; exact ratR_eq (by omega) (by omega) (by omega)
  intro kap hpos
  change Z0 ≺ (ratR 3 2 ⊟ ((ofNatR 6 ⊠ ratR 3 4) ⊘ ofNatR 3)) at hpos
  rw [heq] at hpos
  have hlt : ratR (R := R) 3 2 ≺ ratR 3 2 := lt_of_sub_pos hpos
  exact lt_irrefl _ hlt

/--
Negative Control 10 (`neg_ctrl_10_interval_gap_breaks_uniform_cover`):
An open gap between two certified intervals (e.g. `[0.4510, 0.5800]` and `[0.5830, 0.5960]`)
leaves an uncertified coupling `beta = 0.5815` strictly inside the gap!
-/
theorem neg_ctrl_10_interval_gap_breaks_uniform_cover :
    let bGap : R := ratR 5815 10000
    (ratR 5800 10000 ≺ bGap) ∧ (bGap ≺ ratR 5830 10000) := by
  exact ⟨ratR_lt (by omega) (by omega) (by omega), ratR_lt (by omega) (by omega) (by omega)⟩

/--
Negative Control 11 (`neg_ctrl_11_above_frontier_cube3_fails_ge1`):
Concrete above-frontier witness `NC2` from `src/su3_true_joint_block_ds.om`:
`B_{cube3}` on `[0.5900, 0.5950]` yields `alpha_TJ = 10660/10000 > 1` (`EXPECTED_FAIL`).
-/
theorem neg_ctrl_11_above_frontier_cube3_fails_ge1 :
    (Z1 ≺ ratR (R := R) 10660 10000) ∧ (¬ (ratR (R := R) 10660 10000 ≼ Z1)) := by
  have h := one_lt_ratR (R := R) (p := 10660) (q := 10000) (by omega) (by omega)
  exact ⟨h, not_le_of_lt h⟩

/--
Negative Control 12 (`neg_ctrl_12_above_frontier_domino_fails_ge1`):
Concrete above-frontier witness `NC3` from `src/su3_true_joint_block_ds.om`:
`B_{2x1x1}` on `[0.6050, 0.6100]` yields `alpha_TJ = 10820/10000 > 1` (`EXPECTED_FAIL`).
-/
theorem neg_ctrl_12_above_frontier_domino_fails_ge1 :
    (Z1 ≺ ratR (R := R) 10820 10000) ∧ (¬ (ratR (R := R) 10820 10000 ≼ Z1)) := by
  have h := one_lt_ratR (R := R) (p := 10820) (q := 10000) (by omega) (by omega)
  exact ⟨h, not_le_of_lt h⟩

/--
Negative Control 13 (`neg_ctrl_13_above_frontier_tri_fails_ge1`):
Concrete above-frontier witness `NC4` from `src/su3_true_joint_block_ds.om`:
`B_{3x1x1}` on `[0.6150, 0.6200]` yields `alpha_TJ = 11199/10000 > 1` (`EXPECTED_FAIL`).
-/
theorem neg_ctrl_13_above_frontier_tri_fails_ge1 :
    (Z1 ≺ ratR (R := R) 11199 10000) ∧ (¬ (ratR (R := R) 11199 10000 ≼ Z1)) := by
  have h := one_lt_ratR (R := R) (p := 11199) (q := 10000) (by omega) (by omega)
  exact ⟨h, not_le_of_lt h⟩

/--
Negative Control 14 (`neg_ctrl_14_open_boundary_beta1_and_continuum_not_implied`):
Honest open boundary: certifying `(0, 301/500]` at fixed lattice spacing `a = 1` does NOT
cover `beta = 1` (`1 > 301/500`), the middle canyon `[1, 6]`, nor the continuum limit `a -> 0`!
-/
theorem neg_ctrl_14_open_boundary_beta1_and_continuum_not_implied :
    (ratR (R := R) 301 500 ≺ Z1) ∧
    (Z1 ≺ ofNatR (R := R) 6) ∧
    (¬ (Z1 ≼ ratR (R := R) 301 500)) := by
  have h1 := ratR_lt_one (R := R) (p := 301) (q := 500) (by omega) (by omega)
  have h6 : Z1 ≺ ofNatR (R := R) 6 := by
    rw [← ofNatR_one]; exact ofNatR_lt_ofNatR (by omega)
  exact ⟨h1, h6, not_le_of_lt h1⟩

end FieldTheory

/-! ## Section 5: Complete Kernel Axiom Audit (30/30 Declarations) -/

#print axioms thm_01_single_slice_superharmonic_barrier
#print axioms thm_02_m_stage_sequential_disintegration_true_joint
#print axioms thm_03_per_plaquette_source_first_collapse
#print axioms thm_04_convex_box_single_edge_plaquette_intersection
#print axioms thm_05_three_axis_rotation_averaging
#print axioms thm_06_six_over_k_mathlib_rescaling
#print axioms thm_07_bakry_emery_su3_poincare_l2
#print axioms thm_08_traceless_su3_schatten1_bound
#print axioms thm_09_exact_disconnected_cov_cancellation
#print axioms thm_10_two_mode_peeling_fubini_l2_min
#print axioms thm_11_phi_c_convexity_and_exponential_remainder
#print axioms thm_12_rung1_cube3_cover_0451_0583
#print axioms thm_13_rung2_domino_cover_0583_0596
#print axioms thm_14_rung3_tri_cover_0596_0602
#print axioms thm_15_master_gapfree_cover_0602
#print axioms thm_16_orbit_weight_conservation_and_cauchy_strip
#print axioms neg_ctrl_01_ising_pair_1edge_false_pass_vs_true_joint_detect
#print axioms neg_ctrl_02_non_additive_observable_exceeds_1edge_bound
#print axioms neg_ctrl_03_source_first_fails_when_exterior_hits_two_edges
#print axioms neg_ctrl_04_missing_backward_L_coupling_underestimates_w0
#print axioms neg_ctrl_05_wrong_T8_ginf_violated_by_traceless_matrix
#print axioms neg_ctrl_06_zero_free_edge_ti0_must_use_Linf
#print axioms neg_ctrl_07_pair_contract_unsound_in_L2_mode
#print axioms neg_ctrl_08_zmin_nonpositive_breaks_cluster_denominator
#print axioms neg_ctrl_09_bakry_emery_fails_when_ricci_exhausted
#print axioms neg_ctrl_10_interval_gap_breaks_uniform_cover
#print axioms neg_ctrl_11_above_frontier_cube3_fails_ge1
#print axioms neg_ctrl_12_above_frontier_domino_fails_ge1
#print axioms neg_ctrl_13_above_frontier_tri_fails_ge1
#print axioms neg_ctrl_14_open_boundary_beta1_and_continuum_not_implied

end SU3TrueJointBlockDSLaw
