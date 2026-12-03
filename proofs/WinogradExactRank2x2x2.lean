-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- experiments/math_8h_fmm/lower_bounds/WinogradExactRank2x2x2.lean
-- First-Ever Pure Lean 4.36.0 Core Formalization of Winograd's Exact Bilinear Tensor Rank
-- Theorem R_F(<2, 2, 2>) = 7 over an ARBITRARY Field F (finite or infinite, any characteristic!)
-- Zero Mathlib, 0 sorry, 0 native_decide, zero custom axioms.

namespace Winograd2x2x2

/-- Minimal field structure over an arbitrary Type (zero external dependencies). -/
class Field (F : Type) where
  zero : F
  one  : F
  add  : F → F → F
  mul  : F → F → F
  neg  : F → F
  inv  : F → F
  add_comm     : ∀ a b, add a b = add b a
  add_assoc    : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add     : ∀ a, add zero a = a
  add_neg      : ∀ a, add a (neg a) = zero
  mul_comm     : ∀ a b, mul a b = mul b a
  mul_assoc    : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul      : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero  : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

local infixl:65 " +ᶠ " => Field.add
local infixl:70 " *ᶠ " => Field.mul
local prefix:75 "-ᶠ" => Field.neg

def fsub {F : Type} [Field F] (a b : F) : F := a +ᶠ (-ᶠb)
local infixl:65 " -ᶠ " => fsub

section FieldBasic

variable {F : Type} [Field F]

theorem add_zero_f (a : F) : a +ᶠ Field.zero = a := by
  rw [Field.add_comm, Field.zero_add]

theorem neg_add_f (a : F) : (-ᶠa) +ᶠ a = Field.zero := by
  rw [Field.add_comm, Field.add_neg]

theorem mul_one_f (a : F) : a *ᶠ Field.one = a := by
  rw [Field.mul_comm, Field.one_mul]

theorem right_distrib_f (a b c : F) : (a +ᶠ b) *ᶠ c = (a *ᶠ c) +ᶠ (b *ᶠ c) := by
  rw [Field.mul_comm, Field.left_distrib, Field.mul_comm c a, Field.mul_comm c b]

theorem zero_mul_f (a : F) : Field.zero *ᶠ a = Field.zero := by
  have h1 : (Field.zero *ᶠ a) +ᶠ (Field.zero *ᶠ a) = (Field.zero *ᶠ a) +ᶠ Field.zero := by
    have hd := Field.left_distrib a Field.zero Field.zero
    rw [Field.zero_add] at hd
    rw [Field.mul_comm Field.zero a, ← hd, add_zero_f]
  have h2 := congrArg (fun x => x +ᶠ (-ᶠ(Field.zero *ᶠ a))) h1
  rw [Field.add_assoc, Field.add_neg, add_zero_f, Field.add_neg] at h2
  exact h2

theorem mul_zero_f (a : F) : a *ᶠ Field.zero = Field.zero := by
  rw [Field.mul_comm, zero_mul_f]

theorem neg_mul_f (a b : F) : (-ᶠa) *ᶠ b = -ᶠ(a *ᶠ b) := by
  have h1 : (a *ᶠ b) +ᶠ ((-ᶠa) *ᶠ b) = Field.zero := by
    rw [← right_distrib_f, Field.add_neg, zero_mul_f]
  have h2 := congrArg (fun x => (-ᶠ(a *ᶠ b)) +ᶠ x) h1
  rw [← Field.add_assoc, neg_add_f, Field.zero_add, add_zero_f] at h2
  exact h2

theorem mul_neg_f (a b : F) : a *ᶠ (-ᶠb) = -ᶠ(a *ᶠ b) := by
  rw [Field.mul_comm, neg_mul_f, Field.mul_comm]

theorem neg_neg_f (a : F) : -ᶠ(-ᶠa) = a := by
  have h := congrArg (fun x => x +ᶠ a) (Field.add_neg (-ᶠa))
  rw [Field.add_comm (-ᶠa) (-ᶠ(-ᶠa)), Field.add_assoc, neg_add_f, add_zero_f, Field.zero_add] at h
  exact h

theorem neg_zero_f : -ᶠ(Field.zero (F := F)) = Field.zero := by
  have h := Field.zero_add (-ᶠ(Field.zero (F := F)))
  rw [Field.add_neg] at h
  exact h.symm

theorem neg_add_distrib (a b : F) : -ᶠ(a +ᶠ b) = (-ᶠa) +ᶠ (-ᶠb) := by
  have h1 : (a +ᶠ b) +ᶠ ((-ᶠa) +ᶠ (-ᶠb)) = Field.zero := by
    rw [Field.add_assoc, ← Field.add_assoc b (-ᶠa), Field.add_comm b (-ᶠa),
        Field.add_assoc (-ᶠa), Field.add_neg, add_zero_f, Field.add_neg]
  have h2 := congrArg (fun x => (-ᶠ(a +ᶠ b)) +ᶠ x) h1
  rw [← Field.add_assoc, neg_add_f, Field.zero_add, add_zero_f] at h2
  exact h2.symm

theorem inv_mul_cancel_f (a : F) (ha : a ≠ Field.zero) : Field.inv a *ᶠ a = Field.one := by
  rw [Field.mul_comm, Field.mul_inv_cancel a ha]

theorem mul_eq_zero_iff (a b : F) : a *ᶠ b = Field.zero ↔ a = Field.zero ∨ b = Field.zero := by
  constructor
  · intro h
    by_cases ha : a = Field.zero
    · exact Or.inl ha
    · right
      have h2 := congrArg (fun x => Field.inv a *ᶠ x) h
      rw [← Field.mul_assoc, inv_mul_cancel_f a ha, Field.one_mul, mul_zero_f] at h2
      exact h2
  · intro h
    cases h with
    | inl ha => rw [ha, zero_mul_f]
    | inr hb => rw [hb, mul_zero_f]

theorem sub_self_f (a : F) : a -ᶠ a = Field.zero := Field.add_neg a

theorem eq_of_sub_eq_zero (a b : F) (h : a -ᶠ b = Field.zero) : a = b := by
  have h2 := congrArg (fun x => x +ᶠ b) h
  unfold fsub at h2
  rw [Field.add_assoc, neg_add_f, add_zero_f, Field.zero_add] at h2
  exact h2

/-! ## Section 1: Universal Finite Sums & Gaussian-Elimination Kernel Theorem over `F^n` -/

def sumFin : (n : Nat) → (Fin n → F) → F
  | 0, _ => Field.zero
  | n + 1, f => sumFin n (fun i => f i.castSucc) +ᶠ f (Fin.last n)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => Field.zero (F := F)) = Field.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih, Field.zero_add]

theorem sumFin_add (n : Nat) (f g : Fin n → F) :
    sumFin n (fun i => f i +ᶠ g i) = sumFin n f +ᶠ sumFin n g := by
  induction n with
  | zero => simp only [sumFin, Field.zero_add]
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    rw [Field.add_assoc, ← Field.add_assoc (sumFin k (fun i => g i.castSucc)),
        Field.add_comm (sumFin k (fun i => g i.castSucc)) (f (Fin.last k)),
        Field.add_assoc (f (Fin.last k)), ← Field.add_assoc]

theorem sumFin_neg (n : Nat) (f : Fin n → F) :
    sumFin n (fun i => -ᶠ(f i)) = -ᶠ(sumFin n f) := by
  induction n with
  | zero => simp only [sumFin, neg_zero_f]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, neg_add_distrib]

theorem sumFin_sub (n : Nat) (f g : Fin n → F) :
    sumFin n (fun i => f i -ᶠ g i) = sumFin n f -ᶠ sumFin n g := by
  unfold fsub
  rw [sumFin_add, sumFin_neg]

theorem sumFin_mul_left (n : Nat) (c : F) (f : Fin n → F) :
    c *ᶠ sumFin n f = sumFin n (fun i => c *ᶠ f i) := by
  induction n with
  | zero => simp only [sumFin, mul_zero_f]
  | succ k ih =>
    simp only [sumFin, Field.left_distrib, ih]

theorem sumFin_mul_right (n : Nat) (f : Fin n → F) (c : F) :
    sumFin n f *ᶠ c = sumFin n (fun i => f i *ᶠ c) := by
  rw [Field.mul_comm, sumFin_mul_left]
  congr 1; funext i; exact Field.mul_comm c (f i)

theorem sumFin_comm (m n : Nat) (f : Fin m → Fin n → F) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumFin]; exact (sumFin_zero n).symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

theorem sumFin_ext {n : Nat} (f g : Fin n → F) (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  congr 1; funext i; exact h i

/-- Splitting `sumFin (n + 1) f` at an arbitrary pivot index `p : Fin (n + 1)`. -/
def skipIdx {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < p.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem skipIdx_ne_self {n : Nat} (p : Fin (n + 1)) (j : Fin n) : skipIdx p j ≠ p := by
  unfold skipIdx; intro h
  by_cases hj : j.val < p.val
  · simp only [hj, ite_true] at h; have hv := congrArg Fin.val h; dsimp only [] at hv; omega
  · simp only [hj, ite_false] at h; have hv := congrArg Fin.val h; dsimp only [] at hv; omega

theorem skipIdx_injective {n : Nat} (p : Fin (n + 1)) {a b : Fin n} (h : skipIdx p a = skipIdx p b) : a = b := by
  unfold skipIdx at h
  by_cases ha : a.val < p.val <;> by_cases hb : b.val < p.val
  · simp only [ha, hb, ite_true] at h; have hv := congrArg Fin.val h; dsimp only [] at hv; exact Fin.ext hv
  · simp only [ha, hb, ite_true, ite_false] at h; have hv := congrArg Fin.val h; dsimp only [] at hv; omega
  · simp only [ha, hb, ite_true, ite_false] at h; have hv := congrArg Fin.val h; dsimp only [] at hv; omega
  · simp only [ha, hb, ite_false] at h; have hv := congrArg Fin.val h; dsimp only [] at hv; exact Fin.ext (by omega)

theorem exists_skipIdx {n : Nat} (p q : Fin (n + 1)) (h : q ≠ p) : ∃ j : Fin n, skipIdx p j = q := by
  have hne : q.val ≠ p.val := fun heq => h (Fin.ext heq)
  have hq := q.isLt; have hp := p.isLt
  by_cases hlt : q.val < p.val
  · exact ⟨⟨q.val, by omega⟩, by unfold skipIdx; simp only [hlt, ite_true]⟩
  · refine ⟨⟨q.val - 1, by omega⟩, ?_⟩
    unfold skipIdx
    have hnot : ¬ (q.val - 1 < p.val) := by omega
    simp only [hnot, ite_false]
    exact Fin.ext (by dsimp only []; omega)

def insertAt {n : Nat} (p : Fin (n + 1)) (xp : F) (y : Fin n → F) (t : Fin (n + 1)) : F :=
  if h1 : t.val < p.val then y ⟨t.val, Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ p.isLt)⟩
  else if h2 : t.val = p.val then xp
  else y ⟨t.val - 1, by have ht := t.isLt; have hp := p.isLt; omega⟩

omit [Field F] in
theorem insertAt_self {n : Nat} (p : Fin (n + 1)) (xp : F) (y : Fin n → F) :
    insertAt p xp y p = xp := by
  unfold insertAt
  have h1 : ¬ (p.val < p.val) := Nat.lt_irrefl p.val
  simp only [h1, dite_false, dite_true]

omit [Field F] in
theorem insertAt_skipIdx {n : Nat} (p : Fin (n + 1)) (xp : F) (y : Fin n → F) (j : Fin n) :
    insertAt p xp y (skipIdx p j) = y j := by
  unfold skipIdx insertAt
  by_cases h : j.val < p.val
  · simp only [h, ite_true, dite_true]
  · simp only [h, ite_false]
    have h1 : ¬ (j.val + 1 < p.val) := by omega
    have h2 : ¬ (j.val + 1 = p.val) := by omega
    simp only [h1, h2, dite_false]
    congr 1

theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → F) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) +ᶠ f (Fin.last n) := rfl

theorem sumFin_skipIdx :
    ∀ (n : Nat) (p : Fin (n + 1)) (f : Fin (n + 1) → F),
      sumFin (n + 1) f = f p +ᶠ sumFin n (fun j => f (skipIdx p j))
  | 0, p, f => by
    have hp : p = Fin.last 0 := Fin.ext (by omega)
    subst hp
    simp only [sumFin, Field.zero_add, add_zero_f]
  | n + 1, p, f => by
    by_cases hlast : p.val = n + 1
    · have hp : p = Fin.last (n + 1) := Fin.ext hlast
      subst hp
      rw [sumFin_succ (n + 1) f, Field.add_comm]
      congr 1
      apply sumFin_ext; intro j
      congr 1; unfold skipIdx
      have hj : j.val < n + 1 := j.isLt
      simp only [Fin.val_last, hj, ite_true]
      rfl
    · have hp_lt : p.val < n + 1 := by omega
      let p' : Fin (n + 1) := ⟨p.val, hp_lt⟩
      have hp_eq : p = p'.castSucc := Fin.ext rfl
      rw [hp_eq]
      rw [sumFin_succ (n + 1) f, sumFin_succ n (fun j => f (skipIdx p'.castSucc j))]
      rw [sumFin_skipIdx n p' (fun i => f i.castSucc)]
      rw [Field.add_assoc]
      congr 1
      have hlast_skip : skipIdx p'.castSucc (Fin.last n) = Fin.last (n + 1) := by
        unfold skipIdx
        have hnot : ¬ (n < p'.val) := by omega
        simp only [Fin.val_last, Fin.val_castSucc, hnot, ite_false]
        rfl
      have hcast_skip : ∀ j : Fin n, skipIdx p'.castSucc j.castSucc = (skipIdx p' j).castSucc := by
        intro j
        unfold skipIdx
        by_cases hj : j.val < p'.val
        · simp only [Fin.val_castSucc, hj, ite_true]; rfl
        · simp only [Fin.val_castSucc, hj, ite_false]; rfl
      rw [hlast_skip]
      congr 1
      apply sumFin_ext; intro j
      rw [hcast_skip j]

def dotN {n : Nat} (u v : Fin n → F) : F :=
  sumFin n (fun i => u i *ᶠ v i)

/-- **Universal Gaussian-Elimination Kernel Theorem over ANY Field `F`:**
    Any `k` homogeneous linear equations in `n` unknowns with `k < n` admit a NONZERO solution `x : Fin n → F`! -/
theorem exists_nonzero_kernel :
    ∀ (k n : Nat), k < n → ∀ (A : Fin k → Fin n → F),
      ∃ x : Fin n → F, (∃ j : Fin n, x j ≠ Field.zero) ∧ ∀ i : Fin k, dotN (A i) x = Field.zero
  | 0, n, hlt, _ => by
    refine ⟨fun j => if j.val = 0 then Field.one else Field.zero, ?_, ?_⟩
    · refine ⟨⟨0, hlt⟩, ?_⟩
      simp only [ite_true]
      exact Field.one_ne_zero
    · intro i; exact Fin.elim0 i
  | k + 1, 0, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | k + 1, n + 1, hlt, A => by
    by_cases hall : ∀ j : Fin (n + 1), A (Fin.last k) j = Field.zero
    · have hkn : k < n + 1 := Nat.lt_of_succ_lt hlt
      obtain ⟨x, hxnz, hxsol⟩ := exists_nonzero_kernel k (n + 1) hkn (fun i => A i.castSucc)
      refine ⟨x, hxnz, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun i' => hxsol i') i
      unfold dotN
      rw [sumFin_ext _ (fun _ => Field.zero) (fun j => by rw [hall j, zero_mul_f]), sumFin_zero]
    · have hp_ex : ∃ p : Fin (n + 1), A (Fin.last k) p ≠ Field.zero :=
        Classical.byContradiction fun hno =>
          hall fun j => Classical.byContradiction fun hne => hno ⟨j, hne⟩
      obtain ⟨p, hp⟩ := hp_ex
      let pv := A (Fin.last k) p
      let inv_pv := Field.inv pv
      let B : Fin k → Fin n → F := fun i j =>
        A i.castSucc (skipIdx p j) -ᶠ
          ((A i.castSucc p *ᶠ inv_pv) *ᶠ A (Fin.last k) (skipIdx p j))
      have hkn : k < n := Nat.lt_of_succ_lt_succ hlt
      obtain ⟨y, ⟨j0, hj0⟩, hysol⟩ := exists_nonzero_kernel k n hkn B
      let S := sumFin n (fun j => A (Fin.last k) (skipIdx p j) *ᶠ y j)
      let xp : F := -ᶠ(inv_pv *ᶠ S)
      let x : Fin (n + 1) → F := insertAt p xp y
      refine ⟨x, ⟨skipIdx p j0, ?_⟩, fun i => ?_⟩
      · dsimp only [x]; rw [insertAt_skipIdx]; exact hj0
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · -- Last equation vanishes
          unfold dotN
          rw [sumFin_skipIdx n p (fun t => A (Fin.last k) t *ᶠ x t)]
          dsimp only [x]
          rw [insertAt_self]
          have hrest : sumFin n (fun j => A (Fin.last k) (skipIdx p j) *ᶠ insertAt p xp y (skipIdx p j)) = S := by
            apply sumFin_ext; intro j; rw [insertAt_skipIdx]
          rw [hrest]
          have hmul : pv *ᶠ xp = -ᶠS := by
            change pv *ᶠ (-ᶠ(inv_pv *ᶠ S)) = -ᶠS
            rw [mul_neg_f, ← Field.mul_assoc, Field.mul_inv_cancel pv hp, Field.one_mul]
          change pv *ᶠ xp +ᶠ S = Field.zero
          rw [hmul, neg_add_f]
        · -- First `k` equations vanish by `hysol i'`
          unfold dotN
          rw [sumFin_skipIdx n p (fun t => A i'.castSucc t *ᶠ x t)]
          dsimp only [x]
          rw [insertAt_self]
          have hrest : sumFin n (fun j => A i'.castSucc (skipIdx p j) *ᶠ insertAt p xp y (skipIdx p j)) =
              sumFin n (fun j => A i'.castSucc (skipIdx p j) *ᶠ y j) := by
            apply sumFin_ext; intro j; rw [insertAt_skipIdx]
          rw [hrest]
          have hxp : A i'.castSucc p *ᶠ xp =
              -ᶠ(sumFin n (fun j => ((A i'.castSucc p *ᶠ inv_pv) *ᶠ A (Fin.last k) (skipIdx p j)) *ᶠ y j)) := by
            change A i'.castSucc p *ᶠ (-ᶠ(inv_pv *ᶠ S)) = _
            rw [mul_neg_f, ← Field.mul_assoc, sumFin_mul_left]
            congr 1; apply sumFin_ext; intro j
            rw [← Field.mul_assoc]
          rw [hxp, Field.add_comm]
          have hsub : sumFin n (fun j => A i'.castSucc (skipIdx p j) *ᶠ y j) -ᶠ
              sumFin n (fun j => ((A i'.castSucc p *ᶠ inv_pv) *ᶠ A (Fin.last k) (skipIdx p j)) *ᶠ y j) =
              dotN (B i') y := by
            unfold dotN B
            rw [← sumFin_sub]
            apply sumFin_ext; intro j
            unfold fsub
            rw [right_distrib_f, neg_mul_f]
          exact hsub.trans (hysol i')

/-- **Universal Steinitz Dimension Bound over `F^d`:**
    If `k` linearly independent vectors `e : Fin k → (Fin d → F)` lie in the span of `m` vectors
    `w : Fin m → (Fin d → F)`, then `k ≤ m`! -/
theorem steinitz_dim_le {d k m : Nat}
    (e : Fin k → Fin d → F)
    (w : Fin m → Fin d → F)
    (hind : ∀ α : Fin k → F, (∀ t : Fin d, sumFin k (fun i => α i *ᶠ e i t) = Field.zero) →
      ∀ i : Fin k, α i = Field.zero)
    (hspan : ∀ i : Fin k, ∃ c : Fin m → F, ∀ t : Fin d, e i t = sumFin m (fun j => c j *ᶠ w j t)) :
    k ≤ m := by
  apply Classical.byContradiction
  intro hlt_not
  have hmk : m < k := Nat.gt_of_not_le hlt_not
  -- Extract coefficient matrix `C : Fin k → Fin m → F`
  have hC : ∃ C : Fin k → Fin m → F, ∀ i t, e i t = sumFin m (fun j => C i j *ᶠ w j t) := by
    have hstep : ∀ (r : Nat) (hr : r ≤ k),
        ∃ C : Fin r → Fin m → F, ∀ (i : Fin r) t, e ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ t =
          sumFin m (fun j => C i j *ᶠ w j t) := by
      intro r
      induction r with
      | zero => intro _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | succ r' ih =>
        intro hr
        obtain ⟨C', hC'⟩ := ih (Nat.le_of_succ_le hr)
        obtain ⟨clast, hclast⟩ := hspan ⟨r', hr⟩
        refine ⟨fun i => Fin.lastCases clast C' i, fun i t => ?_⟩
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.lastCases_last]; exact hclast t
        · simp only [Fin.lastCases_castSucc]; exact hC' i' t
    exact hstep k (Nat.le_refl k)
  obtain ⟨C, hC⟩ := hC
  -- Transpose `C` into `m` equations in `k` unknowns (`m < k`)
  obtain ⟨α, ⟨i0, hi0⟩, hα⟩ := exists_nonzero_kernel m k hmk (fun j i => C i j)
  have hzero : ∀ t : Fin d, sumFin k (fun i => α i *ᶠ e i t) = Field.zero := by
    intro t
    have h1 : sumFin k (fun i => α i *ᶠ e i t) =
        sumFin k (fun i => sumFin m (fun j => α i *ᶠ (C i j *ᶠ w j t))) := by
      apply sumFin_ext; intro i
      rw [hC i t, sumFin_mul_left]
    rw [h1, sumFin_comm]
    have h2 : sumFin m (fun j => sumFin k (fun i => α i *ᶠ (C i j *ᶠ w j t))) =
        sumFin m (fun _ => Field.zero) := by
      apply sumFin_ext; intro j
      have h3 : sumFin k (fun i => α i *ᶠ (C i j *ᶠ w j t)) =
          dotN (fun i => C i j) α *ᶠ w j t := by
        unfold dotN
        rw [sumFin_mul_right]
        apply sumFin_ext; intro i
        dsimp only []
        rw [← Field.mul_assoc, Field.mul_comm (α i) (C i j), Field.mul_assoc]
      rw [h3, hα j, zero_mul_f]
    rw [h2, sumFin_zero]
  exact hi0 (hind α hzero i0)

end FieldBasic

/-! ## Section 2: `2 × 2` Matrices, Bilinear Rank Schemes, Universal Strassen (`≤ 7`), and Substitution Lower Bounds -/

section MatrixAndSubstitution

variable {F : Type} [Field F]

/-- `2 × 2` matrices represented directly as `Fin 4 → F` (`0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1)`). -/
abbrev M2 (F : Type) := Fin 4 → F

def mkM2 (a b c d : F) : M2 F :=
  fun i => match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => d

def m00 (A : M2 F) : F := A ⟨0, by omega⟩
def m01 (A : M2 F) : F := A ⟨1, by omega⟩
def m10 (A : M2 F) : F := A ⟨2, by omega⟩
def m11 (A : M2 F) : F := A ⟨3, by omega⟩

theorem sumFin2 (f : Fin 2 → F) :
    sumFin 2 f = f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩ := by
  change (Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩ = _
  rw [Field.zero_add]

theorem sumFin4 (f : Fin 4 → F) :
    sumFin 4 f = ((f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ f ⟨3, by omega⟩ := by
  change (((Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ f ⟨3, by omega⟩ = _
  rw [Field.zero_add]

theorem dotN4_expand (u v : M2 F) :
    dotN u v = ((m00 u *ᶠ m00 v +ᶠ m01 u *ᶠ m01 v) +ᶠ m10 u *ᶠ m10 v) +ᶠ m11 u *ᶠ m11 v :=
  sumFin4 (fun i => u i *ᶠ v i)

def detM2 (A : M2 F) : F := m00 A *ᶠ m11 A -ᶠ m01 A *ᶠ m10 A

def matMul (A B : M2 F) : M2 F :=
  mkM2
    (m00 A *ᶠ m00 B +ᶠ m01 A *ᶠ m10 B)
    (m00 A *ᶠ m01 B +ᶠ m01 A *ᶠ m11 B)
    (m10 A *ᶠ m00 B +ᶠ m11 A *ᶠ m10 B)
    (m10 A *ᶠ m01 B +ᶠ m11 A *ᶠ m11 B)

def adjM2 (A : M2 F) : M2 F :=
  mkM2 (m11 A) (-ᶠ(m01 A)) (-ᶠ(m10 A)) (m00 A)

def smulM2 (c : F) (A : M2 F) : M2 F := fun t => c *ᶠ A t

def outerM2 (c0 c1 r0 r1 : F) : M2 F :=
  mkM2 (c0 *ᶠ r0) (c0 *ᶠ r1) (c1 *ᶠ r0) (c1 *ᶠ r1)

def stdBasis4 (i : Fin 4) : M2 F :=
  fun t => match i.val, t.val with
    | 0, 0 => Field.one
    | 1, 1 => Field.one
    | 2, 2 => Field.one
    | 3, 3 => Field.one
    | _, _ => Field.zero

/-- Any exact rank-`r` bilinear scheme computing `2 × 2` matrix multiplication over `F`. -/
structure BilinearScheme2x2x2 (F : Type) [Field F] (r : Nat) where
  U : Fin r → M2 F
  V : Fin r → M2 F
  W : Fin r → M2 F
  correct : ∀ (A B : M2 F) (t : Fin 4),
    matMul A B t = sumFin r (fun q => (dotN (U q) A *ᶠ dotN (V q) B) *ᶠ W q t)

/-- Reusable ring identity: `(x + y) + (-y + z) = x + z`. -/
theorem add_cancel_mid (x y z : F) : (x +ᶠ y) +ᶠ ((-ᶠy) +ᶠ z) = x +ᶠ z := by
  rw [Field.add_assoc, ← Field.add_assoc y (-ᶠy), Field.add_neg, Field.zero_add]

theorem adj_cancel_diag (a b c d di x y : F) (hdi : (a *ᶠ d -ᶠ b *ᶠ c) *ᶠ di = Field.one) :
    a *ᶠ (di *ᶠ (d *ᶠ x +ᶠ (-ᶠb) *ᶠ y)) +ᶠ b *ᶠ (di *ᶠ ((-ᶠc) *ᶠ x +ᶠ a *ᶠ y)) = x := by
  have h1 : a *ᶠ (di *ᶠ (d *ᶠ x +ᶠ (-ᶠb) *ᶠ y)) =
      di *ᶠ ((a *ᶠ d) *ᶠ x +ᶠ (-ᶠ((a *ᶠ b) *ᶠ y))) := by
    rw [← Field.mul_assoc, Field.mul_comm a di, Field.mul_assoc, Field.left_distrib]
    congr 1
    rw [← Field.mul_assoc, neg_mul_f, mul_neg_f, ← Field.mul_assoc]
  have h2 : b *ᶠ (di *ᶠ ((-ᶠc) *ᶠ x +ᶠ a *ᶠ y)) =
      di *ᶠ (((a *ᶠ b) *ᶠ y) +ᶠ (-ᶠ((b *ᶠ c) *ᶠ x))) := by
    rw [← Field.mul_assoc, Field.mul_comm b di, Field.mul_assoc, Field.left_distrib]
    congr 1
    rw [Field.add_comm, neg_mul_f, mul_neg_f, ← Field.mul_assoc, ← Field.mul_assoc, Field.mul_comm b a]
  rw [h1, h2, ← Field.left_distrib]
  have h3 : ((a *ᶠ d) *ᶠ x +ᶠ (-ᶠ((a *ᶠ b) *ᶠ y))) +ᶠ (((a *ᶠ b) *ᶠ y) +ᶠ (-ᶠ((b *ᶠ c) *ᶠ x))) =
      (a *ᶠ d -ᶠ b *ᶠ c) *ᶠ x := by
    rw [Field.add_assoc, ← Field.add_assoc (-ᶠ((a *ᶠ b) *ᶠ y)), neg_add_f, Field.zero_add]
    unfold fsub
    rw [right_distrib_f, neg_mul_f]
  rw [h3, ← Field.mul_assoc, Field.mul_comm di, hdi, Field.one_mul]

theorem adj_cancel_anti (a b c d di x y : F) (hdi : (a *ᶠ d -ᶠ b *ᶠ c) *ᶠ di = Field.one) :
    c *ᶠ (di *ᶠ (d *ᶠ x +ᶠ (-ᶠb) *ᶠ y)) +ᶠ d *ᶠ (di *ᶠ ((-ᶠc) *ᶠ x +ᶠ a *ᶠ y)) = y := by
  have h1 : c *ᶠ (di *ᶠ (d *ᶠ x +ᶠ (-ᶠb) *ᶠ y)) =
      di *ᶠ (((c *ᶠ d) *ᶠ x) +ᶠ (-ᶠ((b *ᶠ c) *ᶠ y))) := by
    rw [← Field.mul_assoc, Field.mul_comm c di, Field.mul_assoc, Field.left_distrib]
    congr 1
    rw [← Field.mul_assoc, neg_mul_f, mul_neg_f, ← Field.mul_assoc, Field.mul_comm c b]
  have h2 : d *ᶠ (di *ᶠ ((-ᶠc) *ᶠ x +ᶠ a *ᶠ y)) =
      di *ᶠ ((-ᶠ((c *ᶠ d) *ᶠ x)) +ᶠ ((a *ᶠ d) *ᶠ y)) := by
    rw [← Field.mul_assoc, Field.mul_comm d di, Field.mul_assoc, Field.left_distrib]
    congr 1
    rw [neg_mul_f, mul_neg_f, ← Field.mul_assoc, Field.mul_comm d c, ← Field.mul_assoc, Field.mul_comm d a]
  rw [h1, h2, ← Field.left_distrib]
  have h3 : (((c *ᶠ d) *ᶠ x) +ᶠ (-ᶠ((b *ᶠ c) *ᶠ y))) +ᶠ ((-ᶠ((c *ᶠ d) *ᶠ x)) +ᶠ ((a *ᶠ d) *ᶠ y)) =
      (a *ᶠ d -ᶠ b *ᶠ c) *ᶠ y := by
    rw [Field.add_comm ((c *ᶠ d) *ᶠ x), Field.add_assoc, ← Field.add_assoc ((c *ᶠ d) *ᶠ x),
        Field.add_neg, Field.zero_add, Field.add_comm]
    unfold fsub
    rw [right_distrib_f, neg_mul_f]
  rw [h3, ← Field.mul_assoc, Field.mul_comm di, hdi, Field.one_mul]

/-- Helper: `A * (det(A)⁻¹ • adj(A) * B) = B` whenever `det(A) ≠ 0`. -/
theorem matMul_inv_right (A B : M2 F) (hdet : detM2 A ≠ Field.zero) :
    matMul A (smulM2 (Field.inv (detM2 A)) (matMul (adjM2 A) B)) = B := by
  have hdi : (m00 A *ᶠ m11 A -ᶠ m01 A *ᶠ m10 A) *ᶠ Field.inv (detM2 A) = Field.one :=
    Field.mul_inv_cancel (detM2 A) hdet
  funext t
  match t with
  | ⟨0, _⟩ => exact adj_cancel_diag (m00 A) (m01 A) (m10 A) (m11 A) (Field.inv (detM2 A)) (m00 B) (m10 B) hdi
  | ⟨1, _⟩ => exact adj_cancel_diag (m00 A) (m01 A) (m10 A) (m11 A) (Field.inv (detM2 A)) (m01 B) (m11 B) hdi
  | ⟨2, _⟩ => exact adj_cancel_anti (m00 A) (m01 A) (m10 A) (m11 A) (Field.inv (detM2 A)) (m00 B) (m10 B) hdi
  | ⟨3, _⟩ => exact adj_cancel_anti (m00 A) (m01 A) (m10 A) (m11 A) (Field.inv (detM2 A)) (m01 B) (m11 B) hdi

/-- Keep-filter counting and projection for arbitrary boolean masks on `Fin r`. -/
def countKeep : {r : Nat} → (Fin r → Bool) → Nat
  | 0, _ => 0
  | r + 1, keep => countKeep (fun i : Fin r => keep i.castSucc) + (if keep (Fin.last r) = true then 1 else 0)

def pickKeep : {r : Nat} → (keep : Fin r → Bool) → Fin (countKeep keep) → Fin r
  | 0, _, j => Fin.elim0 j
  | r + 1, keep, j =>
    if hlast : keep (Fin.last r) = true then
      if hj : j.val < countKeep (fun i : Fin r => keep i.castSucc) then
        (pickKeep (fun i : Fin r => keep i.castSucc) ⟨j.val, hj⟩).castSucc
      else
        Fin.last r
    else
      have hj : j.val < countKeep (fun i : Fin r => keep i.castSucc) := by
        have h1 := j.isLt
        unfold countKeep at h1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hlast)] at h1
        omega
      (pickKeep (fun i : Fin r => keep i.castSucc) ⟨j.val, hj⟩).castSucc

theorem sumFin_eq_sumFin_keep :
    ∀ {r : Nat} (keep : Fin r → Bool) (f : Fin r → F),
      (∀ q : Fin r, keep q = false → f q = Field.zero) →
      sumFin r f = sumFin (countKeep keep) (fun j => f (pickKeep keep j))
  | 0, _, _, _ => rfl
  | r + 1, keep, f, hzero => by
    rw [sumFin_succ]
    have ih := sumFin_eq_sumFin_keep (fun i : Fin r => keep i.castSucc)
      (fun i : Fin r => f i.castSucc) (fun i hi => hzero i.castSucc hi)
    cases hlast : keep (Fin.last r)
    · -- `keep (Fin.last r) = false`
      have hflast : f (Fin.last r) = Field.zero := hzero (Fin.last r) hlast
      rw [hflast, add_zero_f, ih]
      have hcnt : countKeep keep = countKeep (fun i : Fin r => keep i.castSucc) := by
        simp only [countKeep, hlast, Bool.false_eq_true, ite_false, Nat.add_zero]
      let m := countKeep (fun i : Fin r => keep i.castSucc)
      have hstep : ∀ (n : Nat) (hn : n = m) (g : Fin n → F),
          (∀ j : Fin m, g ⟨j.val, by omega⟩ = f (pickKeep (fun i : Fin r => keep i.castSucc) j).castSucc) →
          sumFin m (fun j => f (pickKeep (fun i : Fin r => keep i.castSucc) j).castSucc) = sumFin n g := by
        intro n hn g hg
        subst hn
        apply sumFin_ext; intro j; exact (hg j).symm
      apply hstep (countKeep keep) hcnt
      intro j
      change f (if h : keep (Fin.last r) = true then _ else (pickKeep (fun i : Fin r => keep i.castSucc) ⟨j.val, _⟩).castSucc) = _
      simp only [hlast, Bool.false_eq_true, dite_false]
      rfl
    · -- `keep (Fin.last r) = true`
      have hcnt : countKeep keep = countKeep (fun i : Fin r => keep i.castSucc) + 1 := by
        simp only [countKeep, hlast, ite_true]
      rw [ih]
      let m := countKeep (fun i : Fin r => keep i.castSucc)
      have hstep : ∀ (n : Nat) (hn : n = m + 1) (g : Fin n → F),
          (∀ j : Fin m, g ⟨j.val, by omega⟩ = f (pickKeep (fun i : Fin r => keep i.castSucc) j).castSucc) →
          g ⟨m, by omega⟩ = f (Fin.last r) →
          sumFin m (fun j => f (pickKeep (fun i : Fin r => keep i.castSucc) j).castSucc) +ᶠ f (Fin.last r) = sumFin n g := by
        intro n hn g hg hgl
        subst hn
        rw [sumFin_succ]
        congr 1
        · apply sumFin_ext; intro j; exact (hg j).symm
        · exact hgl.symm
      apply hstep (countKeep keep) hcnt
      · intro j
        change f (if h : keep (Fin.last r) = true then
          if hj : j.val < m then (pickKeep (fun i : Fin r => keep i.castSucc) ⟨j.val, hj⟩).castSucc
          else Fin.last r else _) = _
        have hj : j.val < m := j.isLt
        simp only [hlast, hj, dite_true]
        rfl
      · change f (if h : keep (Fin.last r) = true then
          if hj : m < m then (pickKeep (fun i : Fin r => keep i.castSucc) ⟨m, hj⟩).castSucc
          else Fin.last r else _) = _
        have hnot : ¬ (m < m) := Nat.lt_irrefl m
        simp only [hlast, dite_true, hnot, dite_false]

/-- **Universal Substitution Span Lemma:**
    If `A : M2 F` annihilates every `U q` with `keep q = false`, then for every `B : M2 F`,
    `matMul A B` lies in the span of the `countKeep keep` vectors `W (pickKeep keep j)`. -/
theorem matMul_in_active_span {r : Nat} (S : BilinearScheme2x2x2 F r) (A : M2 F)
    (keep : Fin r → Bool)
    (hkill : ∀ q : Fin r, keep q = false → dotN (S.U q) A = Field.zero) :
    ∀ B : M2 F, ∃ c : Fin (countKeep keep) → F,
      ∀ t : Fin 4, matMul A B t = sumFin (countKeep keep) (fun j => c j *ᶠ S.W (pickKeep keep j) t) := by
  intro B
  refine ⟨fun j => dotN (S.U (pickKeep keep j)) A *ᶠ dotN (S.V (pickKeep keep j)) B, fun t => ?_⟩
  rw [S.correct A B t]
  apply sumFin_eq_sumFin_keep keep
  intro q hq
  rw [hkill q hq, zero_mul_f, zero_mul_f]

/-- Standard basis `stdBasis4` is linearly independent in `M2 F = Fin 4 → F`. -/
theorem stdBasis4_indep :
    ∀ α : Fin 4 → F, (∀ t : Fin 4, sumFin 4 (fun i => α i *ᶠ stdBasis4 i t) = Field.zero) →
      ∀ i : Fin 4, α i = Field.zero := by
  intro α h i
  have ht := h i
  rw [sumFin4] at ht
  match i with
  | ⟨0, _⟩ => dsimp only [stdBasis4] at ht; simp only [mul_one_f, mul_zero_f, add_zero_f] at ht; exact ht
  | ⟨1, _⟩ => dsimp only [stdBasis4] at ht; simp only [mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at ht; exact ht
  | ⟨2, _⟩ => dsimp only [stdBasis4] at ht; simp only [mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at ht; exact ht
  | ⟨3, _⟩ => dsimp only [stdBasis4] at ht; simp only [mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at ht; exact ht

/-- **Universal Rank-1 Substitution Lower Bound:**
    If `A ≠ 0` kills every `U q` with `keep q = false`, then at least `2` terms remain active! -/
theorem nonzero_sub_lb {r : Nat} (S : BilinearScheme2x2x2 F r) (A : M2 F)
    (hAnz : ∃ t : Fin 4, A t ≠ Field.zero)
    (keep : Fin r → Bool)
    (hkill : ∀ q : Fin r, keep q = false → dotN (S.U q) A = Field.zero) :
    2 ≤ countKeep keep := by
  have hcol : (m00 A ≠ Field.zero ∨ m10 A ≠ Field.zero) ∨ (m01 A ≠ Field.zero ∨ m11 A ≠ Field.zero) := by
    obtain ⟨t, ht⟩ := hAnz
    match t with
    | ⟨0, _⟩ => exact Or.inl (Or.inl ht)
    | ⟨1, _⟩ => exact Or.inr (Or.inl ht)
    | ⟨2, _⟩ => exact Or.inl (Or.inr ht)
    | ⟨3, _⟩ => exact Or.inr (Or.inr ht)
  rcases hcol with hcol0 | hcol1
  · -- Use `A * e00` and `A * e01`
    let e : Fin 2 → M2 F := fun i =>
      match i.val with
      | 0 => matMul A (stdBasis4 ⟨0, by omega⟩)
      | _ => matMul A (stdBasis4 ⟨1, by omega⟩)
    apply steinitz_dim_le e (fun j => S.W (pickKeep keep j))
    · intro α hα i
      have h0 := hα ⟨0, by omega⟩; rw [sumFin2] at h0
      have h1 := hα ⟨1, by omega⟩; rw [sumFin2] at h1
      have h2 := hα ⟨2, by omega⟩; rw [sumFin2] at h2
      have h3 := hα ⟨3, by omega⟩; rw [sumFin2] at h3
      dsimp only [e, matMul, stdBasis4, m00, m01, m10, m11] at h0 h1 h2 h3
      simp only [mkM2, mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at h0 h1 h2 h3
      rcases hcol0 with h00 | h10
      · match i with
        | ⟨0, _⟩ => rcases (mul_eq_zero_iff (α ⟨0, by omega⟩) (m00 A)).mp h0 with h | h; exact h; exact absurd h h00
        | ⟨1, _⟩ => rcases (mul_eq_zero_iff (α ⟨1, by omega⟩) (m00 A)).mp h1 with h | h; exact h; exact absurd h h00
      · match i with
        | ⟨0, _⟩ => rcases (mul_eq_zero_iff (α ⟨0, by omega⟩) (m10 A)).mp h2 with h | h; exact h; exact absurd h h10
        | ⟨1, _⟩ => rcases (mul_eq_zero_iff (α ⟨1, by omega⟩) (m10 A)).mp h3 with h | h; exact h; exact absurd h h10
    · intro i
      match i with
      | ⟨0, _⟩ => exact matMul_in_active_span S A keep hkill (stdBasis4 ⟨0, by omega⟩)
      | ⟨1, _⟩ => exact matMul_in_active_span S A keep hkill (stdBasis4 ⟨1, by omega⟩)
  · -- Use `A * e10` and `A * e11`
    let e : Fin 2 → M2 F := fun i =>
      match i.val with
      | 0 => matMul A (stdBasis4 ⟨2, by omega⟩)
      | _ => matMul A (stdBasis4 ⟨3, by omega⟩)
    apply steinitz_dim_le e (fun j => S.W (pickKeep keep j))
    · intro α hα i
      have h0 := hα ⟨0, by omega⟩; rw [sumFin2] at h0
      have h1 := hα ⟨1, by omega⟩; rw [sumFin2] at h1
      have h2 := hα ⟨2, by omega⟩; rw [sumFin2] at h2
      have h3 := hα ⟨3, by omega⟩; rw [sumFin2] at h3
      dsimp only [e, matMul, stdBasis4, m00, m01, m10, m11] at h0 h1 h2 h3
      simp only [mkM2, mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at h0 h1 h2 h3
      rcases hcol1 with h01 | h11
      · match i with
        | ⟨0, _⟩ => rcases (mul_eq_zero_iff (α ⟨0, by omega⟩) (m01 A)).mp h0 with h | h; exact h; exact absurd h h01
        | ⟨1, _⟩ => rcases (mul_eq_zero_iff (α ⟨1, by omega⟩) (m01 A)).mp h1 with h | h; exact h; exact absurd h h01
      · match i with
        | ⟨0, _⟩ => rcases (mul_eq_zero_iff (α ⟨0, by omega⟩) (m11 A)).mp h2 with h | h; exact h; exact absurd h h11
        | ⟨1, _⟩ => rcases (mul_eq_zero_iff (α ⟨1, by omega⟩) (m11 A)).mp h3 with h | h; exact h; exact absurd h h11
    · intro i
      match i with
      | ⟨0, _⟩ => exact matMul_in_active_span S A keep hkill (stdBasis4 ⟨2, by omega⟩)
      | ⟨1, _⟩ => exact matMul_in_active_span S A keep hkill (stdBasis4 ⟨3, by omega⟩)

/-- **Universal Invertible Substitution Lower Bound:**
    If `det(A) ≠ 0` and `A` kills every `U q` with `keep q = false`, then at least `4` terms remain active! -/
theorem invertible_sub_lb {r : Nat} (S : BilinearScheme2x2x2 F r) (A : M2 F)
    (hdet : detM2 A ≠ Field.zero)
    (keep : Fin r → Bool)
    (hkill : ∀ q : Fin r, keep q = false → dotN (S.U q) A = Field.zero) :
    4 ≤ countKeep keep := by
  apply steinitz_dim_le stdBasis4 (fun j => S.W (pickKeep keep j)) stdBasis4_indep
  intro i
  obtain ⟨c, hc⟩ := matMul_in_active_span S A keep hkill
    (smulM2 (Field.inv (detM2 A)) (matMul (adjM2 A) (stdBasis4 i)))
  refine ⟨c, fun t => ?_⟩
  have hinv := congrFun (matMul_inv_right A (stdBasis4 i) hdet) t
  rw [← hinv]
  exact hc t

end MatrixAndSubstitution

/-! ## Section 3: Universal Strassen Rank-7 Upper Bound & Rank-1 Determinant Geometry -/

section StrassenAndRank1

variable {F : Type} [Field F]

theorem sumFin7 (f : Fin 7 → F) :
    sumFin 7 f =
      (((((f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ f ⟨3, by omega⟩) +ᶠ
        f ⟨4, by omega⟩) +ᶠ f ⟨5, by omega⟩) +ᶠ f ⟨6, by omega⟩ := by
  change ((((((Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ
    f ⟨3, by omega⟩) +ᶠ f ⟨4, by omega⟩) +ᶠ f ⟨5, by omega⟩) +ᶠ f ⟨6, by omega⟩ = _
  rw [Field.zero_add]

theorem neg_one_mul_f (a : F) : (-ᶠ(Field.one : F)) *ᶠ a = -ᶠa := by
  rw [neg_mul_f, Field.one_mul]

theorem mul_neg_one_f (a : F) : a *ᶠ (-ᶠ(Field.one : F)) = -ᶠa := by
  rw [mul_neg_f, mul_one_f]

/-- **Universal Strassen (1969) Rank-7 Bilinear Scheme over an ARBITRARY Field `F`:**
    Uses only coefficients in `{-1, 0, +1}`, hence valid in EVERY characteristic (including `char F = 2`). -/
def strassen_rank_7_universal : BilinearScheme2x2x2 F 7 where
  U := fun q => match q.val with
    | 0 => mkM2 Field.one Field.zero Field.zero Field.one
    | 1 => mkM2 Field.zero Field.zero Field.one Field.one
    | 2 => mkM2 Field.one Field.zero Field.zero Field.zero
    | 3 => mkM2 Field.zero Field.zero Field.zero Field.one
    | 4 => mkM2 Field.one Field.one Field.zero Field.zero
    | 5 => mkM2 (-ᶠField.one) Field.zero Field.one Field.zero
    | _ => mkM2 Field.zero Field.one Field.zero (-ᶠField.one)
  V := fun q => match q.val with
    | 0 => mkM2 Field.one Field.zero Field.zero Field.one
    | 1 => mkM2 Field.one Field.zero Field.zero Field.zero
    | 2 => mkM2 Field.zero Field.one Field.zero (-ᶠField.one)
    | 3 => mkM2 (-ᶠField.one) Field.zero Field.one Field.zero
    | 4 => mkM2 Field.zero Field.zero Field.zero Field.one
    | 5 => mkM2 Field.one Field.one Field.zero Field.zero
    | _ => mkM2 Field.zero Field.zero Field.one Field.one
  W := fun q => match q.val with
    | 0 => mkM2 Field.one Field.zero Field.zero Field.one
    | 1 => mkM2 Field.zero Field.zero Field.one (-ᶠField.one)
    | 2 => mkM2 Field.zero Field.one Field.zero Field.one
    | 3 => mkM2 Field.one Field.zero Field.one Field.zero
    | 4 => mkM2 (-ᶠField.one) Field.one Field.zero Field.zero
    | 5 => mkM2 Field.zero Field.zero Field.zero Field.one
    | _ => mkM2 Field.one Field.zero Field.zero Field.zero
  correct := by
    intro A B t
    let a0 := m00 A; let a1 := m01 A; let a2 := m10 A; let a3 := m11 A
    let b0 := m00 B; let b1 := m01 B; let b2 := m10 B; let b3 := m11 B
    rw [sumFin7]
    have hd : ∀ u : M2 F, dotN u A = ((m00 u *ᶠ a0 +ᶠ m01 u *ᶠ a1) +ᶠ m10 u *ᶠ a2) +ᶠ m11 u *ᶠ a3 :=
      fun u => dotN4_expand u A
    have hdb : ∀ v : M2 F, dotN v B = ((m00 v *ᶠ b0 +ᶠ m01 v *ᶠ b1) +ᶠ m10 v *ᶠ b2) +ᶠ m11 v *ᶠ b3 :=
      fun v => dotN4_expand v B
    -- Helper identities for the 4 entries
    match t with
    | ⟨0, _⟩ =>
      simp only [hd, hdb, matMul, mkM2, m00, m01, m10, m11,
        Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, neg_one_mul_f, mul_neg_one_f,
        Field.zero_add, add_zero_f]
      -- Goal: a0*b0 + a1*b2 = ((a0+a3)*(b0+b3) + a3*(-b0+b2) + -((a0+a1)*b3)) + (a1+-a3)*(b2+b3)
      have hM1 : (a0 +ᶠ a3) *ᶠ (b0 +ᶠ b3) = (a0 *ᶠ b0 +ᶠ a0 *ᶠ b3) +ᶠ (a3 *ᶠ b0 +ᶠ a3 *ᶠ b3) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib]
      have hM4 : a3 *ᶠ ((-ᶠb0) +ᶠ b2) = (-ᶠ(a3 *ᶠ b0)) +ᶠ a3 *ᶠ b2 := by
        rw [Field.left_distrib, mul_neg_f]
      have hM5 : -ᶠ((a0 +ᶠ a1) *ᶠ b3) = (-ᶠ(a0 *ᶠ b3)) +ᶠ (-ᶠ(a1 *ᶠ b3)) := by
        rw [right_distrib_f, neg_add_distrib]
      have hM7 : (a1 +ᶠ (-ᶠa3)) *ᶠ (b2 +ᶠ b3) = (a1 *ᶠ b2 +ᶠ a1 *ᶠ b3) +ᶠ ((-ᶠ(a3 *ᶠ b2)) +ᶠ (-ᶠ(a3 *ᶠ b3))) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib, neg_mul_f, neg_mul_f]
      change a0 *ᶠ b0 +ᶠ a1 *ᶠ b2 =
        (((a0 +ᶠ a3) *ᶠ (b0 +ᶠ b3) +ᶠ a3 *ᶠ ((-ᶠb0) +ᶠ b2)) +ᶠ (-ᶠ((a0 +ᶠ a1) *ᶠ b3))) +ᶠ
          (a1 +ᶠ (-ᶠa3)) *ᶠ (b2 +ᶠ b3)
      rw [hM1, hM4, hM5, hM7]
      -- Cancel step by step
      have hc1 : ((a0 *ᶠ b0 +ᶠ a0 *ᶠ b3) +ᶠ (a3 *ᶠ b0 +ᶠ a3 *ᶠ b3)) +ᶠ ((-ᶠ(a3 *ᶠ b0)) +ᶠ a3 *ᶠ b2) =
          (a0 *ᶠ b0 +ᶠ a0 *ᶠ b3) +ᶠ (a3 *ᶠ b3 +ᶠ a3 *ᶠ b2) := by
        rw [Field.add_assoc (a0 *ᶠ b0 +ᶠ a0 *ᶠ b3), Field.add_comm (a3 *ᶠ b0) (a3 *ᶠ b3),
            add_cancel_mid]
      rw [hc1]
      have hc2 : ((a0 *ᶠ b0 +ᶠ a0 *ᶠ b3) +ᶠ (a3 *ᶠ b3 +ᶠ a3 *ᶠ b2)) +ᶠ ((-ᶠ(a0 *ᶠ b3)) +ᶠ (-ᶠ(a1 *ᶠ b3))) =
          (a0 *ᶠ b0 +ᶠ (-ᶠ(a1 *ᶠ b3))) +ᶠ (a3 *ᶠ b3 +ᶠ a3 *ᶠ b2) := by
        rw [Field.add_comm (a0 *ᶠ b0 +ᶠ a0 *ᶠ b3) (a3 *ᶠ b3 +ᶠ a3 *ᶠ b2),
            Field.add_assoc (a3 *ᶠ b3 +ᶠ a3 *ᶠ b2), add_cancel_mid, Field.add_comm]
      rw [hc2]
      have hc3 : ((a0 *ᶠ b0 +ᶠ (-ᶠ(a1 *ᶠ b3))) +ᶠ (a3 *ᶠ b3 +ᶠ a3 *ᶠ b2)) +ᶠ
            ((a1 *ᶠ b2 +ᶠ a1 *ᶠ b3) +ᶠ ((-ᶠ(a3 *ᶠ b2)) +ᶠ (-ᶠ(a3 *ᶠ b3)))) =
          a0 *ᶠ b0 +ᶠ a1 *ᶠ b2 := by
        have hpair : (a3 *ᶠ b3 +ᶠ a3 *ᶠ b2) +ᶠ ((-ᶠ(a3 *ᶠ b2)) +ᶠ (-ᶠ(a3 *ᶠ b3))) = Field.zero := by
          rw [add_cancel_mid, Field.add_neg]
        rw [Field.add_assoc (a0 *ᶠ b0 +ᶠ (-ᶠ(a1 *ᶠ b3))),
            ← Field.add_assoc (a3 *ᶠ b3 +ᶠ a3 *ᶠ b2) (a1 *ᶠ b2 +ᶠ a1 *ᶠ b3),
            Field.add_comm (a3 *ᶠ b3 +ᶠ a3 *ᶠ b2) (a1 *ᶠ b2 +ᶠ a1 *ᶠ b3),
            Field.add_assoc (a1 *ᶠ b2 +ᶠ a1 *ᶠ b3), hpair, add_zero_f,
            Field.add_comm (a1 *ᶠ b2) (a1 *ᶠ b3),
            Field.add_assoc (a0 *ᶠ b0), ← Field.add_assoc (-ᶠ(a1 *ᶠ b3)) (a1 *ᶠ b3),
            neg_add_f, Field.zero_add]
      exact hc3.symm
    | ⟨1, _⟩ =>
      simp only [hd, hdb, matMul, mkM2, m00, m01, m10, m11,
        Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, neg_one_mul_f,
        Field.zero_add, add_zero_f]
      change a0 *ᶠ b1 +ᶠ a1 *ᶠ b3 = a0 *ᶠ (b1 +ᶠ (-ᶠb3)) +ᶠ (a0 +ᶠ a1) *ᶠ b3
      rw [Field.left_distrib, mul_neg_f, right_distrib_f,
          Field.add_assoc (a0 *ᶠ b1), ← Field.add_assoc (-ᶠ(a0 *ᶠ b3)) (a0 *ᶠ b3),
          neg_add_f, Field.zero_add]
    | ⟨2, _⟩ =>
      simp only [hd, hdb, matMul, mkM2, m00, m01, m10, m11,
        Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, neg_one_mul_f,
        Field.zero_add, add_zero_f]
      change a2 *ᶠ b0 +ᶠ a3 *ᶠ b2 = (a2 +ᶠ a3) *ᶠ b0 +ᶠ a3 *ᶠ ((-ᶠb0) +ᶠ b2)
      rw [right_distrib_f, Field.left_distrib, mul_neg_f, add_cancel_mid]
    | ⟨3, _⟩ =>
      simp only [hd, hdb, matMul, mkM2, m00, m01, m10, m11,
        Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, neg_one_mul_f, mul_neg_one_f,
        Field.zero_add, add_zero_f]
      change a2 *ᶠ b1 +ᶠ a3 *ᶠ b3 =
        (((a0 +ᶠ a3) *ᶠ (b0 +ᶠ b3) +ᶠ (-ᶠ((a2 +ᶠ a3) *ᶠ b0))) +ᶠ a0 *ᶠ (b1 +ᶠ (-ᶠb3))) +ᶠ
          ((-ᶠa0) +ᶠ a2) *ᶠ (b0 +ᶠ b1)
      have hM1 : (a0 +ᶠ a3) *ᶠ (b0 +ᶠ b3) = (a0 *ᶠ b0 +ᶠ a0 *ᶠ b3) +ᶠ (a3 *ᶠ b0 +ᶠ a3 *ᶠ b3) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib]
      have hM2 : -ᶠ((a2 +ᶠ a3) *ᶠ b0) = (-ᶠ(a2 *ᶠ b0)) +ᶠ (-ᶠ(a3 *ᶠ b0)) := by
        rw [right_distrib_f, neg_add_distrib]
      have hM3 : a0 *ᶠ (b1 +ᶠ (-ᶠb3)) = a0 *ᶠ b1 +ᶠ (-ᶠ(a0 *ᶠ b3)) := by
        rw [Field.left_distrib, mul_neg_f]
      have hM6 : ((-ᶠa0) +ᶠ a2) *ᶠ (b0 +ᶠ b1) = ((-ᶠ(a0 *ᶠ b0)) +ᶠ (-ᶠ(a0 *ᶠ b1))) +ᶠ (a2 *ᶠ b0 +ᶠ a2 *ᶠ b1) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib, neg_mul_f, neg_mul_f]
      rw [hM1, hM2, hM3, hM6]
      have hc1 : ((a0 *ᶠ b0 +ᶠ a0 *ᶠ b3) +ᶠ (a3 *ᶠ b0 +ᶠ a3 *ᶠ b3)) +ᶠ ((-ᶠ(a2 *ᶠ b0)) +ᶠ (-ᶠ(a3 *ᶠ b0))) =
          (a0 *ᶠ b0 +ᶠ a0 *ᶠ b3) +ᶠ (a3 *ᶠ b3 +ᶠ (-ᶠ(a2 *ᶠ b0))) := by
        rw [Field.add_assoc (a0 *ᶠ b0 +ᶠ a0 *ᶠ b3), Field.add_comm (a3 *ᶠ b0) (a3 *ᶠ b3),
            Field.add_comm (-ᶠ(a2 *ᶠ b0)) (-ᶠ(a3 *ᶠ b0)), add_cancel_mid]
      rw [hc1]
      have hc2 : ((a0 *ᶠ b0 +ᶠ a0 *ᶠ b3) +ᶠ (a3 *ᶠ b3 +ᶠ (-ᶠ(a2 *ᶠ b0)))) +ᶠ (a0 *ᶠ b1 +ᶠ (-ᶠ(a0 *ᶠ b3))) =
          (a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ (a3 *ᶠ b3 +ᶠ (-ᶠ(a2 *ᶠ b0))) := by
        rw [Field.add_comm (a0 *ᶠ b0 +ᶠ a0 *ᶠ b3) (a3 *ᶠ b3 +ᶠ (-ᶠ(a2 *ᶠ b0))),
            Field.add_assoc (a3 *ᶠ b3 +ᶠ (-ᶠ(a2 *ᶠ b0))),
            Field.add_comm (a0 *ᶠ b1) (-ᶠ(a0 *ᶠ b3)), add_cancel_mid, Field.add_comm]
      rw [hc2]
      have hc3 : ((a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ (a3 *ᶠ b3 +ᶠ (-ᶠ(a2 *ᶠ b0)))) +ᶠ
            (((-ᶠ(a0 *ᶠ b0)) +ᶠ (-ᶠ(a0 *ᶠ b1))) +ᶠ (a2 *ᶠ b0 +ᶠ a2 *ᶠ b1)) =
          a2 *ᶠ b1 +ᶠ a3 *ᶠ b3 := by
        have hp1 : (a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ ((-ᶠ(a0 *ᶠ b0)) +ᶠ (-ᶠ(a0 *ᶠ b1))) = Field.zero := by
          rw [Field.add_comm (-ᶠ(a0 *ᶠ b0)) (-ᶠ(a0 *ᶠ b1)), add_cancel_mid, Field.add_neg]
        rw [Field.add_comm (a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) (a3 *ᶠ b3 +ᶠ (-ᶠ(a2 *ᶠ b0))),
            Field.add_assoc (a3 *ᶠ b3 +ᶠ (-ᶠ(a2 *ᶠ b0))),
            ← Field.add_assoc (a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) ((-ᶠ(a0 *ᶠ b0)) +ᶠ (-ᶠ(a0 *ᶠ b1))),
            hp1, Field.zero_add,
            Field.add_assoc (a3 *ᶠ b3), ← Field.add_assoc (-ᶠ(a2 *ᶠ b0)) (a2 *ᶠ b0),
            neg_add_f, Field.zero_add, Field.add_comm]
      exact hc3.symm

/-- 2D determinant `x0 * y1 - x1 * y0`. -/
def det2 (x0 x1 y0 y1 : F) : F := x0 *ᶠ y1 -ᶠ x1 *ᶠ y0

/-- Every singular `2 × 2` matrix (`det(A) = 0`) over ANY field `F` factors as a rank-1 outer product `c · rᵀ`. -/
theorem rank1_factor_of_det_zero (A : M2 F) (hdet : detM2 A = Field.zero) :
    ∃ c0 c1 r0 r1 : F, A = outerM2 c0 c1 r0 r1 := by
  have heq : m00 A *ᶠ m11 A = m01 A *ᶠ m10 A := eq_of_sub_eq_zero _ _ hdet
  by_cases h00 : m00 A = Field.zero
  · rw [h00, zero_mul_f] at heq
    rcases (mul_eq_zero_iff (m01 A) (m10 A)).mp heq.symm with h01 | h10
    · refine ⟨Field.zero, Field.one, m10 A, m11 A, ?_⟩
      funext t; match t with
      | ⟨0, _⟩ => simp only [outerM2, mkM2, zero_mul_f]; exact h00
      | ⟨1, _⟩ => simp only [outerM2, mkM2, zero_mul_f]; exact h01
      | ⟨2, _⟩ => simp only [outerM2, mkM2, Field.one_mul]; rfl
      | ⟨3, _⟩ => simp only [outerM2, mkM2, Field.one_mul]; rfl
    · refine ⟨m01 A, m11 A, Field.zero, Field.one, ?_⟩
      funext t; match t with
      | ⟨0, _⟩ => simp only [outerM2, mkM2, mul_zero_f]; exact h00
      | ⟨1, _⟩ => simp only [outerM2, mkM2, mul_one_f]; rfl
      | ⟨2, _⟩ => simp only [outerM2, mkM2, mul_zero_f]; exact h10
      | ⟨3, _⟩ => simp only [outerM2, mkM2, mul_one_f]; rfl
  · refine ⟨Field.one, m10 A *ᶠ Field.inv (m00 A), m00 A, m01 A, ?_⟩
    funext t; match t with
    | ⟨0, _⟩ => simp only [outerM2, mkM2, Field.one_mul]; rfl
    | ⟨1, _⟩ => simp only [outerM2, mkM2, Field.one_mul]; rfl
    | ⟨2, _⟩ =>
      simp only [outerM2, mkM2]
      rw [Field.mul_assoc, inv_mul_cancel_f (m00 A) h00, mul_one_f]; rfl
    | ⟨3, _⟩ =>
      simp only [outerM2, mkM2]
      have h1 : m10 A *ᶠ Field.inv (m00 A) *ᶠ m01 A = Field.inv (m00 A) *ᶠ (m01 A *ᶠ m10 A) := by
        rw [Field.mul_comm (m10 A) (Field.inv (m00 A)), Field.mul_assoc, Field.mul_comm (m10 A) (m01 A)]
      rw [h1, ← heq, ← Field.mul_assoc, inv_mul_cancel_f (m00 A) h00, Field.one_mul]; rfl

theorem add4_rearr (A X Y B : F) : (A +ᶠ X) +ᶠ (Y +ᶠ B) = (A +ᶠ B) +ᶠ (X +ᶠ Y) := by
  rw [Field.add_assoc A X (Y +ᶠ B), ← Field.add_assoc X Y B, Field.add_comm (X +ᶠ Y) B,
      ← Field.add_assoc A B (X +ᶠ Y)]

/-- Fundamental rank-1 bilinear determinant identity:
    `det(α (c · rᵀ) + β (c' · r'ᵀ)) = α β · det2(c, c') · det2(r, r')`. -/
theorem detM2_lincomb_outer (α β c0 c1 r0 r1 c0' c1' r0' r1' : F) :
    detM2 (fun t => α *ᶠ outerM2 c0 c1 r0 r1 t +ᶠ β *ᶠ outerM2 c0' c1' r0' r1' t) =
    (α *ᶠ β) *ᶠ (det2 c0 c1 c0' c1' *ᶠ det2 r0 r1 r0' r1') := by
  change ((α *ᶠ (c0 *ᶠ r0) +ᶠ β *ᶠ (c0' *ᶠ r0')) *ᶠ (α *ᶠ (c1 *ᶠ r1) +ᶠ β *ᶠ (c1' *ᶠ r1'))) -ᶠ
      ((α *ᶠ (c0 *ᶠ r1) +ᶠ β *ᶠ (c0' *ᶠ r1')) *ᶠ (α *ᶠ (c1 *ᶠ r0) +ᶠ β *ᶠ (c1' *ᶠ r0'))) =
    (α *ᶠ β) *ᶠ ((c0 *ᶠ c1' -ᶠ c1 *ᶠ c0') *ᶠ (r0 *ᶠ r1' -ᶠ r1 *ᶠ r0'))
  have h1 : (α *ᶠ (c0 *ᶠ r0) +ᶠ β *ᶠ (c0' *ᶠ r0')) *ᶠ (α *ᶠ (c1 *ᶠ r1) +ᶠ β *ᶠ (c1' *ᶠ r1')) =
      ((α *ᶠ (c0 *ᶠ r0)) *ᶠ (α *ᶠ (c1 *ᶠ r1)) +ᶠ (β *ᶠ (c0' *ᶠ r0')) *ᶠ (β *ᶠ (c1' *ᶠ r1'))) +ᶠ
      ((α *ᶠ β) *ᶠ ((c0 *ᶠ c1') *ᶠ (r0 *ᶠ r1')) +ᶠ (α *ᶠ β) *ᶠ ((c1 *ᶠ c0') *ᶠ (r1 *ᶠ r0'))) := by
    rw [right_distrib_f, Field.left_distrib, Field.left_distrib]
    have hx : (α *ᶠ (c0 *ᶠ r0)) *ᶠ (β *ᶠ (c1' *ᶠ r1')) = (α *ᶠ β) *ᶠ ((c0 *ᶠ c1') *ᶠ (r0 *ᶠ r1')) := by
      have ha : (α *ᶠ (c0 *ᶠ r0)) *ᶠ (β *ᶠ (c1' *ᶠ r1')) = (α *ᶠ β) *ᶠ ((c0 *ᶠ r0) *ᶠ (c1' *ᶠ r1')) := by
        rw [Field.mul_assoc, ← Field.mul_assoc (c0 *ᶠ r0) β, Field.mul_comm (c0 *ᶠ r0) β,
            Field.mul_assoc β, ← Field.mul_assoc]
      have hb : (c0 *ᶠ r0) *ᶠ (c1' *ᶠ r1') = (c0 *ᶠ c1') *ᶠ (r0 *ᶠ r1') := by
        rw [Field.mul_assoc, ← Field.mul_assoc r0 c1', Field.mul_comm r0 c1',
            Field.mul_assoc c1', ← Field.mul_assoc]
      rw [ha, hb]
    have hy : (β *ᶠ (c0' *ᶠ r0')) *ᶠ (α *ᶠ (c1 *ᶠ r1)) = (α *ᶠ β) *ᶠ ((c1 *ᶠ c0') *ᶠ (r1 *ᶠ r0')) := by
      rw [Field.mul_comm (β *ᶠ (c0' *ᶠ r0')) (α *ᶠ (c1 *ᶠ r1))]
      have ha : (α *ᶠ (c1 *ᶠ r1)) *ᶠ (β *ᶠ (c0' *ᶠ r0')) = (α *ᶠ β) *ᶠ ((c1 *ᶠ r1) *ᶠ (c0' *ᶠ r0')) := by
        rw [Field.mul_assoc, ← Field.mul_assoc (c1 *ᶠ r1) β, Field.mul_comm (c1 *ᶠ r1) β,
            Field.mul_assoc β, ← Field.mul_assoc]
      have hb : (c1 *ᶠ r1) *ᶠ (c0' *ᶠ r0') = (c1 *ᶠ c0') *ᶠ (r1 *ᶠ r0') := by
        rw [Field.mul_assoc, ← Field.mul_assoc r1 c0', Field.mul_comm r1 c0',
            Field.mul_assoc c0', ← Field.mul_assoc]
      rw [ha, hb]
    rw [hx, hy, add4_rearr]
  have h2 : (α *ᶠ (c0 *ᶠ r1) +ᶠ β *ᶠ (c0' *ᶠ r1')) *ᶠ (α *ᶠ (c1 *ᶠ r0) +ᶠ β *ᶠ (c1' *ᶠ r0')) =
      ((α *ᶠ (c0 *ᶠ r0)) *ᶠ (α *ᶠ (c1 *ᶠ r1)) +ᶠ (β *ᶠ (c0' *ᶠ r0')) *ᶠ (β *ᶠ (c1' *ᶠ r1'))) +ᶠ
      ((α *ᶠ β) *ᶠ ((c0 *ᶠ c1') *ᶠ (r1 *ᶠ r0')) +ᶠ (α *ᶠ β) *ᶠ ((c1 *ᶠ c0') *ᶠ (r0 *ᶠ r1'))) := by
    rw [right_distrib_f, Field.left_distrib, Field.left_distrib]
    have hdiag1 : (α *ᶠ (c0 *ᶠ r1)) *ᶠ (α *ᶠ (c1 *ᶠ r0)) = (α *ᶠ (c0 *ᶠ r0)) *ᶠ (α *ᶠ (c1 *ᶠ r1)) := by
      have ha : (α *ᶠ (c0 *ᶠ r1)) *ᶠ (α *ᶠ (c1 *ᶠ r0)) = (α *ᶠ α) *ᶠ ((c0 *ᶠ c1) *ᶠ (r1 *ᶠ r0)) := by
        rw [Field.mul_assoc, ← Field.mul_assoc (c0 *ᶠ r1) α, Field.mul_comm (c0 *ᶠ r1) α,
            Field.mul_assoc α, ← Field.mul_assoc, Field.mul_assoc c0, ← Field.mul_assoc r1 c1,
            Field.mul_comm r1 c1, Field.mul_assoc c1, ← Field.mul_assoc c0]
      have hb : (α *ᶠ (c0 *ᶠ r0)) *ᶠ (α *ᶠ (c1 *ᶠ r1)) = (α *ᶠ α) *ᶠ ((c0 *ᶠ c1) *ᶠ (r0 *ᶠ r1)) := by
        rw [Field.mul_assoc, ← Field.mul_assoc (c0 *ᶠ r0) α, Field.mul_comm (c0 *ᶠ r0) α,
            Field.mul_assoc α, ← Field.mul_assoc, Field.mul_assoc c0, ← Field.mul_assoc r0 c1,
            Field.mul_comm r0 c1, Field.mul_assoc c1, ← Field.mul_assoc c0]
      rw [ha, hb, Field.mul_comm r1 r0]
    have hdiag2 : (β *ᶠ (c0' *ᶠ r1')) *ᶠ (β *ᶠ (c1' *ᶠ r0')) = (β *ᶠ (c0' *ᶠ r0')) *ᶠ (β *ᶠ (c1' *ᶠ r1')) := by
      have ha : (β *ᶠ (c0' *ᶠ r1')) *ᶠ (β *ᶠ (c1' *ᶠ r0')) = (β *ᶠ β) *ᶠ ((c0' *ᶠ c1') *ᶠ (r1' *ᶠ r0')) := by
        rw [Field.mul_assoc, ← Field.mul_assoc (c0' *ᶠ r1') β, Field.mul_comm (c0' *ᶠ r1') β,
            Field.mul_assoc β, ← Field.mul_assoc, Field.mul_assoc c0', ← Field.mul_assoc r1' c1',
            Field.mul_comm r1' c1', Field.mul_assoc c1', ← Field.mul_assoc c0']
      have hb : (β *ᶠ (c0' *ᶠ r0')) *ᶠ (β *ᶠ (c1' *ᶠ r1')) = (β *ᶠ β) *ᶠ ((c0' *ᶠ c1') *ᶠ (r0' *ᶠ r1')) := by
        rw [Field.mul_assoc, ← Field.mul_assoc (c0' *ᶠ r0') β, Field.mul_comm (c0' *ᶠ r0') β,
            Field.mul_assoc β, ← Field.mul_assoc, Field.mul_assoc c0', ← Field.mul_assoc r0' c1',
            Field.mul_comm r0' c1', Field.mul_assoc c1', ← Field.mul_assoc c0']
      rw [ha, hb, Field.mul_comm r1' r0']
    have hx : (α *ᶠ (c0 *ᶠ r1)) *ᶠ (β *ᶠ (c1' *ᶠ r0')) = (α *ᶠ β) *ᶠ ((c0 *ᶠ c1') *ᶠ (r1 *ᶠ r0')) := by
      rw [Field.mul_assoc, ← Field.mul_assoc (c0 *ᶠ r1) β, Field.mul_comm (c0 *ᶠ r1) β,
          Field.mul_assoc β, ← Field.mul_assoc, Field.mul_assoc c0, ← Field.mul_assoc r1 c1',
          Field.mul_comm r1 c1', Field.mul_assoc c1', ← Field.mul_assoc c0]
    have hy : (β *ᶠ (c0' *ᶠ r1')) *ᶠ (α *ᶠ (c1 *ᶠ r0)) = (α *ᶠ β) *ᶠ ((c1 *ᶠ c0') *ᶠ (r0 *ᶠ r1')) := by
      rw [Field.mul_comm (β *ᶠ (c0' *ᶠ r1')) (α *ᶠ (c1 *ᶠ r0))]
      rw [Field.mul_assoc, ← Field.mul_assoc (c1 *ᶠ r0) β, Field.mul_comm (c1 *ᶠ r0) β,
          Field.mul_assoc β, ← Field.mul_assoc, Field.mul_assoc c1, ← Field.mul_assoc r0 c0',
          Field.mul_comm r0 c0', Field.mul_assoc c0', ← Field.mul_assoc c1]
    rw [hdiag1, hdiag2, hx, hy, add4_rearr]
  unfold fsub
  rw [h1, h2, neg_add_distrib]
  have hcancel : ∀ D X Y : F, (D +ᶠ X) +ᶠ ((-ᶠD) +ᶠ (-ᶠY)) = X +ᶠ (-ᶠY) := by
    intro D X Y
    rw [Field.add_comm D X, add_cancel_mid]
  rw [hcancel]
  rw [right_distrib_f, Field.left_distrib, neg_mul_f, mul_neg_f,
      Field.left_distrib, Field.left_distrib, Field.left_distrib, Field.left_distrib,
      mul_neg_f, mul_neg_f, mul_neg_f, mul_neg_f, neg_add_distrib, neg_add_distrib, neg_neg_f]
  have hre : ∀ A B C D : F, (A +ᶠ B) +ᶠ (C +ᶠ D) = (A +ᶠ C) +ᶠ (D +ᶠ B) := by
    intro A B C D
    rw [Field.add_comm C D, add4_rearr, Field.add_comm B D]
  exact hre _ _ _ _

/-- Collinearity of 2D vectors: if `det2 u v = 0` and `u ≠ 0`, then `v = λ • u`. -/
theorem collinear_scale (u0 u1 v0 v1 : F) (hunz : u0 ≠ Field.zero ∨ u1 ≠ Field.zero)
    (hdet : det2 u0 u1 v0 v1 = Field.zero) :
    ∃ s : F, v0 = s *ᶠ u0 ∧ v1 = s *ᶠ u1 := by
  have heq : u0 *ᶠ v1 = u1 *ᶠ v0 := eq_of_sub_eq_zero _ _ hdet
  rcases hunz with hu0 | hu1
  · refine ⟨v0 *ᶠ Field.inv u0, ?_, ?_⟩
    · rw [Field.mul_assoc, inv_mul_cancel_f u0 hu0, mul_one_f]
    · have h1 : v0 *ᶠ Field.inv u0 *ᶠ u1 = Field.inv u0 *ᶠ (u1 *ᶠ v0) := by
        rw [Field.mul_comm v0 (Field.inv u0), Field.mul_assoc, Field.mul_comm v0 u1]
      rw [h1, ← heq, ← Field.mul_assoc, inv_mul_cancel_f u0 hu0, Field.one_mul]
  · refine ⟨v1 *ᶠ Field.inv u1, ?_, ?_⟩
    · have h1 : v1 *ᶠ Field.inv u1 *ᶠ u0 = Field.inv u1 *ᶠ (u0 *ᶠ v1) := by
        rw [Field.mul_comm v1 (Field.inv u1), Field.mul_assoc, Field.mul_comm v1 u0]
      rw [h1, heq, ← Field.mul_assoc, inv_mul_cancel_f u1 hu1, Field.one_mul]
    · rw [Field.mul_assoc, inv_mul_cancel_f u1 hu1, mul_one_f]

/-- Three linearly independent rank-1 matrices in `M_2(F)` CANNOT have pairwise collinear columns. -/
theorem not_three_collinear_cols (c0 c1 r0 r1 : Fin 3 → F)
    (hind : ∀ α : Fin 3 → F,
      (∀ t : Fin 4, sumFin 3 (fun i => α i *ᶠ outerM2 (c0 i) (c1 i) (r0 i) (r1 i) t) = Field.zero) →
      ∀ i : Fin 3, α i = Field.zero)
    (h01 : det2 (c0 ⟨0, by omega⟩) (c1 ⟨0, by omega⟩) (c0 ⟨1, by omega⟩) (c1 ⟨1, by omega⟩) = Field.zero)
    (h02 : det2 (c0 ⟨0, by omega⟩) (c1 ⟨0, by omega⟩) (c0 ⟨2, by omega⟩) (c1 ⟨2, by omega⟩) = Field.zero) :
    False := by
  have hc0nz : c0 ⟨0, by omega⟩ ≠ Field.zero ∨ c1 ⟨0, by omega⟩ ≠ Field.zero := by
    apply Classical.byContradiction
    intro hnot
    have hcz0 : c0 ⟨0, by omega⟩ = Field.zero :=
      Classical.byContradiction fun h => hnot (Or.inl h)
    have hcz1 : c1 ⟨0, by omega⟩ = Field.zero :=
      Classical.byContradiction fun h => hnot (Or.inr h)
    let α : Fin 3 → F := fun i => match i.val with | 0 => Field.one | _ => Field.zero
    have hα0 : Field.one = Field.zero := hind α (fun t => by
      change ((Field.zero +ᶠ Field.one *ᶠ outerM2 (c0 ⟨0, by omega⟩) (c1 ⟨0, by omega⟩) (r0 ⟨0, by omega⟩) (r1 ⟨0, by omega⟩) t) +ᶠ
        Field.zero *ᶠ outerM2 (c0 ⟨1, by omega⟩) (c1 ⟨1, by omega⟩) (r0 ⟨1, by omega⟩) (r1 ⟨1, by omega⟩) t) +ᶠ
        Field.zero *ᶠ outerM2 (c0 ⟨2, by omega⟩) (c1 ⟨2, by omega⟩) (r0 ⟨2, by omega⟩) (r1 ⟨2, by omega⟩) t = Field.zero
      rw [Field.zero_add, zero_mul_f, zero_mul_f, add_zero_f, add_zero_f, Field.one_mul]
      unfold outerM2 mkM2; match t with
      | ⟨0, _⟩ => simp only [hcz0, zero_mul_f]
      | ⟨1, _⟩ => simp only [hcz0, zero_mul_f]
      | ⟨2, _⟩ => simp only [hcz1, zero_mul_f]
      | ⟨3, _⟩ => simp only [hcz1, zero_mul_f]) ⟨0, by omega⟩
    exact Field.one_ne_zero hα0
  obtain ⟨s1, hs10, hs11⟩ := collinear_scale _ _ _ _ hc0nz h01
  obtain ⟨s2, hs20, hs21⟩ := collinear_scale _ _ _ _ hc0nz h02
  let w : Fin 2 → M2 F := fun j => match j.val with
    | 0 => outerM2 (c0 ⟨0, by omega⟩) (c1 ⟨0, by omega⟩) Field.one Field.zero
    | _ => outerM2 (c0 ⟨0, by omega⟩) (c1 ⟨0, by omega⟩) Field.zero Field.one
  have hmul3 : ∀ s x y : F, (s *ᶠ x) *ᶠ y = (s *ᶠ y) *ᶠ x := by
    intro s x y; rw [Field.mul_assoc, Field.mul_comm x y, ← Field.mul_assoc]
  have hle : 3 ≤ 2 := steinitz_dim_le (fun i => outerM2 (c0 i) (c1 i) (r0 i) (r1 i)) w hind (fun i => by
    match i with
    | ⟨0, _⟩ =>
      refine ⟨fun j => match j.val with | 0 => r0 ⟨0, by omega⟩ | _ => r1 ⟨0, by omega⟩, fun t => ?_⟩
      rw [sumFin2]; dsimp only [w, outerM2]
      match t with
      | ⟨0, _⟩ => simp only [mkM2, mul_one_f, mul_zero_f, add_zero_f]; exact Field.mul_comm _ _
      | ⟨1, _⟩ => simp only [mkM2, mul_one_f, mul_zero_f, Field.zero_add]; exact Field.mul_comm _ _
      | ⟨2, _⟩ => simp only [mkM2, mul_one_f, mul_zero_f, add_zero_f]; exact Field.mul_comm _ _
      | ⟨3, _⟩ => simp only [mkM2, mul_one_f, mul_zero_f, Field.zero_add]; exact Field.mul_comm _ _
    | ⟨1, _⟩ =>
      refine ⟨fun j => match j.val with | 0 => s1 *ᶠ r0 ⟨1, by omega⟩ | _ => s1 *ᶠ r1 ⟨1, by omega⟩, fun t => ?_⟩
      rw [sumFin2]; dsimp only [w, outerM2]
      match t with
      | ⟨0, _⟩ => simp only [mkM2, mul_one_f, mul_zero_f, add_zero_f, hs10]; exact hmul3 _ _ _
      | ⟨1, _⟩ => simp only [mkM2, mul_one_f, mul_zero_f, Field.zero_add, hs10]; exact hmul3 _ _ _
      | ⟨2, _⟩ => simp only [mkM2, mul_one_f, mul_zero_f, add_zero_f, hs11]; exact hmul3 _ _ _
      | ⟨3, _⟩ => simp only [mkM2, mul_one_f, mul_zero_f, Field.zero_add, hs11]; exact hmul3 _ _ _
    | ⟨2, _⟩ =>
      refine ⟨fun j => match j.val with | 0 => s2 *ᶠ r0 ⟨2, by omega⟩ | _ => s2 *ᶠ r1 ⟨2, by omega⟩, fun t => ?_⟩
      rw [sumFin2]; dsimp only [w, outerM2]
      match t with
      | ⟨0, _⟩ => simp only [mkM2, mul_one_f, mul_zero_f, add_zero_f, hs20]; exact hmul3 _ _ _
      | ⟨1, _⟩ => simp only [mkM2, mul_one_f, mul_zero_f, Field.zero_add, hs20]; exact hmul3 _ _ _
      | ⟨2, _⟩ => simp only [mkM2, mul_one_f, mul_zero_f, add_zero_f, hs21]; exact hmul3 _ _ _
      | ⟨3, _⟩ => simp only [mkM2, mul_one_f, mul_zero_f, Field.zero_add, hs21]; exact hmul3 _ _ _)
  omega

/-- Three linearly independent rank-1 matrices in `M_2(F)` CANNOT have pairwise collinear rows. -/
theorem not_three_collinear_rows (c0 c1 r0 r1 : Fin 3 → F)
    (hind : ∀ α : Fin 3 → F,
      (∀ t : Fin 4, sumFin 3 (fun i => α i *ᶠ outerM2 (c0 i) (c1 i) (r0 i) (r1 i) t) = Field.zero) →
      ∀ i : Fin 3, α i = Field.zero)
    (h01 : det2 (r0 ⟨0, by omega⟩) (r1 ⟨0, by omega⟩) (r0 ⟨1, by omega⟩) (r1 ⟨1, by omega⟩) = Field.zero)
    (h02 : det2 (r0 ⟨0, by omega⟩) (r1 ⟨0, by omega⟩) (r0 ⟨2, by omega⟩) (r1 ⟨2, by omega⟩) = Field.zero) :
    False := by
  have hr0nz : r0 ⟨0, by omega⟩ ≠ Field.zero ∨ r1 ⟨0, by omega⟩ ≠ Field.zero := by
    apply Classical.byContradiction
    intro hnot
    have hrz0 : r0 ⟨0, by omega⟩ = Field.zero :=
      Classical.byContradiction fun h => hnot (Or.inl h)
    have hrz1 : r1 ⟨0, by omega⟩ = Field.zero :=
      Classical.byContradiction fun h => hnot (Or.inr h)
    let α : Fin 3 → F := fun i => match i.val with | 0 => Field.one | _ => Field.zero
    have hα0 : Field.one = Field.zero := hind α (fun t => by
      change ((Field.zero +ᶠ Field.one *ᶠ outerM2 (c0 ⟨0, by omega⟩) (c1 ⟨0, by omega⟩) (r0 ⟨0, by omega⟩) (r1 ⟨0, by omega⟩) t) +ᶠ
        Field.zero *ᶠ outerM2 (c0 ⟨1, by omega⟩) (c1 ⟨1, by omega⟩) (r0 ⟨1, by omega⟩) (r1 ⟨1, by omega⟩) t) +ᶠ
        Field.zero *ᶠ outerM2 (c0 ⟨2, by omega⟩) (c1 ⟨2, by omega⟩) (r0 ⟨2, by omega⟩) (r1 ⟨2, by omega⟩) t = Field.zero
      rw [Field.zero_add, zero_mul_f, zero_mul_f, add_zero_f, add_zero_f, Field.one_mul]
      unfold outerM2 mkM2; match t with
      | ⟨0, _⟩ => simp only [hrz0, mul_zero_f]
      | ⟨1, _⟩ => simp only [hrz1, mul_zero_f]
      | ⟨2, _⟩ => simp only [hrz0, mul_zero_f]
      | ⟨3, _⟩ => simp only [hrz1, mul_zero_f]) ⟨0, by omega⟩
    exact Field.one_ne_zero hα0
  obtain ⟨s1, hs10, hs11⟩ := collinear_scale _ _ _ _ hr0nz h01
  obtain ⟨s2, hs20, hs21⟩ := collinear_scale _ _ _ _ hr0nz h02
  let w : Fin 2 → M2 F := fun j => match j.val with
    | 0 => outerM2 Field.one Field.zero (r0 ⟨0, by omega⟩) (r1 ⟨0, by omega⟩)
    | _ => outerM2 Field.zero Field.one (r0 ⟨0, by omega⟩) (r1 ⟨0, by omega⟩)
  have hle : 3 ≤ 2 := steinitz_dim_le (fun i => outerM2 (c0 i) (c1 i) (r0 i) (r1 i)) w hind (fun i => by
    match i with
    | ⟨0, _⟩ =>
      refine ⟨fun j => match j.val with | 0 => c0 ⟨0, by omega⟩ | _ => c1 ⟨0, by omega⟩, fun t => ?_⟩
      rw [sumFin2]; dsimp only [w, outerM2]
      match t with
      | ⟨0, _⟩ => simp only [mkM2, Field.one_mul, zero_mul_f, mul_zero_f, add_zero_f]
      | ⟨1, _⟩ => simp only [mkM2, Field.one_mul, zero_mul_f, mul_zero_f, add_zero_f]
      | ⟨2, _⟩ => simp only [mkM2, Field.one_mul, zero_mul_f, mul_zero_f, Field.zero_add]
      | ⟨3, _⟩ => simp only [mkM2, Field.one_mul, zero_mul_f, mul_zero_f, Field.zero_add]
    | ⟨1, _⟩ =>
      refine ⟨fun j => match j.val with | 0 => c0 ⟨1, by omega⟩ *ᶠ s1 | _ => c1 ⟨1, by omega⟩ *ᶠ s1, fun t => ?_⟩
      rw [sumFin2]; dsimp only [w, outerM2]
      match t with
      | ⟨0, _⟩ => simp only [mkM2, Field.one_mul, zero_mul_f, mul_zero_f, add_zero_f, hs10]; exact (Field.mul_assoc _ _ _).symm
      | ⟨1, _⟩ => simp only [mkM2, Field.one_mul, zero_mul_f, mul_zero_f, add_zero_f, hs11]; exact (Field.mul_assoc _ _ _).symm
      | ⟨2, _⟩ => simp only [mkM2, Field.one_mul, zero_mul_f, mul_zero_f, Field.zero_add, hs10]; exact (Field.mul_assoc _ _ _).symm
      | ⟨3, _⟩ => simp only [mkM2, Field.one_mul, zero_mul_f, mul_zero_f, Field.zero_add, hs11]; exact (Field.mul_assoc _ _ _).symm
    | ⟨2, _⟩ =>
      refine ⟨fun j => match j.val with | 0 => c0 ⟨2, by omega⟩ *ᶠ s2 | _ => c1 ⟨2, by omega⟩ *ᶠ s2, fun t => ?_⟩
      rw [sumFin2]; dsimp only [w, outerM2]
      match t with
      | ⟨0, _⟩ => simp only [mkM2, Field.one_mul, zero_mul_f, mul_zero_f, add_zero_f, hs20]; exact (Field.mul_assoc _ _ _).symm
      | ⟨1, _⟩ => simp only [mkM2, Field.one_mul, zero_mul_f, mul_zero_f, add_zero_f, hs21]; exact (Field.mul_assoc _ _ _).symm
      | ⟨2, _⟩ => simp only [mkM2, Field.one_mul, zero_mul_f, mul_zero_f, Field.zero_add, hs20]; exact (Field.mul_assoc _ _ _).symm
      | ⟨3, _⟩ => simp only [mkM2, Field.one_mul, zero_mul_f, mul_zero_f, Field.zero_add, hs21]; exact (Field.mul_assoc _ _ _).symm)
  omega

end StrassenAndRank1

/-! ## Section 4: Winograd's Exact Lower Bound `R_F(<2, 2, 2>) ≥ 7` Over an Arbitrary Field `F` -/

section WinogradLowerBound

variable {F : Type} [Field F]

/-- Pad any rank-`r` bilinear scheme to rank `r + 1` by appending a zero triple. -/
def pad_scheme_succ {r : Nat} (S : BilinearScheme2x2x2 F r) : BilinearScheme2x2x2 F (r + 1) where
  U := fun q => Fin.lastCases (fun _ => Field.zero) S.U q
  V := fun q => Fin.lastCases (fun _ => Field.zero) S.V q
  W := fun q => Fin.lastCases (fun _ => Field.zero) S.W q
  correct := by
    intro A B t
    rw [sumFin_succ]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    have hzero : dotN (fun _ : Fin 4 => (Field.zero : F)) A = Field.zero := by
      unfold dotN
      rw [sumFin_ext _ (fun _ => Field.zero) (fun _ => zero_mul_f _), sumFin_zero]
    rw [hzero, zero_mul_f, zero_mul_f, add_zero_f]
    exact S.correct A B t

def pad_scheme_to_6 : {r : Nat} → r ≤ 6 → BilinearScheme2x2x2 F r → BilinearScheme2x2x2 F 6
  | 6, _, S => S
  | 5, _, S => pad_scheme_succ S
  | 4, _, S => pad_scheme_succ (pad_scheme_succ S)
  | 3, _, S => pad_scheme_succ (pad_scheme_succ (pad_scheme_succ S))
  | 2, _, S => pad_scheme_succ (pad_scheme_succ (pad_scheme_succ (pad_scheme_succ S)))
  | 1, _, S => pad_scheme_succ (pad_scheme_succ (pad_scheme_succ (pad_scheme_succ (pad_scheme_succ S))))
  | 0, _, S => pad_scheme_succ (pad_scheme_succ (pad_scheme_succ (pad_scheme_succ (pad_scheme_succ (pad_scheme_succ S)))))
  | r + 7, h, _ => absurd h (by omega)

/-- Bilinearity of `dotN` on linear combinations of the left argument. -/
theorem dotN_sumFin_left {k n : Nat} (α : Fin k → F) (U : Fin k → Fin n → F) (A : Fin n → F) :
    dotN (fun t => sumFin k (fun i => α i *ᶠ U i t)) A =
    sumFin k (fun i => α i *ᶠ dotN (U i) A) := by
  unfold dotN
  have h1 : sumFin n (fun t => sumFin k (fun i => α i *ᶠ U i t) *ᶠ A t) =
      sumFin n (fun t => sumFin k (fun i => α i *ᶠ (U i t *ᶠ A t))) := by
    apply sumFin_ext; intro t
    rw [sumFin_mul_right]
    apply sumFin_ext; intro i
    exact Field.mul_assoc _ _ _
  rw [h1, sumFin_comm]
  apply sumFin_ext; intro i
  rw [← sumFin_mul_left]

theorem dotN_smul_right {n : Nat} (u : Fin n → F) (c : F) (v : Fin n → F) :
    dotN u (fun t => c *ᶠ v t) = c *ᶠ dotN u v := by
  unfold dotN
  rw [sumFin_mul_left]
  apply sumFin_ext; intro i
  rw [← Field.mul_assoc, Field.mul_comm (u i) c, Field.mul_assoc]

theorem dotN_add_right {n : Nat} (u v w : Fin n → F) :
    dotN u (fun t => v t +ᶠ w t) = dotN u v +ᶠ dotN u w := by
  unfold dotN
  rw [← sumFin_add]
  apply sumFin_ext; intro i
  exact Field.left_distrib _ _ _

/-- **Greedy Basis Extraction:** Every exact scheme `S : BilinearScheme2x2x2 F r` contains `k`
    linearly independent `U`-forms for every `k ≤ 4`. -/
theorem extract_indep_U {r : Nat} (S : BilinearScheme2x2x2 F r) :
    ∀ k : Nat, k ≤ 4 →
      ∃ idx : Fin k → Fin r,
        (∀ i j : Fin k, idx i = idx j → i = j) ∧
        (∀ α : Fin k → F, (∀ t : Fin 4, sumFin k (fun i => α i *ᶠ S.U (idx i) t) = Field.zero) →
          ∀ i : Fin k, α i = Field.zero)
  | 0, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  | k + 1, hk => by
    obtain ⟨idx, hinj, hind⟩ := extract_indep_U S k (by omega)
    obtain ⟨A, hAnz, hAkill⟩ := exists_nonzero_kernel k 4 (by omega) (fun i => S.U (idx i))
    have hq0_ex : ∃ q0 : Fin r, dotN (S.U q0) A ≠ Field.zero := by
      apply Classical.byContradiction
      intro hno
      have hall : ∀ q : Fin r, dotN (S.U q) A = Field.zero :=
        fun q => Classical.byContradiction fun hne => hno ⟨q, hne⟩
      have hlb := nonzero_sub_lb S A hAnz (fun _ => false) (fun q _ => hall q)
      have hcnt0 : countKeep (fun _ : Fin r => false) = 0 := by
        clear hlb hall hno hAkill hAnz hind hinj idx A S
        induction r with
        | zero => rfl
        | succ m ih =>
          unfold countKeep
          rw [ih]
          rfl
      omega
    obtain ⟨q0, hq0⟩ := hq0_ex
    let idx' : Fin (k + 1) → Fin r := fun i => Fin.lastCases q0 idx i
    refine ⟨idx', ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; rfl
        · intro hij
          simp only [idx', Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          rw [hij] at hq0
          exact absurd (hAkill j') hq0
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro hij
          simp only [idx', Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          rw [← hij] at hq0
          exact absurd (hAkill i') hq0
        · intro hij
          simp only [idx', Fin.lastCases_castSucc] at hij
          exact congrArg Fin.castSucc (hinj i' j' hij)
    · intro α hα
      have hdot : dotN (fun t => sumFin (k + 1) (fun i => α i *ᶠ S.U (idx' i) t)) A = Field.zero := by
        unfold dotN
        rw [sumFin_ext _ (fun _ => Field.zero) (fun t => by dsimp only []; rw [hα t, zero_mul_f]), sumFin_zero]
      rw [dotN_sumFin_left, sumFin_succ] at hdot
      simp only [idx', Fin.lastCases_castSucc, Fin.lastCases_last] at hdot
      have hsum0 : sumFin k (fun i => α i.castSucc *ᶠ dotN (S.U (idx i)) A) = Field.zero := by
        rw [sumFin_ext _ (fun _ => Field.zero) (fun i => by rw [hAkill i, mul_zero_f]), sumFin_zero]
      rw [hsum0, Field.zero_add] at hdot
      have hlast0 : α (Fin.last k) = Field.zero := by
        rcases (mul_eq_zero_iff (α (Fin.last k)) (dotN (S.U q0) A)).mp hdot with h | h
        · exact h
        · exact absurd h hq0
      have hrest : ∀ t : Fin 4, sumFin k (fun i => α i.castSucc *ᶠ S.U (idx i) t) = Field.zero := by
        intro t
        have ht := hα t
        rw [sumFin_succ] at ht
        simp only [idx', Fin.lastCases_castSucc, Fin.lastCases_last, hlast0, zero_mul_f, add_zero_f] at ht
        exact ht
      intro i
      refine Fin.lastCases hlast0 (fun i' => hind (fun j => α j.castSucc) hrest i') i

/-- **Dual Basis Construction:** Any 4 linearly independent `U : Fin 4 → M2 F` admit a dual basis
    `E : Fin 4 → M2 F` with `dotN (U i) (E j) = δ_{ij}`. -/
theorem exists_dual_basis (U : Fin 4 → M2 F)
    (hind : ∀ α : Fin 4 → F, (∀ t : Fin 4, sumFin 4 (fun i => α i *ᶠ U i t) = Field.zero) →
      ∀ i : Fin 4, α i = Field.zero) :
    ∃ E : Fin 4 → M2 F, ∀ i j : Fin 4,
      dotN (U i) (E j) = if i = j then Field.one else Field.zero := by
  -- Construct each `E j` independently
  have hsingle : ∀ j : Fin 4, ∃ Ej : M2 F,
      ∀ i : Fin 4, dotN (U i) Ej = if i = j then Field.one else Field.zero := by
    intro j
    obtain ⟨E0, ⟨p, hp⟩, hkill⟩ := exists_nonzero_kernel 3 4 (by omega) (fun k : Fin 3 => U (skipIdx j k))
    have hdiag : dotN (U j) E0 ≠ Field.zero := by
      intro hzj
      have hall : ∀ i : Fin 4, dotN (U i) E0 = Field.zero := by
        intro i
        by_cases hij : i = j
        · rw [hij]; exact hzj
        · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          by_cases hlt : i.val < j.val
          · have hsk : skipIdx j ⟨i.val, by omega⟩ = i := by
              unfold skipIdx; simp only [hlt, ite_true]
            rw [← hsk]; exact hkill ⟨i.val, by omega⟩
          · have hsk : skipIdx j ⟨i.val - 1, by omega⟩ = i := by
              unfold skipIdx
              have hnot : ¬ (i.val - 1 < j.val) := by omega
              simp only [hnot, ite_false]
              apply Fin.ext; dsimp only []; omega
            rw [← hsk]; exact hkill ⟨i.val - 1, by omega⟩
      -- Every `U i` lies in the 3D hyperplane `{v : dotN v E0 = 0}`
      let w : Fin 3 → M2 F := fun k =>
        insertAt p (-ᶠ(Field.inv (E0 p) *ᶠ E0 (skipIdx p k)))
          (fun m : Fin 3 => if m.val = k.val then Field.one else Field.zero)
      have hle : 4 ≤ 3 := steinitz_dim_le U w hind (fun i => by
        refine ⟨fun k : Fin 3 => U i (skipIdx p k), fun t => ?_⟩
        by_cases htp : t = p
        · rw [htp]
          have h0 := hall i
          unfold dotN at h0
          rw [sumFin_skipIdx 3 p (fun s => U i s *ᶠ E0 s)] at h0
          have h1 : U i p *ᶠ E0 p = -ᶠ(sumFin 3 (fun k => U i (skipIdx p k) *ᶠ E0 (skipIdx p k))) := by
            have h2 := congrArg (fun x => x +ᶠ (-ᶠ(sumFin 3 (fun k => U i (skipIdx p k) *ᶠ E0 (skipIdx p k))))) h0
            rw [Field.add_assoc, Field.add_neg, add_zero_f, Field.zero_add] at h2
            exact h2
          have h2 := congrArg (fun x => Field.inv (E0 p) *ᶠ x) h1
          rw [Field.mul_comm (U i p) (E0 p), ← Field.mul_assoc, inv_mul_cancel_f (E0 p) hp, Field.one_mul] at h2
          rw [h2, mul_neg_f, sumFin_mul_left, ← sumFin_neg]
          apply sumFin_ext; intro k
          dsimp only [w]
          rw [insertAt_self, mul_neg_f]
          congr 1
          rw [← Field.mul_assoc, Field.mul_comm (Field.inv (E0 p)), Field.mul_assoc]
        · have hne : t.val ≠ p.val := fun h => htp (Fin.ext h)
          have hsk_ex : ∃ m : Fin 3, skipIdx p m = t := by
            by_cases hlt : t.val < p.val
            · exact ⟨⟨t.val, by omega⟩, by unfold skipIdx; simp only [hlt, ite_true]⟩
            · refine ⟨⟨t.val - 1, by omega⟩, ?_⟩
              unfold skipIdx
              have hnot : ¬ (t.val - 1 < p.val) := by omega
              simp only [hnot, ite_false]
              apply Fin.ext; dsimp only []; omega
          obtain ⟨m, rfl⟩ := hsk_ex
          have h3 : sumFin 3 (fun k => U i (skipIdx p k) *ᶠ w k (skipIdx p m)) =
              sumFin 3 (fun k => if m.val = k.val then U i (skipIdx p k) else Field.zero) := by
            apply sumFin_ext; intro k
            dsimp only [w]
            rw [insertAt_skipIdx]
            by_cases hmk : m.val = k.val
            · simp only [hmk, ite_true, mul_one_f]
            · simp only [hmk, ite_false, mul_zero_f]
          rw [h3]
          match m with
          | ⟨0, _⟩ =>
            change U i (skipIdx p ⟨0, by omega⟩) =
              ((Field.zero +ᶠ (if 0 = 0 then U i (skipIdx p ⟨0, by omega⟩) else Field.zero)) +ᶠ
               (if 0 = 1 then U i (skipIdx p ⟨1, by omega⟩) else Field.zero)) +ᶠ
               (if 0 = 2 then U i (skipIdx p ⟨2, by omega⟩) else Field.zero)
            have h01 : (0 : Nat) ≠ 1 := by decide
            have h02 : (0 : Nat) ≠ 2 := by decide
            simp only [ite_true, h01, h02, ite_false, Field.zero_add, add_zero_f]
          | ⟨1, _⟩ =>
            change U i (skipIdx p ⟨1, by omega⟩) =
              ((Field.zero +ᶠ (if 1 = 0 then U i (skipIdx p ⟨0, by omega⟩) else Field.zero)) +ᶠ
               (if 1 = 1 then U i (skipIdx p ⟨1, by omega⟩) else Field.zero)) +ᶠ
               (if 1 = 2 then U i (skipIdx p ⟨2, by omega⟩) else Field.zero)
            have h10 : (1 : Nat) ≠ 0 := by decide
            have h12 : (1 : Nat) ≠ 2 := by decide
            simp only [ite_true, h10, h12, ite_false, Field.zero_add, add_zero_f]
          | ⟨2, _⟩ =>
            change U i (skipIdx p ⟨2, by omega⟩) =
              ((Field.zero +ᶠ (if 2 = 0 then U i (skipIdx p ⟨0, by omega⟩) else Field.zero)) +ᶠ
               (if 2 = 1 then U i (skipIdx p ⟨1, by omega⟩) else Field.zero)) +ᶠ
               (if 2 = 2 then U i (skipIdx p ⟨2, by omega⟩) else Field.zero)
            have h20 : (2 : Nat) ≠ 0 := by decide
            have h21 : (2 : Nat) ≠ 1 := by decide
            simp only [ite_true, h20, h21, ite_false, Field.zero_add, add_zero_f])
      omega
    refine ⟨smulM2 (Field.inv (dotN (U j) E0)) E0, fun i => ?_⟩
    unfold smulM2
    rw [dotN_smul_right]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      exact inv_mul_cancel_f (dotN (U i) E0) hdiag
    · simp only [hij, ite_false]
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have h0 : dotN (U i) E0 = Field.zero := by
        by_cases hlt : i.val < j.val
        · have hsk : skipIdx j ⟨i.val, by omega⟩ = i := by
            unfold skipIdx; simp only [hlt, ite_true]
          rw [← hsk]; exact hkill ⟨i.val, by omega⟩
        · have hsk : skipIdx j ⟨i.val - 1, by omega⟩ = i := by
            unfold skipIdx
            have hnot : ¬ (i.val - 1 < j.val) := by omega
            simp only [hnot, ite_false]
            apply Fin.ext; dsimp only []; omega
          rw [← hsk]; exact hkill ⟨i.val - 1, by omega⟩
      rw [h0, mul_zero_f]
  obtain ⟨E0, hE0⟩ := hsingle ⟨0, by omega⟩
  obtain ⟨E1, hE1⟩ := hsingle ⟨1, by omega⟩
  obtain ⟨E2, hE2⟩ := hsingle ⟨2, by omega⟩
  obtain ⟨E3, hE3⟩ := hsingle ⟨3, by omega⟩
  refine ⟨fun j => match j.val with | 0 => E0 | 1 => E1 | 2 => E2 | _ => E3, fun i j => ?_⟩
  match j with
  | ⟨0, _⟩ => exact hE0 i
  | ⟨1, _⟩ => exact hE1 i
  | ⟨2, _⟩ => exact hE2 i
  | ⟨3, _⟩ => exact hE3 i

/-- Finite complement lemma on `Fin 6`: any 4 distinct indices leave exactly 2 complementary indices. -/
def allFin6List : List (Fin 6) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩]

def fin6Comp (a0 a1 a2 a3 : Fin 6) : List (Fin 6) :=
  allFin6List.filter (fun q => !(q == a0 || q == a1 || q == a2 || q == a3))

def checkFin6CompAll : Bool :=
  allFin6List.all fun a0 => allFin6List.all fun a1 => allFin6List.all fun a2 => allFin6List.all fun a3 =>
    if a0 == a1 || a0 == a2 || a0 == a3 || a1 == a2 || a1 == a3 || a2 == a3 then true
    else
      match fin6Comp a0 a1 a2 a3 with
      | [q4, q5] =>
        (q4 != q5) &&
        (q4 != a0 && q4 != a1 && q4 != a2 && q4 != a3) &&
        (q5 != a0 && q5 != a1 && q5 != a2 && q5 != a3) &&
        allFin6List.all (fun q => q == a0 || q == a1 || q == a2 || q == a3 || q == q4 || q == q5)
      | _ => false

theorem checkFin6CompAll_true : checkFin6CompAll = true := by decide

theorem mem_allFin6List (q : Fin 6) : q ∈ allFin6List := by
  match q with
  | ⟨0, _⟩ => simp only [allFin6List, List.mem_cons, true_or]
  | ⟨1, _⟩ => simp only [allFin6List, List.mem_cons, true_or, or_true]
  | ⟨2, _⟩ => simp only [allFin6List, List.mem_cons, true_or, or_true]
  | ⟨3, _⟩ => simp only [allFin6List, List.mem_cons, true_or, or_true]
  | ⟨4, _⟩ => simp only [allFin6List, List.mem_cons, true_or, or_true]
  | ⟨5, _⟩ => simp only [allFin6List, List.mem_cons, true_or, or_true]

theorem fin6_complement4
    (a0 a1 a2 a3 : Fin 6)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    ∃ q4 q5 : Fin 6, q4 ≠ q5 ∧
      (q4 ≠ a0 ∧ q4 ≠ a1 ∧ q4 ≠ a2 ∧ q4 ≠ a3) ∧
      (q5 ≠ a0 ∧ q5 ≠ a1 ∧ q5 ≠ a2 ∧ q5 ≠ a3) ∧
      (∀ q : Fin 6, q = a0 ∨ q = a1 ∨ q = a2 ∨ q = a3 ∨ q = q4 ∨ q = q5) := by
  have h := checkFin6CompAll_true
  unfold checkFin6CompAll at h
  rw [List.all_eq_true] at h
  have h0 := h a0 (mem_allFin6List a0); rw [List.all_eq_true] at h0
  have h1 := h0 a1 (mem_allFin6List a1); rw [List.all_eq_true] at h1
  have h2 := h1 a2 (mem_allFin6List a2); rw [List.all_eq_true] at h2
  have h3 := h2 a3 (mem_allFin6List a3)
  have hcond : (a0 == a1 || a0 == a2 || a0 == a3 || a1 == a2 || a1 == a3 || a2 == a3) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  rw [hcond] at h3
  simp only [Bool.false_eq_true, ite_false] at h3
  match hc : fin6Comp a0 a1 a2 a3 with
  | [q4, q5] =>
    rw [hc] at h3
    simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h3
    refine ⟨q4, q5, h3.1.1.1,
      ⟨h3.1.1.2.1.1.1, h3.1.1.2.1.1.2, h3.1.1.2.1.2, h3.1.1.2.2⟩,
      ⟨h3.1.2.1.1.1, h3.1.2.1.1.2, h3.1.2.1.2, h3.1.2.2⟩,
      fun q => ?_⟩
    have hq := h3.2 q (mem_allFin6List q)
    rcases hq with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> simp only [true_or, or_true]
  | [] => rw [hc] at h3; exact Bool.noConfusion h3
  | [_] => rw [hc] at h3; exact Bool.noConfusion h3
  | _ :: _ :: _ :: _ => rw [hc] at h3; exact Bool.noConfusion h3

/-- Universal count bound: `countKeep (fun q => q == a) ≤ 1` for any `r` and `a : Fin r`. -/
theorem countKeep_eq_le1 : ∀ {r : Nat} (a : Fin r), countKeep (fun q : Fin r => q == a) ≤ 1
  | 0, a => Fin.elim0 a
  | r + 1, a => by
    unfold countKeep
    by_cases hlast : a = Fin.last r
    · subst hlast
      have hsub : countKeep (fun i : Fin r => i.castSucc == Fin.last r) = 0 := by
        have hzero : ∀ (m : Nat) (f : Fin m → Bool), (∀ i, f i = false) → countKeep f = 0 := by
          intro m; induction m with
          | zero => intros; rfl
          | succ m' ih =>
            intro f hf; unfold countKeep
            rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m')]; rfl
        apply hzero; intro i
        simp only [beq_eq_false_iff_ne]; intro h; have hv := congrArg Fin.val h; rw [Fin.val_castSucc, Fin.val_last] at hv; have hi := i.isLt; omega
      rw [hsub]; simp only [beq_self_eq_true, ite_true]; omega
    · have hne : (Fin.last r == a) = false := by simp only [beq_eq_false_iff_ne]; exact Ne.symm hlast
      have ha_lt : a.val < r := by have := a.isLt; have : a.val ≠ r := fun h => hlast (Fin.ext h); omega
      have hcast : (fun i : Fin r => i.castSucc == a) = (fun i : Fin r => i == ⟨a.val, ha_lt⟩) := by
        funext i; by_cases hi : i.val = a.val
        · have h1 : i.castSucc = a := Fin.ext hi
          have h2 : i = ⟨a.val, ha_lt⟩ := Fin.ext hi
          rw [h1, h2, beq_self_eq_true, beq_self_eq_true]
        · have h1 : i.castSucc ≠ a := fun h => hi (congrArg Fin.val h)
          have h2 : i ≠ ⟨a.val, ha_lt⟩ := fun h => hi (congrArg Fin.val h)
          simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
      dsimp only []
      simp only [hcast, hne, Bool.false_eq_true, ite_false, Nat.add_zero]
      exact countKeep_eq_le1 ⟨a.val, ha_lt⟩

/-- Subadditivity of `countKeep` under pointwise `||`. -/
theorem countKeep_or_le : ∀ {r : Nat} (f g : Fin r → Bool),
    countKeep (fun q => f q || g q) ≤ countKeep f + countKeep g
  | 0, _, _ => Nat.le_refl 0
  | r + 1, f, g => by
    unfold countKeep
    have ih := countKeep_or_le (fun i : Fin r => f i.castSucc) (fun i : Fin r => g i.castSucc)
    dsimp only []
    have hbit : ∀ a b : Bool, (if (a || b) = true then 1 else 0) ≤ (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
      intro a b; cases a <;> cases b <;> decide
    have hb := hbit (f (Fin.last r)) (g (Fin.last r))
    omega

theorem countKeep_fin6_le1 (a : Fin 6) : countKeep (fun q : Fin 6 => q == a) ≤ 1 :=
  countKeep_eq_le1 a

theorem countKeep_fin6_le2 (a b : Fin 6) : countKeep (fun q : Fin 6 => (q == a) || (q == b)) ≤ 2 := by
  have h := countKeep_or_le (fun q : Fin 6 => q == a) (fun q : Fin 6 => q == b)
  have ha := countKeep_eq_le1 a
  have hb := countKeep_eq_le1 b
  omega

theorem countKeep_fin6_le3 (a b c : Fin 6) : countKeep (fun q : Fin 6 => (q == a) || (q == b) || (q == c)) ≤ 3 := by
  have h := countKeep_or_le (fun q : Fin 6 => (q == a) || (q == b)) (fun q : Fin 6 => q == c)
  have hab := countKeep_fin6_le2 a b
  have hc := countKeep_eq_le1 c
  omega

/-- 2×2 homogeneous system with nonzero determinant has only the zero solution. -/
theorem hom2x2_zero (a b c d x y : F) (hdet : det2 a b c d ≠ Field.zero)
    (h1 : a *ᶠ x +ᶠ b *ᶠ y = Field.zero) (h2 : c *ᶠ x +ᶠ d *ᶠ y = Field.zero) :
    x = Field.zero ∧ y = Field.zero := by
  have hx : det2 a b c d *ᶠ x = Field.zero := by
    have ha : d *ᶠ (a *ᶠ x +ᶠ b *ᶠ y) = Field.zero := by rw [h1, mul_zero_f]
    have hb : (-ᶠb) *ᶠ (c *ᶠ x +ᶠ d *ᶠ y) = Field.zero := by rw [h2, mul_zero_f]
    have hsum : d *ᶠ (a *ᶠ x +ᶠ b *ᶠ y) +ᶠ (-ᶠb) *ᶠ (c *ᶠ x +ᶠ d *ᶠ y) = Field.zero := by
      rw [ha, hb, Field.zero_add]
    rw [Field.left_distrib, Field.left_distrib] at hsum
    have ht1 : d *ᶠ (a *ᶠ x) = (a *ᶠ d) *ᶠ x := by rw [← Field.mul_assoc, Field.mul_comm d a]
    have ht2 : d *ᶠ (b *ᶠ y) = (b *ᶠ d) *ᶠ y := by rw [← Field.mul_assoc, Field.mul_comm d b]
    have ht3 : (-ᶠb) *ᶠ (c *ᶠ x) = (-ᶠ(b *ᶠ c)) *ᶠ x := by rw [← Field.mul_assoc, neg_mul_f]
    have ht4 : (-ᶠb) *ᶠ (d *ᶠ y) = -ᶠ((b *ᶠ d) *ᶠ y) := by rw [← Field.mul_assoc, neg_mul_f, neg_mul_f]
    rw [ht1, ht2, ht3, ht4] at hsum
    rw [Field.add_comm ((-ᶠ(b *ᶠ c)) *ᶠ x), add_cancel_mid, ← right_distrib_f] at hsum
    exact hsum
  have hy : det2 a b c d *ᶠ y = Field.zero := by
    have ha : (-ᶠc) *ᶠ (a *ᶠ x +ᶠ b *ᶠ y) = Field.zero := by rw [h1, mul_zero_f]
    have hb : a *ᶠ (c *ᶠ x +ᶠ d *ᶠ y) = Field.zero := by rw [h2, mul_zero_f]
    have hsum : (-ᶠc) *ᶠ (a *ᶠ x +ᶠ b *ᶠ y) +ᶠ a *ᶠ (c *ᶠ x +ᶠ d *ᶠ y) = Field.zero := by
      rw [ha, hb, Field.zero_add]
    rw [Field.left_distrib, Field.left_distrib] at hsum
    have ht1 : (-ᶠc) *ᶠ (a *ᶠ x) = -ᶠ((a *ᶠ c) *ᶠ x) := by rw [← Field.mul_assoc, neg_mul_f, Field.mul_comm c a, neg_mul_f]
    have ht2 : (-ᶠc) *ᶠ (b *ᶠ y) = (-ᶠ(b *ᶠ c)) *ᶠ y := by rw [← Field.mul_assoc, neg_mul_f, Field.mul_comm c b]
    have ht3 : a *ᶠ (c *ᶠ x) = (a *ᶠ c) *ᶠ x := by rw [← Field.mul_assoc]
    have ht4 : a *ᶠ (d *ᶠ y) = (a *ᶠ d) *ᶠ y := by rw [← Field.mul_assoc]
    rw [ht1, ht2, ht3, ht4] at hsum
    rw [Field.add_comm (-ᶠ((a *ᶠ c) *ᶠ x)), Field.add_assoc, ← Field.add_assoc (-ᶠ((a *ᶠ c) *ᶠ x)),
        neg_add_f, Field.zero_add, Field.add_comm, ← right_distrib_f] at hsum
    exact hsum
  constructor
  · rcases (mul_eq_zero_iff _ _).mp hx with h | h; exact absurd h hdet; exact h
  · rcases (mul_eq_zero_iff _ _).mp hy with h | h; exact absurd h hdet; exact h

/-- If two linearly independent matrices `v0, v1 ∈ span(W0, W1)` both satisfy `c1 * m00 M = c0 * m10 M`
    and `c1 * m01 M = c0 * m11 M`, then `W1` itself satisfies both equations! -/
theorem col_rel_inherited_by_W1 (W0 W1 v0 v1 : M2 F) (c0 c1 : F)
    (hind : ∀ α0 α1 : F, (∀ t : Fin 4, α0 *ᶠ v0 t +ᶠ α1 *ᶠ v1 t = Field.zero) → α0 = Field.zero ∧ α1 = Field.zero)
    (hv0 : ∃ x00 x01 : F, ∀ t : Fin 4, v0 t = x00 *ᶠ W0 t +ᶠ x01 *ᶠ W1 t)
    (hv1 : ∃ x10 x11 : F, ∀ t : Fin 4, v1 t = x10 *ᶠ W0 t +ᶠ x11 *ᶠ W1 t)
    (hrel0 : c1 *ᶠ m00 v0 = c0 *ᶠ m10 v0 ∧ c1 *ᶠ m01 v0 = c0 *ᶠ m11 v0)
    (hrel1 : c1 *ᶠ m00 v1 = c0 *ᶠ m10 v1 ∧ c1 *ᶠ m01 v1 = c0 *ᶠ m11 v1) :
    c1 *ᶠ m00 W1 = c0 *ᶠ m10 W1 ∧ c1 *ᶠ m01 W1 = c0 *ᶠ m11 W1 := by
  obtain ⟨x00, x01, hx0⟩ := hv0
  obtain ⟨x10, x11, hx1⟩ := hv1
  have hdet : det2 x00 x01 x10 x11 ≠ Field.zero := by
    intro hdz
    have heq : x00 *ᶠ x11 = x01 *ᶠ x10 := eq_of_sub_eq_zero _ _ hdz
    by_cases hx00 : x00 = Field.zero
    · by_cases hx10 : x10 = Field.zero
      · -- Both `v0, v1` are scalar multiples of `W1`: `x11 v0 - x01 v1 = 0`
        have hlin : ∀ t : Fin 4, x11 *ᶠ v0 t +ᶠ (-ᶠx01) *ᶠ v1 t = Field.zero := by
          intro t
          rw [hx0 t, hx1 t, hx00, hx10, zero_mul_f, Field.zero_add, Field.zero_add]
          rw [← Field.mul_assoc, ← Field.mul_assoc, neg_mul_f, neg_mul_f, Field.mul_comm x11 x01, Field.add_neg]
        obtain ⟨hx11, hx01n⟩ := hind x11 (-ᶠx01) hlin
        have hx01 : x01 = Field.zero := by
          have := congrArg (fun z => -ᶠz) hx01n; rw [neg_neg_f, neg_zero_f] at this; exact this
        have hv0z : ∀ t : Fin 4, Field.one *ᶠ v0 t +ᶠ Field.zero *ᶠ v1 t = Field.zero := by
          intro t; rw [hx0 t, hx00, hx01, zero_mul_f, Field.zero_add, zero_mul_f, mul_zero_f, zero_mul_f, Field.zero_add]
        exact Field.one_ne_zero (hind Field.one Field.zero hv0z).1
      · -- `x00 = 0, x10 ≠ 0`, so `x01 * x10 = 0` → `x01 = 0` → `v0 = 0`!
        rw [hx00, zero_mul_f] at heq
        have hx01 : x01 = Field.zero := by
          rcases (mul_eq_zero_iff x01 x10).mp heq.symm with h | h; exact h; exact absurd h hx10
        have hv0z : ∀ t : Fin 4, Field.one *ᶠ v0 t +ᶠ Field.zero *ᶠ v1 t = Field.zero := by
          intro t; rw [hx0 t, hx00, hx01, zero_mul_f, Field.zero_add, zero_mul_f, mul_zero_f, zero_mul_f, Field.zero_add]
        exact Field.one_ne_zero (hind Field.one Field.zero hv0z).1
    · -- `x00 ≠ 0`: `(-x10) * v0 + x00 * v1 = 0`!
      have hlin : ∀ t : Fin 4, (-ᶠx10) *ᶠ v0 t +ᶠ x00 *ᶠ v1 t = Field.zero := by
        intro t
        rw [hx0 t, hx1 t, Field.left_distrib, Field.left_distrib]
        rw [← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc]
        simp only [neg_mul_f]
        rw [Field.mul_comm x10 x00, Field.mul_comm x10 x01, ← heq]
        rw [add4_rearr, Field.mul_comm x00 x10, add_cancel_mid, neg_add_f]
      exact hx00 (hind (-ᶠx10) x00 hlin).2
  -- Invert: `W1 t = (det⁻¹ * (-x10)) * v0 t + (det⁻¹ * x00) * v1 t`
  let di := Field.inv (det2 x00 x01 x10 x11)
  have hW1 : ∀ t : Fin 4, W1 t = (di *ᶠ (-ᶠx10)) *ᶠ v0 t +ᶠ (di *ᶠ x00) *ᶠ v1 t := by
    intro t
    rw [hx0 t, hx1 t, Field.left_distrib, Field.left_distrib]
    have h1 : (di *ᶠ (-ᶠx10)) *ᶠ (x00 *ᶠ W0 t) = -ᶠ((di *ᶠ (x00 *ᶠ x10)) *ᶠ W0 t) := by
      rw [← Field.mul_assoc, mul_neg_f, neg_mul_f, neg_mul_f, Field.mul_assoc di x10 x00, Field.mul_comm x10 x00]
    have h2 : (di *ᶠ x00) *ᶠ (x10 *ᶠ W0 t) = (di *ᶠ (x00 *ᶠ x10)) *ᶠ W0 t := by
      rw [← Field.mul_assoc, Field.mul_assoc di x00 x10]
    have h3 : (di *ᶠ (-ᶠx10)) *ᶠ (x01 *ᶠ W1 t) = (di *ᶠ (-ᶠ(x01 *ᶠ x10))) *ᶠ W1 t := by
      rw [← Field.mul_assoc, mul_neg_f, neg_mul_f, Field.mul_assoc di x10 x01, Field.mul_comm x10 x01, ← mul_neg_f]
    have h4 : (di *ᶠ x00) *ᶠ (x11 *ᶠ W1 t) = (di *ᶠ (x00 *ᶠ x11)) *ᶠ W1 t := by
      rw [← Field.mul_assoc, Field.mul_assoc di x00 x11]
    rw [h1, h2, h3, h4]
    rw [Field.add_comm (-ᶠ((di *ᶠ (x00 *ᶠ x10)) *ᶠ W0 t)), Field.add_assoc,
        ← Field.add_assoc (-ᶠ((di *ᶠ (x00 *ᶠ x10)) *ᶠ W0 t)), neg_add_f, Field.zero_add,
        Field.add_comm, ← right_distrib_f, ← Field.left_distrib]
    change W1 t = (di *ᶠ det2 x00 x01 x10 x11) *ᶠ W1 t
    rw [inv_mul_cancel_f _ hdet, Field.one_mul]
  unfold m00 m01 m10 m11 at hrel0 hrel1 ⊢
  constructor
  · rw [hW1 ⟨0, by omega⟩, hW1 ⟨2, by omega⟩, Field.left_distrib, Field.left_distrib]
    rw [← Field.mul_assoc c1 (di *ᶠ (-ᶠx10)), Field.mul_comm c1 (di *ᶠ (-ᶠx10)), Field.mul_assoc (di *ᶠ (-ᶠx10)) c1,
        ← Field.mul_assoc c1 (di *ᶠ x00), Field.mul_comm c1 (di *ᶠ x00), Field.mul_assoc (di *ᶠ x00) c1,
        hrel0.1, hrel1.1]
    rw [← Field.mul_assoc (di *ᶠ (-ᶠx10)) c0, Field.mul_comm (di *ᶠ (-ᶠx10)) c0, Field.mul_assoc c0,
        ← Field.mul_assoc (di *ᶠ x00) c0, Field.mul_comm (di *ᶠ x00) c0, Field.mul_assoc c0]
  · rw [hW1 ⟨1, by omega⟩, hW1 ⟨3, by omega⟩, Field.left_distrib, Field.left_distrib]
    rw [← Field.mul_assoc c1 (di *ᶠ (-ᶠx10)), Field.mul_comm c1 (di *ᶠ (-ᶠx10)), Field.mul_assoc (di *ᶠ (-ᶠx10)) c1,
        ← Field.mul_assoc c1 (di *ᶠ x00), Field.mul_comm c1 (di *ᶠ x00), Field.mul_assoc (di *ᶠ x00) c1,
        hrel0.2, hrel1.2]
    rw [← Field.mul_assoc (di *ᶠ (-ᶠx10)) c0, Field.mul_comm (di *ᶠ (-ᶠx10)) c0, Field.mul_assoc c0,
        ← Field.mul_assoc (di *ᶠ x00) c0, Field.mul_comm (di *ᶠ x00) c0, Field.mul_assoc c0]

/-- For any nonzero `E = outerM2 c0 c1 r0 r1` killing all `U q` outside `{qa, q4}`,
    `W q4` must satisfy the column relation `c1 * m00 (W q4) = c0 * m10 (W q4)` and
    `c1 * m01 (W q4) = c0 * m11 (W q4)`. -/
theorem W_satisfies_col_rel (S : BilinearScheme2x2x2 F 6) (qa q4 : Fin 6)
    (c0 c1 r0 r1 : F) (hEnz : ∃ t : Fin 4, outerM2 c0 c1 r0 r1 t ≠ Field.zero)
    (hkill : ∀ q : Fin 6, q ≠ qa → q ≠ q4 → dotN (S.U q) (outerM2 c0 c1 r0 r1) = Field.zero) :
    c1 *ᶠ m00 (S.W q4) = c0 *ᶠ m10 (S.W q4) ∧ c1 *ᶠ m01 (S.W q4) = c0 *ᶠ m11 (S.W q4) := by
  let E := outerM2 c0 c1 r0 r1
  -- Every `matMul E B` lies in `span(S.W qa, S.W q4)`
  have hspan2 : ∀ B : M2 F, ∃ x0 x1 : F, ∀ t : Fin 4,
      matMul E B t = x0 *ᶠ S.W qa t +ᶠ x1 *ᶠ S.W q4 t := by
    intro B
    by_cases hqq : qa = q4
    · refine ⟨Field.zero, dotN (S.U q4) E *ᶠ dotN (S.V q4) B, fun t => ?_⟩
      rw [zero_mul_f, Field.zero_add, S.correct E B t]
      rw [sumFin_skipIdx 5 q4 (fun q => (dotN (S.U q) E *ᶠ dotN (S.V q) B) *ᶠ S.W q t)]
      have hrest : sumFin 5 (fun j => (dotN (S.U (skipIdx q4 j)) E *ᶠ dotN (S.V (skipIdx q4 j)) B) *ᶠ S.W (skipIdx q4 j) t) = Field.zero := by
        rw [sumFin_ext _ (fun _ => Field.zero) (fun j => by
          have hne : skipIdx q4 j ≠ q4 := skipIdx_ne_self q4 j
          rw [hkill (skipIdx q4 j) (hqq ▸ hne) hne, zero_mul_f, zero_mul_f]), sumFin_zero]
      rw [hrest, add_zero_f]
    · refine ⟨dotN (S.U qa) E *ᶠ dotN (S.V qa) B, dotN (S.U q4) E *ᶠ dotN (S.V q4) B, fun t => ?_⟩
      rw [S.correct E B t]
      rw [sumFin_skipIdx 5 qa (fun q => (dotN (S.U q) E *ᶠ dotN (S.V q) B) *ᶠ S.W q t)]
      obtain ⟨j4, hj4⟩ := exists_skipIdx qa q4 (Ne.symm hqq)
      rw [sumFin_skipIdx 4 j4 (fun j => (dotN (S.U (skipIdx qa j)) E *ᶠ dotN (S.V (skipIdx qa j)) B) *ᶠ S.W (skipIdx qa j) t)]
      rw [hj4]
      have hrest : sumFin 4 (fun k =>
          (dotN (S.U (skipIdx qa (skipIdx j4 k))) E *ᶠ dotN (S.V (skipIdx qa (skipIdx j4 k))) B) *ᶠ
            S.W (skipIdx qa (skipIdx j4 k)) t) = Field.zero := by
        rw [sumFin_ext _ (fun _ => Field.zero) (fun k => by
          have hne_qa : skipIdx qa (skipIdx j4 k) ≠ qa := skipIdx_ne_self qa _
          have hne_q4 : skipIdx qa (skipIdx j4 k) ≠ q4 := fun h =>
            skipIdx_ne_self j4 k (skipIdx_injective qa (h.trans hj4.symm))
          rw [hkill _ hne_qa hne_q4, zero_mul_f, zero_mul_f]), sumFin_zero]
      rw [hrest, add_zero_f]
  -- Every `matMul E B` satisfies the column relation
  have hcol_rel : ∀ B : M2 F,
      c1 *ᶠ m00 (matMul E B) = c0 *ᶠ m10 (matMul E B) ∧
      c1 *ᶠ m01 (matMul E B) = c0 *ᶠ m11 (matMul E B) := by
    intro B
    constructor
    · change c1 *ᶠ ((c0 *ᶠ r0) *ᶠ m00 B +ᶠ (c0 *ᶠ r1) *ᶠ m10 B) =
             c0 *ᶠ ((c1 *ᶠ r0) *ᶠ m00 B +ᶠ (c1 *ᶠ r1) *ᶠ m10 B)
      rw [Field.left_distrib, Field.left_distrib]
      congr 1
      · rw [← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc, Field.mul_comm c1 c0]
      · rw [← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc, Field.mul_comm c1 c0]
    · change c1 *ᶠ ((c0 *ᶠ r0) *ᶠ m01 B +ᶠ (c0 *ᶠ r1) *ᶠ m11 B) =
             c0 *ᶠ ((c1 *ᶠ r0) *ᶠ m01 B +ᶠ (c1 *ᶠ r1) *ᶠ m11 B)
      rw [Field.left_distrib, Field.left_distrib]
      congr 1
      · rw [← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc, Field.mul_comm c1 c0]
      · rw [← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc, Field.mul_comm c1 c0]
  -- Pick 2 linearly independent `matMul E B0`, `matMul E B1`
  have hcol : (m00 E ≠ Field.zero ∨ m10 E ≠ Field.zero) ∨ (m01 E ≠ Field.zero ∨ m11 E ≠ Field.zero) := by
    obtain ⟨t, ht⟩ := hEnz
    match t with
    | ⟨0, _⟩ => exact Or.inl (Or.inl ht)
    | ⟨1, _⟩ => exact Or.inr (Or.inl ht)
    | ⟨2, _⟩ => exact Or.inl (Or.inr ht)
    | ⟨3, _⟩ => exact Or.inr (Or.inr ht)
  rcases hcol with hcol0 | hcol1
  · apply col_rel_inherited_by_W1 (S.W qa) (S.W q4)
      (matMul E (stdBasis4 ⟨0, by omega⟩)) (matMul E (stdBasis4 ⟨1, by omega⟩)) c0 c1
    · intro α0 α1 hlin
      have h0 := hlin ⟨0, by omega⟩; have h1 := hlin ⟨1, by omega⟩
      have h2 := hlin ⟨2, by omega⟩; have h3 := hlin ⟨3, by omega⟩
      dsimp only [matMul, stdBasis4, m00, m01, m10, m11] at h0 h1 h2 h3
      simp only [mkM2, mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at h0 h1 h2 h3
      rcases hcol0 with h00 | h10
      · constructor
        · rcases (mul_eq_zero_iff α0 (m00 E)).mp h0 with h | h; exact h; exact absurd h h00
        · rcases (mul_eq_zero_iff α1 (m00 E)).mp h1 with h | h; exact h; exact absurd h h00
      · constructor
        · rcases (mul_eq_zero_iff α0 (m10 E)).mp h2 with h | h; exact h; exact absurd h h10
        · rcases (mul_eq_zero_iff α1 (m10 E)).mp h3 with h | h; exact h; exact absurd h h10
    · exact hspan2 (stdBasis4 ⟨0, by omega⟩)
    · exact hspan2 (stdBasis4 ⟨1, by omega⟩)
    · exact hcol_rel (stdBasis4 ⟨0, by omega⟩)
    · exact hcol_rel (stdBasis4 ⟨1, by omega⟩)
  · apply col_rel_inherited_by_W1 (S.W qa) (S.W q4)
      (matMul E (stdBasis4 ⟨2, by omega⟩)) (matMul E (stdBasis4 ⟨3, by omega⟩)) c0 c1
    · intro α0 α1 hlin
      have h0 := hlin ⟨0, by omega⟩; have h1 := hlin ⟨1, by omega⟩
      have h2 := hlin ⟨2, by omega⟩; have h3 := hlin ⟨3, by omega⟩
      dsimp only [matMul, stdBasis4, m00, m01, m10, m11] at h0 h1 h2 h3
      simp only [mkM2, mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at h0 h1 h2 h3
      rcases hcol1 with h01 | h11
      · constructor
        · rcases (mul_eq_zero_iff α0 (m01 E)).mp h0 with h | h; exact h; exact absurd h h01
        · rcases (mul_eq_zero_iff α1 (m01 E)).mp h1 with h | h; exact h; exact absurd h h01
      · constructor
        · rcases (mul_eq_zero_iff α0 (m11 E)).mp h2 with h | h; exact h; exact absurd h h11
        · rcases (mul_eq_zero_iff α1 (m11 E)).mp h3 with h | h; exact h; exact absurd h h11
    · exact hspan2 (stdBasis4 ⟨2, by omega⟩)
    · exact hspan2 (stdBasis4 ⟨3, by omega⟩)
    · exact hcol_rel (stdBasis4 ⟨2, by omega⟩)
    · exact hcol_rel (stdBasis4 ⟨3, by omega⟩)

/-- **Core Pair Contradiction:** In a rank-6 scheme, two distinct dual-basis elements `Ea, Eb`
    whose ONLY extra active term is the same index `q4` lead to a contradiction! -/
theorem pair_same_extra_contradiction (S : BilinearScheme2x2x2 F 6) (qa qb q4 : Fin 6)
    (ca0 ca1 ra0 ra1 cb0 cb1 rb0 rb1 : F)
    (ha_self : dotN (S.U qa) (outerM2 ca0 ca1 ra0 ra1) = Field.one)
    (hb_self : dotN (S.U qb) (outerM2 cb0 cb1 rb0 rb1) = Field.one)
    (hb_a : dotN (S.U qb) (outerM2 ca0 ca1 ra0 ra1) = Field.zero)
    (ha_kill : ∀ q : Fin 6, q ≠ qa → q ≠ q4 → dotN (S.U q) (outerM2 ca0 ca1 ra0 ra1) = Field.zero)
    (hb_kill : ∀ q : Fin 6, q ≠ qb → q ≠ q4 → dotN (S.U q) (outerM2 cb0 cb1 rb0 rb1) = Field.zero) :
    False := by
  let Ea := outerM2 ca0 ca1 ra0 ra1
  let Eb := outerM2 cb0 cb1 rb0 rb1
  have hEanz : ∃ t : Fin 4, Ea t ≠ Field.zero := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ t : Fin 4, Ea t = Field.zero := fun t => Classical.byContradiction fun h => hno ⟨t, h⟩
    have h0 : dotN (S.U qa) Ea = Field.zero := by
      unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun t => by rw [hall t, mul_zero_f]), sumFin_zero]
    exact Field.one_ne_zero (ha_self.symm.trans h0)
  have hEbnz : ∃ t : Fin 4, Eb t ≠ Field.zero := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ t : Fin 4, Eb t = Field.zero := fun t => Classical.byContradiction fun h => hno ⟨t, h⟩
    have h0 : dotN (S.U qb) Eb = Field.zero := by
      unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun t => by rw [hall t, mul_zero_f]), sumFin_zero]
    exact Field.one_ne_zero (hb_self.symm.trans h0)
  have hcanz : ca0 ≠ Field.zero ∨ ca1 ≠ Field.zero := by
    apply Classical.byContradiction; intro hno
    have h0 : ca0 = Field.zero := Classical.byContradiction fun h => hno (Or.inl h)
    have h1 : ca1 = Field.zero := Classical.byContradiction fun h => hno (Or.inr h)
    obtain ⟨t, ht⟩ := hEanz
    match t with
    | ⟨0, _⟩ => exact ht (by change ca0 *ᶠ ra0 = Field.zero; rw [h0, zero_mul_f])
    | ⟨1, _⟩ => exact ht (by change ca0 *ᶠ ra1 = Field.zero; rw [h0, zero_mul_f])
    | ⟨2, _⟩ => exact ht (by change ca1 *ᶠ ra0 = Field.zero; rw [h1, zero_mul_f])
    | ⟨3, _⟩ => exact ht (by change ca1 *ᶠ ra1 = Field.zero; rw [h1, zero_mul_f])
  have hcbnz : cb0 ≠ Field.zero ∨ cb1 ≠ Field.zero := by
    apply Classical.byContradiction; intro hno
    have h0 : cb0 = Field.zero := Classical.byContradiction fun h => hno (Or.inl h)
    have h1 : cb1 = Field.zero := Classical.byContradiction fun h => hno (Or.inr h)
    obtain ⟨t, ht⟩ := hEbnz
    match t with
    | ⟨0, _⟩ => exact ht (by change cb0 *ᶠ rb0 = Field.zero; rw [h0, zero_mul_f])
    | ⟨1, _⟩ => exact ht (by change cb0 *ᶠ rb1 = Field.zero; rw [h0, zero_mul_f])
    | ⟨2, _⟩ => exact ht (by change cb1 *ᶠ rb0 = Field.zero; rw [h1, zero_mul_f])
    | ⟨3, _⟩ => exact ht (by change cb1 *ᶠ rb1 = Field.zero; rw [h1, zero_mul_f])
  have hranz : ra0 ≠ Field.zero ∨ ra1 ≠ Field.zero := by
    apply Classical.byContradiction; intro hno
    have h0 : ra0 = Field.zero := Classical.byContradiction fun h => hno (Or.inl h)
    have h1 : ra1 = Field.zero := Classical.byContradiction fun h => hno (Or.inr h)
    obtain ⟨t, ht⟩ := hEanz
    match t with
    | ⟨0, _⟩ => exact ht (by change ca0 *ᶠ ra0 = Field.zero; rw [h0, mul_zero_f])
    | ⟨1, _⟩ => exact ht (by change ca0 *ᶠ ra1 = Field.zero; rw [h1, mul_zero_f])
    | ⟨2, _⟩ => exact ht (by change ca1 *ᶠ ra0 = Field.zero; rw [h0, mul_zero_f])
    | ⟨3, _⟩ => exact ht (by change ca1 *ᶠ ra1 = Field.zero; rw [h1, mul_zero_f])
  -- Step 1: `det2 ca cb = 0` (else `W q4 = 0`, contradicting `nonzero_sub_lb`!)
  have hdetc : det2 ca0 ca1 cb0 cb1 = Field.zero := by
    apply Classical.byContradiction
    intro hcdet
    obtain ⟨ha0, ha1⟩ := W_satisfies_col_rel S qa q4 ca0 ca1 ra0 ra1 hEanz ha_kill
    obtain ⟨hb0, hb1⟩ := W_satisfies_col_rel S qb q4 cb0 cb1 rb0 rb1 hEbnz hb_kill
    have hdet' : det2 ca1 (-ᶠca0) cb1 (-ᶠcb0) ≠ Field.zero := by
      intro hz; apply hcdet
      unfold det2 fsub at hz ⊢
      rw [mul_neg_f, neg_mul_f, neg_neg_f, Field.add_comm] at hz
      exact hz
    have h0_eq : ca1 *ᶠ m00 (S.W q4) +ᶠ (-ᶠca0) *ᶠ m10 (S.W q4) = Field.zero := by
      rw [ha0, neg_mul_f, Field.add_neg]
    have h1_eq : cb1 *ᶠ m00 (S.W q4) +ᶠ (-ᶠcb0) *ᶠ m10 (S.W q4) = Field.zero := by
      rw [hb0, neg_mul_f, Field.add_neg]
    have h2_eq : ca1 *ᶠ m01 (S.W q4) +ᶠ (-ᶠca0) *ᶠ m11 (S.W q4) = Field.zero := by
      rw [ha1, neg_mul_f, Field.add_neg]
    have h3_eq : cb1 *ᶠ m01 (S.W q4) +ᶠ (-ᶠcb0) *ᶠ m11 (S.W q4) = Field.zero := by
      rw [hb1, neg_mul_f, Field.add_neg]
    obtain ⟨hw0, hw2⟩ := hom2x2_zero _ _ _ _ _ _ hdet' h0_eq h1_eq
    obtain ⟨hw1, hw3⟩ := hom2x2_zero _ _ _ _ _ _ hdet' h2_eq h3_eq
    have hWq4z : ∀ t : Fin 4, S.W q4 t = Field.zero := fun t => match t with
      | ⟨0, _⟩ => hw0 | ⟨1, _⟩ => hw1 | ⟨2, _⟩ => hw2 | ⟨3, _⟩ => hw3
    -- Now `Ea · M_2(F)` is spanned by the single vector `S.W qa`, contradicting `2 ≤ 1`!
    let S' : BilinearScheme2x2x2 F 6 := {
      U := fun q => if q = q4 then (fun _ => Field.zero) else S.U q
      V := S.V
      W := S.W
      correct := by
        intro A B t
        rw [S.correct A B t]
        apply sumFin_ext; intro q
        by_cases hq : q = q4
        · subst hq; simp only [ite_true, hWq4z t, mul_zero_f]
        · simp only [hq, ite_false]
    }
    have hlb := nonzero_sub_lb S' Ea hEanz (fun q => q == qa) (fun q hq => by
      dsimp only [S']
      by_cases hqq4 : q = q4
      · simp only [hqq4, ite_true]
        unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun _ => zero_mul_f _), sumFin_zero]
      · simp only [hqq4, ite_false]
        have hne_qa : q ≠ qa := fun h => by simp only [h, beq_self_eq_true] at hq; exact Bool.noConfusion hq
        exact ha_kill q hne_qa hqq4)
    have hle1 := countKeep_fin6_le1 qa
    omega
  -- Step 2: `det2 ra rb ≠ 0` (else `Eb = (s * t) • Ea`, contradicting `hb_self = 1` and `hb_a = 0`!)
  have hdetr : det2 ra0 ra1 rb0 rb1 ≠ Field.zero := by
    intro hrdet
    obtain ⟨sc, hsc0, hsc1⟩ := collinear_scale ca0 ca1 cb0 cb1 hcanz hdetc
    obtain ⟨sr, hsr0, hsr1⟩ := collinear_scale ra0 ra1 rb0 rb1 hranz hrdet
    have hEb_eq : Eb = smulM2 (sc *ᶠ sr) Ea := by
      funext t
      unfold Eb Ea smulM2 outerM2 mkM2
      match t with
      | ⟨0, _⟩ => simp only [hsc0, hsr0]; rw [Field.mul_assoc, ← Field.mul_assoc ca0 sr, Field.mul_comm ca0 sr, Field.mul_assoc sr, ← Field.mul_assoc]
      | ⟨1, _⟩ => simp only [hsc0, hsr1]; rw [Field.mul_assoc, ← Field.mul_assoc ca0 sr, Field.mul_comm ca0 sr, Field.mul_assoc sr, ← Field.mul_assoc]
      | ⟨2, _⟩ => simp only [hsc1, hsr0]; rw [Field.mul_assoc, ← Field.mul_assoc ca1 sr, Field.mul_comm ca1 sr, Field.mul_assoc sr, ← Field.mul_assoc]
      | ⟨3, _⟩ => simp only [hsc1, hsr1]; rw [Field.mul_assoc, ← Field.mul_assoc ca1 sr, Field.mul_comm ca1 sr, Field.mul_assoc sr, ← Field.mul_assoc]
    have hcontra : dotN (S.U qb) Eb = Field.zero := by
      rw [hEb_eq]; unfold smulM2; rw [dotN_smul_right, hb_a, mul_zero_f]
    exact Field.one_ne_zero (hb_self.symm.trans hcontra)
  -- Step 3: Kernel `B0 ≠ 0` of `{V qa, V qb, V q4}` forces `Ea * B0 = 0 ∧ Eb * B0 = 0`, hence `B0 = 0`!
  let V3 : Fin 3 → M2 F := fun i => match i.val with
    | 0 => S.V qa
    | 1 => S.V qb
    | _ => S.V q4
  obtain ⟨B0, ⟨t0, ht0⟩, hBkill⟩ := exists_nonzero_kernel 3 4 (by omega) V3
  have hVa : dotN (S.V qa) B0 = Field.zero := by simpa only [V3] using hBkill ⟨0, by omega⟩
  have hVb : dotN (S.V qb) B0 = Field.zero := by simpa only [V3] using hBkill ⟨1, by omega⟩
  have hVq4 : dotN (S.V q4) B0 = Field.zero := by simpa only [V3] using hBkill ⟨2, by omega⟩
  have hEaB0 : ∀ t : Fin 4, matMul Ea B0 t = Field.zero := by
    intro t
    rw [S.correct Ea B0 t]
    rw [sumFin_ext _ (fun _ => Field.zero) (fun q => by
      by_cases h1 : q = qa
      · subst h1; rw [hVa, mul_zero_f, zero_mul_f]
      · by_cases h2 : q = q4
        · subst h2; rw [hVq4, mul_zero_f, zero_mul_f]
        · rw [ha_kill q h1 h2, zero_mul_f, zero_mul_f]), sumFin_zero]
  have hEbB0 : ∀ t : Fin 4, matMul Eb B0 t = Field.zero := by
    intro t
    rw [S.correct Eb B0 t]
    rw [sumFin_ext _ (fun _ => Field.zero) (fun q => by
      by_cases h1 : q = qb
      · subst h1; rw [hVb, mul_zero_f, zero_mul_f]
      · by_cases h2 : q = q4
        · subst h2; rw [hVq4, mul_zero_f, zero_mul_f]
        · rw [hb_kill q h1 h2, zero_mul_f, zero_mul_f]), sumFin_zero]
  -- Extract `ra · col_j(B0) = 0` and `rb · col_j(B0) = 0` for both columns `j = 0, 1`
  have hra_col0 : ra0 *ᶠ m00 B0 +ᶠ ra1 *ᶠ m10 B0 = Field.zero := by
    rcases hcanz with hc0 | hc1
    · have h := hEaB0 ⟨0, by omega⟩
      change (ca0 *ᶠ ra0) *ᶠ m00 B0 +ᶠ (ca0 *ᶠ ra1) *ᶠ m10 B0 = Field.zero at h
      rw [Field.mul_assoc, Field.mul_assoc, ← Field.left_distrib] at h
      rcases (mul_eq_zero_iff _ _).mp h with h | h; exact absurd h hc0; exact h
    · have h := hEaB0 ⟨2, by omega⟩
      change (ca1 *ᶠ ra0) *ᶠ m00 B0 +ᶠ (ca1 *ᶠ ra1) *ᶠ m10 B0 = Field.zero at h
      rw [Field.mul_assoc, Field.mul_assoc, ← Field.left_distrib] at h
      rcases (mul_eq_zero_iff _ _).mp h with h | h; exact absurd h hc1; exact h
  have hra_col1 : ra0 *ᶠ m01 B0 +ᶠ ra1 *ᶠ m11 B0 = Field.zero := by
    rcases hcanz with hc0 | hc1
    · have h := hEaB0 ⟨1, by omega⟩
      change (ca0 *ᶠ ra0) *ᶠ m01 B0 +ᶠ (ca0 *ᶠ ra1) *ᶠ m11 B0 = Field.zero at h
      rw [Field.mul_assoc, Field.mul_assoc, ← Field.left_distrib] at h
      rcases (mul_eq_zero_iff _ _).mp h with h | h; exact absurd h hc0; exact h
    · have h := hEaB0 ⟨3, by omega⟩
      change (ca1 *ᶠ ra0) *ᶠ m01 B0 +ᶠ (ca1 *ᶠ ra1) *ᶠ m11 B0 = Field.zero at h
      rw [Field.mul_assoc, Field.mul_assoc, ← Field.left_distrib] at h
      rcases (mul_eq_zero_iff _ _).mp h with h | h; exact absurd h hc1; exact h
  have hrb_col0 : rb0 *ᶠ m00 B0 +ᶠ rb1 *ᶠ m10 B0 = Field.zero := by
    rcases hcbnz with hc0 | hc1
    · have h := hEbB0 ⟨0, by omega⟩
      change (cb0 *ᶠ rb0) *ᶠ m00 B0 +ᶠ (cb0 *ᶠ rb1) *ᶠ m10 B0 = Field.zero at h
      rw [Field.mul_assoc, Field.mul_assoc, ← Field.left_distrib] at h
      rcases (mul_eq_zero_iff _ _).mp h with h | h; exact absurd h hc0; exact h
    · have h := hEbB0 ⟨2, by omega⟩
      change (cb1 *ᶠ rb0) *ᶠ m00 B0 +ᶠ (cb1 *ᶠ rb1) *ᶠ m10 B0 = Field.zero at h
      rw [Field.mul_assoc, Field.mul_assoc, ← Field.left_distrib] at h
      rcases (mul_eq_zero_iff _ _).mp h with h | h; exact absurd h hc1; exact h
  have hrb_col1 : rb0 *ᶠ m01 B0 +ᶠ rb1 *ᶠ m11 B0 = Field.zero := by
    rcases hcbnz with hc0 | hc1
    · have h := hEbB0 ⟨1, by omega⟩
      change (cb0 *ᶠ rb0) *ᶠ m01 B0 +ᶠ (cb0 *ᶠ rb1) *ᶠ m11 B0 = Field.zero at h
      rw [Field.mul_assoc, Field.mul_assoc, ← Field.left_distrib] at h
      rcases (mul_eq_zero_iff _ _).mp h with h | h; exact absurd h hc0; exact h
    · have h := hEbB0 ⟨3, by omega⟩
      change (cb1 *ᶠ rb0) *ᶠ m01 B0 +ᶠ (cb1 *ᶠ rb1) *ᶠ m11 B0 = Field.zero at h
      rw [Field.mul_assoc, Field.mul_assoc, ← Field.left_distrib] at h
      rcases (mul_eq_zero_iff _ _).mp h with h | h; exact absurd h hc1; exact h
  obtain ⟨hb00, hb10⟩ := hom2x2_zero _ _ _ _ _ _ hdetr hra_col0 hrb_col0
  obtain ⟨hb01, hb11⟩ := hom2x2_zero _ _ _ _ _ _ hdetr hra_col1 hrb_col1
  match t0 with
  | ⟨0, _⟩ => exact ht0 hb00
  | ⟨1, _⟩ => exact ht0 hb01
  | ⟨2, _⟩ => exact ht0 hb10
  | ⟨3, _⟩ => exact ht0 hb11

/-- **MAIN THEOREM (Winograd 1971, Arbitrary Field `F`):**
    No exact rank-6 bilinear scheme for `2 × 2` matrix multiplication exists over ANY field `F`. -/
theorem winograd_no_rank_6 (S : BilinearScheme2x2x2 F 6) : False := by
  -- 1. Extract 4 linearly independent `U`-forms and their dual basis `E`
  obtain ⟨idx, hinj, hind⟩ := extract_indep_U S 4 (Nat.le_refl 4)
  obtain ⟨E, hdual⟩ := exists_dual_basis (fun i => S.U (idx i)) hind
  -- 2. Find the 2 complementary indices `q4, q5 : Fin 6`
  have hne : ∀ i j : Fin 4, i ≠ j → idx i ≠ idx j := fun i j h hij => h (hinj i j hij)
  obtain ⟨q4, q5, hq45, ⟨hq40, hq41, hq42, hq43⟩, ⟨hq50, hq51, hq52, hq53⟩, hcover⟩ :=
    fin6_complement4 (idx ⟨0, by omega⟩) (idx ⟨1, by omega⟩) (idx ⟨2, by omega⟩) (idx ⟨3, by omega⟩)
      (hne ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide))
      (hne ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide))
      (hne ⟨0, by omega⟩ ⟨3, by omega⟩ (by decide))
      (hne ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide))
      (hne ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide))
      (hne ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide))
  -- 3. Every `E j` has `detM2 (E j) = 0` (active set `⊆ {idx j, q4, q5}`, size `≤ 3 < 4`)
  have hEdet : ∀ j : Fin 4, detM2 (E j) = Field.zero := by
    intro j
    apply Classical.byContradiction
    intro hdnz
    have hlb := invertible_sub_lb S (E j) hdnz
      (fun q => (q == idx j) || (q == q4) || (q == q5))
      (fun q hq => by
        have hnqj : q ≠ idx j := fun h => by simp only [h, beq_self_eq_true, Bool.true_or] at hq; exact Bool.noConfusion hq
        have hnq4 : q ≠ q4 := fun h => by simp only [h, beq_self_eq_true, Bool.or_true, Bool.true_or] at hq; exact Bool.noConfusion hq
        have hnq5 : q ≠ q5 := fun h => by simp only [h, beq_self_eq_true, Bool.or_true] at hq; exact Bool.noConfusion hq
        rcases hcover q with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hdual ⟨0, by omega⟩ j]; simp only [show (⟨0, by omega⟩ : Fin 4) ≠ j from fun h => hnqj (congrArg idx h), ite_false]
        · rw [hdual ⟨1, by omega⟩ j]; simp only [show (⟨1, by omega⟩ : Fin 4) ≠ j from fun h => hnqj (congrArg idx h), ite_false]
        · rw [hdual ⟨2, by omega⟩ j]; simp only [show (⟨2, by omega⟩ : Fin 4) ≠ j from fun h => hnqj (congrArg idx h), ite_false]
        · rw [hdual ⟨3, by omega⟩ j]; simp only [show (⟨3, by omega⟩ : Fin 4) ≠ j from fun h => hnqj (congrArg idx h), ite_false]
        · exact absurd rfl hnq4
        · exact absurd rfl hnq5)
    have hle3 := countKeep_fin6_le3 (idx j) q4 q5
    omega
  -- 4. Factor each `E j = outerM2 (c0 j) (c1 j) (r0 j) (r1 j)`
  obtain ⟨c0_0, c1_0, r0_0, r1_0, hE0⟩ := rank1_factor_of_det_zero (E ⟨0, by omega⟩) (hEdet ⟨0, by omega⟩)
  obtain ⟨c0_1, c1_1, r0_1, r1_1, hE1⟩ := rank1_factor_of_det_zero (E ⟨1, by omega⟩) (hEdet ⟨1, by omega⟩)
  obtain ⟨c0_2, c1_2, r0_2, r1_2, hE2⟩ := rank1_factor_of_det_zero (E ⟨2, by omega⟩) (hEdet ⟨2, by omega⟩)
  obtain ⟨c0_3, c1_3, r0_3, r1_3, hE3⟩ := rank1_factor_of_det_zero (E ⟨3, by omega⟩) (hEdet ⟨3, by omega⟩)
  let c0 : Fin 4 → F := fun j => match j.val with | 0 => c0_0 | 1 => c0_1 | 2 => c0_2 | _ => c0_3
  let c1 : Fin 4 → F := fun j => match j.val with | 0 => c1_0 | 1 => c1_1 | 2 => c1_2 | _ => c1_3
  let r0 : Fin 4 → F := fun j => match j.val with | 0 => r0_0 | 1 => r0_1 | 2 => r0_2 | _ => r0_3
  let r1 : Fin 4 → F := fun j => match j.val with | 0 => r1_0 | 1 => r1_1 | 2 => r1_2 | _ => r1_3
  have hEfac : ∀ j : Fin 4, E j = outerM2 (c0 j) (c1 j) (r0 j) (r1 j) := fun j => match j with
    | ⟨0, _⟩ => hE0 | ⟨1, _⟩ => hE1 | ⟨2, _⟩ => hE2 | ⟨3, _⟩ => hE3
  -- 5. `E 0..E 3` are linearly independent
  have hEind : ∀ α : Fin 4 → F, (∀ t : Fin 4, sumFin 4 (fun j => α j *ᶠ E j t) = Field.zero) →
      ∀ j : Fin 4, α j = Field.zero := by
    intro α hα j
    have hdot : dotN (S.U (idx j)) (fun t => sumFin 4 (fun k => α k *ᶠ E k t)) = Field.zero := by
      unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun t => by dsimp only []; rw [hα t, mul_zero_f]), sumFin_zero]
    have hswap : dotN (S.U (idx j)) (fun t => sumFin 4 (fun k => α k *ᶠ E k t)) =
        sumFin 4 (fun k => α k *ᶠ dotN (S.U (idx j)) (E k)) := by
      unfold dotN
      have h1 : sumFin 4 (fun t => S.U (idx j) t *ᶠ sumFin 4 (fun k => α k *ᶠ E k t)) =
          sumFin 4 (fun t => sumFin 4 (fun k => α k *ᶠ (S.U (idx j) t *ᶠ E k t))) := by
        apply sumFin_ext; intro t; rw [sumFin_mul_left]; apply sumFin_ext; intro k
        rw [← Field.mul_assoc, Field.mul_comm (S.U (idx j) t) (α k), Field.mul_assoc]
      rw [h1, sumFin_comm]
      apply sumFin_ext; intro k; rw [← sumFin_mul_left]
    rw [hswap] at hdot
    rw [sumFin4] at hdot
    match j with
    | ⟨0, _⟩ =>
      rw [hdual ⟨0, by omega⟩ ⟨0, by omega⟩, hdual ⟨0, by omega⟩ ⟨1, by omega⟩,
          hdual ⟨0, by omega⟩ ⟨2, by omega⟩, hdual ⟨0, by omega⟩ ⟨3, by omega⟩] at hdot
      have h01 : (⟨0, by omega⟩ : Fin 4) ≠ ⟨1, by omega⟩ := fun h => by cases h
      have h02 : (⟨0, by omega⟩ : Fin 4) ≠ ⟨2, by omega⟩ := fun h => by cases h
      have h03 : (⟨0, by omega⟩ : Fin 4) ≠ ⟨3, by omega⟩ := fun h => by cases h
      simp only [ite_true, h01, h02, h03, ite_false, mul_one_f, mul_zero_f, add_zero_f] at hdot; exact hdot
    | ⟨1, _⟩ =>
      rw [hdual ⟨1, by omega⟩ ⟨0, by omega⟩, hdual ⟨1, by omega⟩ ⟨1, by omega⟩,
          hdual ⟨1, by omega⟩ ⟨2, by omega⟩, hdual ⟨1, by omega⟩ ⟨3, by omega⟩] at hdot
      have h10 : (⟨1, by omega⟩ : Fin 4) ≠ ⟨0, by omega⟩ := fun h => by cases h
      have h12 : (⟨1, by omega⟩ : Fin 4) ≠ ⟨2, by omega⟩ := fun h => by cases h
      have h13 : (⟨1, by omega⟩ : Fin 4) ≠ ⟨3, by omega⟩ := fun h => by cases h
      simp only [ite_true, h10, h12, h13, ite_false, mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at hdot; exact hdot
    | ⟨2, _⟩ =>
      rw [hdual ⟨2, by omega⟩ ⟨0, by omega⟩, hdual ⟨2, by omega⟩ ⟨1, by omega⟩,
          hdual ⟨2, by omega⟩ ⟨2, by omega⟩, hdual ⟨2, by omega⟩ ⟨3, by omega⟩] at hdot
      have h20 : (⟨2, by omega⟩ : Fin 4) ≠ ⟨0, by omega⟩ := fun h => by cases h
      have h21 : (⟨2, by omega⟩ : Fin 4) ≠ ⟨1, by omega⟩ := fun h => by cases h
      have h23 : (⟨2, by omega⟩ : Fin 4) ≠ ⟨3, by omega⟩ := fun h => by cases h
      simp only [ite_true, h20, h21, h23, ite_false, mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at hdot; exact hdot
    | ⟨3, _⟩ =>
      rw [hdual ⟨3, by omega⟩ ⟨0, by omega⟩, hdual ⟨3, by omega⟩ ⟨1, by omega⟩,
          hdual ⟨3, by omega⟩ ⟨2, by omega⟩, hdual ⟨3, by omega⟩ ⟨3, by omega⟩] at hdot
      have h30 : (⟨3, by omega⟩ : Fin 4) ≠ ⟨0, by omega⟩ := fun h => by cases h
      have h31 : (⟨3, by omega⟩ : Fin 4) ≠ ⟨1, by omega⟩ := fun h => by cases h
      have h32 : (⟨3, by omega⟩ : Fin 4) ≠ ⟨2, by omega⟩ := fun h => by cases h
      simp only [ite_true, h30, h31, h32, ite_false, mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at hdot; exact hdot
  -- 6. Every `E j` is active on at least one of `q4, q5` (else only `idx j` active → `2 ≤ 1`)
  have hEact : ∀ j : Fin 4, dotN (S.U q4) (E j) ≠ Field.zero ∨ dotN (S.U q5) (E j) ≠ Field.zero := by
    intro j
    apply Classical.byContradiction; intro hno
    have hz4 : dotN (S.U q4) (E j) = Field.zero := Classical.byContradiction fun h => hno (Or.inl h)
    have hz5 : dotN (S.U q5) (E j) = Field.zero := Classical.byContradiction fun h => hno (Or.inr h)
    have hEnz : ∃ t : Fin 4, E j t ≠ Field.zero := by
      apply Classical.byContradiction; intro h0
      have hall : ∀ t, E j t = Field.zero := fun t => Classical.byContradiction fun h => h0 ⟨t, h⟩
      have hd0 : dotN (S.U (idx j)) (E j) = Field.zero := by
        unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun t => by rw [hall t, mul_zero_f]), sumFin_zero]
      have hd1 := hdual j j; simp only [ite_true] at hd1
      exact Field.one_ne_zero (hd1.symm.trans hd0)
    have hlb := nonzero_sub_lb S (E j) hEnz (fun q => q == idx j) (fun q hq => by
      have hnqj : q ≠ idx j := fun h => by simp only [h, beq_self_eq_true] at hq; exact Bool.noConfusion hq
      rcases hcover q with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hdual ⟨0, by omega⟩ j]; simp only [show (⟨0, by omega⟩ : Fin 4) ≠ j from fun h => hnqj (congrArg idx h), ite_false]
      · rw [hdual ⟨1, by omega⟩ j]; simp only [show (⟨1, by omega⟩ : Fin 4) ≠ j from fun h => hnqj (congrArg idx h), ite_false]
      · rw [hdual ⟨2, by omega⟩ j]; simp only [show (⟨2, by omega⟩ : Fin 4) ≠ j from fun h => hnqj (congrArg idx h), ite_false]
      · rw [hdual ⟨3, by omega⟩ j]; simp only [show (⟨3, by omega⟩ : Fin 4) ≠ j from fun h => hnqj (congrArg idx h), ite_false]
      · exact hz4
      · exact hz5)
    have hle1 := countKeep_fin6_le1 (idx j)
    omega
  -- 7. Pairwise RED ∨ BLUE lemma: if `j1 ≠ j2` are both active on `q4` (or both on `q5`), then
  --    `det2 c_{j1} c_{j2} = 0 ∨ det2 r_{j1} r_{j2} = 0`!
  have hpair_rb : ∀ (qe qo : Fin 6), (qe = q4 ∧ qo = q5 ∨ qe = q5 ∧ qo = q4) →
      ∀ j1 j2 : Fin 4, j1 ≠ j2 →
        dotN (S.U qe) (E j1) ≠ Field.zero → dotN (S.U qe) (E j2) ≠ Field.zero →
        det2 (c0 j1) (c1 j1) (c0 j2) (c1 j2) = Field.zero ∨
        det2 (r0 j1) (r1 j1) (r0 j2) (r1 j2) = Field.zero := by
    intro qe qo hqeo j1 j2 hj12 h1 h2
    let α := dotN (S.U qe) (E j2)
    let β := -ᶠ(dotN (S.U qe) (E j1))
    let A : M2 F := fun t => α *ᶠ E j1 t +ᶠ β *ᶠ E j2 t
    have hAdet : detM2 A = Field.zero := by
      apply Classical.byContradiction; intro hdnz
      have hlb := invertible_sub_lb S A hdnz
        (fun q => (q == idx j1) || (q == idx j2) || (q == qo))
        (fun q hq => by
          have hnq1 : q ≠ idx j1 := fun h => by simp only [h, beq_self_eq_true, Bool.true_or] at hq; exact Bool.noConfusion hq
          have hnq2 : q ≠ idx j2 := fun h => by simp only [h, beq_self_eq_true, Bool.or_true, Bool.true_or] at hq; exact Bool.noConfusion hq
          have hnqo : q ≠ qo := fun h => by simp only [h, beq_self_eq_true, Bool.or_true] at hq; exact Bool.noConfusion hq
          have hdotA : dotN (S.U q) A = α *ᶠ dotN (S.U q) (E j1) +ᶠ β *ᶠ dotN (S.U q) (E j2) := by
            dsimp only [A]; rw [dotN_add_right, dotN_smul_right, dotN_smul_right]
          rw [hdotA]
          by_cases hqqe : q = qe
          · subst hqqe
            change α *ᶠ dotN (S.U q) (E j1) +ᶠ (-ᶠ(dotN (S.U q) (E j1))) *ᶠ α = Field.zero
            rw [neg_mul_f, Field.mul_comm (dotN (S.U q) (E j1)) α, Field.add_neg]
          · have hkill_both : dotN (S.U q) (E j1) = Field.zero ∧ dotN (S.U q) (E j2) = Field.zero := by
              rcases hcover q with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨by rw [hdual ⟨0, by omega⟩ j1]; simp only [show (⟨0, by omega⟩ : Fin 4) ≠ j1 from fun h => hnq1 (congrArg idx h), ite_false],
                       by rw [hdual ⟨0, by omega⟩ j2]; simp only [show (⟨0, by omega⟩ : Fin 4) ≠ j2 from fun h => hnq2 (congrArg idx h), ite_false]⟩
              · exact ⟨by rw [hdual ⟨1, by omega⟩ j1]; simp only [show (⟨1, by omega⟩ : Fin 4) ≠ j1 from fun h => hnq1 (congrArg idx h), ite_false],
                       by rw [hdual ⟨1, by omega⟩ j2]; simp only [show (⟨1, by omega⟩ : Fin 4) ≠ j2 from fun h => hnq2 (congrArg idx h), ite_false]⟩
              · exact ⟨by rw [hdual ⟨2, by omega⟩ j1]; simp only [show (⟨2, by omega⟩ : Fin 4) ≠ j1 from fun h => hnq1 (congrArg idx h), ite_false],
                       by rw [hdual ⟨2, by omega⟩ j2]; simp only [show (⟨2, by omega⟩ : Fin 4) ≠ j2 from fun h => hnq2 (congrArg idx h), ite_false]⟩
              · exact ⟨by rw [hdual ⟨3, by omega⟩ j1]; simp only [show (⟨3, by omega⟩ : Fin 4) ≠ j1 from fun h => hnq1 (congrArg idx h), ite_false],
                       by rw [hdual ⟨3, by omega⟩ j2]; simp only [show (⟨3, by omega⟩ : Fin 4) ≠ j2 from fun h => hnq2 (congrArg idx h), ite_false]⟩
              · rcases hqeo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact absurd rfl hqqe
                · exact absurd rfl hnqo
              · rcases hqeo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact absurd rfl hnqo
                · exact absurd rfl hqqe
            rw [hkill_both.1, hkill_both.2, mul_zero_f, mul_zero_f, Field.zero_add])
      have hle3 := countKeep_fin6_le3 (idx j1) (idx j2) qo
      omega
    have hAdet_fac : detM2 A = (α *ᶠ β) *ᶠ (det2 (c0 j1) (c1 j1) (c0 j2) (c1 j2) *ᶠ det2 (r0 j1) (r1 j1) (r0 j2) (r1 j2)) := by
      have hAeq : A = fun t => α *ᶠ outerM2 (c0 j1) (c1 j1) (r0 j1) (r1 j1) t +ᶠ
          β *ᶠ outerM2 (c0 j2) (c1 j2) (r0 j2) (r1 j2) t := by
        funext t; dsimp only [A]; rw [hEfac j1, hEfac j2]
      rw [hAeq, detM2_lincomb_outer]
    rw [hAdet_fac] at hAdet
    have hαβ : α *ᶠ β ≠ Field.zero := by
      intro hz
      rcases (mul_eq_zero_iff α β).mp hz with hα0 | hβ0
      · exact h2 hα0
      · have := congrArg (fun x => -ᶠx) hβ0; rw [neg_neg_f, neg_zero_f] at this; exact h1 this
    rcases (mul_eq_zero_iff _ _).mp hAdet with h | h
    · exact absurd h hαβ
    · exact (mul_eq_zero_iff _ _).mp h
  -- 8. At most 2 of `{0,1,2,3}` can be active on `q4` (and at most 2 on `q5`) — Triangle-Free `RED ∪ BLUE`!
  have hno3 : ∀ (qe qo : Fin 6), (qe = q4 ∧ qo = q5 ∨ qe = q5 ∧ qo = q4) →
      ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
        dotN (S.U qe) (E a) ≠ Field.zero → dotN (S.U qe) (E b) ≠ Field.zero → dotN (S.U qe) (E c) ≠ Field.zero →
        False := by
    intro qe qo hqeo a b c hab hac hbc ha hb hc
    have h3ind : ∀ (x y z : Fin 4), x ≠ y → x ≠ z → y ≠ z →
        ∀ α : Fin 3 → F,
          (∀ t : Fin 4, sumFin 3 (fun i => α i *ᶠ outerM2
            (c0 (match i.val with | 0 => x | 1 => y | _ => z))
            (c1 (match i.val with | 0 => x | 1 => y | _ => z))
            (r0 (match i.val with | 0 => x | 1 => y | _ => z))
            (r1 (match i.val with | 0 => x | 1 => y | _ => z)) t) = Field.zero) →
          ∀ i : Fin 3, α i = Field.zero := by
      intro x y z hxy hxz hyz α hα
      let β : Fin 4 → F := fun j =>
        if j = x then α ⟨0, by omega⟩
        else if j = y then α ⟨1, by omega⟩
        else if j = z then α ⟨2, by omega⟩
        else Field.zero
      have hβ : ∀ t : Fin 4, sumFin 4 (fun j => β j *ᶠ E j t) = Field.zero := by
        intro t
        have ht := hα t
        change ((Field.zero +ᶠ α ⟨0, by omega⟩ *ᶠ outerM2 (c0 x) (c1 x) (r0 x) (r1 x) t) +ᶠ
                α ⟨1, by omega⟩ *ᶠ outerM2 (c0 y) (c1 y) (r0 y) (r1 y) t) +ᶠ
                α ⟨2, by omega⟩ *ᶠ outerM2 (c0 z) (c1 z) (r0 z) (r1 z) t = Field.zero at ht
        rw [Field.zero_add, ← hEfac x, ← hEfac y, ← hEfac z] at ht
        -- Sum over `Fin 4` equals sum over `{x, y, z}` since the 4th term has `β = 0`
        rw [sumFin_skipIdx 3 x (fun j => β j *ᶠ E j t)]
        have hbx : β x = α ⟨0, by omega⟩ := by dsimp only [β]; simp only [ite_true]
        rw [hbx]
        obtain ⟨jy, hjy⟩ := exists_skipIdx x y (Ne.symm hxy)
        rw [sumFin_skipIdx 2 jy (fun k => β (skipIdx x k) *ᶠ E (skipIdx x k) t), hjy]
        have hby : β y = α ⟨1, by omega⟩ := by dsimp only [β]; simp only [Ne.symm hxy, ite_false, ite_true]
        rw [hby]
        obtain ⟨kz, hkz⟩ := exists_skipIdx x z (Ne.symm hxz)
        have hkz_ne : kz ≠ jy := fun h => hyz (hjy.symm.trans (h ▸ hkz))
        obtain ⟨jz, hjz'⟩ := exists_skipIdx jy kz hkz_ne
        have hjz : skipIdx x (skipIdx jy jz) = z := by rw [hjz', hkz]
        rw [sumFin_skipIdx 1 jz (fun m => β (skipIdx x (skipIdx jy m)) *ᶠ E (skipIdx x (skipIdx jy m)) t), hjz]
        have hbz : β z = α ⟨2, by omega⟩ := by
          dsimp only [β]; simp only [Ne.symm hxz, Ne.symm hyz, ite_false, ite_true]
        rw [hbz]
        have hlast0 : sumFin 1 (fun n => β (skipIdx x (skipIdx jy (skipIdx jz n))) *ᶠ E (skipIdx x (skipIdx jy (skipIdx jz n))) t) = Field.zero := by
          change Field.zero +ᶠ β (skipIdx x (skipIdx jy (skipIdx jz ⟨0, by omega⟩))) *ᶠ E _ t = Field.zero
          rw [Field.zero_add]
          let w4 := skipIdx x (skipIdx jy (skipIdx jz ⟨0, by omega⟩))
          have hw_ne_x : w4 ≠ x := skipIdx_ne_self x _
          have hw_ne_y : w4 ≠ y := fun h => skipIdx_ne_self jy _ (skipIdx_injective x (h.trans hjy.symm))
          have hw_ne_z : w4 ≠ z := fun h => skipIdx_ne_self jz _ (skipIdx_injective jy (skipIdx_injective x (h.trans hjz.symm)))
          have hbw : β w4 = Field.zero := by
            dsimp only [β]; simp only [hw_ne_x, hw_ne_y, hw_ne_z, ite_false]
          change β w4 *ᶠ E w4 t = Field.zero
          rw [hbw, zero_mul_f]
        rw [hlast0, add_zero_f, ← Field.add_assoc]
        exact ht
      have hβz := hEind β hβ
      intro i; match i with
      | ⟨0, _⟩ => have := hβz x; dsimp only [β] at this; simp only [ite_true] at this; exact this
      | ⟨1, _⟩ => have := hβz y; dsimp only [β] at this; simp only [Ne.symm hxy, ite_false, ite_true] at this; exact this
      | ⟨2, _⟩ => have := hβz z; dsimp only [β] at this; simp only [Ne.symm hxz, Ne.symm hyz, ite_false, ite_true] at this; exact this
    have hdet2_symm : ∀ x0 x1 y0 y1 : F, det2 x0 x1 y0 y1 = Field.zero → det2 y0 y1 x0 x1 = Field.zero := by
      intro x0 x1 y0 y1 h
      have heq := eq_of_sub_eq_zero _ _ h
      unfold det2 fsub
      rw [Field.mul_comm y0 x1, Field.mul_comm y1 x0, heq, Field.add_neg]
    rcases hpair_rb qe qo hqeo a b hab ha hb with hcab | hrab
    · rcases hpair_rb qe qo hqeo a c hac ha hc with hcac | hrac
      · exact not_three_collinear_cols
          (fun i => c0 (match i.val with | 0 => a | 1 => b | _ => c))
          (fun i => c1 (match i.val with | 0 => a | 1 => b | _ => c))
          (fun i => r0 (match i.val with | 0 => a | 1 => b | _ => c))
          (fun i => r1 (match i.val with | 0 => a | 1 => b | _ => c))
          (h3ind a b c hab hac hbc) hcab hcac
      · rcases hpair_rb qe qo hqeo b c hbc hb hc with hcbc | hrbc
        · exact not_three_collinear_cols
            (fun i => c0 (match i.val with | 0 => b | 1 => a | _ => c))
            (fun i => c1 (match i.val with | 0 => b | 1 => a | _ => c))
            (fun i => r0 (match i.val with | 0 => b | 1 => a | _ => c))
            (fun i => r1 (match i.val with | 0 => b | 1 => a | _ => c))
            (h3ind b a c (Ne.symm hab) hbc hac) (hdet2_symm _ _ _ _ hcab) hcbc
        · exact not_three_collinear_rows
            (fun i => c0 (match i.val with | 0 => c | 1 => a | _ => b))
            (fun i => c1 (match i.val with | 0 => c | 1 => a | _ => b))
            (fun i => r0 (match i.val with | 0 => c | 1 => a | _ => b))
            (fun i => r1 (match i.val with | 0 => c | 1 => a | _ => b))
            (h3ind c a b (Ne.symm hac) (Ne.symm hbc) hab) (hdet2_symm _ _ _ _ hrac) (hdet2_symm _ _ _ _ hrbc)
    · rcases hpair_rb qe qo hqeo a c hac ha hc with hcac | hrac
      · rcases hpair_rb qe qo hqeo b c hbc hb hc with hcbc | hrbc
        · exact not_three_collinear_cols
            (fun i => c0 (match i.val with | 0 => c | 1 => a | _ => b))
            (fun i => c1 (match i.val with | 0 => c | 1 => a | _ => b))
            (fun i => r0 (match i.val with | 0 => c | 1 => a | _ => b))
            (fun i => r1 (match i.val with | 0 => c | 1 => a | _ => b))
            (h3ind c a b (Ne.symm hac) (Ne.symm hbc) hab) (hdet2_symm _ _ _ _ hcac) (hdet2_symm _ _ _ _ hcbc)
        · exact not_three_collinear_rows
            (fun i => c0 (match i.val with | 0 => b | 1 => a | _ => c))
            (fun i => c1 (match i.val with | 0 => b | 1 => a | _ => c))
            (fun i => r0 (match i.val with | 0 => b | 1 => a | _ => c))
            (fun i => r1 (match i.val with | 0 => b | 1 => a | _ => c))
            (h3ind b a c (Ne.symm hab) hbc hac) (hdet2_symm _ _ _ _ hrab) hrbc
      · exact not_three_collinear_rows
          (fun i => c0 (match i.val with | 0 => a | 1 => b | _ => c))
          (fun i => c1 (match i.val with | 0 => a | 1 => b | _ => c))
          (fun i => r0 (match i.val with | 0 => a | 1 => b | _ => c))
          (fun i => r1 (match i.val with | 0 => a | 1 => b | _ => c))
          (h3ind a b c hab hac hbc) hrab hrac
  -- 9. Partition `{0,1,2,3}` into `{a, b}` active ONLY on `q4` (killing `q5`) and apply `pair_same_extra_contradiction`!
  have hkill_on_q4 : ∀ a b : Fin 4, a ≠ b →
      dotN (S.U q5) (E a) = Field.zero → dotN (S.U q5) (E b) = Field.zero → False := by
    intro a b hab ha5 hb5
    apply pair_same_extra_contradiction S (idx a) (idx b) q4
      (c0 a) (c1 a) (r0 a) (r1 a) (c0 b) (c1 b) (r0 b) (r1 b)
    · rw [← hEfac a, hdual a a]; simp only [ite_true]
    · rw [← hEfac b, hdual b b]; simp only [ite_true]
    · rw [← hEfac a, hdual b a]; simp only [Ne.symm hab, ite_false]
    · intro q hqa hq4'
      rw [← hEfac a]
      rcases hcover q with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hdual ⟨0, by omega⟩ a]; simp only [show (⟨0, by omega⟩ : Fin 4) ≠ a from fun h => hqa (congrArg idx h), ite_false]
      · rw [hdual ⟨1, by omega⟩ a]; simp only [show (⟨1, by omega⟩ : Fin 4) ≠ a from fun h => hqa (congrArg idx h), ite_false]
      · rw [hdual ⟨2, by omega⟩ a]; simp only [show (⟨2, by omega⟩ : Fin 4) ≠ a from fun h => hqa (congrArg idx h), ite_false]
      · rw [hdual ⟨3, by omega⟩ a]; simp only [show (⟨3, by omega⟩ : Fin 4) ≠ a from fun h => hqa (congrArg idx h), ite_false]
      · exact absurd rfl hq4'
      · exact ha5
    · intro q hqb hq4'
      rw [← hEfac b]
      rcases hcover q with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hdual ⟨0, by omega⟩ b]; simp only [show (⟨0, by omega⟩ : Fin 4) ≠ b from fun h => hqb (congrArg idx h), ite_false]
      · rw [hdual ⟨1, by omega⟩ b]; simp only [show (⟨1, by omega⟩ : Fin 4) ≠ b from fun h => hqb (congrArg idx h), ite_false]
      · rw [hdual ⟨2, by omega⟩ b]; simp only [show (⟨2, by omega⟩ : Fin 4) ≠ b from fun h => hqb (congrArg idx h), ite_false]
      · rw [hdual ⟨3, by omega⟩ b]; simp only [show (⟨3, by omega⟩ : Fin 4) ≠ b from fun h => hqb (congrArg idx h), ite_false]
      · exact absurd rfl hq4'
      · exact hb5
  -- By `hno3` on `q5`, at most 2 of `{0,1,2,3}` have `dotN (U q5) (E j) ≠ 0`, so at least 2 have `dotN (U q5) (E j) = 0`!
  by_cases h50 : dotN (S.U q5) (E ⟨0, by omega⟩) = Field.zero
  · by_cases h51 : dotN (S.U q5) (E ⟨1, by omega⟩) = Field.zero
    · exact hkill_on_q4 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) h50 h51
    · by_cases h52 : dotN (S.U q5) (E ⟨2, by omega⟩) = Field.zero
      · exact hkill_on_q4 ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) h50 h52
      · by_cases h53 : dotN (S.U q5) (E ⟨3, by omega⟩) = Field.zero
        · exact hkill_on_q4 ⟨0, by omega⟩ ⟨3, by omega⟩ (by decide) h50 h53
        · exact hno3 q5 q4 (Or.inr ⟨rfl, rfl⟩) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
            (by decide) (by decide) (by decide) h51 h52 h53
  · by_cases h51 : dotN (S.U q5) (E ⟨1, by omega⟩) = Field.zero
    · by_cases h52 : dotN (S.U q5) (E ⟨2, by omega⟩) = Field.zero
      · exact hkill_on_q4 ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) h51 h52
      · by_cases h53 : dotN (S.U q5) (E ⟨3, by omega⟩) = Field.zero
        · exact hkill_on_q4 ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) h51 h53
        · exact hno3 q5 q4 (Or.inr ⟨rfl, rfl⟩) ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
            (by decide) (by decide) (by decide) h50 h52 h53
    · by_cases h52 : dotN (S.U q5) (E ⟨2, by omega⟩) = Field.zero
      · by_cases h53 : dotN (S.U q5) (E ⟨3, by omega⟩) = Field.zero
        · exact hkill_on_q4 ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) h52 h53
        · exact hno3 q5 q4 (Or.inr ⟨rfl, rfl⟩) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
            (by decide) (by decide) (by decide) h50 h51 h53
      · exact hno3 q5 q4 (Or.inr ⟨rfl, rfl⟩) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by decide) (by decide) (by decide) h50 h51 h52

/-- **MAIN THEOREM (Winograd 1971, Arbitrary Field `F`):**
    Every exact bilinear scheme for `2 × 2` matrix multiplication over ANY field `F` requires
    at least `7` multiplications: `7 ≤ r`! -/
theorem winograd_rank_ge_7 {r : Nat} (S : BilinearScheme2x2x2 F r) : 7 ≤ r := by
  apply Classical.byContradiction
  intro hlt
  have hle6 : r ≤ 6 := by omega
  exact winograd_no_rank_6 (pad_scheme_to_6 hle6 S)

/-- **COMPLETE EXACT BILINEAR RANK THEOREM `R_F(<2, 2, 2>) = 7` OVER AN ARBITRARY FIELD `F`:**
    (1) There EXISTS an exact rank-7 bilinear scheme (Strassen), AND
    (2) NO exact bilinear scheme of rank `r < 7` exists over ANY field `F`! -/
theorem winograd_exact_rank_2x2x2 :
    Nonempty (BilinearScheme2x2x2 F 7) ∧ ∀ r < 7, ¬ Nonempty (BilinearScheme2x2x2 F r) := by
  refine ⟨⟨strassen_rank_7_universal⟩, fun r hr ⟨S⟩ => ?_⟩
  have h7 := winograd_rank_ge_7 S
  omega

end WinogradLowerBound

/-! ## Section 5: Concrete Field Instances (`F_2`, `F_3`), Non-Vacuity, `5` Broken-Model Negative Controls & Axiom Audit -/

section InstancesAndNegativeControls

/-- Concrete `Field` instance for `F_2 = Bool` (characteristic `2`: `1 + 1 = 0`, `-1 = 1`). -/
instance instFieldF2 : Field Bool where
  zero := false
  one  := true
  add  := xor
  mul  := and
  neg  := id
  inv  := id
  add_comm     := by decide
  add_assoc    := by decide
  zero_add     := by decide
  add_neg      := by decide
  mul_comm     := by decide
  mul_assoc    := by decide
  one_mul      := by decide
  left_distrib := by decide
  one_ne_zero  := by decide
  mul_inv_cancel := by decide

/-- Concrete `Field` instance for `F_3` (odd characteristic `3`). -/
inductive F3 where
  | z0 | z1 | z2
  deriving DecidableEq

def F3.add : F3 → F3 → F3
  | z0, x => x
  | x, z0 => x
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z1 => z0
  | z2, z2 => z1

def F3.mul : F3 → F3 → F3
  | z0, _ => z0
  | _, z0 => z0
  | z1, x => x
  | x, z1 => x
  | z2, z2 => z1

def F3.neg : F3 → F3
  | z0 => z0
  | z1 => z2
  | z2 => z1

instance instFieldF3 : Field F3 where
  zero := F3.z0
  one  := F3.z1
  add  := F3.add
  mul  := F3.mul
  neg  := F3.neg
  inv  := id
  add_comm     := by intro a b; cases a <;> cases b <;> rfl
  add_assoc    := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add     := by intro a; cases a <;> rfl
  add_neg      := by intro a; cases a <;> rfl
  mul_comm     := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc    := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul      := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero  := by decide
  mul_inv_cancel := by intro a ha; cases a <;> first | exact absurd rfl ha | rfl

/-- Non-vacuity specialization to `F_2` (`char = 2`): `R_{F_2}(<2, 2, 2>) = 7`. -/
theorem winograd_exact_rank_F2 :
    Nonempty (BilinearScheme2x2x2 Bool 7) ∧ ∀ r < 7, ¬ Nonempty (BilinearScheme2x2x2 Bool r) :=
  winograd_exact_rank_2x2x2

/-- Non-vacuity specialization to `F_3` (`char = 3`): `R_{F_3}(<2, 2, 2>) = 7`. -/
theorem winograd_exact_rank_F3 :
    Nonempty (BilinearScheme2x2x2 F3 7) ∧ ∀ r < 7, ¬ Nonempty (BilinearScheme2x2x2 F3 r) :=
  winograd_exact_rank_2x2x2

/-- Negative Control 1: No rank-6 scheme exists over ANY field `F`. -/
theorem neg_ctrl_no_rank6_over_arbitrary_field {F : Type} [Field F] :
    ¬ Nonempty (BilinearScheme2x2x2 F 6) :=
  (winograd_exact_rank_2x2x2 (F := F)).2 6 (by omega)

/-- Negative Control 2: No rank-5 scheme exists over `F_2`. -/
theorem neg_ctrl_no_rank5_over_F2 : ¬ Nonempty (BilinearScheme2x2x2 Bool 5) :=
  winograd_exact_rank_F2.2 5 (by omega)

/-- Negative Control 3: No rank-4 scheme exists over `F_3`. -/
theorem neg_ctrl_no_rank4_over_F3 : ¬ Nonempty (BilinearScheme2x2x2 F3 4) :=
  winograd_exact_rank_F3.2 4 (by omega)

/-- Negative Control 4 (Tampered Strassen Fails): Flipping entry `(0,0)` of `W 4` from `-1` to `+1`
    in Strassen's rank-7 scheme produces the WRONG `(0,0)` entry on `I_2 * I_2` over `F_3`. -/
theorem neg_ctrl_strassen_flipped_sign_fails :
    let S := strassen_rank_7_universal (F := F3)
    let Wbad : Fin 7 → M2 F3 := fun q =>
      if q.val = 4 then mkM2 Field.one Field.one Field.zero Field.zero else S.W q
    let I2 : M2 F3 := mkM2 Field.one Field.zero Field.zero Field.one
    matMul I2 I2 ⟨0, by omega⟩ ≠
      sumFin 7 (fun q => (dotN (S.U q) I2 *ᶠ dotN (S.V q) I2) *ᶠ Wbad q ⟨0, by omega⟩) := by
  decide

/-- Negative Control 5 (Singular Matrix Excluded from `invertible_sub_lb`):
    The all-ones matrix `J_2 = [[1, 1], [1, 1]]` has `detM2 J_2 = 0` over EVERY field `F`. -/
theorem neg_ctrl_singular_matrix_det_zero {F : Type} [Field F] :
    detM2 (mkM2 (Field.one : F) Field.one Field.one Field.one) = Field.zero := by
  unfold detM2 m00 m01 m10 m11 mkM2
  dsimp only []
  exact sub_self_f (Field.one *ᶠ Field.one)

end InstancesAndNegativeControls

#print axioms exists_nonzero_kernel
#print axioms steinitz_dim_le
#print axioms invertible_sub_lb
#print axioms nonzero_sub_lb
#print axioms strassen_rank_7_universal
#print axioms winograd_rank_ge_7
#print axioms winograd_exact_rank_2x2x2
#print axioms winograd_exact_rank_F2
#print axioms winograd_exact_rank_F3
#print axioms neg_ctrl_no_rank6_over_arbitrary_field
#print axioms neg_ctrl_no_rank5_over_F2
#print axioms neg_ctrl_no_rank4_over_F3
#print axioms neg_ctrl_strassen_flipped_sign_fails
#print axioms neg_ctrl_singular_matrix_det_zero

end Winograd2x2x2

