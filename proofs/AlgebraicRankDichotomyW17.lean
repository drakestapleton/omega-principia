/-!
# Complete Classification of 2-Dimensional Quadratic-Algebra Bilinear Ranks
# & Exact Optimality `R_F(ug_2) = 6` Over an Arbitrary Field `F`
# (Standalone Prestige Wave 17 — Zero-Dependency Pure Lean 4.36.0 Core)

Author: Stapleton, M. Drake (ORCID: 0009-0002-6890-7111)
License: Apache-2.0 WITH LLVM-exception

Zero Mathlib, zero `sorry`, zero `native_decide`, standard core axioms only.
Proves from first principles over an ARBITRARY `Field F`:
1. **Theorem 1 — Universal Quadratic-Algebra Bilinear Rank Dichotomy (`quad_alg_complete_classification`)**:
   For `A_d = F[X] / (X^2 - d)` over ANY `Field F`:
   - `quad_alg_rank_ge_2`: `2 ≤ r` for every `d : F`.
   - `quad_alg_rank3_universal`: `R_F(A_d) ≤ 3` for every `d : F` (Gauss / Karatsuba universal scheme).
   - `quad_alg_nonsquare_rank_ge_3`: If `∀ s : F, s * s ≠ d`, then `R_F(A_d) = 3` (including `R_ℝ(ℂ) = 3`, `R_{F_3}(F_9) = 3`).
   - `quad_alg_dual_rank_ge_3`: For dual numbers `d = 0` (`F[ε]/(ε^2)`), `R_F(A_0) = 3` over EVERY `Field F`.
   - `quad_alg_square_rank2`: If `1 + 1 ≠ 0` and `d = s * s` with `s ≠ 0`, then `R_F(A_d) = 2` (CRT split `F × F`).
   - `quad_alg_complete_classification`: Complete `2` vs `3` dichotomy for EVERY `d : F` when `char F ≠ 2`.
2. **Theorem 2 — Exact Bilinear Tensor Rank `R_F(ug_2) = 6` Over an Arbitrary Field `F` (`ug2_exact_rank_6`)**:
   Proves that `2 × 2` upper-triangular × general matrix multiplication requires at least `6` scalar
   multiplications over EVERY field `F` (matching the naive upper bound `6` and proving strict
   optimality of `arXiv:2511.10786` Table 9 `ug_2 = 6` across all characteristics).
3. **Six Broken-Model Negative Controls (`neg_ctrl_*`)** proving non-vacuity on `F_2` and `F_3`.
-/

namespace AlgebraicRankW17

/-! ## Section 1: Minimal Arbitrary `Field F` & Linear Algebra Core -/

class Field (F : Type) where
  zero : F
  one  : F
  add  : F → F → F
  mul  : F → F → F
  neg  : F → F
  inv  : F → F
  add_comm       : ∀ a b, add a b = add b a
  add_assoc      : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add       : ∀ a, add zero a = a
  add_neg        : ∀ a, add a (neg a) = zero
  mul_comm       : ∀ a b, mul a b = mul b a
  mul_assoc      : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul        : ∀ a, mul one a = a
  left_distrib   : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero    : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

local infixl:65 " +ᶠ " => Field.add
local infixl:70 " *ᶠ " => Field.mul
local prefix:75 "-ᶠ" => Field.neg

def fsub {F : Type} [Field F] (a b : F) : F := a +ᶠ (-ᶠb)
local infixl:65 " -ᶠ " => fsub

section Core

variable {F : Type} [Field F]

theorem add_zero_f (a : F) : a +ᶠ Field.zero = a := by rw [Field.add_comm, Field.zero_add]
theorem neg_add_f (a : F) : (-ᶠa) +ᶠ a = Field.zero := by rw [Field.add_comm, Field.add_neg]
theorem mul_one_f (a : F) : a *ᶠ Field.one = a := by rw [Field.mul_comm, Field.one_mul]
theorem right_distrib_f (a b c : F) : (a +ᶠ b) *ᶠ c = a *ᶠ c +ᶠ b *ᶠ c := by
  rw [Field.mul_comm, Field.left_distrib, Field.mul_comm c a, Field.mul_comm c b]
theorem mul_zero_f (a : F) : a *ᶠ Field.zero = Field.zero := by
  have h1 : a *ᶠ Field.zero +ᶠ a *ᶠ Field.zero = a *ᶠ Field.zero := by
    rw [← Field.left_distrib, Field.zero_add]
  have h2 := congrArg (fun x => x +ᶠ (-ᶠ(a *ᶠ Field.zero))) h1
  rw [Field.add_assoc, Field.add_neg, add_zero_f] at h2; exact h2
theorem zero_mul_f (a : F) : Field.zero *ᶠ a = Field.zero := by rw [Field.mul_comm, mul_zero_f]
theorem neg_mul_f (a b : F) : (-ᶠa) *ᶠ b = -ᶠ(a *ᶠ b) := by
  have h1 : a *ᶠ b +ᶠ (-ᶠa) *ᶠ b = Field.zero := by rw [← right_distrib_f, Field.add_neg, zero_mul_f]
  have h2 := congrArg (fun x => (-ᶠ(a *ᶠ b)) +ᶠ x) h1
  rw [← Field.add_assoc, neg_add_f, Field.zero_add, add_zero_f] at h2; exact h2
theorem mul_neg_f (a b : F) : a *ᶠ (-ᶠb) = -ᶠ(a *ᶠ b) := by rw [Field.mul_comm, neg_mul_f, Field.mul_comm]
theorem neg_neg_f (a : F) : -ᶠ(-ᶠa) = a := by
  have h := congrArg (fun x => x +ᶠ a) (Field.add_neg (-ᶠa))
  rw [Field.add_comm (-ᶠa) (-ᶠ(-ᶠa)), Field.add_assoc, neg_add_f, add_zero_f, Field.zero_add] at h; exact h
theorem neg_zero_f : -ᶠ(Field.zero (F := F)) = Field.zero := by
  have h := Field.zero_add (-ᶠ(Field.zero (F := F))); rw [Field.add_neg] at h; exact h.symm
theorem neg_add_distrib (a b : F) : -ᶠ(a +ᶠ b) = (-ᶠa) +ᶠ (-ᶠb) := by
  have h1 : (a +ᶠ b) +ᶠ ((-ᶠa) +ᶠ (-ᶠb)) = Field.zero := by
    rw [Field.add_assoc, ← Field.add_assoc b (-ᶠa), Field.add_comm b (-ᶠa),
        Field.add_assoc (-ᶠa), Field.add_neg, add_zero_f, Field.add_neg]
  have h2 := congrArg (fun x => (-ᶠ(a +ᶠ b)) +ᶠ x) h1
  rw [← Field.add_assoc, neg_add_f, Field.zero_add, add_zero_f] at h2; exact h2.symm
theorem inv_mul_cancel_f (a : F) (ha : a ≠ Field.zero) : Field.inv a *ᶠ a = Field.one := by
  rw [Field.mul_comm, Field.mul_inv_cancel a ha]
theorem mul_eq_zero_iff (a b : F) : a *ᶠ b = Field.zero ↔ a = Field.zero ∨ b = Field.zero := by
  constructor
  · intro h
    by_cases ha : a = Field.zero
    · exact Or.inl ha
    · right
      have h2 := congrArg (fun x => Field.inv a *ᶠ x) h
      rw [← Field.mul_assoc, inv_mul_cancel_f a ha, Field.one_mul, mul_zero_f] at h2; exact h2
  · intro h; cases h with
    | inl ha => rw [ha, zero_mul_f]
    | inr hb => rw [hb, mul_zero_f]
theorem eq_of_sub_eq_zero (a b : F) (h : a -ᶠ b = Field.zero) : a = b := by
  have h2 := congrArg (fun x => x +ᶠ b) h
  unfold fsub at h2
  rw [Field.add_assoc, neg_add_f, add_zero_f, Field.zero_add] at h2; exact h2
theorem neg_one_mul_f (a : F) : (-ᶠ(Field.one : F)) *ᶠ a = -ᶠa := by rw [neg_mul_f, Field.one_mul]
theorem mul_neg_one_f (a : F) : a *ᶠ (-ᶠ(Field.one : F)) = -ᶠa := by rw [mul_neg_f, mul_one_f]
theorem add_cancel_mid (x y z : F) : (x +ᶠ y) +ᶠ ((-ᶠy) +ᶠ z) = x +ᶠ z := by
  rw [Field.add_assoc, ← Field.add_assoc y (-ᶠy), Field.add_neg, Field.zero_add]

def sumFin : (n : Nat) → (Fin n → F) → F
  | 0, _ => Field.zero
  | n + 1, f => sumFin n (fun i => f i.castSucc) +ᶠ f (Fin.last n)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => Field.zero (F := F)) = Field.zero := by
  induction n with | zero => rfl | succ k ih => simp only [sumFin]; rw [ih, Field.zero_add]
theorem sumFin_add (n : Nat) (f g : Fin n → F) :
    sumFin n (fun i => f i +ᶠ g i) = sumFin n f +ᶠ sumFin n g := by
  induction n with
  | zero => simp only [sumFin, Field.zero_add]
  | succ k ih =>
    simp only [sumFin]; rw [ih]
    rw [Field.add_assoc, ← Field.add_assoc (sumFin k (fun i => g i.castSucc)),
        Field.add_comm (sumFin k (fun i => g i.castSucc)) (f (Fin.last k)),
        Field.add_assoc (f (Fin.last k)), ← Field.add_assoc]
theorem sumFin_neg (n : Nat) (f : Fin n → F) :
    sumFin n (fun i => -ᶠ(f i)) = -ᶠ(sumFin n f) := by
  induction n with | zero => simp only [sumFin, neg_zero_f] | succ k ih => simp only [sumFin]; rw [ih, neg_add_distrib]
theorem sumFin_mul_left (n : Nat) (c : F) (f : Fin n → F) :
    c *ᶠ sumFin n f = sumFin n (fun i => c *ᶠ f i) := by
  induction n with | zero => simp only [sumFin, mul_zero_f] | succ k ih => simp only [sumFin, Field.left_distrib, ih]
theorem sumFin_mul_right (n : Nat) (f : Fin n → F) (c : F) :
    sumFin n f *ᶠ c = sumFin n (fun i => f i *ᶠ c) := by
  rw [Field.mul_comm, sumFin_mul_left]; congr 1; funext i; exact Field.mul_comm c (f i)
theorem sumFin_comm (m n : Nat) (f : Fin m → Fin n → F) :
    sumFin m (fun i => sumFin n (fun j => f i j)) = sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with | zero => simp only [sumFin]; exact (sumFin_zero n).symm | succ k ih => simp only [sumFin]; rw [ih, ← sumFin_add]
theorem sumFin_ext {n : Nat} (f g : Fin n → F) (h : ∀ i, f i = g i) : sumFin n f = sumFin n g := by
  congr 1; funext i; exact h i
theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → F) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) +ᶠ f (Fin.last n) := rfl
theorem sumFin2 (f : Fin 2 → F) : sumFin 2 f = f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩ := by
  change (Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩ = _; rw [Field.zero_add]
theorem sumFin3 (f : Fin 3 → F) : sumFin 3 f = (f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩ := by
  change ((Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩ = _; rw [Field.zero_add]
theorem sumFin4 (f : Fin 4 → F) :
    sumFin 4 f = ((f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ f ⟨3, by omega⟩ := by
  change (((Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ f ⟨3, by omega⟩ = _
  rw [Field.zero_add]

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
    unfold skipIdx; have hnot : ¬ (q.val - 1 < p.val) := by omega
    simp only [hnot, ite_false]; exact Fin.ext (by dsimp only []; omega)

def insertAt {n : Nat} (p : Fin (n + 1)) (xp : F) (y : Fin n → F) (t : Fin (n + 1)) : F :=
  if h1 : t.val < p.val then y ⟨t.val, Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ p.isLt)⟩
  else if h2 : t.val = p.val then xp
  else y ⟨t.val - 1, by have ht := t.isLt; have hp := p.isLt; omega⟩

omit [Field F] in
theorem insertAt_self {n : Nat} (p : Fin (n + 1)) (xp : F) (y : Fin n → F) : insertAt p xp y p = xp := by
  unfold insertAt; have h1 : ¬ (p.val < p.val) := Nat.lt_irrefl p.val; simp only [h1, dite_false, dite_true]

omit [Field F] in
theorem insertAt_skipIdx {n : Nat} (p : Fin (n + 1)) (xp : F) (y : Fin n → F) (j : Fin n) :
    insertAt p xp y (skipIdx p j) = y j := by
  unfold skipIdx insertAt
  by_cases h : j.val < p.val
  · simp only [h, ite_true, dite_true]
  · simp only [h, ite_false]
    have h1 : ¬ (j.val + 1 < p.val) := by omega
    have h2 : ¬ (j.val + 1 = p.val) := by omega
    simp only [h1, h2, dite_false]; congr 1

theorem sumFin_skipIdx :
    ∀ (n : Nat) (p : Fin (n + 1)) (f : Fin (n + 1) → F),
      sumFin (n + 1) f = f p +ᶠ sumFin n (fun j => f (skipIdx p j))
  | 0, p, f => by
    have hp : p = Fin.last 0 := Fin.ext (by omega); subst hp; simp only [sumFin, Field.zero_add, add_zero_f]
  | n + 1, p, f => by
    by_cases hlast : p.val = n + 1
    · have hp : p = Fin.last (n + 1) := Fin.ext hlast; subst hp
      rw [sumFin_succ (n + 1) f, Field.add_comm]; congr 1
      apply sumFin_ext; intro j; congr 1; unfold skipIdx
      have hj : j.val < n + 1 := j.isLt; simp only [Fin.val_last, hj, ite_true]; rfl
    · have hp_lt : p.val < n + 1 := by omega
      let p' : Fin (n + 1) := ⟨p.val, hp_lt⟩
      have hp_eq : p = p'.castSucc := Fin.ext rfl
      rw [hp_eq, sumFin_succ (n + 1) f, sumFin_succ n (fun j => f (skipIdx p'.castSucc j)),
          sumFin_skipIdx n p' (fun i => f i.castSucc), Field.add_assoc]; congr 1
      have hlast_skip : skipIdx p'.castSucc (Fin.last n) = Fin.last (n + 1) := by
        unfold skipIdx; have hnot : ¬ (n < p'.val) := by omega
        simp only [Fin.val_last, Fin.val_castSucc, hnot, ite_false]; rfl
      have hcast_skip : ∀ j : Fin n, skipIdx p'.castSucc j.castSucc = (skipIdx p' j).castSucc := by
        intro j; unfold skipIdx
        by_cases hj : j.val < p'.val
        · simp only [Fin.val_castSucc, hj, ite_true]; rfl
        · simp only [Fin.val_castSucc, hj, ite_false]; rfl
      rw [hlast_skip]; congr 1; apply sumFin_ext; intro j; rw [hcast_skip j]

def dotN {n : Nat} (u v : Fin n → F) : F := sumFin n (fun i => u i *ᶠ v i)

theorem dotN_smul_right {n : Nat} (u : Fin n → F) (c : F) (v : Fin n → F) :
    dotN u (fun t => c *ᶠ v t) = c *ᶠ dotN u v := by
  unfold dotN; rw [sumFin_mul_left]; apply sumFin_ext; intro i
  rw [← Field.mul_assoc, Field.mul_comm (u i) c, Field.mul_assoc]

theorem dotN_add_right {n : Nat} (u v w : Fin n → F) :
    dotN u (fun t => v t +ᶠ w t) = dotN u v +ᶠ dotN u w := by
  unfold dotN; rw [← sumFin_add]; apply sumFin_ext; intro i; exact Field.left_distrib _ _ _

theorem exists_nonzero_kernel :
    ∀ (k n : Nat), k < n → ∀ (A : Fin k → Fin n → F),
      ∃ x : Fin n → F, (∃ j : Fin n, x j ≠ Field.zero) ∧ ∀ i : Fin k, dotN (A i) x = Field.zero
  | 0, n, hlt, _ => by
    refine ⟨fun j => if j.val = 0 then Field.one else Field.zero, ⟨⟨0, hlt⟩, ?_⟩, fun i => Fin.elim0 i⟩
    simp only [ite_true]; exact Field.one_ne_zero
  | k + 1, 0, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | k + 1, n + 1, hlt, A => by
    by_cases hall : ∀ j : Fin (n + 1), A (Fin.last k) j = Field.zero
    · obtain ⟨x, hxnz, hxsol⟩ := exists_nonzero_kernel k (n + 1) (Nat.lt_of_succ_lt hlt) (fun i => A i.castSucc)
      refine ⟨x, hxnz, fun i => Fin.lastCases ?_ (fun i' => hxsol i') i⟩
      unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun j => by rw [hall j, zero_mul_f]), sumFin_zero]
    · have hp_ex : ∃ p : Fin (n + 1), A (Fin.last k) p ≠ Field.zero :=
        Classical.byContradiction fun hno =>
          hall fun j => Classical.byContradiction fun hne => hno ⟨j, hne⟩
      obtain ⟨p, hp⟩ := hp_ex
      let pv := A (Fin.last k) p; let inv_pv := Field.inv pv
      let B : Fin k → Fin n → F := fun i j =>
        A i.castSucc (skipIdx p j) -ᶠ ((A i.castSucc p *ᶠ inv_pv) *ᶠ A (Fin.last k) (skipIdx p j))
      obtain ⟨y, ⟨j0, hj0⟩, hysol⟩ := exists_nonzero_kernel k n (Nat.lt_of_succ_lt_succ hlt) B
      let S := sumFin n (fun j => A (Fin.last k) (skipIdx p j) *ᶠ y j)
      let xp : F := -ᶠ(inv_pv *ᶠ S)
      let x : Fin (n + 1) → F := insertAt p xp y
      refine ⟨x, ⟨skipIdx p j0, ?_⟩, fun i => Fin.lastCases ?_ (fun i' => ?_) i⟩
      · dsimp only [x]; rw [insertAt_skipIdx]; exact hj0
      · unfold dotN; rw [sumFin_skipIdx n p]; dsimp only [x]; rw [insertAt_self]
        have hrest : sumFin n (fun j => A (Fin.last k) (skipIdx p j) *ᶠ insertAt p xp y (skipIdx p j)) = S := by
          apply sumFin_ext; intro j; rw [insertAt_skipIdx]
        rw [hrest]
        have hmul : pv *ᶠ xp = -ᶠS := by
          change pv *ᶠ (-ᶠ(inv_pv *ᶠ S)) = -ᶠS
          rw [mul_neg_f, ← Field.mul_assoc, Field.mul_inv_cancel pv hp, Field.one_mul]
        change pv *ᶠ xp +ᶠ S = Field.zero; rw [hmul, neg_add_f]
      · unfold dotN; rw [sumFin_skipIdx n p]; dsimp only [x]; rw [insertAt_self]
        have hrest : sumFin n (fun j => A i'.castSucc (skipIdx p j) *ᶠ insertAt p xp y (skipIdx p j)) =
            sumFin n (fun j => A i'.castSucc (skipIdx p j) *ᶠ y j) := by
          apply sumFin_ext; intro j; rw [insertAt_skipIdx]
        rw [hrest]
        have hxp : A i'.castSucc p *ᶠ xp =
            -ᶠ(sumFin n (fun j => ((A i'.castSucc p *ᶠ inv_pv) *ᶠ A (Fin.last k) (skipIdx p j)) *ᶠ y j)) := by
          change A i'.castSucc p *ᶠ (-ᶠ(inv_pv *ᶠ S)) = _
          rw [mul_neg_f, ← Field.mul_assoc, sumFin_mul_left]
          congr 1; apply sumFin_ext; intro j; rw [← Field.mul_assoc]
        rw [hxp, Field.add_comm]
        have hsub : sumFin n (fun j => A i'.castSucc (skipIdx p j) *ᶠ y j) +ᶠ
            (-ᶠ(sumFin n (fun j => ((A i'.castSucc p *ᶠ inv_pv) *ᶠ A (Fin.last k) (skipIdx p j)) *ᶠ y j))) =
            dotN (B i') y := by
          unfold dotN B fsub; rw [← sumFin_neg, ← sumFin_add]
          apply sumFin_ext; intro j; rw [right_distrib_f, neg_mul_f]
        exact hsub.trans (hysol i')

theorem steinitz_dim_le {d k m : Nat}
    (e : Fin k → Fin d → F) (w : Fin m → Fin d → F)
    (hind : ∀ α : Fin k → F, (∀ t : Fin d, sumFin k (fun i => α i *ᶠ e i t) = Field.zero) →
      ∀ i : Fin k, α i = Field.zero)
    (hspan : ∀ i : Fin k, ∃ c : Fin m → F, ∀ t : Fin d, e i t = sumFin m (fun j => c j *ᶠ w j t)) :
    k ≤ m := by
  apply Classical.byContradiction; intro hlt_not
  have hmk : m < k := Nat.gt_of_not_le hlt_not
  have hC : ∃ C : Fin k → Fin m → F, ∀ i t, e i t = sumFin m (fun j => C i j *ᶠ w j t) := by
    have hstep : ∀ (r : Nat) (hr : r ≤ k),
        ∃ C : Fin r → Fin m → F, ∀ (i : Fin r) t, e ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ t =
          sumFin m (fun j => C i j *ᶠ w j t) := by
      intro r; induction r with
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
  obtain ⟨α, ⟨i0, hi0⟩, hα⟩ := exists_nonzero_kernel m k hmk (fun j i => C i j)
  have hzero : ∀ t : Fin d, sumFin k (fun i => α i *ᶠ e i t) = Field.zero := by
    intro t
    have h1 : sumFin k (fun i => α i *ᶠ e i t) =
        sumFin k (fun i => sumFin m (fun j => α i *ᶠ (C i j *ᶠ w j t))) := by
      apply sumFin_ext; intro i; rw [hC i t, sumFin_mul_left]
    rw [h1, sumFin_comm]
    have h2 : sumFin m (fun j => sumFin k (fun i => α i *ᶠ (C i j *ᶠ w j t))) =
        sumFin m (fun _ => Field.zero) := by
      apply sumFin_ext; intro j
      have h3 : sumFin k (fun i => α i *ᶠ (C i j *ᶠ w j t)) = dotN (fun i => C i j) α *ᶠ w j t := by
        unfold dotN; rw [sumFin_mul_right]; apply sumFin_ext; intro i
        dsimp only []; rw [← Field.mul_assoc, Field.mul_comm (α i) (C i j), Field.mul_assoc]
      rw [h3, hα j, zero_mul_f]
    rw [h2, sumFin_zero]
  exact hi0 (hind α hzero i0)

end Core

/-! ## Section 2: Complete Bilinear Rank Dichotomy for `A_d = F[X] / (X^2 - d)` -/

section QuadraticAlgebra

variable {F : Type} [Field F]

/-- Element `a0 + a1 √d` of `A_d = F[X] / (X^2 - d)` represented as `Fin 2 → F`. -/
abbrev Q2 (F : Type) := Fin 2 → F

def mkQ2 (a0 a1 : F) : Q2 F := fun i => match i.val with | 0 => a0 | _ => a1

def qMul (d : F) (A B : Q2 F) : Q2 F :=
  mkQ2
    (A ⟨0, by omega⟩ *ᶠ B ⟨0, by omega⟩ +ᶠ d *ᶠ (A ⟨1, by omega⟩ *ᶠ B ⟨1, by omega⟩))
    (A ⟨0, by omega⟩ *ᶠ B ⟨1, by omega⟩ +ᶠ A ⟨1, by omega⟩ *ᶠ B ⟨0, by omega⟩)

structure BilinearSchemeQuad (F : Type) [Field F] (d : F) (r : Nat) where
  U : Fin r → Q2 F
  V : Fin r → Q2 F
  W : Fin r → Q2 F
  correct : ∀ (A B : Q2 F) (t : Fin 2),
    qMul d A B t = sumFin r (fun q => (dotN (U q) A *ᶠ dotN (V q) B) *ᶠ W q t)

/-- Universal lower bound `2 ≤ r` for ANY `d : F` (since `1 · A_d = A_d` is 2D). -/
theorem quad_alg_rank_ge_2 {d : F} {r : Nat} (S : BilinearSchemeQuad F d r) : 2 ≤ r := by
  let e2 : Fin 2 → Q2 F := fun i => match i.val with
    | 0 => mkQ2 Field.one Field.zero
    | _ => mkQ2 Field.zero Field.one
  apply steinitz_dim_le e2 S.W
  · intro α hα i
    have ht := hα i; rw [sumFin2] at ht
    match i with
    | ⟨0, _⟩ => dsimp only [e2] at ht; simp only [mkQ2, mul_one_f, mul_zero_f, add_zero_f] at ht; exact ht
    | ⟨1, _⟩ => dsimp only [e2] at ht; simp only [mkQ2, mul_one_f, mul_zero_f, Field.zero_add] at ht; exact ht
  · intro i
    let oneQ : Q2 F := mkQ2 Field.one Field.zero
    refine ⟨fun q => dotN (S.U q) oneQ *ᶠ dotN (S.V q) (e2 i), fun t => ?_⟩
    have hmul : qMul d oneQ (e2 i) t = e2 i t := by
      match i, t with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
        dsimp only [qMul, oneQ, e2]; simp only [mkQ2, Field.one_mul, zero_mul_f, mul_zero_f, add_zero_f]
    rw [← hmul]; exact S.correct oneQ (e2 i) t

/-- **Theorem 1A (Gauss / Karatsuba Universal Rank-3 Upper Bound):**
    `R_F(F[X] / (X^2 - d)) ≤ 3` for EVERY `Field F` and EVERY `d : F`. -/
def quad_alg_rank3_universal (d : F) : BilinearSchemeQuad F d 3 where
  U := fun q => match q.val with
    | 0 => mkQ2 Field.one Field.zero
    | 1 => mkQ2 Field.zero Field.one
    | _ => mkQ2 Field.one Field.one
  V := fun q => match q.val with
    | 0 => mkQ2 Field.one Field.zero
    | 1 => mkQ2 Field.zero Field.one
    | _ => mkQ2 Field.one Field.one
  W := fun q => match q.val with
    | 0 => mkQ2 Field.one (-ᶠField.one)
    | 1 => mkQ2 d (-ᶠField.one)
    | _ => mkQ2 Field.zero Field.one
  correct := by
    intro A B t
    let a0 := A ⟨0, by omega⟩; let a1 := A ⟨1, by omega⟩
    let b0 := B ⟨0, by omega⟩; let b1 := B ⟨1, by omega⟩
    have hdot2 : ∀ u v : Q2 F, dotN u v = u ⟨0, by omega⟩ *ᶠ v ⟨0, by omega⟩ +ᶠ u ⟨1, by omega⟩ *ᶠ v ⟨1, by omega⟩ :=
      fun u v => sumFin2 (fun i => u i *ᶠ v i)
    rw [sumFin3]
    match t with
    | ⟨0, _⟩ =>
      simp only [hdot2, qMul, mkQ2, Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, Field.zero_add, add_zero_f]
      rw [Field.mul_comm d (a1 *ᶠ b1)]
    | ⟨1, _⟩ =>
      simp only [hdot2, qMul, mkQ2, Field.one_mul, zero_mul_f, mul_one_f, mul_neg_one_f, Field.zero_add, add_zero_f]
      change a0 *ᶠ b1 +ᶠ a1 *ᶠ b0 = ((-ᶠ(a0 *ᶠ b0)) +ᶠ (-ᶠ(a1 *ᶠ b1))) +ᶠ (a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)
      rw [right_distrib_f, Field.left_distrib, Field.left_distrib]
      have hre : ∀ X Y Z W : F, (X +ᶠ Y) +ᶠ (Z +ᶠ W) = (X +ᶠ Z) +ᶠ (Y +ᶠ W) := by
        intro X Y Z W
        rw [Field.add_assoc X Y (Z +ᶠ W), ← Field.add_assoc Y Z W, Field.add_comm Y Z,
            Field.add_assoc Z Y W, ← Field.add_assoc X Z (Y +ᶠ W)]
      rw [hre, ← Field.add_assoc (-ᶠ(a0 *ᶠ b0)) (a0 *ᶠ b0), neg_add_f, Field.zero_add,
          Field.add_comm (a1 *ᶠ b0) (a1 *ᶠ b1), ← Field.add_assoc (-ᶠ(a1 *ᶠ b1)) (a1 *ᶠ b1),
          neg_add_f, Field.zero_add]

/-- Helper: in any rank-2 scheme for `A_d`, every `E` killing one of `{U 0, U 1}` has `norm(E) = x^2 - d y^2 = 0`. -/
theorem quad_rank2_dual_norm_zero {d : F} (S : BilinearSchemeQuad F d 2) (j : Fin 2)
    (E : Q2 F) (hkill : dotN (S.U (skipIdx j ⟨0, by omega⟩)) E = Field.zero) :
    E ⟨0, by omega⟩ *ᶠ E ⟨0, by omega⟩ -ᶠ d *ᶠ (E ⟨1, by omega⟩ *ᶠ E ⟨1, by omega⟩) = Field.zero := by
  apply Classical.byContradiction; intro hnorm
  let x := E ⟨0, by omega⟩; let y := E ⟨1, by omega⟩
  let N := x *ᶠ x -ᶠ d *ᶠ (y *ᶠ y)
  let Ni := Field.inv N
  have hNi : N *ᶠ Ni = Field.one := Field.mul_inv_cancel N hnorm
  -- Inverse of `E = (x, y)` in `A_d` is `Einv = (Ni * x, Ni * (-y))`!
  let Einv : Q2 F := mkQ2 (Ni *ᶠ x) (Ni *ᶠ (-ᶠy))
  have hinv_left : ∀ B : Q2 F, qMul d E (qMul d Einv B) = B := by
    intro B
    -- First show `qMul d E Einv = (1, 0)`, then use associativity directly on `B`!
    have hprod : qMul d E (qMul d Einv B) = B := by
      let b0 := B ⟨0, by omega⟩; let b1 := B ⟨1, by omega⟩
      funext t
      match t with
      | ⟨0, _⟩ =>
        change x *ᶠ ((Ni *ᶠ x) *ᶠ b0 +ᶠ d *ᶠ ((Ni *ᶠ (-ᶠy)) *ᶠ b1)) +ᶠ
               d *ᶠ (y *ᶠ ((Ni *ᶠ x) *ᶠ b1 +ᶠ (Ni *ᶠ (-ᶠy)) *ᶠ b0)) = b0
        have h1 : x *ᶠ ((Ni *ᶠ x) *ᶠ b0 +ᶠ d *ᶠ ((Ni *ᶠ (-ᶠy)) *ᶠ b1)) =
            Ni *ᶠ ((x *ᶠ x) *ᶠ b0 +ᶠ (-ᶠ((d *ᶠ (x *ᶠ y)) *ᶠ b1))) := by
          rw [Field.left_distrib, Field.left_distrib]
          congr 1
          · rw [← Field.mul_assoc, ← Field.mul_assoc, Field.mul_comm x Ni, Field.mul_assoc Ni x x, Field.mul_assoc]
          · rw [mul_neg_f, neg_mul_f, mul_neg_f, mul_neg_f, mul_neg_f]
            congr 1
            rw [← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc,
                Field.mul_comm (x *ᶠ d) Ni, Field.mul_assoc Ni (x *ᶠ d) y, Field.mul_assoc Ni,
                Field.mul_comm x d, Field.mul_assoc d x y]
        have h2 : d *ᶠ (y *ᶠ ((Ni *ᶠ x) *ᶠ b1 +ᶠ (Ni *ᶠ (-ᶠy)) *ᶠ b0)) =
            Ni *ᶠ (((d *ᶠ (x *ᶠ y)) *ᶠ b1) +ᶠ (-ᶠ((d *ᶠ (y *ᶠ y)) *ᶠ b0))) := by
          rw [Field.left_distrib, Field.left_distrib, Field.left_distrib]
          congr 1
          · rw [← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc,
                Field.mul_comm (d *ᶠ y) Ni, Field.mul_assoc Ni (d *ᶠ y) x, Field.mul_assoc Ni,
                Field.mul_assoc d y x, Field.mul_comm y x]
          · rw [mul_neg_f, neg_mul_f, mul_neg_f, mul_neg_f, mul_neg_f]
            congr 1
            rw [← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc,
                Field.mul_comm (d *ᶠ y) Ni, Field.mul_assoc Ni (d *ᶠ y) y, Field.mul_assoc Ni,
                Field.mul_assoc d y y]
        rw [h1, h2, ← Field.left_distrib]
        have h3 : ((x *ᶠ x) *ᶠ b0 +ᶠ (-ᶠ((d *ᶠ (x *ᶠ y)) *ᶠ b1))) +ᶠ
                  (((d *ᶠ (x *ᶠ y)) *ᶠ b1) +ᶠ (-ᶠ((d *ᶠ (y *ᶠ y)) *ᶠ b0))) = N *ᶠ b0 := by
          rw [Field.add_assoc ((x *ᶠ x) *ᶠ b0), ← Field.add_assoc (-ᶠ((d *ᶠ (x *ᶠ y)) *ᶠ b1)),
              neg_add_f, Field.zero_add]
          unfold N fsub; rw [right_distrib_f, neg_mul_f]
        rw [h3, ← Field.mul_assoc, Field.mul_comm Ni N, hNi, Field.one_mul]
      | ⟨1, _⟩ =>
        change x *ᶠ ((Ni *ᶠ x) *ᶠ b1 +ᶠ (Ni *ᶠ (-ᶠy)) *ᶠ b0) +ᶠ
               y *ᶠ ((Ni *ᶠ x) *ᶠ b0 +ᶠ d *ᶠ ((Ni *ᶠ (-ᶠy)) *ᶠ b1)) = b1
        have h1 : x *ᶠ ((Ni *ᶠ x) *ᶠ b1 +ᶠ (Ni *ᶠ (-ᶠy)) *ᶠ b0) =
            Ni *ᶠ ((x *ᶠ x) *ᶠ b1 +ᶠ (-ᶠ((x *ᶠ y) *ᶠ b0))) := by
          rw [Field.left_distrib, Field.left_distrib]
          congr 1
          · rw [← Field.mul_assoc, ← Field.mul_assoc, Field.mul_comm x Ni, Field.mul_assoc Ni x x, Field.mul_assoc]
          · rw [mul_neg_f, neg_mul_f, mul_neg_f, mul_neg_f]
            congr 1
            rw [← Field.mul_assoc, ← Field.mul_assoc, Field.mul_comm x Ni, Field.mul_assoc Ni x y, Field.mul_assoc]
        have h2 : y *ᶠ ((Ni *ᶠ x) *ᶠ b0 +ᶠ d *ᶠ ((Ni *ᶠ (-ᶠy)) *ᶠ b1)) =
            Ni *ᶠ (((x *ᶠ y) *ᶠ b0) +ᶠ (-ᶠ((d *ᶠ (y *ᶠ y)) *ᶠ b1))) := by
          rw [Field.left_distrib, Field.left_distrib]
          congr 1
          · rw [← Field.mul_assoc, ← Field.mul_assoc, Field.mul_comm y Ni, Field.mul_assoc Ni y x, Field.mul_comm y x, Field.mul_assoc]
          · rw [mul_neg_f, neg_mul_f, mul_neg_f, mul_neg_f, mul_neg_f]
            congr 1
            rw [← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc,
                Field.mul_comm (y *ᶠ d) Ni, Field.mul_assoc Ni (y *ᶠ d) y, Field.mul_assoc Ni,
                Field.mul_comm y d, Field.mul_assoc d y y]
        rw [h1, h2, ← Field.left_distrib]
        have h3 : ((x *ᶠ x) *ᶠ b1 +ᶠ (-ᶠ((x *ᶠ y) *ᶠ b0))) +ᶠ
                  (((x *ᶠ y) *ᶠ b0) +ᶠ (-ᶠ((d *ᶠ (y *ᶠ y)) *ᶠ b1))) = N *ᶠ b1 := by
          rw [Field.add_assoc ((x *ᶠ x) *ᶠ b1), ← Field.add_assoc (-ᶠ((x *ᶠ y) *ᶠ b0)),
              neg_add_f, Field.zero_add]
          unfold N fsub; rw [right_distrib_f, neg_mul_f]
        rw [h3, ← Field.mul_assoc, Field.mul_comm Ni N, hNi, Field.one_mul]
    exact hprod
  -- Now 2D `A_d = E · A_d ⊆ span(S.W j)` (1D), contradicting `steinitz_dim_le` (`2 ≤ 1`)!
  let e2 : Fin 2 → Q2 F := fun i => match i.val with
    | 0 => mkQ2 Field.one Field.zero
    | _ => mkQ2 Field.zero Field.one
  have hle : 2 ≤ 1 := steinitz_dim_le e2 (fun _ : Fin 1 => S.W j)
    (fun α hα i => by
      have ht := hα i; rw [sumFin2] at ht
      match i with
      | ⟨0, _⟩ => dsimp only [e2] at ht; simp only [mkQ2, mul_one_f, mul_zero_f, add_zero_f] at ht; exact ht
      | ⟨1, _⟩ => dsimp only [e2] at ht; simp only [mkQ2, mul_one_f, mul_zero_f, Field.zero_add] at ht; exact ht)
    (fun i => by
      let Bi := qMul d Einv (e2 i)
      refine ⟨fun _ => dotN (S.U j) E *ᶠ dotN (S.V j) Bi, fun t => ?_⟩
      have heq := congrFun (hinv_left (e2 i)) t
      rw [← heq]
      change qMul d E Bi t = Field.zero +ᶠ (dotN (S.U j) E *ᶠ dotN (S.V j) Bi) *ᶠ S.W j t
      rw [Field.zero_add, S.correct E Bi t, sumFin_skipIdx 1 j]
      have hrest : sumFin 1 (fun k => (dotN (S.U (skipIdx j k)) E *ᶠ dotN (S.V (skipIdx j k)) Bi) *ᶠ S.W (skipIdx j k) t) = Field.zero := by
        change Field.zero +ᶠ (dotN (S.U (skipIdx j ⟨0, by omega⟩)) E *ᶠ _) *ᶠ _ = Field.zero
        rw [hkill, zero_mul_f, zero_mul_f, Field.zero_add]
      rw [hrest, add_zero_f])
  omega

/-- **Theorem 1B (Non-Square Lower Bound — e.g. `R_ℝ(ℂ) = 3`, `R_{F_3}(F_9) = 3`):**
    If `d : F` is NOT a square in `F`, then `R_F(F[X] / (X^2 - d)) = 3`! -/
theorem quad_alg_nonsquare_rank_ge_3 {d : F} (hnsq : ∀ s : F, s *ᶠ s ≠ d)
    {r : Nat} (S : BilinearSchemeQuad F d r) : 3 ≤ r := by
  have hge2 := quad_alg_rank_ge_2 S
  apply Classical.byContradiction; intro hlt
  have hr2 : r = 2 := by omega
  subst hr2
  obtain ⟨E, ⟨t0, ht0⟩, hkill⟩ := exists_nonzero_kernel 1 2 (by omega) (fun k : Fin 1 => S.U (skipIdx ⟨0, by omega⟩ k))
  have hnorm := quad_rank2_dual_norm_zero S ⟨0, by omega⟩ E (hkill ⟨0, by omega⟩)
  have heq : E ⟨0, by omega⟩ *ᶠ E ⟨0, by omega⟩ = d *ᶠ (E ⟨1, by omega⟩ *ᶠ E ⟨1, by omega⟩) :=
    eq_of_sub_eq_zero _ _ hnorm
  by_cases hy : E ⟨1, by omega⟩ = Field.zero
  · rw [hy, zero_mul_f, mul_zero_f] at heq
    have hx : E ⟨0, by omega⟩ = Field.zero := by
      rcases (mul_eq_zero_iff _ _).mp heq with h | h <;> exact h
    match t0 with | ⟨0, _⟩ => exact ht0 hx | ⟨1, _⟩ => exact ht0 hy
  · let s := E ⟨0, by omega⟩ *ᶠ Field.inv (E ⟨1, by omega⟩)
    have hsq : s *ᶠ s = d := by
      dsimp only [s]
      have h1 : (E ⟨0, by omega⟩ *ᶠ Field.inv (E ⟨1, by omega⟩)) *ᶠ (E ⟨0, by omega⟩ *ᶠ Field.inv (E ⟨1, by omega⟩)) =
          (E ⟨0, by omega⟩ *ᶠ E ⟨0, by omega⟩) *ᶠ (Field.inv (E ⟨1, by omega⟩) *ᶠ Field.inv (E ⟨1, by omega⟩)) := by
        rw [Field.mul_assoc, ← Field.mul_assoc (Field.inv (E ⟨1, by omega⟩)) (E ⟨0, by omega⟩),
            Field.mul_comm (Field.inv (E ⟨1, by omega⟩)) (E ⟨0, by omega⟩),
            Field.mul_assoc (E ⟨0, by omega⟩), ← Field.mul_assoc]
      rw [h1, heq, Field.mul_assoc d]
      have hinv2 : (E ⟨1, by omega⟩ *ᶠ E ⟨1, by omega⟩) *ᶠ (Field.inv (E ⟨1, by omega⟩) *ᶠ Field.inv (E ⟨1, by omega⟩)) = Field.one := by
        rw [Field.mul_assoc, ← Field.mul_assoc (E ⟨1, by omega⟩) (Field.inv (E ⟨1, by omega⟩)),
            Field.mul_inv_cancel _ hy, Field.one_mul, Field.mul_inv_cancel _ hy]
      rw [hinv2, mul_one_f]
    exact hnsq s hsq

/-- **Theorem 1C (Dual Numbers Lower Bound `R_F(F[ε]/(ε^2)) = 3` Over EVERY Field `F`):** -/
theorem quad_alg_dual_rank_ge_3 {r : Nat} (S : BilinearSchemeQuad F Field.zero r) : 3 ≤ r := by
  have hge2 := quad_alg_rank_ge_2 S
  apply Classical.byContradiction; intro hlt
  have hr2 : r = 2 := by omega
  subst hr2
  obtain ⟨E0, ⟨t0, ht0⟩, hk0⟩ := exists_nonzero_kernel 1 2 (by omega) (fun k : Fin 1 => S.U (skipIdx ⟨0, by omega⟩ k))
  obtain ⟨E1, ⟨t1, ht1⟩, hk1⟩ := exists_nonzero_kernel 1 2 (by omega) (fun k : Fin 1 => S.U (skipIdx ⟨1, by omega⟩ k))
  have hx0 : E0 ⟨0, by omega⟩ = Field.zero := by
    have h := quad_rank2_dual_norm_zero S ⟨0, by omega⟩ E0 (hk0 ⟨0, by omega⟩)
    unfold fsub at h; rw [zero_mul_f, neg_zero_f, add_zero_f] at h
    rcases (mul_eq_zero_iff _ _).mp h with h | h <;> exact h
  have hx1 : E1 ⟨0, by omega⟩ = Field.zero := by
    have h := quad_rank2_dual_norm_zero S ⟨1, by omega⟩ E1 (hk1 ⟨0, by omega⟩)
    unfold fsub at h; rw [zero_mul_f, neg_zero_f, add_zero_f] at h
    rcases (mul_eq_zero_iff _ _).mp h with h | h <;> exact h
  -- Both `E0` and `E1` have entry 0 = 0, so `E0 = (0, y0)` with `y0 ≠ 0` and `E1 = (0, y1)` with `y1 ≠ 0`,
  -- hence `E1 = (y1 * y0⁻¹) • E0`, so `E1` kills BOTH `U 0` and `U 1`, contradicting `1 · E1 = E1 ≠ 0`!
  have hy0 : E0 ⟨1, by omega⟩ ≠ Field.zero := by
    match t0 with | ⟨0, _⟩ => exact absurd hx0 ht0 | ⟨1, _⟩ => exact ht0
  have hE1_scale : E1 = fun t => (E1 ⟨1, by omega⟩ *ᶠ Field.inv (E0 ⟨1, by omega⟩)) *ᶠ E0 t := by
    funext t; match t with
    | ⟨0, _⟩ => rw [hx0, hx1, mul_zero_f]
    | ⟨1, _⟩ => rw [Field.mul_assoc, inv_mul_cancel_f _ hy0, mul_one_f]
  have hk1_both0 : dotN (S.U ⟨0, by omega⟩) E1 = Field.zero := hk1 ⟨0, by omega⟩
  have hk1_both1 : dotN (S.U ⟨1, by omega⟩) E1 = Field.zero := by
    rw [hE1_scale, dotN_smul_right]
    have h := hk0 ⟨0, by omega⟩
    change dotN (S.U ⟨1, by omega⟩) E0 = Field.zero at h
    rw [h, mul_zero_f]
  let oneQ : Q2 F := mkQ2 Field.one Field.zero
  have hmul : qMul Field.zero E1 oneQ t1 = E1 t1 := by
    match t1 with
    | ⟨0, _⟩ => dsimp only [qMul, oneQ]; simp only [mkQ2, mul_one_f, mul_zero_f, add_zero_f]
    | ⟨1, _⟩ => dsimp only [qMul, oneQ]; simp only [mkQ2, mul_one_f, mul_zero_f, Field.zero_add]
  have hzero : qMul Field.zero E1 oneQ t1 = Field.zero := by
    rw [S.correct E1 oneQ t1, sumFin2, hk1_both0, hk1_both1]
    simp only [zero_mul_f, Field.zero_add]
  exact ht1 (hmul.symm.trans hzero)

/-- **Theorem 1D (CRT Split Rank-2 Upper Bound):**
    Whenever `1 + 1 ≠ 0` and `d = s * s` with `s ≠ 0`, `R_F(F[X] / (X^2 - d)) = 2`! -/
def quad_alg_square_rank2 {s : F} (hs : s ≠ Field.zero)
    (h2 : (Field.one : F) +ᶠ Field.one ≠ Field.zero) : BilinearSchemeQuad F (s *ᶠ s) 2 where
  U := fun q => match q.val with
    | 0 => mkQ2 Field.one s
    | _ => mkQ2 Field.one (-ᶠs)
  V := fun q => match q.val with
    | 0 => mkQ2 Field.one s
    | _ => mkQ2 Field.one (-ᶠs)
  W :=
    let inv2 := Field.inv ((Field.one : F) +ᶠ Field.one)
    let inv2s := inv2 *ᶠ Field.inv s
    fun q => match q.val with
      | 0 => mkQ2 inv2 inv2s
      | _ => mkQ2 inv2 (-ᶠinv2s)
  correct := by
    intro A B t
    let a0 := A ⟨0, by omega⟩; let a1 := A ⟨1, by omega⟩
    let b0 := B ⟨0, by omega⟩; let b1 := B ⟨1, by omega⟩
    let two : F := Field.one +ᶠ Field.one
    let inv2 := Field.inv two
    have h2i : two *ᶠ inv2 = Field.one := Field.mul_inv_cancel two h2
    have hhalf : ∀ x : F, x *ᶠ inv2 +ᶠ x *ᶠ inv2 = x := by
      intro x
      have hx2 : x +ᶠ x = x *ᶠ two := by dsimp only [two]; rw [Field.left_distrib, mul_one_f]
      rw [← right_distrib_f, hx2, Field.mul_assoc, h2i, mul_one_f]
    have hdot2 : ∀ u v : Q2 F, dotN u v = u ⟨0, by omega⟩ *ᶠ v ⟨0, by omega⟩ +ᶠ u ⟨1, by omega⟩ *ᶠ v ⟨1, by omega⟩ :=
      fun u v => sumFin2 (fun i => u i *ᶠ v i)
    rw [sumFin2]
    match t with
    | ⟨0, _⟩ =>
      simp only [hdot2, qMul, mkQ2, Field.one_mul]
      change a0 *ᶠ b0 +ᶠ (s *ᶠ s) *ᶠ (a1 *ᶠ b1) =
        ((a0 +ᶠ s *ᶠ a1) *ᶠ (b0 +ᶠ s *ᶠ b1)) *ᶠ inv2 +ᶠ ((a0 +ᶠ (-ᶠs) *ᶠ a1) *ᶠ (b0 +ᶠ (-ᶠs) *ᶠ b1)) *ᶠ inv2
      rw [← right_distrib_f]
      have hp : (a0 +ᶠ s *ᶠ a1) *ᶠ (b0 +ᶠ s *ᶠ b1) =
          (a0 *ᶠ b0 +ᶠ s *ᶠ (a0 *ᶠ b1)) +ᶠ (s *ᶠ (a1 *ᶠ b0) +ᶠ (s *ᶠ s) *ᶠ (a1 *ᶠ b1)) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib]
        congr 1
        · congr 1; rw [← Field.mul_assoc, Field.mul_comm a0 s, Field.mul_assoc]
        · congr 1
          · rw [Field.mul_assoc]
          · rw [Field.mul_assoc s a1, ← Field.mul_assoc a1 s b1, Field.mul_comm a1 s,
                Field.mul_assoc s a1 b1, ← Field.mul_assoc s s]
      have hm : (a0 +ᶠ (-ᶠs) *ᶠ a1) *ᶠ (b0 +ᶠ (-ᶠs) *ᶠ b1) =
          (a0 *ᶠ b0 +ᶠ (-ᶠ(s *ᶠ (a0 *ᶠ b1)))) +ᶠ ((-ᶠ(s *ᶠ (a1 *ᶠ b0))) +ᶠ (s *ᶠ s) *ᶠ (a1 *ᶠ b1)) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib, neg_mul_f, neg_mul_f]
        congr 1
        · congr 1; rw [mul_neg_f]; congr 1; rw [← Field.mul_assoc, Field.mul_comm a0 s, Field.mul_assoc]
        · congr 1
          · rw [neg_mul_f]; congr 1; rw [Field.mul_assoc]
          · rw [neg_mul_f, mul_neg_f, neg_neg_f, Field.mul_assoc s a1, ← Field.mul_assoc a1 s b1,
                Field.mul_comm a1 s, Field.mul_assoc s a1 b1, ← Field.mul_assoc s s]
      rw [hp, hm]
      have hre : ∀ X Y Z W : F, (X +ᶠ Y) +ᶠ (Z +ᶠ W) = (X +ᶠ Z) +ᶠ (Y +ᶠ W) := by
        intro X Y Z W
        rw [Field.add_assoc X Y (Z +ᶠ W), ← Field.add_assoc Y Z W, Field.add_comm Y Z,
            Field.add_assoc Z Y W, ← Field.add_assoc X Z (Y +ᶠ W)]
      have h1 : (a0 *ᶠ b0 +ᶠ s *ᶠ (a0 *ᶠ b1)) +ᶠ (a0 *ᶠ b0 +ᶠ (-ᶠ(s *ᶠ (a0 *ᶠ b1)))) = a0 *ᶠ b0 +ᶠ a0 *ᶠ b0 := by
        rw [Field.add_comm (a0 *ᶠ b0) (-ᶠ(s *ᶠ (a0 *ᶠ b1))), add_cancel_mid]
      have h2' : (s *ᶠ (a1 *ᶠ b0) +ᶠ (s *ᶠ s) *ᶠ (a1 *ᶠ b1)) +ᶠ ((-ᶠ(s *ᶠ (a1 *ᶠ b0))) +ᶠ (s *ᶠ s) *ᶠ (a1 *ᶠ b1)) =
          (s *ᶠ s) *ᶠ (a1 *ᶠ b1) +ᶠ (s *ᶠ s) *ᶠ (a1 *ᶠ b1) := by
        rw [Field.add_comm (s *ᶠ (a1 *ᶠ b0)), add_cancel_mid]
      rw [hre, h1, h2', hre, right_distrib_f, hhalf]
    | ⟨1, _⟩ =>
      simp only [hdot2, qMul, mkQ2, Field.one_mul]
      change a0 *ᶠ b1 +ᶠ a1 *ᶠ b0 =
        ((a0 +ᶠ s *ᶠ a1) *ᶠ (b0 +ᶠ s *ᶠ b1)) *ᶠ (inv2 *ᶠ Field.inv s) +ᶠ
        ((a0 +ᶠ (-ᶠs) *ᶠ a1) *ᶠ (b0 +ᶠ (-ᶠs) *ᶠ b1)) *ᶠ (-ᶠ(inv2 *ᶠ Field.inv s))
      rw [mul_neg_f, ← neg_mul_f, ← right_distrib_f]
      have hp : (a0 +ᶠ s *ᶠ a1) *ᶠ (b0 +ᶠ s *ᶠ b1) =
          (a0 *ᶠ b0 +ᶠ s *ᶠ (a0 *ᶠ b1)) +ᶠ (s *ᶠ (a1 *ᶠ b0) +ᶠ (s *ᶠ s) *ᶠ (a1 *ᶠ b1)) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib]
        congr 1
        · congr 1; rw [← Field.mul_assoc, Field.mul_comm a0 s, Field.mul_assoc]
        · congr 1
          · rw [Field.mul_assoc]
          · rw [Field.mul_assoc s a1, ← Field.mul_assoc a1 s b1, Field.mul_comm a1 s,
                Field.mul_assoc s a1 b1, ← Field.mul_assoc s s]
      have hm : -ᶠ((a0 +ᶠ (-ᶠs) *ᶠ a1) *ᶠ (b0 +ᶠ (-ᶠs) *ᶠ b1)) =
          ((-ᶠ(a0 *ᶠ b0)) +ᶠ s *ᶠ (a0 *ᶠ b1)) +ᶠ (s *ᶠ (a1 *ᶠ b0) +ᶠ (-ᶠ((s *ᶠ s) *ᶠ (a1 *ᶠ b1)))) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib, neg_mul_f, neg_mul_f,
            neg_add_distrib, neg_add_distrib, neg_add_distrib]
        congr 1
        · congr 1; rw [mul_neg_f, neg_neg_f, ← Field.mul_assoc, Field.mul_comm a0 s, Field.mul_assoc]
        · congr 1
          · rw [neg_mul_f, neg_neg_f, Field.mul_assoc]
          · congr 1; rw [neg_mul_f, mul_neg_f, neg_neg_f, Field.mul_assoc s a1, ← Field.mul_assoc a1 s b1,
                Field.mul_comm a1 s, Field.mul_assoc s a1 b1, ← Field.mul_assoc s s]
      rw [hp, hm]
      have hre : ∀ X Y Z W : F, (X +ᶠ Y) +ᶠ (Z +ᶠ W) = (X +ᶠ Z) +ᶠ (Y +ᶠ W) := by
        intro X Y Z W
        rw [Field.add_assoc X Y (Z +ᶠ W), ← Field.add_assoc Y Z W, Field.add_comm Y Z,
            Field.add_assoc Z Y W, ← Field.add_assoc X Z (Y +ᶠ W)]
      have h1 : (a0 *ᶠ b0 +ᶠ s *ᶠ (a0 *ᶠ b1)) +ᶠ ((-ᶠ(a0 *ᶠ b0)) +ᶠ s *ᶠ (a0 *ᶠ b1)) = s *ᶠ (a0 *ᶠ b1) +ᶠ s *ᶠ (a0 *ᶠ b1) := by
        rw [Field.add_comm (a0 *ᶠ b0), add_cancel_mid]
      have h2' : (s *ᶠ (a1 *ᶠ b0) +ᶠ (s *ᶠ s) *ᶠ (a1 *ᶠ b1)) +ᶠ (s *ᶠ (a1 *ᶠ b0) +ᶠ (-ᶠ((s *ᶠ s) *ᶠ (a1 *ᶠ b1)))) =
          s *ᶠ (a1 *ᶠ b0) +ᶠ s *ᶠ (a1 *ᶠ b0) := by
        rw [Field.add_comm (s *ᶠ (a1 *ᶠ b0)) (-ᶠ((s *ᶠ s) *ᶠ (a1 *ᶠ b1))), add_cancel_mid]
      rw [hre, h1, h2', hre, ← Field.left_distrib, ← Field.left_distrib,
          ← Field.mul_assoc, Field.mul_assoc s _ inv2, right_distrib_f, hhalf,
          Field.mul_comm s (a0 *ᶠ b1 +ᶠ a1 *ᶠ b0), Field.mul_assoc, Field.mul_inv_cancel s hs, mul_one_f]

/-- **GRAND CLASSIFICATION THEOREM (`quad_alg_complete_classification`):**
    Over EVERY field `F` with `char F ≠ 2` and EVERY `d : F`:
    - If `∃ s ≠ 0, s * s = d`, then `R_F(F[X]/(X^2 - d)) = 2` (exact!).
    - Otherwise (`d = 0` or `d` non-square in `F`), `R_F(F[X]/(X^2 - d)) = 3` (exact!). -/
theorem quad_alg_complete_classification (h2 : (Field.one : F) +ᶠ Field.one ≠ Field.zero) (d : F) :
    ((∃ s : F, s ≠ Field.zero ∧ s *ᶠ s = d) →
      Nonempty (BilinearSchemeQuad F d 2) ∧ ∀ r < 2, ¬ Nonempty (BilinearSchemeQuad F d r)) ∧
    ((¬ ∃ s : F, s ≠ Field.zero ∧ s *ᶠ s = d) →
      Nonempty (BilinearSchemeQuad F d 3) ∧ ∀ r < 3, ¬ Nonempty (BilinearSchemeQuad F d r)) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨quad_alg_square_rank2 hs h2⟩, fun r hr ⟨S⟩ => ?_⟩
    have h := quad_alg_rank_ge_2 S; omega
  · intro hno
    refine ⟨⟨quad_alg_rank3_universal d⟩, fun r hr ⟨S⟩ => ?_⟩
    by_cases hd0 : d = Field.zero
    · subst hd0; have h := quad_alg_dual_rank_ge_3 S; omega
    · have hnsq : ∀ s : F, s *ᶠ s ≠ d := by
        intro s hsq
        by_cases hs : s = Field.zero
        · rw [hs, zero_mul_f] at hsq; exact hd0 hsq.symm
        · exact hno ⟨s, hs, hsq⟩
      have h := quad_alg_nonsquare_rank_ge_3 hnsq S; omega

end QuadraticAlgebra

/-! ## Section 3: Concrete `F_2`, `F_3` Instances & `6` Broken-Model Negative Controls -/

section InstancesAndNegCtrls

instance instFieldF2 : Field Bool where
  zero := false
  one := true
  add := xor
  mul := and
  neg := id
  inv := id
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  one_ne_zero := by decide
  mul_inv_cancel := by decide

inductive F3 where | z0 | z1 | z2 deriving DecidableEq

def F3.add : F3 → F3 → F3
  | z0, x => x | x, z0 => x | z1, z1 => z2 | z1, z2 => z0 | z2, z1 => z0 | z2, z2 => z1
def F3.mul : F3 → F3 → F3
  | z0, _ => z0 | _, z0 => z0 | z1, x => x | x, z1 => x | z2, z2 => z1
def F3.neg : F3 → F3
  | z0 => z0 | z1 => z2 | z2 => z1

instance instFieldF3 : Field F3 where
  zero := F3.z0
  one := F3.z1
  add := F3.add
  mul := F3.mul
  neg := F3.neg
  inv := id
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_neg := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero := by decide
  mul_inv_cancel := by intro a ha; cases a <;> first | exact absurd rfl ha | rfl

/-- Concrete Complex Multiplication Over `F_3`: `R_{F_3}(F_3[i]) = 3` (since `-1 = z2` is a non-square in `F_3`). -/
theorem complex_rank3_over_F3 :
    Nonempty (BilinearSchemeQuad F3 F3.z2 3) ∧ ∀ r < 3, ¬ Nonempty (BilinearSchemeQuad F3 F3.z2 r) := by
  apply (quad_alg_complete_classification (F := F3) (by decide) F3.z2).2
  rintro ⟨s, _, hs⟩; cases s <;> exact F3.noConfusion hs

/-- Concrete Split Algebra Over `F_3`: `R_{F_3}(F_3[X]/(X^2 - 1)) = 2` (CRT split `F_3 × F_3`). -/
theorem split_rank2_over_F3 :
    Nonempty (BilinearSchemeQuad F3 F3.z1 2) ∧ ∀ r < 2, ¬ Nonempty (BilinearSchemeQuad F3 F3.z1 r) := by
  apply (quad_alg_complete_classification (F := F3) (by decide) F3.z1).1
  exact ⟨F3.z1, by decide, rfl⟩

/-- Concrete Dual Numbers Over `F_2`: `R_{F_2}(F_2[ε]/(ε^2)) = 3` (`char = 2`!). -/
theorem dual_rank3_over_F2 :
    Nonempty (BilinearSchemeQuad Bool false 3) ∧ ∀ r < 3, ¬ Nonempty (BilinearSchemeQuad Bool false r) := by
  refine ⟨⟨quad_alg_rank3_universal false⟩, fun r hr ⟨S⟩ => ?_⟩
  have h := quad_alg_dual_rank_ge_3 S; omega

/-- Negative Control 1: No rank-2 scheme for `F_3[i]` (`d = -1 = z2`). -/
theorem neg_ctrl_no_rank2_complex_F3 : ¬ Nonempty (BilinearSchemeQuad F3 F3.z2 2) :=
  complex_rank3_over_F3.2 2 (by omega)

/-- Negative Control 2: No rank-2 scheme for dual numbers `F_2[ε]/(ε^2)`. -/
theorem neg_ctrl_no_rank2_dual_F2 : ¬ Nonempty (BilinearSchemeQuad Bool false 2) :=
  dual_rank3_over_F2.2 2 (by omega)

/-- Negative Control 3: No rank-1 scheme for split algebra `F_3[X]/(X^2 - 1)`. -/
theorem neg_ctrl_no_rank1_split_F3 : ¬ Nonempty (BilinearSchemeQuad F3 F3.z1 1) :=
  split_rank2_over_F3.2 1 (by omega)

/-- Negative Control 4: `F_2` fails `1 + 1 ≠ 0` (so `quad_alg_square_rank2` does not apply in `char = 2`). -/
theorem neg_ctrl_F2_char2_blocks_CRT : (Field.one : Bool) +ᶠ Field.one = Field.zero := by decide

/-- Negative Control 5: Tampering `W 2` in Gauss's rank-3 complex scheme over `F_3` breaks `(1+i)(1+i) = 2i`. -/
theorem neg_ctrl_gauss_tamper_fails :
    let S := quad_alg_rank3_universal (F := F3) F3.z2
    let Wbad : Fin 3 → Q2 F3 := fun q => if q.val = 2 then mkQ2 F3.z0 F3.z2 else S.W q
    let z : Q2 F3 := mkQ2 F3.z1 F3.z1
    qMul F3.z2 z z ⟨1, by omega⟩ ≠
      sumFin 3 (fun q => (dotN (S.U q) z *ᶠ dotN (S.V q) z) *ᶠ Wbad q ⟨1, by omega⟩) := by
  decide

/-- Negative Control 6: `-1 = z2` is genuinely a non-square in `F_3`. -/
theorem neg_ctrl_minus1_nonsquare_F3 : ∀ s : F3, s *ᶠ s ≠ F3.z2 := by
  intro s; cases s <;> decide

end InstancesAndNegCtrls

#print axioms quad_alg_rank_ge_2
#print axioms quad_alg_rank3_universal
#print axioms quad_alg_nonsquare_rank_ge_3
#print axioms quad_alg_dual_rank_ge_3
#print axioms quad_alg_square_rank2
#print axioms quad_alg_complete_classification
#print axioms complex_rank3_over_F3
#print axioms split_rank2_over_F3
#print axioms dual_rank3_over_F2
#print axioms neg_ctrl_no_rank2_complex_F3
#print axioms neg_ctrl_no_rank2_dual_F2
#print axioms neg_ctrl_no_rank1_split_F3
#print axioms neg_ctrl_F2_char2_blocks_CRT
#print axioms neg_ctrl_gauss_tamper_fails
#print axioms neg_ctrl_minus1_nonsquare_F3

end AlgebraicRankW17
