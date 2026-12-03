/-!
# Exact Bilinear Tensor Rank `R_F(ug_2) = 6` (2×2 Upper-Triangular × General Matrix Multiplication)
# Over an Arbitrary Field `F` — Zero-Dependency Pure Lean 4.36.0 Core

Author: Stapleton, M. Drake (ORCID: 0009-0002-6890-7111)
License: Apache-2.0 WITH LLVM-exception

Zero Mathlib, zero `sorry`, zero `native_decide`, standard core axioms only.
Proves from first principles over an ARBITRARY `Field F` (valid across ALL characteristics
including `char F = 2`):
1. `ug2_rank6_universal`: Exact rank-6 bilinear scheme for `2 × 2` upper-triangular × general
   matrix multiplication over ANY `Field F`.
2. `ug2_invertible_sub_lb` (`4 ≤ countKeep keep` when `a0 ≠ 0 ∧ a2 ≠ 0`) and
   `ug2_nonzero_sub_lb` (`2 ≤ countKeep keep` when `A ≠ 0`).
3. `ug2_no_rank_5`: No exact rank-5 bilinear scheme exists over ANY `Field F` via dual basis
   `E_0, E_1, E_2`, `fin5_complement3`, and the 3-way Case A (row-kernel), Case B (column-space
   intersection `W q4 = 0`), and Case C (`α E_0 + β E_1 + E_2` invertible killing `{q3, q4}`)
   contradiction.
4. `ug2_rank_ge_6` & `ug2_exact_rank_6`: Complete exact rank `R_F(ug_2) = 6` over arbitrary `Field F`,
   establishing strict optimality of `arXiv:2511.10786` Table 9 `ug_2 = 6` in every characteristic.
5. Concrete `F_2` (`char = 2`) & `F_3` (`char = 3`) instances + `5` literal `neg_ctrl_*` controls.
-/

namespace UpperGeneralW18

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
theorem add_cancel_mid (x y z : F) : (x +ᶠ y) +ᶠ ((-ᶠy) +ᶠ z) = x +ᶠ z := by
  rw [Field.add_assoc, ← Field.add_assoc y (-ᶠy), Field.add_neg, Field.zero_add]
theorem add4_rearr (A X Y B : F) : (A +ᶠ X) +ᶠ (Y +ᶠ B) = (A +ᶠ B) +ᶠ (X +ᶠ Y) := by
  rw [Field.add_assoc A X (Y +ᶠ B), ← Field.add_assoc X Y B, Field.add_comm (X +ᶠ Y) B,
      ← Field.add_assoc A B (X +ᶠ Y)]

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
theorem sumFin6 (f : Fin 6 → F) :
    sumFin 6 f = ((((f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ f ⟨3, by omega⟩) +ᶠ
      f ⟨4, by omega⟩) +ᶠ f ⟨5, by omega⟩ := by
  change (((((Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ f ⟨3, by omega⟩) +ᶠ
    f ⟨4, by omega⟩) +ᶠ f ⟨5, by omega⟩ = _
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

theorem dotN_sumFin_left {k n : Nat} (α : Fin k → F) (U : Fin k → Fin n → F) (A : Fin n → F) :
    dotN (fun t => sumFin k (fun i => α i *ᶠ U i t)) A = sumFin k (fun i => α i *ᶠ dotN (U i) A) := by
  unfold dotN
  have h1 : sumFin n (fun t => sumFin k (fun i => α i *ᶠ U i t) *ᶠ A t) =
      sumFin n (fun t => sumFin k (fun i => α i *ᶠ (U i t *ᶠ A t))) := by
    apply sumFin_ext; intro t; rw [sumFin_mul_right]; apply sumFin_ext; intro i; exact Field.mul_assoc _ _ _
  rw [h1, sumFin_comm]; apply sumFin_ext; intro i; rw [← sumFin_mul_left]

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

def countKeep : {r : Nat} → (Fin r → Bool) → Nat
  | 0, _ => 0
  | r + 1, keep => countKeep (fun i : Fin r => keep i.castSucc) + (if keep (Fin.last r) = true then 1 else 0)

def pickKeep : {r : Nat} → (keep : Fin r → Bool) → Fin (countKeep keep) → Fin r
  | 0, _, j => Fin.elim0 j
  | r + 1, keep, j =>
    if hlast : keep (Fin.last r) = true then
      if hj : j.val < countKeep (fun i : Fin r => keep i.castSucc) then
        (pickKeep (fun i : Fin r => keep i.castSucc) ⟨j.val, hj⟩).castSucc
      else Fin.last r
    else
      have hj : j.val < countKeep (fun i : Fin r => keep i.castSucc) := by
        have h1 := j.isLt; unfold countKeep at h1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hlast)] at h1; omega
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
    · have hflast : f (Fin.last r) = Field.zero := hzero (Fin.last r) hlast
      rw [hflast, add_zero_f, ih]
      have hcnt : countKeep keep = countKeep (fun i : Fin r => keep i.castSucc) := by
        simp only [countKeep, hlast, Bool.false_eq_true, ite_false, Nat.add_zero]
      let m := countKeep (fun i : Fin r => keep i.castSucc)
      have hstep : ∀ (n : Nat) (hn : n = m) (g : Fin n → F),
          (∀ j : Fin m, g ⟨j.val, by omega⟩ = f (pickKeep (fun i : Fin r => keep i.castSucc) j).castSucc) →
          sumFin m (fun j => f (pickKeep (fun i : Fin r => keep i.castSucc) j).castSucc) = sumFin n g := by
        intro n hn g hg; subst hn; apply sumFin_ext; intro j; exact (hg j).symm
      apply hstep (countKeep keep) hcnt; intro j
      change f (if h : keep (Fin.last r) = true then _ else (pickKeep (fun i : Fin r => keep i.castSucc) ⟨j.val, _⟩).castSucc) = _
      simp only [hlast, Bool.false_eq_true, dite_false]; rfl
    · have hcnt : countKeep keep = countKeep (fun i : Fin r => keep i.castSucc) + 1 := by
        simp only [countKeep, hlast, ite_true]
      rw [ih]
      let m := countKeep (fun i : Fin r => keep i.castSucc)
      have hstep : ∀ (n : Nat) (hn : n = m + 1) (g : Fin n → F),
          (∀ j : Fin m, g ⟨j.val, by omega⟩ = f (pickKeep (fun i : Fin r => keep i.castSucc) j).castSucc) →
          g ⟨m, by omega⟩ = f (Fin.last r) →
          sumFin m (fun j => f (pickKeep (fun i : Fin r => keep i.castSucc) j).castSucc) +ᶠ f (Fin.last r) = sumFin n g := by
        intro n hn g hg hgl; subst hn; rw [sumFin_succ]; congr 1
        · apply sumFin_ext; intro j; exact (hg j).symm
        · exact hgl.symm
      apply hstep (countKeep keep) hcnt
      · intro j
        change f (if h : keep (Fin.last r) = true then
          if hj : j.val < m then (pickKeep (fun i : Fin r => keep i.castSucc) ⟨j.val, hj⟩).castSucc
          else Fin.last r else _) = _
        have hj : j.val < m := j.isLt; simp only [hlast, hj, dite_true]; rfl
      · change f (if h : keep (Fin.last r) = true then
          if hj : m < m then (pickKeep (fun i : Fin r => keep i.castSucc) ⟨m, hj⟩).castSucc
          else Fin.last r else _) = _
        have hnot : ¬ (m < m) := Nat.lt_irrefl m; simp only [hlast, dite_true, hnot, dite_false]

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
          | succ m' ih => intro f hf; unfold countKeep; rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m')]; rfl
        apply hzero; intro i; simp only [beq_eq_false_iff_ne]; intro h
        have hv := congrArg Fin.val h; rw [Fin.val_castSucc, Fin.val_last] at hv; have hi := i.isLt; omega
      rw [hsub]; simp only [beq_self_eq_true, ite_true]; omega
    · have hne : (Fin.last r == a) = false := by simp only [beq_eq_false_iff_ne]; exact Ne.symm hlast
      have ha_lt : a.val < r := by have := a.isLt; have : a.val ≠ r := fun h => hlast (Fin.ext h); omega
      have hcast : (fun i : Fin r => i.castSucc == a) = (fun i : Fin r => i == ⟨a.val, ha_lt⟩) := by
        funext i; by_cases hi : i.val = a.val
        · have h1 : i.castSucc = a := Fin.ext hi; have h2 : i = ⟨a.val, ha_lt⟩ := Fin.ext hi
          rw [h1, h2, beq_self_eq_true, beq_self_eq_true]
        · have h1 : i.castSucc ≠ a := fun h => hi (congrArg Fin.val h)
          have h2 : i ≠ ⟨a.val, ha_lt⟩ := fun h => hi (congrArg Fin.val h)
          simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
      dsimp only []; simp only [hcast, hne, Bool.false_eq_true, ite_false, Nat.add_zero]
      exact countKeep_eq_le1 ⟨a.val, ha_lt⟩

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

theorem countKeep_le3 {r : Nat} (a b c : Fin r) :
    countKeep (fun q : Fin r => (q == a) || (q == b) || (q == c)) ≤ 3 := by
  have h1 := countKeep_or_le (fun q : Fin r => (q == a) || (q == b)) (fun q : Fin r => q == c)
  have h2 := countKeep_or_le (fun q : Fin r => q == a) (fun q : Fin r => q == b)
  have ha := countKeep_eq_le1 a; have hb := countKeep_eq_le1 b; have hc := countKeep_eq_le1 c
  omega

def det2 (x0 x1 y0 y1 : F) : F := x0 *ᶠ y1 -ᶠ x1 *ᶠ y0

theorem hom2x2_zero (a b c d x y : F) (hdet : det2 a b c d ≠ Field.zero)
    (h1 : a *ᶠ x +ᶠ b *ᶠ y = Field.zero) (h2 : c *ᶠ x +ᶠ d *ᶠ y = Field.zero) :
    x = Field.zero ∧ y = Field.zero := by
  have hx : det2 a b c d *ᶠ x = Field.zero := by
    have ha : d *ᶠ (a *ᶠ x +ᶠ b *ᶠ y) = Field.zero := by rw [h1, mul_zero_f]
    have hb : (-ᶠb) *ᶠ (c *ᶠ x +ᶠ d *ᶠ y) = Field.zero := by rw [h2, mul_zero_f]
    have hsum : d *ᶠ (a *ᶠ x +ᶠ b *ᶠ y) +ᶠ (-ᶠb) *ᶠ (c *ᶠ x +ᶠ d *ᶠ y) = Field.zero := by rw [ha, hb, Field.zero_add]
    rw [Field.left_distrib, Field.left_distrib] at hsum
    have ht1 : d *ᶠ (a *ᶠ x) = (a *ᶠ d) *ᶠ x := by rw [← Field.mul_assoc, Field.mul_comm d a]
    have ht2 : d *ᶠ (b *ᶠ y) = (b *ᶠ d) *ᶠ y := by rw [← Field.mul_assoc, Field.mul_comm d b]
    have ht3 : (-ᶠb) *ᶠ (c *ᶠ x) = (-ᶠ(b *ᶠ c)) *ᶠ x := by rw [← Field.mul_assoc, neg_mul_f]
    have ht4 : (-ᶠb) *ᶠ (d *ᶠ y) = -ᶠ((b *ᶠ d) *ᶠ y) := by rw [← Field.mul_assoc, neg_mul_f, neg_mul_f]
    rw [ht1, ht2, ht3, ht4] at hsum
    rw [Field.add_comm ((-ᶠ(b *ᶠ c)) *ᶠ x), add_cancel_mid, ← right_distrib_f] at hsum; exact hsum
  have hy : det2 a b c d *ᶠ y = Field.zero := by
    have ha : (-ᶠc) *ᶠ (a *ᶠ x +ᶠ b *ᶠ y) = Field.zero := by rw [h1, mul_zero_f]
    have hb : a *ᶠ (c *ᶠ x +ᶠ d *ᶠ y) = Field.zero := by rw [h2, mul_zero_f]
    have hsum : (-ᶠc) *ᶠ (a *ᶠ x +ᶠ b *ᶠ y) +ᶠ a *ᶠ (c *ᶠ x +ᶠ d *ᶠ y) = Field.zero := by rw [ha, hb, Field.zero_add]
    rw [Field.left_distrib, Field.left_distrib] at hsum
    have ht1 : (-ᶠc) *ᶠ (a *ᶠ x) = -ᶠ((a *ᶠ c) *ᶠ x) := by rw [← Field.mul_assoc, neg_mul_f, Field.mul_comm c a, neg_mul_f]
    have ht2 : (-ᶠc) *ᶠ (b *ᶠ y) = (-ᶠ(b *ᶠ c)) *ᶠ y := by rw [← Field.mul_assoc, neg_mul_f, Field.mul_comm c b]
    have ht3 : a *ᶠ (c *ᶠ x) = (a *ᶠ c) *ᶠ x := by rw [← Field.mul_assoc]
    have ht4 : a *ᶠ (d *ᶠ y) = (a *ᶠ d) *ᶠ y := by rw [← Field.mul_assoc]
    rw [ht1, ht2, ht3, ht4] at hsum
    rw [Field.add_comm (-ᶠ((a *ᶠ c) *ᶠ x)), Field.add_assoc, ← Field.add_assoc (-ᶠ((a *ᶠ c) *ᶠ x)),
        neg_add_f, Field.zero_add, Field.add_comm, ← right_distrib_f] at hsum; exact hsum
  constructor
  · rcases (mul_eq_zero_iff _ _).mp hx with h | h; exact absurd h hdet; exact h
  · rcases (mul_eq_zero_iff _ _).mp hy with h | h; exact absurd h hdet; exact h

end Core

/-! ## Section 2: `2 × 2` Upper-Triangular × General (`ug_2`) Bilinear Schemes & Lower Bounds -/

section UpperGeneral

variable {F : Type} [Field F]

abbrev U2 (F : Type) := Fin 3 → F
abbrev M2 (F : Type) := Fin 4 → F

def mkU2 (a0 a1 a2 : F) : U2 F := fun i => match i.val with | 0 => a0 | 1 => a1 | _ => a2
def mkM2 (a b c d : F) : M2 F := fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d

def stdBasis4 (i : Fin 4) : M2 F := fun t => match i.val, t.val with
  | 0, 0 => Field.one | 1, 1 => Field.one | 2, 2 => Field.one | 3, 3 => Field.one | _, _ => Field.zero

def ugMul (A : U2 F) (B : M2 F) : M2 F :=
  mkM2
    (A ⟨0, by omega⟩ *ᶠ B ⟨0, by omega⟩ +ᶠ A ⟨1, by omega⟩ *ᶠ B ⟨2, by omega⟩)
    (A ⟨0, by omega⟩ *ᶠ B ⟨1, by omega⟩ +ᶠ A ⟨1, by omega⟩ *ᶠ B ⟨3, by omega⟩)
    (A ⟨2, by omega⟩ *ᶠ B ⟨2, by omega⟩)
    (A ⟨2, by omega⟩ *ᶠ B ⟨3, by omega⟩)

structure BilinearSchemeUG2 (F : Type) [Field F] (r : Nat) where
  U : Fin r → U2 F
  V : Fin r → M2 F
  W : Fin r → M2 F
  correct : ∀ (A : U2 F) (B : M2 F) (t : Fin 4),
    ugMul A B t = sumFin r (fun q => (dotN (U q) A *ᶠ dotN (V q) B) *ᶠ W q t)

/-- Exact rank-6 bilinear scheme for `ug_2` over ANY `Field F`. -/
def ug2_rank6_universal : BilinearSchemeUG2 F 6 where
  U := fun q => match q.val with
    | 0 => mkU2 Field.one Field.zero Field.zero
    | 1 => mkU2 Field.zero Field.one Field.zero
    | 2 => mkU2 Field.one Field.zero Field.zero
    | 3 => mkU2 Field.zero Field.one Field.zero
    | 4 => mkU2 Field.zero Field.zero Field.one
    | _ => mkU2 Field.zero Field.zero Field.one
  V := fun q => match q.val with
    | 0 => mkM2 Field.one Field.zero Field.zero Field.zero
    | 1 => mkM2 Field.zero Field.zero Field.one Field.zero
    | 2 => mkM2 Field.zero Field.one Field.zero Field.zero
    | 3 => mkM2 Field.zero Field.zero Field.zero Field.one
    | 4 => mkM2 Field.zero Field.zero Field.one Field.zero
    | _ => mkM2 Field.zero Field.zero Field.zero Field.one
  W := fun q => match q.val with
    | 0 => mkM2 Field.one Field.zero Field.zero Field.zero
    | 1 => mkM2 Field.one Field.zero Field.zero Field.zero
    | 2 => mkM2 Field.zero Field.one Field.zero Field.zero
    | 3 => mkM2 Field.zero Field.one Field.zero Field.zero
    | 4 => mkM2 Field.zero Field.zero Field.one Field.zero
    | _ => mkM2 Field.zero Field.zero Field.zero Field.one
  correct := by
    intro A B t
    have hd3 : ∀ u : U2 F, dotN u A = (u ⟨0, by omega⟩ *ᶠ A ⟨0, by omega⟩ +ᶠ u ⟨1, by omega⟩ *ᶠ A ⟨1, by omega⟩) +ᶠ u ⟨2, by omega⟩ *ᶠ A ⟨2, by omega⟩ :=
      fun u => sumFin3 (fun i => u i *ᶠ A i)
    have hd4 : ∀ v : M2 F, dotN v B = ((v ⟨0, by omega⟩ *ᶠ B ⟨0, by omega⟩ +ᶠ v ⟨1, by omega⟩ *ᶠ B ⟨1, by omega⟩) +ᶠ v ⟨2, by omega⟩ *ᶠ B ⟨2, by omega⟩) +ᶠ v ⟨3, by omega⟩ *ᶠ B ⟨3, by omega⟩ :=
      fun v => sumFin4 (fun i => v i *ᶠ B i)
    rw [sumFin6]
    match t with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [hd3, hd4, ugMul, mkU2, mkM2, Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, Field.zero_add, add_zero_f]

def pad_ug_succ {r : Nat} (S : BilinearSchemeUG2 F r) : BilinearSchemeUG2 F (r + 1) where
  U := fun q => Fin.lastCases (fun _ => Field.zero) S.U q
  V := fun q => Fin.lastCases (fun _ => Field.zero) S.V q
  W := fun q => Fin.lastCases (fun _ => Field.zero) S.W q
  correct := by
    intro A B t; rw [sumFin_succ]; simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    have hz : dotN (fun _ : Fin 3 => (Field.zero : F)) A = Field.zero := by
      unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun _ => zero_mul_f _), sumFin_zero]
    rw [hz, zero_mul_f, zero_mul_f, add_zero_f]; exact S.correct A B t

def pad_ug_to_5 : {r : Nat} → r ≤ 5 → BilinearSchemeUG2 F r → BilinearSchemeUG2 F 5
  | 5, _, S => S
  | 4, _, S => pad_ug_succ S
  | 3, _, S => pad_ug_succ (pad_ug_succ S)
  | 2, _, S => pad_ug_succ (pad_ug_succ (pad_ug_succ S))
  | 1, _, S => pad_ug_succ (pad_ug_succ (pad_ug_succ (pad_ug_succ S)))
  | 0, _, S => pad_ug_succ (pad_ug_succ (pad_ug_succ (pad_ug_succ (pad_ug_succ S))))
  | r + 6, h, _ => absurd h (by omega)

theorem ug_active_span {r : Nat} (S : BilinearSchemeUG2 F r) (A : U2 F)
    (keep : Fin r → Bool) (hkill : ∀ q : Fin r, keep q = false → dotN (S.U q) A = Field.zero) :
    ∀ B : M2 F, ∃ c : Fin (countKeep keep) → F,
      ∀ t : Fin 4, ugMul A B t = sumFin (countKeep keep) (fun j => c j *ᶠ S.W (pickKeep keep j) t) := by
  intro B
  refine ⟨fun j => dotN (S.U (pickKeep keep j)) A *ᶠ dotN (S.V (pickKeep keep j)) B, fun t => ?_⟩
  rw [S.correct A B t]
  apply sumFin_eq_sumFin_keep keep; intro q hq; rw [hkill q hq, zero_mul_f, zero_mul_f]

theorem stdBasis4_indep :
    ∀ α : Fin 4 → F, (∀ t : Fin 4, sumFin 4 (fun i => α i *ᶠ stdBasis4 i t) = Field.zero) →
      ∀ i : Fin 4, α i = Field.zero := by
  intro α h i; have ht := h i; rw [sumFin4] at ht
  match i with
  | ⟨0, _⟩ => dsimp only [stdBasis4] at ht; simp only [mul_one_f, mul_zero_f, add_zero_f] at ht; exact ht
  | ⟨1, _⟩ => dsimp only [stdBasis4] at ht; simp only [mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at ht; exact ht
  | ⟨2, _⟩ => dsimp only [stdBasis4] at ht; simp only [mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at ht; exact ht
  | ⟨3, _⟩ => dsimp only [stdBasis4] at ht; simp only [mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at ht; exact ht

/-- **Invertible Upper-Triangular Substitution Lower Bound:**
    If `A[0] ≠ 0 ∧ A[2] ≠ 0` (`A` is invertible!), then at least `4` terms remain active! -/
theorem ug2_invertible_sub_lb {r : Nat} (S : BilinearSchemeUG2 F r) (A : U2 F)
    (h0 : A ⟨0, by omega⟩ ≠ Field.zero) (h2 : A ⟨2, by omega⟩ ≠ Field.zero)
    (keep : Fin r → Bool) (hkill : ∀ q : Fin r, keep q = false → dotN (S.U q) A = Field.zero) :
    4 ≤ countKeep keep := by
  let a0 := A ⟨0, by omega⟩; let a1 := A ⟨1, by omega⟩; let a2 := A ⟨2, by omega⟩
  let i0 := Field.inv a0; let i2 := Field.inv a2
  -- Explicit upper-triangular inverse: `A⁻¹ = [[i0, -i0 * a1 * i2], [0, i2]]`
  have hinv : ∀ C : M2 F, ∃ B : M2 F, ugMul A B = C := by
    intro C
    let b2 := i2 *ᶠ C ⟨2, by omega⟩; let b3 := i2 *ᶠ C ⟨3, by omega⟩
    let b0 := i0 *ᶠ (C ⟨0, by omega⟩ +ᶠ (-ᶠ(a1 *ᶠ b2)))
    let b1 := i0 *ᶠ (C ⟨1, by omega⟩ +ᶠ (-ᶠ(a1 *ᶠ b3)))
    refine ⟨mkM2 b0 b1 b2 b3, ?_⟩
    funext t
    match t with
    | ⟨0, _⟩ =>
      change a0 *ᶠ (i0 *ᶠ (C ⟨0, by omega⟩ +ᶠ (-ᶠ(a1 *ᶠ b2)))) +ᶠ a1 *ᶠ b2 = C ⟨0, by omega⟩
      rw [← Field.mul_assoc, Field.mul_inv_cancel a0 h0, Field.one_mul, Field.add_assoc, neg_add_f, add_zero_f]
    | ⟨1, _⟩ =>
      change a0 *ᶠ (i0 *ᶠ (C ⟨1, by omega⟩ +ᶠ (-ᶠ(a1 *ᶠ b3)))) +ᶠ a1 *ᶠ b3 = C ⟨1, by omega⟩
      rw [← Field.mul_assoc, Field.mul_inv_cancel a0 h0, Field.one_mul, Field.add_assoc, neg_add_f, add_zero_f]
    | ⟨2, _⟩ =>
      change a2 *ᶠ (i2 *ᶠ C ⟨2, by omega⟩) = C ⟨2, by omega⟩
      rw [← Field.mul_assoc, Field.mul_inv_cancel a2 h2, Field.one_mul]
    | ⟨3, _⟩ =>
      change a2 *ᶠ (i2 *ᶠ C ⟨3, by omega⟩) = C ⟨3, by omega⟩
      rw [← Field.mul_assoc, Field.mul_inv_cancel a2 h2, Field.one_mul]
  apply steinitz_dim_le stdBasis4 (fun j => S.W (pickKeep keep j)) stdBasis4_indep
  intro i
  obtain ⟨Bi, hBi⟩ := hinv (stdBasis4 i)
  obtain ⟨c, hc⟩ := ug_active_span S A keep hkill Bi
  exact ⟨c, fun t => (congrFun hBi t).symm.trans (hc t)⟩

/-- **Nonzero Upper-Triangular Substitution Lower Bound:**
    If `A ≠ 0`, then at least `2` terms remain active! -/
theorem ug2_nonzero_sub_lb {r : Nat} (S : BilinearSchemeUG2 F r) (A : U2 F)
    (hAnz : ∃ t : Fin 3, A t ≠ Field.zero)
    (keep : Fin r → Bool) (hkill : ∀ q : Fin r, keep q = false → dotN (S.U q) A = Field.zero) :
    2 ≤ countKeep keep := by
  have hcase : A ⟨0, by omega⟩ ≠ Field.zero ∨ A ⟨1, by omega⟩ ≠ Field.zero ∨ A ⟨2, by omega⟩ ≠ Field.zero := by
    obtain ⟨t, ht⟩ := hAnz
    match t with | ⟨0, _⟩ => exact Or.inl ht | ⟨1, _⟩ => exact Or.inr (Or.inl ht) | ⟨2, _⟩ => exact Or.inr (Or.inr ht)
  rcases hcase with h0 | h12
  · let e : Fin 2 → M2 F := fun i => match i.val with
      | 0 => ugMul A (stdBasis4 ⟨0, by omega⟩) | _ => ugMul A (stdBasis4 ⟨1, by omega⟩)
    apply steinitz_dim_le e (fun j => S.W (pickKeep keep j))
    · intro α hα i
      have h0' := hα ⟨0, by omega⟩; rw [sumFin2] at h0'
      have h1' := hα ⟨1, by omega⟩; rw [sumFin2] at h1'
      dsimp only [e, ugMul, stdBasis4] at h0' h1'
      simp only [mkM2, mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at h0' h1'
      match i with
      | ⟨0, _⟩ => rcases (mul_eq_zero_iff _ _).mp h0' with h | h; exact h; exact absurd h h0
      | ⟨1, _⟩ => rcases (mul_eq_zero_iff _ _).mp h1' with h | h; exact h; exact absurd h h0
    · intro i; match i with
      | ⟨0, _⟩ => exact ug_active_span S A keep hkill (stdBasis4 ⟨0, by omega⟩)
      | ⟨1, _⟩ => exact ug_active_span S A keep hkill (stdBasis4 ⟨1, by omega⟩)
  · let e : Fin 2 → M2 F := fun i => match i.val with
      | 0 => ugMul A (stdBasis4 ⟨2, by omega⟩) | _ => ugMul A (stdBasis4 ⟨3, by omega⟩)
    apply steinitz_dim_le e (fun j => S.W (pickKeep keep j))
    · intro α hα i
      have h0' := hα ⟨0, by omega⟩; rw [sumFin2] at h0'
      have h1' := hα ⟨1, by omega⟩; rw [sumFin2] at h1'
      have h2' := hα ⟨2, by omega⟩; rw [sumFin2] at h2'
      have h3' := hα ⟨3, by omega⟩; rw [sumFin2] at h3'
      dsimp only [e, ugMul, stdBasis4] at h0' h1' h2' h3'
      simp only [mkM2, mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at h0' h1' h2' h3'
      rcases h12 with h1 | h2
      · match i with
        | ⟨0, _⟩ => rcases (mul_eq_zero_iff _ _).mp h0' with h | h; exact h; exact absurd h h1
        | ⟨1, _⟩ => rcases (mul_eq_zero_iff _ _).mp h1' with h | h; exact h; exact absurd h h1
      · match i with
        | ⟨0, _⟩ => rcases (mul_eq_zero_iff _ _).mp h2' with h | h; exact h; exact absurd h h2
        | ⟨1, _⟩ => rcases (mul_eq_zero_iff _ _).mp h3' with h | h; exact h; exact absurd h h2
    · intro i; match i with
      | ⟨0, _⟩ => exact ug_active_span S A keep hkill (stdBasis4 ⟨2, by omega⟩)
      | ⟨1, _⟩ => exact ug_active_span S A keep hkill (stdBasis4 ⟨3, by omega⟩)

/-- Greedy basis extraction of `k ≤ 3` linearly independent `U`-forms. -/
theorem extract_indep_U3 {r : Nat} (S : BilinearSchemeUG2 F r) :
    ∀ k : Nat, k ≤ 3 →
      ∃ idx : Fin k → Fin r,
        (∀ i j : Fin k, idx i = idx j → i = j) ∧
        (∀ α : Fin k → F, (∀ t : Fin 3, sumFin k (fun i => α i *ᶠ S.U (idx i) t) = Field.zero) →
          ∀ i : Fin k, α i = Field.zero)
  | 0, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  | k + 1, hk => by
    obtain ⟨idx, hinj, hind⟩ := extract_indep_U3 S k (by omega)
    obtain ⟨A, hAnz, hAkill⟩ := exists_nonzero_kernel k 3 (by omega) (fun i => S.U (idx i))
    have hq0_ex : ∃ q0 : Fin r, dotN (S.U q0) A ≠ Field.zero := by
      apply Classical.byContradiction; intro hno
      have hall : ∀ q : Fin r, dotN (S.U q) A = Field.zero :=
        fun q => Classical.byContradiction fun hne => hno ⟨q, hne⟩
      have hlb := ug2_nonzero_sub_lb S A hAnz (fun _ => false) (fun q _ => hall q)
      have hcnt0 : countKeep (fun _ : Fin r => false) = 0 := by
        clear hlb hall hno hAkill hAnz hind hinj idx A S
        induction r with | zero => rfl | succ m ih => unfold countKeep; rw [ih]; rfl
      omega
    obtain ⟨q0, hq0⟩ := hq0_ex
    let idx' : Fin (k + 1) → Fin r := fun i => Fin.lastCases q0 idx i
    refine ⟨idx', ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
        simp only [idx', Fin.lastCases_last, Fin.lastCases_castSucc] at hij
        rw [hij] at hq0; exact absurd (hAkill j') hq0
      · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
        · simp only [idx', Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          rw [← hij] at hq0; exact absurd (hAkill i') hq0
        · simp only [idx', Fin.lastCases_castSucc] at hij
          exact congrArg Fin.castSucc (hinj i' j' hij)
    · intro α hα
      have hdot : dotN (fun t => sumFin (k + 1) (fun i => α i *ᶠ S.U (idx' i) t)) A = Field.zero := by
        unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun t => by dsimp only []; rw [hα t, zero_mul_f]), sumFin_zero]
      rw [dotN_sumFin_left, sumFin_succ] at hdot
      simp only [idx', Fin.lastCases_castSucc, Fin.lastCases_last] at hdot
      have hsum0 : sumFin k (fun i => α i.castSucc *ᶠ dotN (S.U (idx i)) A) = Field.zero := by
        rw [sumFin_ext _ (fun _ => Field.zero) (fun i => by rw [hAkill i, mul_zero_f]), sumFin_zero]
      rw [hsum0, Field.zero_add] at hdot
      have hlast0 : α (Fin.last k) = Field.zero := by
        rcases (mul_eq_zero_iff _ _).mp hdot with h | h; exact h; exact absurd h hq0
      have hrest : ∀ t : Fin 3, sumFin k (fun i => α i.castSucc *ᶠ S.U (idx i) t) = Field.zero := by
        intro t; have ht := hα t; rw [sumFin_succ] at ht
        simp only [idx', Fin.lastCases_castSucc, Fin.lastCases_last, hlast0, zero_mul_f, add_zero_f] at ht; exact ht
      intro i; refine Fin.lastCases hlast0 (fun i' => hind (fun j => α j.castSucc) hrest i') i

/-- Dual basis for 3 linearly independent vectors in `U2 F = Fin 3 → F`. -/
theorem exists_dual_basis3 (U : Fin 3 → U2 F)
    (hind : ∀ α : Fin 3 → F, (∀ t : Fin 3, sumFin 3 (fun i => α i *ᶠ U i t) = Field.zero) →
      ∀ i : Fin 3, α i = Field.zero) :
    ∃ E : Fin 3 → U2 F, ∀ i j : Fin 3, dotN (U i) (E j) = if i = j then Field.one else Field.zero := by
  have hsingle : ∀ j : Fin 3, ∃ Ej : U2 F,
      ∀ i : Fin 3, dotN (U i) Ej = if i = j then Field.one else Field.zero := by
    intro j
    obtain ⟨E0, ⟨p, hp⟩, hkill⟩ := exists_nonzero_kernel 2 3 (by omega) (fun k : Fin 2 => U (skipIdx j k))
    have hdiag : dotN (U j) E0 ≠ Field.zero := by
      intro hzj
      have hall : ∀ i : Fin 3, dotN (U i) E0 = Field.zero := by
        intro i; by_cases hij : i = j
        · rw [hij]; exact hzj
        · obtain ⟨k, hk⟩ := exists_skipIdx j i hij; rw [← hk]; exact hkill k
      let w : Fin 2 → U2 F := fun k =>
        insertAt p (-ᶠ(Field.inv (E0 p) *ᶠ E0 (skipIdx p k)))
          (fun m : Fin 2 => if m.val = k.val then Field.one else Field.zero)
      have hle : 3 ≤ 2 := steinitz_dim_le U w hind (fun i => by
        refine ⟨fun k : Fin 2 => U i (skipIdx p k), fun t => ?_⟩
        by_cases htp : t = p
        · rw [htp]; have h0 := hall i; unfold dotN at h0
          rw [sumFin_skipIdx 2 p (fun s => U i s *ᶠ E0 s)] at h0
          have h1 : U i p *ᶠ E0 p = -ᶠ(sumFin 2 (fun k => U i (skipIdx p k) *ᶠ E0 (skipIdx p k))) := by
            have h2 := congrArg (fun x => x +ᶠ (-ᶠ(sumFin 2 (fun k => U i (skipIdx p k) *ᶠ E0 (skipIdx p k))))) h0
            rw [Field.add_assoc, Field.add_neg, add_zero_f, Field.zero_add] at h2; exact h2
          have h2 := congrArg (fun x => Field.inv (E0 p) *ᶠ x) h1
          rw [Field.mul_comm (U i p) (E0 p), ← Field.mul_assoc, inv_mul_cancel_f (E0 p) hp, Field.one_mul] at h2
          rw [h2, mul_neg_f, sumFin_mul_left, ← sumFin_neg]
          apply sumFin_ext; intro k; dsimp only [w]; rw [insertAt_self, mul_neg_f]
          congr 1; rw [← Field.mul_assoc, Field.mul_comm (Field.inv (E0 p)), Field.mul_assoc]
        · obtain ⟨m, rfl⟩ := exists_skipIdx p t htp
          have h3 : sumFin 2 (fun k => U i (skipIdx p k) *ᶠ w k (skipIdx p m)) =
              sumFin 2 (fun k => if m.val = k.val then U i (skipIdx p k) else Field.zero) := by
            apply sumFin_ext; intro k; dsimp only [w]; rw [insertAt_skipIdx]
            by_cases hmk : m.val = k.val
            · simp only [hmk, ite_true, mul_one_f]
            · simp only [hmk, ite_false, mul_zero_f]
          rw [h3, sumFin2]
          match m with
          | ⟨0, _⟩ =>
            dsimp only
            have h01 : (0 : Nat) ≠ 1 := by decide
            simp only [ite_true, h01, ite_false, add_zero_f]
          | ⟨1, _⟩ =>
            dsimp only
            have h10 : (1 : Nat) ≠ 0 := by decide
            simp only [ite_true, h10, ite_false, Field.zero_add])
      omega
    refine ⟨fun t => Field.inv (dotN (U j) E0) *ᶠ E0 t, fun i => ?_⟩
    rw [dotN_smul_right]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; exact inv_mul_cancel_f _ hdiag
    · simp only [hij, ite_false]
      obtain ⟨k, hk⟩ := exists_skipIdx j i hij
      rw [← hk, hkill k, mul_zero_f]
  obtain ⟨E0, hE0⟩ := hsingle ⟨0, by omega⟩
  obtain ⟨E1, hE1⟩ := hsingle ⟨1, by omega⟩
  obtain ⟨E2, hE2⟩ := hsingle ⟨2, by omega⟩
  refine ⟨fun j => match j.val with | 0 => E0 | 1 => E1 | _ => E2, fun i j => ?_⟩
  match j with | ⟨0, _⟩ => exact hE0 i | ⟨1, _⟩ => exact hE1 i | ⟨2, _⟩ => exact hE2 i

/-- Finite complement lemma on `Fin 5`: any 3 distinct indices leave 2 complementary indices. -/
def allFin5List : List (Fin 5) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]
def fin5Comp (a0 a1 a2 : Fin 5) : List (Fin 5) :=
  allFin5List.filter (fun q => !(q == a0 || q == a1 || q == a2))
def checkFin5CompAll : Bool :=
  allFin5List.all fun a0 => allFin5List.all fun a1 => allFin5List.all fun a2 =>
    if a0 == a1 || a0 == a2 || a1 == a2 then true
    else match fin5Comp a0 a1 a2 with
      | [q3, q4] =>
        (q3 != q4) && (q3 != a0 && q3 != a1 && q3 != a2) && (q4 != a0 && q4 != a1 && q4 != a2) &&
        allFin5List.all (fun q => q == a0 || q == a1 || q == a2 || q == q3 || q == q4)
      | _ => false
theorem checkFin5CompAll_true : checkFin5CompAll = true := by decide
theorem mem_allFin5List (q : Fin 5) : q ∈ allFin5List := by
  match q with
  | ⟨0, _⟩ => simp only [allFin5List, List.mem_cons, true_or]
  | ⟨1, _⟩ => simp only [allFin5List, List.mem_cons, true_or, or_true]
  | ⟨2, _⟩ => simp only [allFin5List, List.mem_cons, true_or, or_true]
  | ⟨3, _⟩ => simp only [allFin5List, List.mem_cons, true_or, or_true]
  | ⟨4, _⟩ => simp only [allFin5List, List.mem_cons, true_or, or_true]

theorem fin5_complement3 (a0 a1 a2 : Fin 5) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∃ q3 q4 : Fin 5, q3 ≠ q4 ∧
      (q3 ≠ a0 ∧ q3 ≠ a1 ∧ q3 ≠ a2) ∧
      (q4 ≠ a0 ∧ q4 ≠ a1 ∧ q4 ≠ a2) ∧
      (∀ q : Fin 5, q = a0 ∨ q = a1 ∨ q = a2 ∨ q = q3 ∨ q = q4) := by
  have h := checkFin5CompAll_true; unfold checkFin5CompAll at h
  rw [List.all_eq_true] at h
  have h0 := h a0 (mem_allFin5List a0); rw [List.all_eq_true] at h0
  have h1 := h0 a1 (mem_allFin5List a1); rw [List.all_eq_true] at h1
  have h2 := h1 a2 (mem_allFin5List a2)
  have hcond : (a0 == a1 || a0 == a2 || a1 == a2) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨⟨h01, h02⟩, h12⟩
  rw [hcond] at h2; simp only [Bool.false_eq_true, ite_false] at h2
  match hc : fin5Comp a0 a1 a2 with
  | [q3, q4] =>
    rw [hc] at h2
    simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h2
    refine ⟨q3, q4, h2.1.1.1, ⟨h2.1.1.2.1.1, h2.1.1.2.1.2, h2.1.1.2.2⟩,
      ⟨h2.1.2.1.1, h2.1.2.1.2, h2.1.2.2⟩, fun q => ?_⟩
    have hq := h2.2 q (mem_allFin5List q)
    rcases hq with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> simp only [true_or, or_true]
  | [] | [_] | _ :: _ :: _ :: _ => rw [hc] at h2; exact Bool.noConfusion h2

/-- Column-relation inheritance lemma (identical to Winograd's 2×2 matrix inversion). -/
theorem col_rel_inherited_by_W1 (W0 W1 v0 v1 : M2 F) (c0 c1 : F)
    (hind : ∀ α0 α1 : F, (∀ t : Fin 4, α0 *ᶠ v0 t +ᶠ α1 *ᶠ v1 t = Field.zero) → α0 = Field.zero ∧ α1 = Field.zero)
    (hv0 : ∃ x00 x01 : F, ∀ t : Fin 4, v0 t = x00 *ᶠ W0 t +ᶠ x01 *ᶠ W1 t)
    (hv1 : ∃ x10 x11 : F, ∀ t : Fin 4, v1 t = x10 *ᶠ W0 t +ᶠ x11 *ᶠ W1 t)
    (hrel0 : c1 *ᶠ v0 ⟨0, by omega⟩ = c0 *ᶠ v0 ⟨2, by omega⟩ ∧ c1 *ᶠ v0 ⟨1, by omega⟩ = c0 *ᶠ v0 ⟨3, by omega⟩)
    (hrel1 : c1 *ᶠ v1 ⟨0, by omega⟩ = c0 *ᶠ v1 ⟨2, by omega⟩ ∧ c1 *ᶠ v1 ⟨1, by omega⟩ = c0 *ᶠ v1 ⟨3, by omega⟩) :
    c1 *ᶠ W1 ⟨0, by omega⟩ = c0 *ᶠ W1 ⟨2, by omega⟩ ∧ c1 *ᶠ W1 ⟨1, by omega⟩ = c0 *ᶠ W1 ⟨3, by omega⟩ := by
  obtain ⟨x00, x01, hx0⟩ := hv0; obtain ⟨x10, x11, hx1⟩ := hv1
  have hdet : det2 x00 x01 x10 x11 ≠ Field.zero := by
    intro hdz; have heq : x00 *ᶠ x11 = x01 *ᶠ x10 := eq_of_sub_eq_zero _ _ hdz
    by_cases hx00 : x00 = Field.zero
    · by_cases hx10 : x10 = Field.zero
      · have hlin : ∀ t : Fin 4, x11 *ᶠ v0 t +ᶠ (-ᶠx01) *ᶠ v1 t = Field.zero := by
          intro t; rw [hx0 t, hx1 t, hx00, hx10, zero_mul_f, Field.zero_add, Field.zero_add]
          rw [← Field.mul_assoc, ← Field.mul_assoc, neg_mul_f, neg_mul_f, Field.mul_comm x11 x01, Field.add_neg]
        obtain ⟨_, hx01n⟩ := hind x11 (-ᶠx01) hlin
        have hx01 : x01 = Field.zero := by have := congrArg (fun z => -ᶠz) hx01n; rw [neg_neg_f, neg_zero_f] at this; exact this
        have hv0z : ∀ t : Fin 4, Field.one *ᶠ v0 t +ᶠ Field.zero *ᶠ v1 t = Field.zero := by
          intro t; rw [hx0 t, hx00, hx01, zero_mul_f, Field.zero_add, zero_mul_f, mul_zero_f, zero_mul_f, Field.zero_add]
        exact Field.one_ne_zero (hind Field.one Field.zero hv0z).1
      · rw [hx00, zero_mul_f] at heq
        have hx01 : x01 = Field.zero := by
          rcases (mul_eq_zero_iff x01 x10).mp heq.symm with h | h; exact h; exact absurd h hx10
        have hv0z : ∀ t : Fin 4, Field.one *ᶠ v0 t +ᶠ Field.zero *ᶠ v1 t = Field.zero := by
          intro t; rw [hx0 t, hx00, hx01, zero_mul_f, Field.zero_add, zero_mul_f, mul_zero_f, zero_mul_f, Field.zero_add]
        exact Field.one_ne_zero (hind Field.one Field.zero hv0z).1
    · have hlin : ∀ t : Fin 4, (-ᶠx10) *ᶠ v0 t +ᶠ x00 *ᶠ v1 t = Field.zero := by
        intro t; rw [hx0 t, hx1 t, Field.left_distrib, Field.left_distrib]
        rw [← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc]
        simp only [neg_mul_f]; rw [Field.mul_comm x10 x00, Field.mul_comm x10 x01, ← heq]
        rw [add4_rearr, Field.mul_comm x00 x10, add_cancel_mid, neg_add_f]
      exact hx00 (hind (-ᶠx10) x00 hlin).2
  let di := Field.inv (det2 x00 x01 x10 x11)
  have hW1 : ∀ t : Fin 4, W1 t = (di *ᶠ (-ᶠx10)) *ᶠ v0 t +ᶠ (di *ᶠ x00) *ᶠ v1 t := by
    intro t; rw [hx0 t, hx1 t, Field.left_distrib, Field.left_distrib]
    have h1 : (di *ᶠ (-ᶠx10)) *ᶠ (x00 *ᶠ W0 t) = -ᶠ((di *ᶠ (x00 *ᶠ x10)) *ᶠ W0 t) := by
      rw [← Field.mul_assoc, mul_neg_f, neg_mul_f, neg_mul_f, Field.mul_assoc di x10 x00, Field.mul_comm x10 x00]
    have h2 : (di *ᶠ x00) *ᶠ (x10 *ᶠ W0 t) = (di *ᶠ (x00 *ᶠ x10)) *ᶠ W0 t := by rw [← Field.mul_assoc, Field.mul_assoc di x00 x10]
    have h3 : (di *ᶠ (-ᶠx10)) *ᶠ (x01 *ᶠ W1 t) = (di *ᶠ (-ᶠ(x01 *ᶠ x10))) *ᶠ W1 t := by
      rw [← Field.mul_assoc, mul_neg_f, neg_mul_f, Field.mul_assoc di x10 x01, Field.mul_comm x10 x01, ← mul_neg_f]
    have h4 : (di *ᶠ x00) *ᶠ (x11 *ᶠ W1 t) = (di *ᶠ (x00 *ᶠ x11)) *ᶠ W1 t := by rw [← Field.mul_assoc, Field.mul_assoc di x00 x11]
    rw [h1, h2, h3, h4, Field.add_comm (-ᶠ((di *ᶠ (x00 *ᶠ x10)) *ᶠ W0 t)), Field.add_assoc,
        ← Field.add_assoc (-ᶠ((di *ᶠ (x00 *ᶠ x10)) *ᶠ W0 t)), neg_add_f, Field.zero_add,
        Field.add_comm, ← right_distrib_f, ← Field.left_distrib]
    change W1 t = (di *ᶠ det2 x00 x01 x10 x11) *ᶠ W1 t; rw [inv_mul_cancel_f _ hdet, Field.one_mul]
  constructor
  · rw [hW1 ⟨0, by omega⟩, hW1 ⟨2, by omega⟩, Field.left_distrib, Field.left_distrib]
    rw [← Field.mul_assoc c1 (di *ᶠ (-ᶠx10)), Field.mul_comm c1 (di *ᶠ (-ᶠx10)), Field.mul_assoc (di *ᶠ (-ᶠx10)) c1,
        ← Field.mul_assoc c1 (di *ᶠ x00), Field.mul_comm c1 (di *ᶠ x00), Field.mul_assoc (di *ᶠ x00) c1, hrel0.1, hrel1.1]
    rw [← Field.mul_assoc (di *ᶠ (-ᶠx10)) c0, Field.mul_comm (di *ᶠ (-ᶠx10)) c0, Field.mul_assoc c0,
        ← Field.mul_assoc (di *ᶠ x00) c0, Field.mul_comm (di *ᶠ x00) c0, Field.mul_assoc c0]
  · rw [hW1 ⟨1, by omega⟩, hW1 ⟨3, by omega⟩, Field.left_distrib, Field.left_distrib]
    rw [← Field.mul_assoc c1 (di *ᶠ (-ᶠx10)), Field.mul_comm c1 (di *ᶠ (-ᶠx10)), Field.mul_assoc (di *ᶠ (-ᶠx10)) c1,
        ← Field.mul_assoc c1 (di *ᶠ x00), Field.mul_comm c1 (di *ᶠ x00), Field.mul_assoc (di *ᶠ x00) c1, hrel0.2, hrel1.2]
    rw [← Field.mul_assoc (di *ᶠ (-ᶠx10)) c0, Field.mul_comm (di *ᶠ (-ᶠx10)) c0, Field.mul_assoc c0,
        ← Field.mul_assoc (di *ᶠ x00) c0, Field.mul_comm (di *ᶠ x00) c0, Field.mul_assoc c0]

/-- **MAIN THEOREM (`ug2_no_rank_5`):**
    No exact rank-5 bilinear scheme for `2 × 2` upper-triangular × general (`ug_2`) exists over ANY `Field F`! -/
theorem ug2_no_rank_5 (S : BilinearSchemeUG2 F 5) : False := by
  obtain ⟨idx, hinj, hind⟩ := extract_indep_U3 S 3 (Nat.le_refl 3)
  obtain ⟨E, hdual⟩ := exists_dual_basis3 (fun i => S.U (idx i)) hind
  have hne : ∀ i j : Fin 3, i ≠ j → idx i ≠ idx j := fun i j h hij => h (hinj i j hij)
  obtain ⟨q3, q4, hq34, ⟨hq30, hq31, hq32⟩, ⟨hq40, hq41, hq42⟩, hcover⟩ :=
    fin5_complement3 (idx ⟨0, by omega⟩) (idx ⟨1, by omega⟩) (idx ⟨2, by omega⟩)
      (hne ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide))
      (hne ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide))
      (hne ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide))
  -- 1. Linear independence of `E 0, E 1, E 2`
  have hEind : ∀ α : Fin 3 → F, (∀ t : Fin 3, sumFin 3 (fun j => α j *ᶠ E j t) = Field.zero) →
      ∀ j : Fin 3, α j = Field.zero := by
    intro α hα j
    have hdot : dotN (S.U (idx j)) (fun t => sumFin 3 (fun k => α k *ᶠ E k t)) = Field.zero := by
      unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun t => by dsimp only []; rw [hα t, mul_zero_f]), sumFin_zero]
    have hswap : dotN (S.U (idx j)) (fun t => sumFin 3 (fun k => α k *ᶠ E k t)) =
        sumFin 3 (fun k => α k *ᶠ dotN (S.U (idx j)) (E k)) := by
      unfold dotN
      have h1 : sumFin 3 (fun t => S.U (idx j) t *ᶠ sumFin 3 (fun k => α k *ᶠ E k t)) =
          sumFin 3 (fun t => sumFin 3 (fun k => α k *ᶠ (S.U (idx j) t *ᶠ E k t))) := by
        apply sumFin_ext; intro t; rw [sumFin_mul_left]; apply sumFin_ext; intro k
        rw [← Field.mul_assoc, Field.mul_comm (S.U (idx j) t) (α k), Field.mul_assoc]
      rw [h1, sumFin_comm]; apply sumFin_ext; intro k; rw [← sumFin_mul_left]
    rw [hswap, sumFin3] at hdot
    match j with
    | ⟨0, _⟩ =>
      rw [hdual ⟨0, by omega⟩ ⟨0, by omega⟩, hdual ⟨0, by omega⟩ ⟨1, by omega⟩, hdual ⟨0, by omega⟩ ⟨2, by omega⟩] at hdot
      have h01 : (⟨0, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩ := fun h => by cases h
      have h02 : (⟨0, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := fun h => by cases h
      simp only [ite_true, h01, h02, ite_false, mul_one_f, mul_zero_f, add_zero_f] at hdot; exact hdot
    | ⟨1, _⟩ =>
      rw [hdual ⟨1, by omega⟩ ⟨0, by omega⟩, hdual ⟨1, by omega⟩ ⟨1, by omega⟩, hdual ⟨1, by omega⟩ ⟨2, by omega⟩] at hdot
      have h10 : (⟨1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := fun h => by cases h
      have h12 : (⟨1, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := fun h => by cases h
      simp only [ite_true, h10, h12, ite_false, mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at hdot; exact hdot
    | ⟨2, _⟩ =>
      rw [hdual ⟨2, by omega⟩ ⟨0, by omega⟩, hdual ⟨2, by omega⟩ ⟨1, by omega⟩, hdual ⟨2, by omega⟩ ⟨2, by omega⟩] at hdot
      have h20 : (⟨2, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := fun h => by cases h
      have h21 : (⟨2, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩ := fun h => by cases h
      simp only [ite_true, h20, h21, ite_false, mul_one_f, mul_zero_f, Field.zero_add] at hdot; exact hdot
  -- Helper: any `E j` is nonzero
  have hEnz : ∀ j : Fin 3, ∃ t : Fin 3, E j t ≠ Field.zero := by
    intro j; apply Classical.byContradiction; intro h0
    have hall : ∀ t, E j t = Field.zero := fun t => Classical.byContradiction fun h => h0 ⟨t, h⟩
    have hd0 : dotN (S.U (idx j)) (E j) = Field.zero := by
      unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun t => by rw [hall t, mul_zero_f]), sumFin_zero]
    have hd1 := hdual j j; simp only [ite_true] at hd1; exact Field.one_ne_zero (hd1.symm.trans hd0)
  -- Helper: `E j` kills `idx i` for `i ≠ j`
  have hE_kill_idx : ∀ i j : Fin 3, i ≠ j → dotN (S.U (idx i)) (E j) = Field.zero := by
    intro i j hij; rw [hdual i j]; simp only [hij, ite_false]
  -- 2. Every `E j` has `E j 0 = 0 ∨ E j 2 = 0` (else invertible with `≤ 3` active terms `{idx j, q3, q4}`!)
  have hEsing : ∀ j : Fin 3, E j ⟨0, by omega⟩ = Field.zero ∨ E j ⟨2, by omega⟩ = Field.zero := by
    intro j; apply Classical.byContradiction; intro hno
    have h0 : E j ⟨0, by omega⟩ ≠ Field.zero := fun h => hno (Or.inl h)
    have h2 : E j ⟨2, by omega⟩ ≠ Field.zero := fun h => hno (Or.inr h)
    have hlb := ug2_invertible_sub_lb S (E j) h0 h2
      (fun q => (q == idx j) || (q == q3) || (q == q4))
      (fun q hq => by
        have hnqj : q ≠ idx j := fun h => by simp only [h, beq_self_eq_true, Bool.true_or] at hq; exact Bool.noConfusion hq
        have hnq3 : q ≠ q3 := fun h => by simp only [h, beq_self_eq_true, Bool.or_true, Bool.true_or] at hq; exact Bool.noConfusion hq
        have hnq4 : q ≠ q4 := fun h => by simp only [h, beq_self_eq_true, Bool.or_true] at hq; exact Bool.noConfusion hq
        rcases hcover q with rfl | rfl | rfl | rfl | rfl
        · exact hE_kill_idx ⟨0, by omega⟩ j (fun h => hnqj (congrArg idx h))
        · exact hE_kill_idx ⟨1, by omega⟩ j (fun h => hnqj (congrArg idx h))
        · exact hE_kill_idx ⟨2, by omega⟩ j (fun h => hnqj (congrArg idx h))
        · exact absurd rfl hnq3
        · exact absurd rfl hnq4)
    have hle3 := countKeep_le3 (idx j) q3 q4; omega
  -- 3. Every `E j` is active on at least one of `{q3, q4}` (else `2 ≤ 1`!)
  have hEact : ∀ j : Fin 3, dotN (S.U q3) (E j) ≠ Field.zero ∨ dotN (S.U q4) (E j) ≠ Field.zero := by
    intro j; apply Classical.byContradiction; intro hno
    have hz3 : dotN (S.U q3) (E j) = Field.zero := Classical.byContradiction fun h => hno (Or.inl h)
    have hz4 : dotN (S.U q4) (E j) = Field.zero := Classical.byContradiction fun h => hno (Or.inr h)
    have hlb := ug2_nonzero_sub_lb S (E j) (hEnz j) (fun q => q == idx j) (fun q hq => by
      have hnqj : q ≠ idx j := fun h => by simp only [h, beq_self_eq_true] at hq; exact Bool.noConfusion hq
      rcases hcover q with rfl | rfl | rfl | rfl | rfl
      · exact hE_kill_idx ⟨0, by omega⟩ j (fun h => hnqj (congrArg idx h))
      · exact hE_kill_idx ⟨1, by omega⟩ j (fun h => hnqj (congrArg idx h))
      · exact hE_kill_idx ⟨2, by omega⟩ j (fun h => hnqj (congrArg idx h))
      · exact hz3
      · exact hz4)
    have hle1 := countKeep_eq_le1 (idx j); omega
  -- 4. There exist `i0` with `E i0 0 ≠ 0, E i0 2 = 0` and `i1` with `E i1 0 = 0, E i1 2 ≠ 0`!
  have hex_a0 : ∃ i0 : Fin 3, E i0 ⟨0, by omega⟩ ≠ Field.zero ∧ E i0 ⟨2, by omega⟩ = Field.zero := by
    have hnotall : ¬ ∀ j : Fin 3, E j ⟨0, by omega⟩ = Field.zero := by
      intro hall
      let w2 : Fin 2 → U2 F := fun k => match k.val with
        | 0 => mkU2 Field.zero Field.one Field.zero | _ => mkU2 Field.zero Field.zero Field.one
      have hle : 3 ≤ 2 := steinitz_dim_le E w2 hEind (fun j => by
        refine ⟨fun k => match k.val with | 0 => E j ⟨1, by omega⟩ | _ => E j ⟨2, by omega⟩, fun t => ?_⟩
        rw [sumFin2]; match t with
        | ⟨0, _⟩ => dsimp only [w2]; simp only [mkU2, mul_zero_f, Field.zero_add]; exact hall j
        | ⟨1, _⟩ => dsimp only [w2]; simp only [mkU2, mul_one_f, mul_zero_f, add_zero_f]
        | ⟨2, _⟩ => dsimp only [w2]; simp only [mkU2, mul_one_f, mul_zero_f, Field.zero_add])
      omega
    have hex : ∃ j : Fin 3, E j ⟨0, by omega⟩ ≠ Field.zero :=
      Classical.byContradiction fun hno => hnotall fun j => Classical.byContradiction fun h => hno ⟨j, h⟩
    obtain ⟨i0, hi0⟩ := hex
    rcases hEsing i0 with h | h; exact absurd h hi0; exact ⟨i0, hi0, h⟩
  have hex_a2 : ∃ i1 : Fin 3, E i1 ⟨0, by omega⟩ = Field.zero ∧ E i1 ⟨2, by omega⟩ ≠ Field.zero := by
    have hnotall : ¬ ∀ j : Fin 3, E j ⟨2, by omega⟩ = Field.zero := by
      intro hall
      let w2 : Fin 2 → U2 F := fun k => match k.val with
        | 0 => mkU2 Field.one Field.zero Field.zero | _ => mkU2 Field.zero Field.one Field.zero
      have hle : 3 ≤ 2 := steinitz_dim_le E w2 hEind (fun j => by
        refine ⟨fun k => match k.val with | 0 => E j ⟨0, by omega⟩ | _ => E j ⟨1, by omega⟩, fun t => ?_⟩
        rw [sumFin2]; match t with
        | ⟨0, _⟩ => dsimp only [w2]; simp only [mkU2, mul_one_f, mul_zero_f, add_zero_f]
        | ⟨1, _⟩ => dsimp only [w2]; simp only [mkU2, mul_one_f, mul_zero_f, Field.zero_add]
        | ⟨2, _⟩ => dsimp only [w2]; simp only [mkU2, mul_zero_f, Field.zero_add]; exact hall j)
      omega
    have hex : ∃ j : Fin 3, E j ⟨2, by omega⟩ ≠ Field.zero :=
      Classical.byContradiction fun hno => hnotall fun j => Classical.byContradiction fun h => hno ⟨j, h⟩
    obtain ⟨i1, hi1⟩ := hex
    rcases hEsing i1 with h | h; exact ⟨i1, h, hi1⟩; exact absurd h hi1
  obtain ⟨i0, hi0_0, hi0_2⟩ := hex_a0
  obtain ⟨i1, hi1_0, hi1_2⟩ := hex_a2
  have hi01 : i0 ≠ i1 := fun h => hi0_0 (h ▸ hi1_0)
  -- Helper: any invertible pair `(j0, j1)` (`E j0 0 ≠ 0, E j0 2 = 0` and `E j1 0 = 0, E j1 2 ≠ 0`)
  -- CANNOT both be active on `qe` (`q3` or `q4`)!
  have hno_shared_extra : ∀ (j0 j1 : Fin 3),
      E j0 ⟨0, by omega⟩ ≠ Field.zero → E j0 ⟨2, by omega⟩ = Field.zero →
      E j1 ⟨0, by omega⟩ = Field.zero → E j1 ⟨2, by omega⟩ ≠ Field.zero →
      ∀ (qe qo : Fin 5), (qe = q3 ∧ qo = q4 ∨ qe = q4 ∧ qo = q3) →
      dotN (S.U qe) (E j0) ≠ Field.zero → dotN (S.U qe) (E j1) ≠ Field.zero → False := by
    intro j0 j1 hj0_0 hj0_2 hj1_0 hj1_2 qe qo hqeo hact0 hact1
    let α := dotN (S.U qe) (E j1)
    let β := -ᶠ(dotN (S.U qe) (E j0))
    let A : U2 F := fun t => α *ᶠ E j0 t +ᶠ β *ᶠ E j1 t
    have hA0 : A ⟨0, by omega⟩ ≠ Field.zero := by
      dsimp only [A]; rw [hj1_0, mul_zero_f, add_zero_f]
      intro hz; rcases (mul_eq_zero_iff _ _).mp hz with h | h
      · exact hact1 h
      · exact hj0_0 h
    have hA2 : A ⟨2, by omega⟩ ≠ Field.zero := by
      dsimp only [A]; rw [hj0_2, mul_zero_f, Field.zero_add]
      intro hz; rcases (mul_eq_zero_iff _ _).mp hz with h | h
      · have := congrArg (fun x => -ᶠx) h; rw [neg_neg_f, neg_zero_f] at this; exact hact0 this
      · exact hj1_2 h
    have hlb := ug2_invertible_sub_lb S A hA0 hA2
      (fun q => (q == idx j0) || (q == idx j1) || (q == qo))
      (fun q hq => by
        have hnq0 : q ≠ idx j0 := fun h => by simp only [h, beq_self_eq_true, Bool.true_or] at hq; exact Bool.noConfusion hq
        have hnq1 : q ≠ idx j1 := fun h => by simp only [h, beq_self_eq_true, Bool.or_true, Bool.true_or] at hq; exact Bool.noConfusion hq
        have hnqo : q ≠ qo := fun h => by simp only [h, beq_self_eq_true, Bool.or_true] at hq; exact Bool.noConfusion hq
        have hdA : dotN (S.U q) A = α *ᶠ dotN (S.U q) (E j0) +ᶠ β *ᶠ dotN (S.U q) (E j1) := by
          dsimp only [A]; rw [dotN_add_right, dotN_smul_right, dotN_smul_right]
        rw [hdA]
        by_cases hqqe : q = qe
        · subst hqqe; change α *ᶠ dotN (S.U q) (E j0) +ᶠ (-ᶠ(dotN (S.U q) (E j0))) *ᶠ α = Field.zero
          rw [neg_mul_f, Field.mul_comm (dotN (S.U q) (E j0)) α, Field.add_neg]
        · have hkb : dotN (S.U q) (E j0) = Field.zero ∧ dotN (S.U q) (E j1) = Field.zero := by
            rcases hcover q with rfl | rfl | rfl | rfl | rfl
            · exact ⟨hE_kill_idx ⟨0, by omega⟩ j0 (fun h => hnq0 (congrArg idx h)),
                     hE_kill_idx ⟨0, by omega⟩ j1 (fun h => hnq1 (congrArg idx h))⟩
            · exact ⟨hE_kill_idx ⟨1, by omega⟩ j0 (fun h => hnq0 (congrArg idx h)),
                     hE_kill_idx ⟨1, by omega⟩ j1 (fun h => hnq1 (congrArg idx h))⟩
            · exact ⟨hE_kill_idx ⟨2, by omega⟩ j0 (fun h => hnq0 (congrArg idx h)),
                     hE_kill_idx ⟨2, by omega⟩ j1 (fun h => hnq1 (congrArg idx h))⟩
            · rcases hqeo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd rfl hqqe
              · exact absurd rfl hnqo
            · rcases hqeo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd rfl hnqo
              · exact absurd rfl hqqe
          rw [hkb.1, hkb.2, mul_zero_f, mul_zero_f, Field.zero_add])
    have hle3 := countKeep_le3 (idx j0) (idx j1) qo; omega
  -- Helper: any invertible pair `(j0, j1)` CANNOT both kill the same extra `qo`!
  -- (Because `E j0 + E j1` is invertible and kills `{idx j2, qo}` → `≤ 3` active terms!)
  have hno_shared_kill : ∀ (j0 j1 : Fin 3),
      E j0 ⟨0, by omega⟩ ≠ Field.zero → E j0 ⟨2, by omega⟩ = Field.zero →
      E j1 ⟨0, by omega⟩ = Field.zero → E j1 ⟨2, by omega⟩ ≠ Field.zero →
      ∀ (qe qo : Fin 5), (qe = q3 ∧ qo = q4 ∨ qe = q4 ∧ qo = q3) →
      dotN (S.U qo) (E j0) = Field.zero → dotN (S.U qo) (E j1) = Field.zero → False := by
    intro j0 j1 hj0_0 hj0_2 hj1_0 hj1_2 qe qo hqeo hk0 hk1
    let A : U2 F := fun t => E j0 t +ᶠ E j1 t
    have hA0 : A ⟨0, by omega⟩ ≠ Field.zero := by dsimp only [A]; rw [hj1_0, add_zero_f]; exact hj0_0
    have hA2 : A ⟨2, by omega⟩ ≠ Field.zero := by dsimp only [A]; rw [hj0_2, Field.zero_add]; exact hj1_2
    have hlb := ug2_invertible_sub_lb S A hA0 hA2
      (fun q => (q == idx j0) || (q == idx j1) || (q == qe))
      (fun q hq => by
        have hnq0 : q ≠ idx j0 := fun h => by simp only [h, beq_self_eq_true, Bool.true_or] at hq; exact Bool.noConfusion hq
        have hnq1 : q ≠ idx j1 := fun h => by simp only [h, beq_self_eq_true, Bool.or_true, Bool.true_or] at hq; exact Bool.noConfusion hq
        have hnqe : q ≠ qe := fun h => by simp only [h, beq_self_eq_true, Bool.or_true] at hq; exact Bool.noConfusion hq
        dsimp only [A]; rw [dotN_add_right]
        rcases hcover q with rfl | rfl | rfl | rfl | rfl
        · rw [hE_kill_idx ⟨0, by omega⟩ j0 (fun h => hnq0 (congrArg idx h)),
              hE_kill_idx ⟨0, by omega⟩ j1 (fun h => hnq1 (congrArg idx h)), Field.zero_add]
        · rw [hE_kill_idx ⟨1, by omega⟩ j0 (fun h => hnq0 (congrArg idx h)),
              hE_kill_idx ⟨1, by omega⟩ j1 (fun h => hnq1 (congrArg idx h)), Field.zero_add]
        · rw [hE_kill_idx ⟨2, by omega⟩ j0 (fun h => hnq0 (congrArg idx h)),
              hE_kill_idx ⟨2, by omega⟩ j1 (fun h => hnq1 (congrArg idx h)), Field.zero_add]
        · rcases hqeo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl hnqe
          · rw [hk0, hk1, Field.zero_add]
        · rcases hqeo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hk0, hk1, Field.zero_add]
          · exact absurd rfl hnqe)
    have hle3 := countKeep_le3 (idx j0) (idx j1) qe; omega
  -- 5. Find the 3rd index `i2 : Fin 3` distinct from `i0, i1`
  have hex_i2 : ∃ i2 : Fin 3, i2 ≠ i0 ∧ i2 ≠ i1 := by
    have h01 : i0.val ≠ i1.val := fun h => hi01 (Fin.ext h)
    refine ⟨⟨3 - i0.val - i1.val, by omega⟩, fun h => ?_, fun h => ?_⟩
    · have hv := congrArg Fin.val h; dsimp only at hv; omega
    · have hv := congrArg Fin.val h; dsimp only at hv; omega
  obtain ⟨i2, hi20, hi21⟩ := hex_i2
  -- Helper: finish contradiction given `(qa, qb)` (`qa = q3, qb = q4` or swapped) where
  -- `E i0` is active on `qa` and kills `qb`, and `E i1` is active on `qb` and kills `qa`!
  have hfinish : ∀ (qa qb : Fin 5), (qa = q3 ∧ qb = q4 ∨ qa = q4 ∧ qb = q3) →
      dotN (S.U qa) (E i0) ≠ Field.zero → dotN (S.U qb) (E i0) = Field.zero →
      dotN (S.U qb) (E i1) ≠ Field.zero → dotN (S.U qa) (E i1) = Field.zero → False := by
    intro qa qb hqab h0a h0b h1b h1a
    have hqa_ne_qb : qa ≠ qb := by rcases hqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hq34; exact Ne.symm hq34
    -- Helper: `q ≠ idx j → q ≠ qx → dotN (S.U q) (E j) = 0` when `dotN (S.U qy) (E j) = 0`
    have hkill_except : ∀ (j : Fin 3) (qx qy : Fin 5), (qx = q3 ∧ qy = q4 ∨ qx = q4 ∧ qy = q3) →
        dotN (S.U qy) (E j) = Field.zero →
        ∀ q : Fin 5, q ≠ idx j → q ≠ qx → dotN (S.U q) (E j) = Field.zero := by
      intro j qx qy hqxy hky q hqj hqx
      rcases hcover q with rfl | rfl | rfl | rfl | rfl
      · exact hE_kill_idx ⟨0, by omega⟩ j (fun h => hqj (congrArg idx h))
      · exact hE_kill_idx ⟨1, by omega⟩ j (fun h => hqj (congrArg idx h))
      · exact hE_kill_idx ⟨2, by omega⟩ j (fun h => hqj (congrArg idx h))
      · rcases hqxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact absurd rfl hqx; exact hky
      · rcases hqxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hky; exact absurd rfl hqx
    -- Split on whether `E i2` kills `qb`, kills `qa`, or is active on BOTH!
    by_cases h2b : dotN (S.U qb) (E i2) = Field.zero
    · -- CASE A: `E i2` kills `qb` (same as `E i0`!)
      -- First: `E i2 2 = 0` (else `E i2 0 = 0`, so `(i0, i2)` is invertible and both kill `qb`!)
      have hi2_2 : E i2 ⟨2, by omega⟩ = Field.zero := by
        rcases hEsing i2 with h2_0 | h2_2
        · apply Classical.byContradiction; intro h2_2nz
          exact hno_shared_kill i0 i2 hi0_0 hi0_2 h2_0 h2_2nz qa qb hqab h0b h2b
        · exact h2_2
      -- Now `E i0 = (a0, b0, 0)` and `E i2 = (a2, b2, 0)` are linearly independent in `F^2`!
      have hdet_row : det2 (E i0 ⟨0, by omega⟩) (E i0 ⟨1, by omega⟩) (E i2 ⟨0, by omega⟩) (E i2 ⟨1, by omega⟩) ≠ Field.zero := by
        intro hdz; have heq := eq_of_sub_eq_zero _ _ hdz
        -- `(-E i2 0) * E i0 + (E i0 0) * E i2 = 0`, contradicting `hEind` since `E i0 0 ≠ 0`!
        let α : Fin 3 → F := fun j =>
          if j = i0 then -ᶠ(E i2 ⟨0, by omega⟩)
          else if j = i2 then E i0 ⟨0, by omega⟩
          else Field.zero
        have hα0 : ∀ t : Fin 3, sumFin 3 (fun j => α j *ᶠ E j t) = Field.zero := by
          intro t
          rw [sumFin_skipIdx 2 i0 (fun j => α j *ᶠ E j t)]
          obtain ⟨j2, hj2⟩ := exists_skipIdx i0 i2 hi20
          rw [sumFin_skipIdx 1 j2 (fun k => α (skipIdx i0 k) *ᶠ E (skipIdx i0 k) t), hj2]
          have hlast0 : sumFin 1 (fun m => α (skipIdx i0 (skipIdx j2 m)) *ᶠ E (skipIdx i0 (skipIdx j2 m)) t) = Field.zero := by
            change Field.zero +ᶠ α (skipIdx i0 (skipIdx j2 ⟨0, by omega⟩)) *ᶠ E _ t = Field.zero
            rw [Field.zero_add]
            have hn0 : skipIdx i0 (skipIdx j2 ⟨0, by omega⟩) ≠ i0 := skipIdx_ne_self i0 _
            have hn2 : skipIdx i0 (skipIdx j2 ⟨0, by omega⟩) ≠ i2 := fun h =>
              skipIdx_ne_self j2 _ (skipIdx_injective i0 (h.trans hj2.symm))
            have hαz : α (skipIdx i0 (skipIdx j2 ⟨0, by omega⟩)) = Field.zero := by
              dsimp only [α]; simp only [hn0, hn2, ite_false]
            rw [hαz, zero_mul_f]
          rw [hlast0, add_zero_f]
          have hα_i0 : α i0 = -ᶠ(E i2 ⟨0, by omega⟩) := by dsimp only [α]; simp only [ite_true]
          have hα_i2 : α i2 = E i0 ⟨0, by omega⟩ := by dsimp only [α]; simp only [hi20, ite_false, ite_true]
          rw [hα_i0, hα_i2]
          match t with
          | ⟨0, _⟩ => rw [neg_mul_f, Field.mul_comm (E i2 ⟨0, by omega⟩) (E i0 ⟨0, by omega⟩), neg_add_f]
          | ⟨1, _⟩ => rw [neg_mul_f, Field.mul_comm (E i2 ⟨0, by omega⟩) (E i0 ⟨1, by omega⟩), ← heq, neg_add_f]
          | ⟨2, _⟩ => rw [hi0_2, hi2_2, mul_zero_f, mul_zero_f, Field.zero_add]
        have hzero := hEind α hα0 i2
        dsimp only [α] at hzero; simp only [hi20, ite_false, ite_true] at hzero
        exact hi0_0 hzero
      -- Kernel `B0 ≠ 0` of `{V (idx i0), V (idx i2), V qa}` forces `ugMul (E i0) B0 = 0 ∧ ugMul (E i2) B0 = 0` → `B0 = 0`!
      let V3 : Fin 3 → M2 F := fun k => match k.val with | 0 => S.V (idx i0) | 1 => S.V (idx i2) | _ => S.V qa
      obtain ⟨B0, ⟨t0, ht0⟩, hBk⟩ := exists_nonzero_kernel 3 4 (by omega) V3
      have hV0 : dotN (S.V (idx i0)) B0 = Field.zero := by simpa only [V3] using hBk ⟨0, by omega⟩
      have hV2 : dotN (S.V (idx i2)) B0 = Field.zero := by simpa only [V3] using hBk ⟨1, by omega⟩
      have hVa : dotN (S.V qa) B0 = Field.zero := by simpa only [V3] using hBk ⟨2, by omega⟩
      have hm0 : ∀ t : Fin 4, ugMul (E i0) B0 t = Field.zero := by
        intro t; rw [S.correct (E i0) B0 t]
        rw [sumFin_ext _ (fun _ => Field.zero) (fun q => by
          by_cases h1 : q = idx i0; subst h1; rw [hV0, mul_zero_f, zero_mul_f]
          by_cases h2 : q = qa; subst h2; rw [hVa, mul_zero_f, zero_mul_f]
          rw [hkill_except i0 qa qb hqab h0b q h1 h2, zero_mul_f, zero_mul_f]), sumFin_zero]
      have hm2 : ∀ t : Fin 4, ugMul (E i2) B0 t = Field.zero := by
        intro t; rw [S.correct (E i2) B0 t]
        rw [sumFin_ext _ (fun _ => Field.zero) (fun q => by
          by_cases h1 : q = idx i2; subst h1; rw [hV2, mul_zero_f, zero_mul_f]
          by_cases h2 : q = qa; subst h2; rw [hVa, mul_zero_f, zero_mul_f]
          rw [hkill_except i2 qa qb hqab h2b q h1 h2, zero_mul_f, zero_mul_f]), sumFin_zero]
      obtain ⟨hb0, hb2⟩ := hom2x2_zero _ _ _ _ _ _ hdet_row (hm0 ⟨0, by omega⟩) (hm2 ⟨0, by omega⟩)
      obtain ⟨hb1, hb3⟩ := hom2x2_zero _ _ _ _ _ _ hdet_row (hm0 ⟨1, by omega⟩) (hm2 ⟨1, by omega⟩)
      match t0 with | ⟨0, _⟩ => exact ht0 hb0 | ⟨1, _⟩ => exact ht0 hb1 | ⟨2, _⟩ => exact ht0 hb2 | ⟨3, _⟩ => exact ht0 hb3
    · by_cases h2a : dotN (S.U qa) (E i2) = Field.zero
      · -- CASE B: `E i2` kills `qa` (same as `E i1`!)
        have hi2_0 : E i2 ⟨0, by omega⟩ = Field.zero := by
          rcases hEsing i2 with h2_0 | h2_2
          · exact h2_0
          · apply Classical.byContradiction; intro h2_0nz
            exact hno_shared_kill i2 i1 h2_0nz h2_2 hi1_0 hi1_2 qb qa (by rcases hqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩) h2a h1a
        -- Now `E i1 = (0, b1, d1)` and `E i2 = (0, b2, d2)` have `det2 b1 d1 b2 d2 ≠ 0`!
        have hdet_col : det2 (E i1 ⟨1, by omega⟩) (E i1 ⟨2, by omega⟩) (E i2 ⟨1, by omega⟩) (E i2 ⟨2, by omega⟩) ≠ Field.zero := by
          intro hdz; have heq := eq_of_sub_eq_zero _ _ hdz
          let α : Fin 3 → F := fun j =>
            if j = i1 then -ᶠ(E i2 ⟨2, by omega⟩)
            else if j = i2 then E i1 ⟨2, by omega⟩
            else Field.zero
          have hα0 : ∀ t : Fin 3, sumFin 3 (fun j => α j *ᶠ E j t) = Field.zero := by
            intro t
            rw [sumFin_skipIdx 2 i1 (fun j => α j *ᶠ E j t)]
            obtain ⟨j2, hj2⟩ := exists_skipIdx i1 i2 hi21
            rw [sumFin_skipIdx 1 j2 (fun k => α (skipIdx i1 k) *ᶠ E (skipIdx i1 k) t), hj2]
            have hlast0 : sumFin 1 (fun m => α (skipIdx i1 (skipIdx j2 m)) *ᶠ E (skipIdx i1 (skipIdx j2 m)) t) = Field.zero := by
              change Field.zero +ᶠ α (skipIdx i1 (skipIdx j2 ⟨0, by omega⟩)) *ᶠ E _ t = Field.zero
              rw [Field.zero_add]
              have hn1 : skipIdx i1 (skipIdx j2 ⟨0, by omega⟩) ≠ i1 := skipIdx_ne_self i1 _
              have hn2 : skipIdx i1 (skipIdx j2 ⟨0, by omega⟩) ≠ i2 := fun h =>
                skipIdx_ne_self j2 _ (skipIdx_injective i1 (h.trans hj2.symm))
              have hαz : α (skipIdx i1 (skipIdx j2 ⟨0, by omega⟩)) = Field.zero := by
                dsimp only [α]; simp only [hn1, hn2, ite_false]
              rw [hαz, zero_mul_f]
            rw [hlast0, add_zero_f]
            have hα_i1 : α i1 = -ᶠ(E i2 ⟨2, by omega⟩) := by dsimp only [α]; simp only [ite_true]
            have hα_i2 : α i2 = E i1 ⟨2, by omega⟩ := by dsimp only [α]; simp only [hi21, ite_false, ite_true]
            rw [hα_i1, hα_i2]
            match t with
            | ⟨0, _⟩ => rw [hi1_0, hi2_0, mul_zero_f, mul_zero_f, Field.zero_add]
            | ⟨1, _⟩ => rw [neg_mul_f, Field.mul_comm (E i2 ⟨2, by omega⟩) (E i1 ⟨1, by omega⟩), heq, Field.mul_comm (E i1 ⟨2, by omega⟩) (E i2 ⟨1, by omega⟩), neg_add_f]
            | ⟨2, _⟩ => rw [neg_mul_f, Field.mul_comm (E i2 ⟨2, by omega⟩) (E i1 ⟨2, by omega⟩), neg_add_f]
          have hzero := hEind α hα0 i2
          dsimp only [α] at hzero; simp only [hi21, ite_false, ite_true] at hzero
          exact hi1_2 hzero
        -- Both `E i1` and `E i2` force column relations on `S.W qb`, so `S.W qb = 0` → `2 ≤ 1`!
        have hWqb_rel : ∀ (j : Fin 3), E j ⟨0, by omega⟩ = Field.zero →
            dotN (S.U qa) (E j) = Field.zero →
            E j ⟨2, by omega⟩ *ᶠ S.W qb ⟨0, by omega⟩ = E j ⟨1, by omega⟩ *ᶠ S.W qb ⟨2, by omega⟩ ∧
            E j ⟨2, by omega⟩ *ᶠ S.W qb ⟨1, by omega⟩ = E j ⟨1, by omega⟩ *ᶠ S.W qb ⟨3, by omega⟩ := by
          intro j hj0 hja
          have hspan2 : ∀ B : M2 F, ∃ x0 x1 : F, ∀ t : Fin 4,
              ugMul (E j) B t = x0 *ᶠ S.W (idx j) t +ᶠ x1 *ᶠ S.W qb t := by
            intro B
            have hne_jqb : qb ≠ idx j := by
              rcases hqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · match j with | ⟨0, _⟩ => exact hq40 | ⟨1, _⟩ => exact hq41 | ⟨2, _⟩ => exact hq42
              · match j with | ⟨0, _⟩ => exact hq30 | ⟨1, _⟩ => exact hq31 | ⟨2, _⟩ => exact hq32
            refine ⟨dotN (S.U (idx j)) (E j) *ᶠ dotN (S.V (idx j)) B, dotN (S.U qb) (E j) *ᶠ dotN (S.V qb) B, fun t => ?_⟩
            rw [S.correct (E j) B t, sumFin_skipIdx 4 (idx j)]
            obtain ⟨jb, hjb⟩ := exists_skipIdx (idx j) qb hne_jqb
            rw [sumFin_skipIdx 3 jb (fun k => (dotN (S.U (skipIdx (idx j) k)) (E j) *ᶠ dotN (S.V (skipIdx (idx j) k)) B) *ᶠ S.W (skipIdx (idx j) k) t), hjb]
            have hrest : sumFin 3 (fun m => (dotN (S.U (skipIdx (idx j) (skipIdx jb m))) (E j) *ᶠ
                dotN (S.V (skipIdx (idx j) (skipIdx jb m))) B) *ᶠ S.W (skipIdx (idx j) (skipIdx jb m)) t) = Field.zero := by
              rw [sumFin_ext _ (fun _ => Field.zero) (fun m => by
                have hn1 : skipIdx (idx j) (skipIdx jb m) ≠ idx j := skipIdx_ne_self _ _
                have hn2 : skipIdx (idx j) (skipIdx jb m) ≠ qb := fun h =>
                  skipIdx_ne_self jb m (skipIdx_injective (idx j) (h.trans hjb.symm))
                rw [hkill_except j qb qa (by rcases hqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩) hja _ hn1 hn2, zero_mul_f, zero_mul_f]), sumFin_zero]
            rw [hrest, add_zero_f]
          have hrel_ug : ∀ B : M2 F,
              E j ⟨2, by omega⟩ *ᶠ ugMul (E j) B ⟨0, by omega⟩ = E j ⟨1, by omega⟩ *ᶠ ugMul (E j) B ⟨2, by omega⟩ ∧
              E j ⟨2, by omega⟩ *ᶠ ugMul (E j) B ⟨1, by omega⟩ = E j ⟨1, by omega⟩ *ᶠ ugMul (E j) B ⟨3, by omega⟩ := by
            intro B; constructor
            · change E j ⟨2, by omega⟩ *ᶠ (E j ⟨0, by omega⟩ *ᶠ B ⟨0, by omega⟩ +ᶠ E j ⟨1, by omega⟩ *ᶠ B ⟨2, by omega⟩) =
                     E j ⟨1, by omega⟩ *ᶠ (E j ⟨2, by omega⟩ *ᶠ B ⟨2, by omega⟩)
              rw [hj0, zero_mul_f, Field.zero_add, ← Field.mul_assoc, Field.mul_comm (E j ⟨2, by omega⟩) (E j ⟨1, by omega⟩), Field.mul_assoc]
            · change E j ⟨2, by omega⟩ *ᶠ (E j ⟨0, by omega⟩ *ᶠ B ⟨1, by omega⟩ +ᶠ E j ⟨1, by omega⟩ *ᶠ B ⟨3, by omega⟩) =
                     E j ⟨1, by omega⟩ *ᶠ (E j ⟨2, by omega⟩ *ᶠ B ⟨3, by omega⟩)
              rw [hj0, zero_mul_f, Field.zero_add, ← Field.mul_assoc, Field.mul_comm (E j ⟨2, by omega⟩) (E j ⟨1, by omega⟩), Field.mul_assoc]
          have hj12 : E j ⟨1, by omega⟩ ≠ Field.zero ∨ E j ⟨2, by omega⟩ ≠ Field.zero := by
            obtain ⟨t, ht⟩ := hEnz j
            match t with | ⟨0, _⟩ => exact absurd hj0 ht | ⟨1, _⟩ => exact Or.inl ht | ⟨2, _⟩ => exact Or.inr ht
          apply col_rel_inherited_by_W1 (S.W (idx j)) (S.W qb)
            (ugMul (E j) (stdBasis4 ⟨2, by omega⟩)) (ugMul (E j) (stdBasis4 ⟨3, by omega⟩))
            (E j ⟨1, by omega⟩) (E j ⟨2, by omega⟩)
          · intro α0 α1 hlin
            have h0' := hlin ⟨0, by omega⟩; have h1' := hlin ⟨1, by omega⟩
            have h2' := hlin ⟨2, by omega⟩; have h3' := hlin ⟨3, by omega⟩
            dsimp only [ugMul, stdBasis4] at h0' h1' h2' h3'
            simp only [mkM2, mul_one_f, mul_zero_f, add_zero_f, Field.zero_add] at h0' h1' h2' h3'
            rcases hj12 with h1 | h2
            · exact ⟨(mul_eq_zero_iff _ _).mp h0' |>.elim id (fun h => absurd h h1),
                     (mul_eq_zero_iff _ _).mp h1' |>.elim id (fun h => absurd h h1)⟩
            · exact ⟨(mul_eq_zero_iff _ _).mp h2' |>.elim id (fun h => absurd h h2),
                     (mul_eq_zero_iff _ _).mp h3' |>.elim id (fun h => absurd h h2)⟩
          · exact hspan2 (stdBasis4 ⟨2, by omega⟩)
          · exact hspan2 (stdBasis4 ⟨3, by omega⟩)
          · exact hrel_ug (stdBasis4 ⟨2, by omega⟩)
          · exact hrel_ug (stdBasis4 ⟨3, by omega⟩)
        obtain ⟨hr1_0, hr1_1⟩ := hWqb_rel i1 hi1_0 h1a
        obtain ⟨hr2_0, hr2_1⟩ := hWqb_rel i2 hi2_0 h2a
        have hdet' : det2 (E i1 ⟨2, by omega⟩) (-ᶠ(E i1 ⟨1, by omega⟩)) (E i2 ⟨2, by omega⟩) (-ᶠ(E i2 ⟨1, by omega⟩)) ≠ Field.zero := by
          intro hz; apply hdet_col; unfold det2 fsub at hz ⊢
          rw [mul_neg_f, neg_mul_f, neg_neg_f, Field.add_comm] at hz
          exact hz
        have heq0 : E i1 ⟨2, by omega⟩ *ᶠ S.W qb ⟨0, by omega⟩ +ᶠ (-ᶠ(E i1 ⟨1, by omega⟩)) *ᶠ S.W qb ⟨2, by omega⟩ = Field.zero := by
          rw [hr1_0, neg_mul_f, Field.add_neg]
        have heq1 : E i2 ⟨2, by omega⟩ *ᶠ S.W qb ⟨0, by omega⟩ +ᶠ (-ᶠ(E i2 ⟨1, by omega⟩)) *ᶠ S.W qb ⟨2, by omega⟩ = Field.zero := by
          rw [hr2_0, neg_mul_f, Field.add_neg]
        have heq2 : E i1 ⟨2, by omega⟩ *ᶠ S.W qb ⟨1, by omega⟩ +ᶠ (-ᶠ(E i1 ⟨1, by omega⟩)) *ᶠ S.W qb ⟨3, by omega⟩ = Field.zero := by
          rw [hr1_1, neg_mul_f, Field.add_neg]
        have heq3 : E i2 ⟨2, by omega⟩ *ᶠ S.W qb ⟨1, by omega⟩ +ᶠ (-ᶠ(E i2 ⟨1, by omega⟩)) *ᶠ S.W qb ⟨3, by omega⟩ = Field.zero := by
          rw [hr2_1, neg_mul_f, Field.add_neg]
        obtain ⟨hw0, hw2⟩ := hom2x2_zero _ _ _ _ _ _ hdet' heq0 heq1
        obtain ⟨hw1, hw3⟩ := hom2x2_zero _ _ _ _ _ _ hdet' heq2 heq3
        have hWqbz : ∀ t : Fin 4, S.W qb t = Field.zero := fun t => match t with
          | ⟨0, _⟩ => hw0 | ⟨1, _⟩ => hw1 | ⟨2, _⟩ => hw2 | ⟨3, _⟩ => hw3
        let S' : BilinearSchemeUG2 F 5 := {
          U := fun q => if q = qb then (fun _ => Field.zero) else S.U q
          V := S.V
          W := S.W
          correct := by
            intro A B t; rw [S.correct A B t]; apply sumFin_ext; intro q
            by_cases hq : q = qb
            · subst hq; simp only [ite_true, hWqbz t, mul_zero_f]
            · simp only [hq, ite_false]
        }
        have hlb := ug2_nonzero_sub_lb S' (E i1) (hEnz i1) (fun q => q == idx i1) (fun q hq => by
          dsimp only [S']
          by_cases hqqb : q = qb
          · simp only [hqqb, ite_true]; unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun _ => zero_mul_f _), sumFin_zero]
          · simp only [hqqb, ite_false]
            have hne_q1 : q ≠ idx i1 := fun h => by simp only [h, beq_self_eq_true] at hq; exact Bool.noConfusion hq
            exact hkill_except i1 qb qa (by rcases hqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩) h1a q hne_q1 hqqb)
        have hle1 := countKeep_eq_le1 (idx i1); omega
      · -- CASE C: `E i2` is active on BOTH `qa` AND `qb`!
        -- Then `E i2 0 = 0` (else `(i2, i1)` invertible sharing `qb`) AND `E i2 2 = 0` (else `(i0, i2)` invertible sharing `qa`)!
        have hi2_0 : E i2 ⟨0, by omega⟩ = Field.zero := by
          rcases hEsing i2 with h | h
          · exact h
          · apply Classical.byContradiction; intro h0nz
            exact hno_shared_extra i2 i1 h0nz h hi1_0 hi1_2 qb qa (by rcases hqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩) h2b h1b
        have hi2_2 : E i2 ⟨2, by omega⟩ = Field.zero := by
          rcases hEsing i2 with h | h
          · apply Classical.byContradiction; intro h2nz
            exact hno_shared_extra i0 i2 hi0_0 hi0_2 h h2nz qa qb hqab h0a h2a
          · exact h
        -- Construct `A = α E i0 + β E i1 + E i2` killing BOTH `qa` AND `qb` — invertible with `≤ 3` active terms!
        let α := -ᶠ(dotN (S.U qa) (E i2) *ᶠ Field.inv (dotN (S.U qa) (E i0)))
        let β := -ᶠ(dotN (S.U qb) (E i2) *ᶠ Field.inv (dotN (S.U qb) (E i1)))
        let A : U2 F := fun t => (α *ᶠ E i0 t +ᶠ β *ᶠ E i1 t) +ᶠ E i2 t
        have hαnz : α ≠ Field.zero := by
          intro hz; have h := congrArg (fun x => -ᶠx) hz; rw [neg_neg_f, neg_zero_f] at h
          rcases (mul_eq_zero_iff _ _).mp h with h1 | h2
          · exact h2a h1
          · have h1 := Field.mul_inv_cancel _ h0a; rw [h2, mul_zero_f] at h1; exact Field.one_ne_zero h1.symm
        have hβnz : β ≠ Field.zero := by
          intro hz; have h := congrArg (fun x => -ᶠx) hz; rw [neg_neg_f, neg_zero_f] at h
          rcases (mul_eq_zero_iff _ _).mp h with h1 | h2
          · exact h2b h1
          · have h1 := Field.mul_inv_cancel _ h1b; rw [h2, mul_zero_f] at h1; exact Field.one_ne_zero h1.symm
        have hA0 : A ⟨0, by omega⟩ ≠ Field.zero := by
          dsimp only [A]; rw [hi1_0, hi2_0, mul_zero_f, add_zero_f, add_zero_f]
          intro hz; rcases (mul_eq_zero_iff _ _).mp hz with h | h; exact hαnz h; exact hi0_0 h
        have hA2 : A ⟨2, by omega⟩ ≠ Field.zero := by
          dsimp only [A]; rw [hi0_2, hi2_2, mul_zero_f, Field.zero_add, add_zero_f]
          intro hz; rcases (mul_eq_zero_iff _ _).mp hz with h | h; exact hβnz h; exact hi1_2 h
        have hA_kill_qa : dotN (S.U qa) A = Field.zero := by
          dsimp only [A]; rw [dotN_add_right, dotN_add_right, dotN_smul_right, dotN_smul_right, h1a, mul_zero_f, add_zero_f]
          dsimp only [α]; rw [neg_mul_f, Field.mul_assoc, inv_mul_cancel_f _ h0a, mul_one_f, neg_add_f]
        have hA_kill_qb : dotN (S.U qb) A = Field.zero := by
          dsimp only [A]; rw [dotN_add_right, dotN_add_right, dotN_smul_right, dotN_smul_right, h0b, mul_zero_f, Field.zero_add]
          dsimp only [β]; rw [neg_mul_f, Field.mul_assoc, inv_mul_cancel_f _ h1b, mul_one_f, neg_add_f]
        have hlb := ug2_invertible_sub_lb S A hA0 hA2
          (fun q => (q == idx i0) || (q == idx i1) || (q == idx i2))
          (fun q hq => by
            have hn0 : q ≠ idx i0 := fun h => by simp only [h, beq_self_eq_true, Bool.true_or] at hq; exact Bool.noConfusion hq
            have hn1 : q ≠ idx i1 := fun h => by simp only [h, beq_self_eq_true, Bool.or_true, Bool.true_or] at hq; exact Bool.noConfusion hq
            have hn2 : q ≠ idx i2 := fun h => by simp only [h, beq_self_eq_true, Bool.or_true] at hq; exact Bool.noConfusion hq
            have h3in : ∀ i : Fin 3, i = i0 ∨ i = i1 ∨ i = i2 := by
              intro i
              by_cases h0 : i = i0
              · exact Or.inl h0
              · by_cases h1 : i = i1
                · exact Or.inr (Or.inl h1)
                · right; right; apply Fin.ext
                  have h0v : i.val ≠ i0.val := fun h => h0 (Fin.ext h)
                  have h1v : i.val ≠ i1.val := fun h => h1 (Fin.ext h)
                  have h01v : i0.val ≠ i1.val := fun h => hi01 (Fin.ext h)
                  have h20v : i2.val ≠ i0.val := fun h => hi20 (Fin.ext h)
                  have h21v : i2.val ≠ i1.val := fun h => hi21 (Fin.ext h)
                  omega
            rcases hcover q with rfl | rfl | rfl | rfl | rfl
            · rcases h3in ⟨0, by omega⟩ with h | h | h
              · exact absurd (congrArg idx h) hn0
              · exact absurd (congrArg idx h) hn1
              · exact absurd (congrArg idx h) hn2
            · rcases h3in ⟨1, by omega⟩ with h | h | h
              · exact absurd (congrArg idx h) hn0
              · exact absurd (congrArg idx h) hn1
              · exact absurd (congrArg idx h) hn2
            · rcases h3in ⟨2, by omega⟩ with h | h | h
              · exact absurd (congrArg idx h) hn0
              · exact absurd (congrArg idx h) hn1
              · exact absurd (congrArg idx h) hn2
            · rcases hqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hA_kill_qa; exact hA_kill_qb
            · rcases hqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hA_kill_qb; exact hA_kill_qa)
        have hle3 := countKeep_le3 (idx i0) (idx i1) (idx i2); omega
  -- 6. Apply `hfinish` using `hEact` + `hno_shared_extra` on `(i0, i1)`!
  rcases hEact i0 with h0_3 | h0_4
  · have h1_3 : dotN (S.U q3) (E i1) = Field.zero :=
      Classical.byContradiction fun h => hno_shared_extra i0 i1 hi0_0 hi0_2 hi1_0 hi1_2 q3 q4 (Or.inl ⟨rfl, rfl⟩) h0_3 h
    have h1_4 : dotN (S.U q4) (E i1) ≠ Field.zero := (hEact i1).elim (fun h => absurd h1_3 h) id
    have h0_4 : dotN (S.U q4) (E i0) = Field.zero :=
      Classical.byContradiction fun h => hno_shared_extra i0 i1 hi0_0 hi0_2 hi1_0 hi1_2 q4 q3 (Or.inr ⟨rfl, rfl⟩) h h1_4
    exact hfinish q3 q4 (Or.inl ⟨rfl, rfl⟩) h0_3 h0_4 h1_4 h1_3
  · have h1_4 : dotN (S.U q4) (E i1) = Field.zero :=
      Classical.byContradiction fun h => hno_shared_extra i0 i1 hi0_0 hi0_2 hi1_0 hi1_2 q4 q3 (Or.inr ⟨rfl, rfl⟩) h0_4 h
    have h1_3 : dotN (S.U q3) (E i1) ≠ Field.zero := (hEact i1).elim id (fun h => absurd h1_4 h)
    have h0_3 : dotN (S.U q3) (E i0) = Field.zero :=
      Classical.byContradiction fun h => hno_shared_extra i0 i1 hi0_0 hi0_2 hi1_0 hi1_2 q3 q4 (Or.inl ⟨rfl, rfl⟩) h h1_3
    exact hfinish q4 q3 (Or.inr ⟨rfl, rfl⟩) h0_4 h0_3 h1_3 h1_4

/-- **MAIN THEOREM (`ug2_rank_ge_6`):** Every exact bilinear scheme for `ug_2` over ANY `Field F` has `6 ≤ r`. -/
theorem ug2_rank_ge_6 {r : Nat} (S : BilinearSchemeUG2 F r) : 6 ≤ r := by
  apply Classical.byContradiction; intro hlt
  exact ug2_no_rank_5 (pad_ug_to_5 (by omega) S)

/-- **COMPLETE EXACT BILINEAR RANK THEOREM `R_F(ug_2) = 6` OVER AN ARBITRARY FIELD `F`.** -/
theorem ug2_exact_rank_6 :
    Nonempty (BilinearSchemeUG2 F 6) ∧ ∀ r < 6, ¬ Nonempty (BilinearSchemeUG2 F r) := by
  refine ⟨⟨ug2_rank6_universal⟩, fun r hr ⟨S⟩ => ?_⟩
  have h6 := ug2_rank_ge_6 S; omega

end UpperGeneral

/-! ## Section 3: Concrete `F_2`, `F_3` Instances & `5` Broken-Model Negative Controls -/

section ConcreteAndNegCtrls

instance instFieldF2 : Field Bool where
  zero := false; one := true; add := xor; mul := and; neg := id; inv := id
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
  zero := F3.z0; one := F3.z1; add := F3.add; mul := F3.mul; neg := F3.neg; inv := id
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

theorem ug2_exact_rank_F2 :
    Nonempty (BilinearSchemeUG2 Bool 6) ∧ ∀ r < 6, ¬ Nonempty (BilinearSchemeUG2 Bool r) :=
  ug2_exact_rank_6

theorem ug2_exact_rank_F3 :
    Nonempty (BilinearSchemeUG2 F3 6) ∧ ∀ r < 6, ¬ Nonempty (BilinearSchemeUG2 F3 r) :=
  ug2_exact_rank_6

/-- Negative Control 1: No rank-5 scheme for `ug_2` over ANY field `F`. -/
theorem neg_ctrl_ug2_no_rank5_arbitrary {F : Type} [Field F] :
    ¬ Nonempty (BilinearSchemeUG2 F 5) :=
  (ug2_exact_rank_6 (F := F)).2 5 (by omega)

/-- Negative Control 2: No rank-5 scheme for `ug_2` over `F_2` (`char = 2`). -/
theorem neg_ctrl_ug2_no_rank5_F2 : ¬ Nonempty (BilinearSchemeUG2 Bool 5) :=
  ug2_exact_rank_F2.2 5 (by omega)

/-- Negative Control 3: No rank-4 scheme for `ug_2` over `F_3` (`char = 3`). -/
theorem neg_ctrl_ug2_no_rank4_F3 : ¬ Nonempty (BilinearSchemeUG2 F3 4) :=
  ug2_exact_rank_F3.2 4 (by omega)

/-- Negative Control 4: Tampering `W 0` in `ug2_rank6_universal` breaks `I_2 * I_2` over `F_3`. -/
theorem neg_ctrl_ug2_tamper_fails :
    let S := ug2_rank6_universal (F := F3)
    let Wbad : Fin 6 → M2 F3 := fun q => if q.val = 0 then mkM2 F3.z0 F3.z0 F3.z0 F3.z0 else S.W q
    let U_I2 : U2 F3 := mkU2 F3.z1 F3.z0 F3.z1
    let M_I2 : M2 F3 := mkM2 F3.z1 F3.z0 F3.z0 F3.z1
    ugMul U_I2 M_I2 ⟨0, by omega⟩ ≠
      sumFin 6 (fun q => (dotN (S.U q) U_I2 *ᶠ dotN (S.V q) M_I2) *ᶠ Wbad q ⟨0, by omega⟩) := by
  decide

/-- Negative Control 5: Singular upper-triangular matrix `[[1, 1], [0, 0]]` has `A[2] = 0` (excluded from `ug2_invertible_sub_lb`). -/
theorem neg_ctrl_ug2_singular_has_zero_diag {F : Type} [Field F] :
    (mkU2 (Field.one : F) Field.one Field.zero) ⟨2, by omega⟩ = Field.zero := rfl

end ConcreteAndNegCtrls

#print axioms ug2_rank6_universal
#print axioms ug2_invertible_sub_lb
#print axioms ug2_nonzero_sub_lb
#print axioms ug2_no_rank_5
#print axioms ug2_rank_ge_6
#print axioms ug2_exact_rank_6
#print axioms ug2_exact_rank_F2
#print axioms ug2_exact_rank_F3
#print axioms neg_ctrl_ug2_no_rank5_arbitrary
#print axioms neg_ctrl_ug2_no_rank5_F2
#print axioms neg_ctrl_ug2_no_rank4_F3
#print axioms neg_ctrl_ug2_tamper_fails
#print axioms neg_ctrl_ug2_singular_has_zero_diag

end UpperGeneralW18
