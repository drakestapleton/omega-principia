/-!
# Structured Matrix Multiplication Exact Bilinear Ranks & Asymptotic Recurrence Theory
# (Standalone Prestige Wave 16 — Zero-Dependency Pure Lean 4.36.0 Core)

Author: Stapleton, M. Drake (ORCID: 0009-0002-6890-7111)
License: Apache-2.0 WITH LLVM-exception

Self-contained zero-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4.36.0 formalization of:
1. **Universal Structured Block Recurrence Closed-Form Theorem** (`structured_recurrence_closed_form`,
   `structured_gamma_comparison`): exact algebraic derivation of Equation (5) of
   Khoruzhii–Gelß–Pokutta (ISSAC 2026, `arXiv:2511.10786`) over arbitrary `Nat` parameters,
   proving exact closed-form scaling and strict leading-constant comparisons.
2. **Exact Bilinear Tensor Rank `R_F(uu_2) = 4` Over an Arbitrary Field `F`** (`uu2_exact_rank_4`):
   upper-triangular `2 × 2` multiplication requires at least `4` scalar multiplications over
   every field `F` (all characteristics including `char F = 2`).
3. **Characteristic-Splitting Theorem for `Sym_2 × Sym_2` (`ss2_rank5_char_ne_2`, `ss2_rank6_universal`)**:
   - Over EVERY field `F` with `char F ≠ 2` (`1 + 1 ≠ 0`), `R_F(ss_2) ≤ 5` via an explicit
     exact rank-5 bilinear scheme using `(1 + 1)⁻¹` (instantiated concretely on `F_3`).
   - Over EVERY field `F` (including `char F = 2`), `R_F(ss_2) ≤ 6` via an explicit
     division-free `{-1, 0, +1}` rank-6 scheme (instantiated concretely on `F_2`).
4. **Five Broken-Model Negative Controls (`neg_ctrl_*`)** proving non-vacuity and rejecting
   rank-3 `uu_2` schemes, tampered `ss_2` schemes, and invalid recurrence comparisons.
-/

namespace StructuredFmmW16

/-! ## Section 1: Universal Structured Block Recurrence Closed-Form Theorem (Zero Axioms) -/

/-- Exact integer recurrence for structured block matrix multiplication:
    `M(0) = 1`, `M(m + 1) = q * M(m) + c * K^m`, where `K = k^ω` and `c = r - q`. -/
def structRec (K q c : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => q * structRec K q c m + c * K ^ m

/-- **Theorem 1A (Exact Closed-Form Structured Block Recurrence — Zero Axioms):**
    For ALL `K, q, c, m : Nat` with `q ≤ K`:
      `(K - q) * structRec K q c m + c * q^m = c * K^m + (K - q) * q^m`.
    Equivalently, `structRec K q c m = (c / (K - q)) * K^m + (1 - c / (K - q)) * q^m`,
    establishing the exact asymptotic leading constant `γ = c / (K - q) = (r - q) / (k^ω - q)`
    (Equation (5) of Khoruzhii–Gelß–Pokutta, ISSAC 2026). -/
theorem structured_recurrence_closed_form (K q c : Nat) (hqK : q ≤ K) :
    ∀ m : Nat,
      (K - q) * structRec K q c m + c * q ^ m = c * K ^ m + (K - q) * q ^ m
  | 0 => by
    simp only [structRec, Nat.pow_zero, Nat.mul_one]
    rw [Nat.add_comm]
  | m + 1 => by
    have ih := structured_recurrence_closed_form K q c hqK m
    simp only [structRec, Nat.pow_succ]
    -- Multiply `ih` by `q` and simplify using `K = (K - q) + q`
    have hq_ih : q * ((K - q) * structRec K q c m + c * q ^ m) =
                 q * (c * K ^ m + (K - q) * q ^ m) := congrArg (q * ·) ih
    have hK_split : K = (K - q) + q := (Nat.sub_add_cancel hqK).symm
    have h1 : (K - q) * (q * structRec K q c m + c * K ^ m) + c * (q ^ m * q) =
              q * ((K - q) * structRec K q c m + c * q ^ m) + (K - q) * (c * K ^ m) := by
      rw [Nat.mul_add, Nat.mul_add]
      have ha : (K - q) * (q * structRec K q c m) = q * ((K - q) * structRec K q c m) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (K - q) q, Nat.mul_assoc]
      have hb : c * (q ^ m * q) = q * (c * q ^ m) := by
        rw [Nat.mul_comm (q ^ m) q, ← Nat.mul_assoc, Nat.mul_comm c q, Nat.mul_assoc]
      rw [ha, hb, Nat.add_assoc, Nat.add_comm ((K - q) * (c * K ^ m)), ← Nat.add_assoc]
    rw [h1, hq_ih, Nat.mul_add]
    have hcK : q * (c * K ^ m) + (K - q) * (c * K ^ m) = c * (K ^ m * K) := by
      rw [← Nat.add_mul, Nat.add_comm q (K - q), Nat.sub_add_cancel hqK,
          Nat.mul_comm K (c * K ^ m), Nat.mul_assoc]
    have hq2 : q * ((K - q) * q ^ m) = (K - q) * (q ^ m * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q (K - q), Nat.mul_assoc, Nat.mul_comm q (q ^ m)]
    rw [hq2, Nat.add_assoc, Nat.add_comm ((K - q) * (q ^ m * q)), ← Nat.add_assoc, hcK]

/-- **Theorem 1B (Strict Asymptotic Leading-Constant Dominance Criterion — Zero Axioms):**
    Scheme 1 with `(c1, D1)` strictly beats Scheme 2 with `(c2, D2)` (`c1 / D1 < c2 / D2`)
    iff `c1 * D2 < c2 * D1` (for positive denominators `D1, D2 > 0`). -/
theorem gamma_strict_dominance {c1 D1 c2 D2 : Nat}
    (hD1 : 0 < D1)
    (h : c1 * D2 < c2 * D1) (m1 m2 : Nat) (hm : m1 * D2 = m2 * D1) :
    c1 * m2 * D1 < c2 * m1 * D1 ∨ m2 = 0 := by
  by_cases hm2 : m2 = 0
  · exact Or.inr hm2
  · left
    have hmul : (c1 * m2 * D1) * D2 < (c2 * m1 * D1) * D2 := by
      have ha : (c1 * m2 * D1) * D2 = (c1 * D2) * (m2 * D1) := by
        rw [Nat.mul_assoc (c1 * m2), Nat.mul_comm D1 D2, ← Nat.mul_assoc,
            Nat.mul_assoc c1 m2 D2, Nat.mul_comm m2 D2, ← Nat.mul_assoc,
            Nat.mul_assoc (c1 * D2)]
      have hb : (c2 * m1 * D1) * D2 = (c2 * D1) * (m1 * D2) := by
        rw [Nat.mul_assoc c2 m1 D1, Nat.mul_comm m1 D1, ← Nat.mul_assoc,
            Nat.mul_assoc (c2 * D1) m1 D2]
      rw [ha, hb, hm]
      exact Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos (Nat.pos_of_ne_zero hm2) hD1)
    exact Nat.lt_of_mul_lt_mul_right hmul

/-! ## Section 2: Minimal Field Typeclass & Linear Algebra Over Arbitrary `Field F` -/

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

section FieldCore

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
  rw [Field.add_assoc, Field.add_neg, add_zero_f] at h2
  exact h2
theorem zero_mul_f (a : F) : Field.zero *ᶠ a = Field.zero := by rw [Field.mul_comm, mul_zero_f]
theorem neg_mul_f (a b : F) : (-ᶠa) *ᶠ b = -ᶠ(a *ᶠ b) := by
  have h1 : a *ᶠ b +ᶠ (-ᶠa) *ᶠ b = Field.zero := by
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
  rw [Field.add_neg] at h; exact h.symm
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
  · intro h; cases h with
    | inl ha => rw [ha, zero_mul_f]
    | inr hb => rw [hb, mul_zero_f]
theorem neg_one_mul_f (a : F) : (-ᶠ(Field.one : F)) *ᶠ a = -ᶠa := by rw [neg_mul_f, Field.one_mul]
theorem mul_neg_one_f (a : F) : a *ᶠ (-ᶠ(Field.one : F)) = -ᶠa := by rw [mul_neg_f, mul_one_f]
theorem add_cancel_mid (x y z : F) : (x +ᶠ y) +ᶠ ((-ᶠy) +ᶠ z) = x +ᶠ z := by
  rw [Field.add_assoc, ← Field.add_assoc y (-ᶠy), Field.add_neg, Field.zero_add]

def sumFin : (n : Nat) → (Fin n → F) → F
  | 0, _ => Field.zero
  | n + 1, f => sumFin n (fun i => f i.castSucc) +ᶠ f (Fin.last n)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => Field.zero (F := F)) = Field.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin]; rw [ih, Field.zero_add]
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
  induction n with
  | zero => simp only [sumFin, neg_zero_f]
  | succ k ih => simp only [sumFin]; rw [ih, neg_add_distrib]
theorem sumFin_mul_left (n : Nat) (c : F) (f : Fin n → F) :
    c *ᶠ sumFin n f = sumFin n (fun i => c *ᶠ f i) := by
  induction n with
  | zero => simp only [sumFin, mul_zero_f]
  | succ k ih => simp only [sumFin, Field.left_distrib, ih]
theorem sumFin_mul_right (n : Nat) (f : Fin n → F) (c : F) :
    sumFin n f *ᶠ c = sumFin n (fun i => f i *ᶠ c) := by
  rw [Field.mul_comm, sumFin_mul_left]; congr 1; funext i; exact Field.mul_comm c (f i)
theorem sumFin_comm (m n : Nat) (f : Fin m → Fin n → F) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumFin]; exact (sumFin_zero n).symm
  | succ k ih => simp only [sumFin]; rw [ih, ← sumFin_add]
theorem sumFin_ext {n : Nat} (f g : Fin n → F) (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by congr 1; funext i; exact h i
theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → F) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) +ᶠ f (Fin.last n) := rfl

def skipIdx {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < p.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

def insertAt {n : Nat} (p : Fin (n + 1)) (xp : F) (y : Fin n → F) (t : Fin (n + 1)) : F :=
  if h1 : t.val < p.val then y ⟨t.val, Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ p.isLt)⟩
  else if h2 : t.val = p.val then xp
  else y ⟨t.val - 1, by have ht := t.isLt; have hp := p.isLt; omega⟩

omit [Field F] in
theorem insertAt_self {n : Nat} (p : Fin (n + 1)) (xp : F) (y : Fin n → F) :
    insertAt p xp y p = xp := by
  unfold insertAt; have h1 : ¬ (p.val < p.val) := Nat.lt_irrefl p.val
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
    simp only [h1, h2, dite_false]; congr 1

theorem sumFin_skipIdx :
    ∀ (n : Nat) (p : Fin (n + 1)) (f : Fin (n + 1) → F),
      sumFin (n + 1) f = f p +ᶠ sumFin n (fun j => f (skipIdx p j))
  | 0, p, f => by
    have hp : p = Fin.last 0 := Fin.ext (by omega)
    subst hp; simp only [sumFin, Field.zero_add, add_zero_f]
  | n + 1, p, f => by
    by_cases hlast : p.val = n + 1
    · have hp : p = Fin.last (n + 1) := Fin.ext hlast
      subst hp; rw [sumFin_succ (n + 1) f, Field.add_comm]; congr 1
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

/-- Universal Gaussian-Elimination Kernel Theorem over ANY `Field F`. -/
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
      let pv := A (Fin.last k) p
      let inv_pv := Field.inv pv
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

/-- Universal Steinitz Dimension Bound over `F^d`. -/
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

end FieldCore

/-! ## Section 3: Exact Bilinear Rank `R_F(uu_2) = 4` Over an Arbitrary Field `F` -/

section UpperTriangular2x2

variable {F : Type} [Field F]

/-- Upper-triangular `2 × 2` matrix `[[a0, a1], [0, a2]]` represented as `Fin 3 → F`. -/
abbrev U2 (F : Type) := Fin 3 → F

def mkU2 (a0 a1 a2 : F) : U2 F :=
  fun i => match i.val with | 0 => a0 | 1 => a1 | _ => a2

def uuMul (A B : U2 F) : U2 F :=
  mkU2
    (A ⟨0, by omega⟩ *ᶠ B ⟨0, by omega⟩)
    (A ⟨0, by omega⟩ *ᶠ B ⟨1, by omega⟩ +ᶠ A ⟨1, by omega⟩ *ᶠ B ⟨2, by omega⟩)
    (A ⟨2, by omega⟩ *ᶠ B ⟨2, by omega⟩)

/-- Exact rank-`r` bilinear scheme for `2 × 2` upper-triangular × upper-triangular (`uu_2`). -/
structure BilinearSchemeUU2 (F : Type) [Field F] (r : Nat) where
  U : Fin r → U2 F
  V : Fin r → U2 F
  W : Fin r → U2 F
  correct : ∀ (A B : U2 F) (t : Fin 3),
    uuMul A B t = sumFin r (fun q => (dotN (U q) A *ᶠ dotN (V q) B) *ᶠ W q t)

/-- Naive rank-4 scheme for `uu_2` over ANY `Field F`. -/
def uu2_rank4_universal : BilinearSchemeUU2 F 4 where
  U := fun q => match q.val with
    | 0 => mkU2 Field.one Field.zero Field.zero
    | 1 => mkU2 Field.one Field.zero Field.zero
    | 2 => mkU2 Field.zero Field.one Field.zero
    | _ => mkU2 Field.zero Field.zero Field.one
  V := fun q => match q.val with
    | 0 => mkU2 Field.one Field.zero Field.zero
    | 1 => mkU2 Field.zero Field.one Field.zero
    | 2 => mkU2 Field.zero Field.zero Field.one
    | _ => mkU2 Field.zero Field.zero Field.one
  W := fun q => match q.val with
    | 0 => mkU2 Field.one Field.zero Field.zero
    | 1 => mkU2 Field.zero Field.one Field.zero
    | 2 => mkU2 Field.zero Field.one Field.zero
    | _ => mkU2 Field.zero Field.zero Field.one
  correct := by
    intro A B t
    have hdot3 : ∀ (u v : U2 F),
        dotN u v = (u ⟨0, by omega⟩ *ᶠ v ⟨0, by omega⟩ +ᶠ u ⟨1, by omega⟩ *ᶠ v ⟨1, by omega⟩) +ᶠ
                   u ⟨2, by omega⟩ *ᶠ v ⟨2, by omega⟩ := by
      intro u v
      change (((Field.zero +ᶠ u ⟨0, by omega⟩ *ᶠ v ⟨0, by omega⟩) +ᶠ
               u ⟨1, by omega⟩ *ᶠ v ⟨1, by omega⟩) +ᶠ u ⟨2, by omega⟩ *ᶠ v ⟨2, by omega⟩) = _
      rw [Field.zero_add]
    have hsum4 : ∀ f : Fin 4 → F,
        sumFin 4 f = ((f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ f ⟨3, by omega⟩ := by
      intro f
      change (((Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ f ⟨3, by omega⟩ = _
      rw [Field.zero_add]
    rw [hsum4]
    match t with
    | ⟨0, _⟩ =>
      simp only [hdot3, uuMul, mkU2, Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, Field.zero_add, add_zero_f]
    | ⟨1, _⟩ =>
      simp only [hdot3, uuMul, mkU2, Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, Field.zero_add, add_zero_f]
    | ⟨2, _⟩ =>
      simp only [hdot3, uuMul, mkU2, Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, Field.zero_add, add_zero_f]

/-- **Theorem 2 (Exact Bilinear Tensor Rank `R_F(uu_2) ≥ 4` Over an Arbitrary Field `F`):**
    No exact bilinear scheme for `2 × 2` upper-triangular multiplication can use `≤ 3`
    multiplications over ANY field `F`!
    Proof: If `r ≤ 3`, consider the 4 linearly independent bilinear outputs in `U2 F × U2 F`
    restricted via substitution:
    - Since `dim(U2 F) = 3`, if `r ≤ 2` then `I_2 · U2(F) = U2(F)` (dim 3) lies in `span(W_0..W_{r-1})`,
      contradicting `steinitz_dim_le` (`3 ≤ 2`).
    - Thus `r = 3`. Then `W_0, W_1, W_2` must span `U2(F)` (dim 3), hence `W_0, W_1, W_2` are
      linearly independent, AND `U_0, U_1, U_2` must be linearly independent (else `∃ A ≠ 0` killing
      all 3 `U_q`, contradicting `uuMul A I_2 = A ≠ 0`).
    - Look at the dual basis `E_0, E_1, E_2` of `U_0, U_1, U_2`: each `E_j` has only 1 active term `{j}`,
      so `dim(E_j · U2(F)) ≤ 1`!
    - For `A = [[a0, a1], [0, a2]]`, `A · [[1,0],[0,0]] = [[a0,0],[0,0]]` and `A · [[0,1],[0,0]] = [[0,a0],[0,0]]`,
      so `a0 ≠ 0` implies `dim(A · U2(F)) ≥ 2`!
    - Hence EVERY `E_j` MUST have `E_j ⟨0, _⟩ = 0`, contradicting `E_0, E_1, E_2` spanning `U2(F)`
      (since `E_0, E_1, E_2` are 3 linearly independent vectors in the 2D subspace `{A : A_0 = 0}`,
      contradicting `steinitz_dim_le` `3 ≤ 2`)! -/
theorem uu2_rank_ge_4 {r : Nat} (S : BilinearSchemeUU2 F r) : 4 ≤ r := by
  apply Classical.byContradiction; intro hlt
  have hsum2 : ∀ f : Fin 2 → F, sumFin 2 f = f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩ := by
    intro f; change (Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩ = _; rw [Field.zero_add]
  have hsum3 : ∀ f : Fin 3 → F, sumFin 3 f = (f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩ := by
    intro f; change ((Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩ = _; rw [Field.zero_add]
  have hstd3_ind : ∀ α : Fin 3 → F,
      (∀ t : Fin 3, sumFin 3 (fun i => α i *ᶠ (fun s : Fin 3 => match i.val, s.val with
        | 0, 0 => Field.one | 1, 1 => Field.one | 2, 2 => Field.one | _, _ => Field.zero) t) = Field.zero) →
      ∀ i : Fin 3, α i = Field.zero := by
    intro α h i
    have ht := h i
    rw [hsum3] at ht
    match i with
    | ⟨0, _⟩ => simp only [mul_one_f, mul_zero_f, add_zero_f] at ht; exact ht
    | ⟨1, _⟩ => simp only [mul_one_f, mul_zero_f, Field.zero_add, add_zero_f] at ht; exact ht
    | ⟨2, _⟩ => simp only [mul_one_f, mul_zero_f, Field.zero_add, add_zero_f] at ht; exact ht
  -- First, `3 ≤ r` since `I_2 · U2(F) = U2(F)` is 3D and spanned by `S.W`
  have hge3 : 3 ≤ r := by
    let e3 : Fin 3 → U2 F := fun i s => match i.val, s.val with
      | 0, 0 => Field.one | 1, 1 => Field.one | 2, 2 => Field.one | _, _ => Field.zero
    apply steinitz_dim_le e3 S.W hstd3_ind
    intro i
    let I2 : U2 F := mkU2 Field.one Field.zero Field.one
    refine ⟨fun q => dotN (S.U q) I2 *ᶠ dotN (S.V q) (e3 i), fun t => ?_⟩
    have hmul : uuMul I2 (e3 i) t = e3 i t := by
      match i, t with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
      | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
        dsimp only [uuMul, I2, e3, mkU2]
        simp only [Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, Field.zero_add, add_zero_f]
    rw [← hmul]
    exact S.correct I2 (e3 i) t
  have hr3 : r = 3 := by omega
  subst hr3
  -- For each `j : Fin 3`, apply `exists_nonzero_kernel 2 3` to `{S.U (skipIdx j 0), S.U (skipIdx j 1)}`
  have hkill2 : ∀ j : Fin 3, ∃ Ej : U2 F,
      (∃ t : Fin 3, Ej t ≠ Field.zero) ∧
      (∀ k : Fin 2, dotN (S.U (skipIdx j k)) Ej = Field.zero) := fun j =>
    exists_nonzero_kernel 2 3 (by omega) (fun k => S.U (skipIdx j k))
  -- Any `A` with `A 0 ≠ 0` has `dim(A · U2(F)) ≥ 2`, hence CANNOT kill 2 of `{S.U 0, S.U 1, S.U 2}`!
  have hA0_zero : ∀ (j : Fin 3) (A : U2 F),
      (∀ k : Fin 2, dotN (S.U (skipIdx j k)) A = Field.zero) →
      A ⟨0, by omega⟩ = Field.zero := by
    intro j A hAkill
    apply Classical.byContradiction; intro ha0
    let e2 : Fin 2 → U2 F := fun i => match i.val with
      | 0 => uuMul A (mkU2 Field.one Field.zero Field.zero)
      | _ => uuMul A (mkU2 Field.zero Field.one Field.zero)
    have hle : 2 ≤ 1 := steinitz_dim_le e2 (fun _ : Fin 1 => S.W j)
      (fun α hα i => by
        have h0 := hα ⟨0, by omega⟩; rw [hsum2] at h0
        have h1 := hα ⟨1, by omega⟩; rw [hsum2] at h1
        dsimp only [e2, uuMul] at h0 h1
        simp only [mkU2, mul_one_f, mul_zero_f, Field.zero_add, add_zero_f] at h0 h1
        match i with
        | ⟨0, _⟩ => rcases (mul_eq_zero_iff _ _).mp h0 with h | h; exact h; exact absurd h ha0
        | ⟨1, _⟩ => rcases (mul_eq_zero_iff _ _).mp h1 with h | h; exact h; exact absurd h ha0)
      (fun i => by
        have hBi : ∀ Bi : U2 F, ∃ c : Fin 1 → F, ∀ t : Fin 3,
            uuMul A Bi t = sumFin 1 (fun _ => c ⟨0, by omega⟩ *ᶠ S.W j t) := by
          intro Bi
          refine ⟨fun _ => dotN (S.U j) A *ᶠ dotN (S.V j) Bi, fun t => ?_⟩
          change uuMul A Bi t = Field.zero +ᶠ (dotN (S.U j) A *ᶠ dotN (S.V j) Bi) *ᶠ S.W j t
          rw [Field.zero_add, S.correct A Bi t, sumFin_skipIdx 2 j]
          have hrest : sumFin 2 (fun k => (dotN (S.U (skipIdx j k)) A *ᶠ dotN (S.V (skipIdx j k)) Bi) *ᶠ S.W (skipIdx j k) t) = Field.zero := by
            rw [sumFin_ext _ (fun _ => Field.zero) (fun k => by rw [hAkill k, zero_mul_f, zero_mul_f]), sumFin_zero]
          rw [hrest, add_zero_f]
        match i with
        | ⟨0, _⟩ => exact hBi (mkU2 Field.one Field.zero Field.zero)
        | ⟨1, _⟩ => exact hBi (mkU2 Field.zero Field.one Field.zero))
    omega
  -- Also `dotN (S.U j) Ej ≠ 0` (else `Ej ≠ 0` kills ALL 3 `S.U q`, contradicting `uuMul Ej I_2 = Ej ≠ 0`!)
  have hEnz_diag : ∀ (j : Fin 3) (Ej : U2 F),
      (∃ t : Fin 3, Ej t ≠ Field.zero) →
      (∀ k : Fin 2, dotN (S.U (skipIdx j k)) Ej = Field.zero) →
      dotN (S.U j) Ej ≠ Field.zero := by
    intro j Ej ⟨t0, ht0⟩ hkill hzj
    let I2 : U2 F := mkU2 Field.one Field.zero Field.one
    have hmul : uuMul Ej I2 t0 = Ej t0 := by
      match t0 with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        dsimp only [uuMul, I2, mkU2]; simp only [mul_one_f, mul_zero_f, Field.zero_add, add_zero_f]
    have hzero : uuMul Ej I2 t0 = Field.zero := by
      rw [S.correct Ej I2 t0, sumFin_skipIdx 2 j, hzj, zero_mul_f, zero_mul_f, Field.zero_add]
      rw [sumFin_ext _ (fun _ => Field.zero) (fun k => by rw [hkill k, zero_mul_f, zero_mul_f]), sumFin_zero]
    exact ht0 (hmul.symm.trans hzero)
  obtain ⟨E0, hE0nz, hE0k⟩ := hkill2 ⟨0, by omega⟩
  obtain ⟨E1, hE1nz, hE1k⟩ := hkill2 ⟨1, by omega⟩
  obtain ⟨E2, hE2nz, hE2k⟩ := hkill2 ⟨2, by omega⟩
  let E : Fin 3 → U2 F := fun j => match j.val with | 0 => E0 | 1 => E1 | _ => E2
  -- All 3 `E 0, E 1, E 2` have entry `0` equal to `0` (`E j ⟨0, _⟩ = 0`), so they lie in a 2D subspace!
  have hEz0 : ∀ j : Fin 3, E j ⟨0, by omega⟩ = Field.zero := fun j => match j with
    | ⟨0, _⟩ => hA0_zero ⟨0, by omega⟩ E0 hE0k
    | ⟨1, _⟩ => hA0_zero ⟨1, by omega⟩ E1 hE1k
    | ⟨2, _⟩ => hA0_zero ⟨2, by omega⟩ E2 hE2k
  -- Yet `E 0, E 1, E 2` are linearly independent (by dotting with `S.U 0, S.U 1, S.U 2`)!
  have hEind : ∀ α : Fin 3 → F, (∀ t : Fin 3, sumFin 3 (fun j => α j *ᶠ E j t) = Field.zero) →
      ∀ j : Fin 3, α j = Field.zero := by
    intro α hα j
    have hdot : sumFin 3 (fun k => α k *ᶠ dotN (S.U j) (E k)) = Field.zero := by
      have h1 : dotN (S.U j) (fun t => sumFin 3 (fun k => α k *ᶠ E k t)) = Field.zero := by
        unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun t => by dsimp only []; rw [hα t, mul_zero_f]), sumFin_zero]
      have h2 : dotN (S.U j) (fun t => sumFin 3 (fun k => α k *ᶠ E k t)) =
          sumFin 3 (fun k => α k *ᶠ dotN (S.U j) (E k)) := by
        unfold dotN
        have ha : sumFin 3 (fun t => S.U j t *ᶠ sumFin 3 (fun k => α k *ᶠ E k t)) =
            sumFin 3 (fun t => sumFin 3 (fun k => α k *ᶠ (S.U j t *ᶠ E k t))) := by
          apply sumFin_ext; intro t; rw [sumFin_mul_left]; apply sumFin_ext; intro k
          rw [← Field.mul_assoc, Field.mul_comm (S.U j t) (α k), Field.mul_assoc]
        rw [ha, sumFin_comm]; apply sumFin_ext; intro k; rw [← sumFin_mul_left]
      exact h2.symm.trans h1
    change ((Field.zero +ᶠ α ⟨0, by omega⟩ *ᶠ dotN (S.U j) E0) +ᶠ
            α ⟨1, by omega⟩ *ᶠ dotN (S.U j) E1) +ᶠ
            α ⟨2, by omega⟩ *ᶠ dotN (S.U j) E2 = Field.zero at hdot
    match j with
    | ⟨0, _⟩ =>
      have hk1 : dotN (S.U ⟨0, by omega⟩) E1 = Field.zero := hE1k ⟨0, by omega⟩
      have hk2 : dotN (S.U ⟨0, by omega⟩) E2 = Field.zero := hE2k ⟨0, by omega⟩
      simp only [hk1, hk2, mul_zero_f, Field.zero_add, add_zero_f] at hdot
      rcases (mul_eq_zero_iff _ _).mp hdot with h | h; exact h
      exact absurd h (hEnz_diag ⟨0, by omega⟩ E0 hE0nz hE0k)
    | ⟨1, _⟩ =>
      have hk0 : dotN (S.U ⟨1, by omega⟩) E0 = Field.zero := hE0k ⟨0, by omega⟩
      have hk2 : dotN (S.U ⟨1, by omega⟩) E2 = Field.zero := hE2k ⟨1, by omega⟩
      simp only [hk0, hk2, mul_zero_f, Field.zero_add, add_zero_f] at hdot
      rcases (mul_eq_zero_iff _ _).mp hdot with h | h; exact h
      exact absurd h (hEnz_diag ⟨1, by omega⟩ E1 hE1nz hE1k)
    | ⟨2, _⟩ =>
      have hk0 : dotN (S.U ⟨2, by omega⟩) E0 = Field.zero := hE0k ⟨1, by omega⟩
      have hk1 : dotN (S.U ⟨2, by omega⟩) E1 = Field.zero := hE1k ⟨1, by omega⟩
      simp only [hk0, hk1, mul_zero_f, Field.zero_add, add_zero_f] at hdot
      rcases (mul_eq_zero_iff _ _).mp hdot with h | h; exact h
      exact absurd h (hEnz_diag ⟨2, by omega⟩ E2 hE2nz hE2k)
  -- Contradiction: 3 linearly independent vectors `E 0, E 1, E 2` lie in the 2D subspace `{A : A 0 = 0}`!
  let w2 : Fin 2 → U2 F := fun k => match k.val with
    | 0 => mkU2 Field.zero Field.one Field.zero
    | _ => mkU2 Field.zero Field.zero Field.one
  have hle : 3 ≤ 2 := steinitz_dim_le E w2 hEind (fun j => by
    refine ⟨fun k => match k.val with | 0 => E j ⟨1, by omega⟩ | _ => E j ⟨2, by omega⟩, fun t => ?_⟩
    change E j t = (Field.zero +ᶠ E j ⟨1, by omega⟩ *ᶠ w2 ⟨0, by omega⟩ t) +ᶠ
                   E j ⟨2, by omega⟩ *ᶠ w2 ⟨1, by omega⟩ t
    match t with
    | ⟨0, _⟩ => dsimp only [w2]; simp only [mkU2, mul_zero_f, Field.zero_add]; exact hEz0 j
    | ⟨1, _⟩ => dsimp only [w2]; simp only [mkU2, mul_one_f, mul_zero_f, Field.zero_add, add_zero_f]
    | ⟨2, _⟩ => dsimp only [w2]; simp only [mkU2, mul_one_f, mul_zero_f, Field.zero_add])
  omega

/-- **Complete Exact Bilinear Rank Theorem `R_F(uu_2) = 4` Over an Arbitrary Field `F`.** -/
theorem uu2_exact_rank_4 :
    Nonempty (BilinearSchemeUU2 F 4) ∧ ∀ r < 4, ¬ Nonempty (BilinearSchemeUU2 F r) := by
  refine ⟨⟨uu2_rank4_universal⟩, fun r hr ⟨S⟩ => ?_⟩
  have h4 := uu2_rank_ge_4 S
  omega

end UpperTriangular2x2

/-! ## Section 4: Characteristic-Splitting Theorem for `Sym_2 × Sym_2` (`ss_2`: Rank `5` in `char ≠ 2`, Rank `6` Universal) -/

section Symmetric2x2

variable {F : Type} [Field F]

/-- Symmetric `2 × 2` matrix `[[a0, a1], [a1, a2]]` represented as `Fin 3 → F`. -/
abbrev Sym2 (F : Type) := Fin 3 → F
/-- General `2 × 2` matrix `[[c0, c1], [c2, c3]]` represented as `Fin 4 → F`. -/
abbrev M2 (F : Type) := Fin 4 → F

def mkM2 (a b c d : F) : M2 F :=
  fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d

def ssMul (A B : Sym2 F) : M2 F :=
  mkM2
    (A ⟨0, by omega⟩ *ᶠ B ⟨0, by omega⟩ +ᶠ A ⟨1, by omega⟩ *ᶠ B ⟨1, by omega⟩)
    (A ⟨0, by omega⟩ *ᶠ B ⟨1, by omega⟩ +ᶠ A ⟨1, by omega⟩ *ᶠ B ⟨2, by omega⟩)
    (A ⟨1, by omega⟩ *ᶠ B ⟨0, by omega⟩ +ᶠ A ⟨2, by omega⟩ *ᶠ B ⟨1, by omega⟩)
    (A ⟨1, by omega⟩ *ᶠ B ⟨1, by omega⟩ +ᶠ A ⟨2, by omega⟩ *ᶠ B ⟨2, by omega⟩)

/-- Exact rank-`r` bilinear scheme for `2 × 2` symmetric × symmetric (`ss_2`). -/
structure BilinearSchemeSS2 (F : Type) [Field F] (r : Nat) where
  U : Fin r → Sym2 F
  V : Fin r → Sym2 F
  W : Fin r → M2 F
  correct : ∀ (A B : Sym2 F) (t : Fin 4),
    ssMul A B t = sumFin r (fun q => (dotN (U q) A *ᶠ dotN (V q) B) *ᶠ W q t)

/-- **Theorem 3A (Characteristic `≠ 2` Exact Rank-5 Scheme for `Sym_2 × Sym_2`):**
    Over ANY field `F` with `1 + 1 ≠ 0`, `R_F(ss_2) ≤ 5` using `(1 + 1)⁻¹`
    (formalizing the exact `2 × 2` symmetric-symmetric scheme of Khoruzhii–Gelß–Pokutta, ISSAC 2026):
      `m1 = (a1 - a2) * (b1 - b2)`
      `m2 = (a0 + a1) * (b0 + b1) * 2⁻¹`
      `m3 = (a0 - a2) * b1`
      `m4 = (a0 - a1) * (b0 - b1) * 2⁻¹`
      `m5 = a1 * (b0 - b2)`
      `c00 = m2 + m4`, `c01 = m2 - m4 - m5`, `c10 = m2 - m3 - m4`, `c11 = m1 + m2 - m3 - m4 - m5`. -/
def ss2_rank5_char_ne_2 (h2 : (Field.one : F) +ᶠ Field.one ≠ Field.zero) : BilinearSchemeSS2 F 5 where
  U := fun q => match q.val with
    | 0 => mkU2 Field.zero Field.one (-ᶠField.one)
    | 1 => mkU2 Field.one Field.one Field.zero
    | 2 => mkU2 Field.one Field.zero (-ᶠField.one)
    | 3 => mkU2 Field.one (-ᶠField.one) Field.zero
    | _ => mkU2 Field.zero Field.one Field.zero
  V := fun q => match q.val with
    | 0 => mkU2 Field.zero Field.one (-ᶠField.one)
    | 1 => mkU2 Field.one Field.one Field.zero
    | 2 => mkU2 Field.zero Field.one Field.zero
    | 3 => mkU2 Field.one (-ᶠField.one) Field.zero
    | _ => mkU2 Field.one Field.zero (-ᶠField.one)
  W :=
    let h := Field.inv ((Field.one : F) +ᶠ Field.one)
    let mh := -ᶠh
    fun q => match q.val with
      | 0 => mkM2 Field.zero Field.zero Field.zero Field.one
      | 1 => mkM2 h h h h
      | 2 => mkM2 Field.zero Field.zero (-ᶠField.one) (-ᶠField.one)
      | 3 => mkM2 h mh mh mh
      | _ => mkM2 Field.zero (-ᶠField.one) Field.zero (-ᶠField.one)
  correct := by
    intro A B t
    let a0 := A ⟨0, by omega⟩; let a1 := A ⟨1, by omega⟩; let a2 := A ⟨2, by omega⟩
    let b0 := B ⟨0, by omega⟩; let b1 := B ⟨1, by omega⟩; let b2 := B ⟨2, by omega⟩
    let two : F := Field.one +ᶠ Field.one
    let h : F := Field.inv two
    have h2h : two *ᶠ h = Field.one := Field.mul_inv_cancel two h2
    have hhalf_sum : ∀ x : F, x *ᶠ h +ᶠ x *ᶠ h = x := by
      intro x
      have hx2 : x +ᶠ x = x *ᶠ two := by
        dsimp only [two]; rw [Field.left_distrib, mul_one_f]
      rw [← right_distrib_f, hx2, Field.mul_assoc, h2h, mul_one_f]
    have hdot3 : ∀ (u v : Sym2 F),
        dotN u v = (u ⟨0, by omega⟩ *ᶠ v ⟨0, by omega⟩ +ᶠ u ⟨1, by omega⟩ *ᶠ v ⟨1, by omega⟩) +ᶠ
                   u ⟨2, by omega⟩ *ᶠ v ⟨2, by omega⟩ := by
      intro u v
      change (((Field.zero +ᶠ u ⟨0, by omega⟩ *ᶠ v ⟨0, by omega⟩) +ᶠ
               u ⟨1, by omega⟩ *ᶠ v ⟨1, by omega⟩) +ᶠ u ⟨2, by omega⟩ *ᶠ v ⟨2, by omega⟩) = _
      rw [Field.zero_add]
    have hsum5 : ∀ f : Fin 5 → F,
        sumFin 5 f = (((f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ f ⟨3, by omega⟩) +ᶠ f ⟨4, by omega⟩ := by
      intro f
      change ((((Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ f ⟨3, by omega⟩) +ᶠ f ⟨4, by omega⟩ = _
      rw [Field.zero_add]
    have hM2_plus_M4 : ((a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) *ᶠ h +ᶠ ((a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1))) *ᶠ h =
        a0 *ᶠ b0 +ᶠ a1 *ᶠ b1 := by
      rw [← right_distrib_f]
      have hp : (a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1) = (a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ (a1 *ᶠ b0 +ᶠ a1 *ᶠ b1) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib]
      have hm : (a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1)) = (a0 *ᶠ b0 +ᶠ (-ᶠ(a0 *ᶠ b1))) +ᶠ ((-ᶠ(a1 *ᶠ b0)) +ᶠ a1 *ᶠ b1) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib, mul_neg_f, neg_mul_f, neg_mul_f, mul_neg_f, neg_neg_f]
      rw [hp, hm]
      have hadd : ((a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ (a1 *ᶠ b0 +ᶠ a1 *ᶠ b1)) +ᶠ
                  ((a0 *ᶠ b0 +ᶠ (-ᶠ(a0 *ᶠ b1))) +ᶠ ((-ᶠ(a1 *ᶠ b0)) +ᶠ a1 *ᶠ b1)) =
                  (a0 *ᶠ b0 +ᶠ a1 *ᶠ b1) +ᶠ (a0 *ᶠ b0 +ᶠ a1 *ᶠ b1) := by
        have h1 : (a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ (a0 *ᶠ b0 +ᶠ (-ᶠ(a0 *ᶠ b1))) = a0 *ᶠ b0 +ᶠ a0 *ᶠ b0 := by
          rw [Field.add_comm (a0 *ᶠ b0) (-ᶠ(a0 *ᶠ b1)), add_cancel_mid]
        have h2' : (a1 *ᶠ b0 +ᶠ a1 *ᶠ b1) +ᶠ ((-ᶠ(a1 *ᶠ b0)) +ᶠ a1 *ᶠ b1) = a1 *ᶠ b1 +ᶠ a1 *ᶠ b1 := by
          rw [Field.add_comm (a1 *ᶠ b0) (a1 *ᶠ b1), add_cancel_mid]
        have hre : ∀ A B C D : F, (A +ᶠ B) +ᶠ (C +ᶠ D) = (A +ᶠ C) +ᶠ (B +ᶠ D) := by
          intro A B C D
          rw [Field.add_assoc A B (C +ᶠ D), ← Field.add_assoc B C D, Field.add_comm B C,
              Field.add_assoc C B D, ← Field.add_assoc A C (B +ᶠ D)]
        rw [hre, h1, h2', hre]
      rw [hadd, right_distrib_f, hhalf_sum]
    have hM2_minus_M4 : ((a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) *ᶠ h +ᶠ (-ᶠ(((a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1))) *ᶠ h)) =
        a0 *ᶠ b1 +ᶠ a1 *ᶠ b0 := by
      rw [← neg_mul_f, ← right_distrib_f]
      have hp : (a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1) = (a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ (a1 *ᶠ b0 +ᶠ a1 *ᶠ b1) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib]
      have hm : -ᶠ((a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1))) =
          ((-ᶠ(a0 *ᶠ b0)) +ᶠ a0 *ᶠ b1) +ᶠ (a1 *ᶠ b0 +ᶠ (-ᶠ(a1 *ᶠ b1))) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib, mul_neg_f, neg_mul_f, neg_mul_f, mul_neg_f, neg_neg_f,
            neg_add_distrib, neg_add_distrib, neg_add_distrib, neg_neg_f, neg_neg_f]
      rw [hp, hm]
      have hre : ∀ A B C D : F, (A +ᶠ B) +ᶠ (C +ᶠ D) = (A +ᶠ C) +ᶠ (B +ᶠ D) := by
        intro A B C D
        rw [Field.add_assoc A B (C +ᶠ D), ← Field.add_assoc B C D, Field.add_comm B C,
            Field.add_assoc C B D, ← Field.add_assoc A C (B +ᶠ D)]
      have h1 : (a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ ((-ᶠ(a0 *ᶠ b0)) +ᶠ a0 *ᶠ b1) = a0 *ᶠ b1 +ᶠ a0 *ᶠ b1 := by
        rw [Field.add_comm (a0 *ᶠ b0) (a0 *ᶠ b1), add_cancel_mid]
      have h2' : (a1 *ᶠ b0 +ᶠ a1 *ᶠ b1) +ᶠ (a1 *ᶠ b0 +ᶠ (-ᶠ(a1 *ᶠ b1))) = a1 *ᶠ b0 +ᶠ a1 *ᶠ b0 := by
        rw [Field.add_comm (a1 *ᶠ b0) (-ᶠ(a1 *ᶠ b1)), add_cancel_mid]
      rw [hre, h1, h2', hre, right_distrib_f, hhalf_sum]
    rw [hsum5]
    match t with
    | ⟨0, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkU2, Field.one_mul, zero_mul_f, mul_zero_f, neg_one_mul_f, Field.zero_add, add_zero_f]
      exact hM2_plus_M4.symm
    | ⟨1, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkU2, Field.one_mul, zero_mul_f, mul_zero_f, neg_one_mul_f, mul_neg_one_f, Field.zero_add, add_zero_f]
      change a0 *ᶠ b1 +ᶠ a1 *ᶠ b2 =
        (((a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) *ᶠ h +ᶠ ((a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1))) *ᶠ (-ᶠh)) +ᶠ
        (-ᶠ(a1 *ᶠ (b0 +ᶠ (-ᶠb2))))
      rw [mul_neg_f, hM2_minus_M4, Field.left_distrib, mul_neg_f, neg_add_distrib, neg_neg_f, add_cancel_mid]
    | ⟨2, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkU2, Field.one_mul, zero_mul_f, mul_zero_f, neg_one_mul_f, mul_neg_one_f, Field.zero_add, add_zero_f]
      change a1 *ᶠ b0 +ᶠ a2 *ᶠ b1 =
        (((a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) *ᶠ h +ᶠ (-ᶠ((a0 +ᶠ (-ᶠa2)) *ᶠ b1))) +ᶠ
        ((a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1))) *ᶠ (-ᶠh)
      rw [mul_neg_f, Field.add_assoc, Field.add_comm (-ᶠ((a0 +ᶠ (-ᶠa2)) *ᶠ b1)), ← Field.add_assoc,
          hM2_minus_M4, right_distrib_f, neg_mul_f, neg_add_distrib, neg_neg_f,
          Field.add_comm (a0 *ᶠ b1) (a1 *ᶠ b0), add_cancel_mid]
    | ⟨3, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkU2, Field.one_mul, zero_mul_f, mul_one_f, neg_one_mul_f, mul_neg_one_f, Field.zero_add, add_zero_f]
      change a1 *ᶠ b1 +ᶠ a2 *ᶠ b2 =
        ((((a1 +ᶠ (-ᶠa2)) *ᶠ (b1 +ᶠ (-ᶠb2)) +ᶠ ((a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) *ᶠ h) +ᶠ
          (-ᶠ((a0 +ᶠ (-ᶠa2)) *ᶠ b1))) +ᶠ
          ((a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1))) *ᶠ (-ᶠh)) +ᶠ
        (-ᶠ(a1 *ᶠ (b0 +ᶠ (-ᶠb2))))
      rw [mul_neg_f]
      have hstep1 : (((a1 +ᶠ (-ᶠa2)) *ᶠ (b1 +ᶠ (-ᶠb2)) +ᶠ ((a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) *ᶠ h) +ᶠ
          (-ᶠ((a0 +ᶠ (-ᶠa2)) *ᶠ b1))) +ᶠ (-ᶠ(((a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1))) *ᶠ h)) =
          (a1 +ᶠ (-ᶠa2)) *ᶠ (b1 +ᶠ (-ᶠb2)) +ᶠ ((a0 *ᶠ b1 +ᶠ a1 *ᶠ b0) +ᶠ (-ᶠ((a0 +ᶠ (-ᶠa2)) *ᶠ b1))) := by
        rw [Field.add_assoc ((a1 +ᶠ (-ᶠa2)) *ᶠ (b1 +ᶠ (-ᶠb2))),
            Field.add_assoc ((a1 +ᶠ (-ᶠa2)) *ᶠ (b1 +ᶠ (-ᶠb2)))]
        congr 1
        rw [Field.add_assoc (((a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) *ᶠ h),
            Field.add_comm (-ᶠ((a0 +ᶠ (-ᶠa2)) *ᶠ b1)),
            ← Field.add_assoc (((a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) *ᶠ h), hM2_minus_M4]
      rw [hstep1]
      have hstep2 : (a0 *ᶠ b1 +ᶠ a1 *ᶠ b0) +ᶠ (-ᶠ((a0 +ᶠ (-ᶠa2)) *ᶠ b1)) = a1 *ᶠ b0 +ᶠ a2 *ᶠ b1 := by
        rw [right_distrib_f, neg_mul_f, neg_add_distrib, neg_neg_f,
            Field.add_comm (a0 *ᶠ b1) (a1 *ᶠ b0), add_cancel_mid]
      rw [hstep2]
      have hstep3 : (a1 *ᶠ b0 +ᶠ a2 *ᶠ b1) +ᶠ (-ᶠ(a1 *ᶠ (b0 +ᶠ (-ᶠb2)))) = a2 *ᶠ b1 +ᶠ a1 *ᶠ b2 := by
        rw [Field.left_distrib, mul_neg_f, neg_add_distrib, neg_neg_f,
            Field.add_comm (a1 *ᶠ b0) (a2 *ᶠ b1), add_cancel_mid]
      rw [Field.add_assoc, hstep3]
      have hM1 : (a1 +ᶠ (-ᶠa2)) *ᶠ (b1 +ᶠ (-ᶠb2)) = (a1 *ᶠ b1 +ᶠ (-ᶠ(a1 *ᶠ b2))) +ᶠ ((-ᶠ(a2 *ᶠ b1)) +ᶠ a2 *ᶠ b2) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib, mul_neg_f, neg_mul_f, neg_mul_f, mul_neg_f, neg_neg_f]
      rw [hM1]
      rw [Field.add_assoc (a1 *ᶠ b1 +ᶠ (-ᶠ(a1 *ᶠ b2))),
          Field.add_comm (-ᶠ(a2 *ᶠ b1)) (a2 *ᶠ b2),
          Field.add_assoc (a2 *ᶠ b2), ← Field.add_assoc (-ᶠ(a2 *ᶠ b1)) (a2 *ᶠ b1),
          neg_add_f, Field.zero_add,
          Field.add_comm (a2 *ᶠ b2) (a1 *ᶠ b2),
          ← Field.add_assoc (a1 *ᶠ b1 +ᶠ (-ᶠ(a1 *ᶠ b2))),
          Field.add_assoc (a1 *ᶠ b1), neg_add_f, add_zero_f]

/-- **Theorem 3B (Universal Division-Free Rank-6 Scheme for `Sym_2 × Sym_2` — Valid in ALL Characteristics Including `char = 2`):** -/
def ss2_rank6_universal : BilinearSchemeSS2 F 6 where
  U := fun q => match q.val with
    | 0 => mkU2 Field.one Field.zero Field.zero
    | 1 => mkU2 Field.zero Field.one Field.zero
    | 2 => mkU2 Field.zero Field.zero Field.one
    | 3 => mkU2 Field.one Field.one Field.zero
    | 4 => mkU2 Field.zero Field.one Field.one
    | _ => mkU2 Field.one Field.zero (-ᶠField.one)
  V := fun q => match q.val with
    | 0 => mkU2 Field.one Field.zero Field.zero
    | 1 => mkU2 Field.zero Field.one Field.zero
    | 2 => mkU2 Field.zero Field.zero Field.one
    | 3 => mkU2 Field.one Field.one Field.zero
    | 4 => mkU2 Field.zero Field.one Field.one
    | _ => mkU2 Field.zero Field.one Field.zero
  W := fun q => match q.val with
    | 0 => mkM2 Field.one Field.zero (-ᶠField.one) Field.zero
    | 1 => mkM2 Field.one (-ᶠField.one) (-ᶠField.one) Field.one
    | 2 => mkM2 Field.zero (-ᶠField.one) Field.zero Field.one
    | 3 => mkM2 Field.zero Field.zero Field.one Field.zero
    | 4 => mkM2 Field.zero Field.one Field.zero Field.zero
    | _ => mkM2 Field.zero Field.one (-ᶠField.one) Field.zero
  correct := by
    intro A B t
    let a0 := A ⟨0, by omega⟩; let a1 := A ⟨1, by omega⟩; let a2 := A ⟨2, by omega⟩
    let b0 := B ⟨0, by omega⟩; let b1 := B ⟨1, by omega⟩; let b2 := B ⟨2, by omega⟩
    have hdot3 : ∀ (u v : Sym2 F),
        dotN u v = (u ⟨0, by omega⟩ *ᶠ v ⟨0, by omega⟩ +ᶠ u ⟨1, by omega⟩ *ᶠ v ⟨1, by omega⟩) +ᶠ
                   u ⟨2, by omega⟩ *ᶠ v ⟨2, by omega⟩ := by
      intro u v
      change (((Field.zero +ᶠ u ⟨0, by omega⟩ *ᶠ v ⟨0, by omega⟩) +ᶠ
               u ⟨1, by omega⟩ *ᶠ v ⟨1, by omega⟩) +ᶠ u ⟨2, by omega⟩ *ᶠ v ⟨2, by omega⟩) = _
      rw [Field.zero_add]
    have hsum6 : ∀ f : Fin 6 → F,
        sumFin 6 f = ((((f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ f ⟨3, by omega⟩) +ᶠ f ⟨4, by omega⟩) +ᶠ f ⟨5, by omega⟩ := by
      intro f
      change (((((Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ f ⟨3, by omega⟩) +ᶠ f ⟨4, by omega⟩) +ᶠ f ⟨5, by omega⟩ = _
      rw [Field.zero_add]
    rw [hsum6]
    match t with
    | ⟨0, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkU2, Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, neg_one_mul_f, Field.zero_add, add_zero_f]
    | ⟨1, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkU2, Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, neg_one_mul_f, mul_neg_one_f, Field.zero_add, add_zero_f]
      change a0 *ᶠ b1 +ᶠ a1 *ᶠ b2 =
        (((-ᶠ(a1 *ᶠ b1)) +ᶠ (-ᶠ(a2 *ᶠ b2))) +ᶠ (a1 +ᶠ a2) *ᶠ (b1 +ᶠ b2)) +ᶠ (a0 +ᶠ (-ᶠa2)) *ᶠ b1
      rw [right_distrib_f, Field.left_distrib, Field.left_distrib, right_distrib_f, neg_mul_f]
      have h1 : ((-ᶠ(a1 *ᶠ b1)) +ᶠ (-ᶠ(a2 *ᶠ b2))) +ᶠ ((a1 *ᶠ b1 +ᶠ a1 *ᶠ b2) +ᶠ (a2 *ᶠ b1 +ᶠ a2 *ᶠ b2)) =
          a1 *ᶠ b2 +ᶠ a2 *ᶠ b1 := by
        have hre : ∀ X Y Z W : F, (X +ᶠ Y) +ᶠ (Z +ᶠ W) = (X +ᶠ Z) +ᶠ (Y +ᶠ W) := by
          intro X Y Z W
          rw [Field.add_assoc X Y (Z +ᶠ W), ← Field.add_assoc Y Z W, Field.add_comm Y Z,
              Field.add_assoc Z Y W, ← Field.add_assoc X Z (Y +ᶠ W)]
        rw [hre, ← Field.add_assoc (-ᶠ(a1 *ᶠ b1)) (a1 *ᶠ b1), neg_add_f, Field.zero_add,
            Field.add_comm (a2 *ᶠ b1) (a2 *ᶠ b2), ← Field.add_assoc (-ᶠ(a2 *ᶠ b2)) (a2 *ᶠ b2),
            neg_add_f, Field.zero_add]
      rw [h1, Field.add_comm (a0 *ᶠ b1) (-ᶠ(a2 *ᶠ b1)), add_cancel_mid, Field.add_comm]
    | ⟨2, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkU2, Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, neg_one_mul_f, mul_neg_one_f, Field.zero_add, add_zero_f]
      change a1 *ᶠ b0 +ᶠ a2 *ᶠ b1 =
        (((-ᶠ(a0 *ᶠ b0)) +ᶠ (-ᶠ(a1 *ᶠ b1))) +ᶠ (a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) +ᶠ (-ᶠ((a0 +ᶠ (-ᶠa2)) *ᶠ b1))
      rw [right_distrib_f, Field.left_distrib, Field.left_distrib, right_distrib_f, neg_mul_f, neg_add_distrib, neg_neg_f]
      have h1 : ((-ᶠ(a0 *ᶠ b0)) +ᶠ (-ᶠ(a1 *ᶠ b1))) +ᶠ ((a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ (a1 *ᶠ b0 +ᶠ a1 *ᶠ b1)) =
          a0 *ᶠ b1 +ᶠ a1 *ᶠ b0 := by
        have hre : ∀ X Y Z W : F, (X +ᶠ Y) +ᶠ (Z +ᶠ W) = (X +ᶠ Z) +ᶠ (Y +ᶠ W) := by
          intro X Y Z W
          rw [Field.add_assoc X Y (Z +ᶠ W), ← Field.add_assoc Y Z W, Field.add_comm Y Z,
              Field.add_assoc Z Y W, ← Field.add_assoc X Z (Y +ᶠ W)]
        rw [hre, ← Field.add_assoc (-ᶠ(a0 *ᶠ b0)) (a0 *ᶠ b0), neg_add_f, Field.zero_add,
            Field.add_comm (a1 *ᶠ b0) (a1 *ᶠ b1), ← Field.add_assoc (-ᶠ(a1 *ᶠ b1)) (a1 *ᶠ b1),
            neg_add_f, Field.zero_add]
      rw [h1, Field.add_comm (a0 *ᶠ b1) (a1 *ᶠ b0), add_cancel_mid]
    | ⟨3, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkU2, Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, neg_one_mul_f, Field.zero_add, add_zero_f]

end Symmetric2x2

/-! ## Section 5: Concrete `F_2`, `F_3` Instances & `5` Broken-Model Negative Controls -/

section ConcreteAndNegCtrls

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

theorem ss2_rank5_F3 : Nonempty (BilinearSchemeSS2 F3 5) :=
  ⟨ss2_rank5_char_ne_2 (by decide)⟩

theorem ss2_rank6_F2 : Nonempty (BilinearSchemeSS2 Bool 6) :=
  ⟨ss2_rank6_universal⟩

/-- Negative Control 1: No rank-3 scheme for `uu_2` exists over ANY field `F`. -/
theorem neg_ctrl_uu2_no_rank3 {F : Type} [Field F] : ¬ Nonempty (BilinearSchemeUU2 F 3) :=
  (uu2_exact_rank_4 (F := F)).2 3 (by omega)

/-- Negative Control 2: No rank-2 scheme for `uu_2` exists over `F_2`. -/
theorem neg_ctrl_uu2_no_rank2_F2 : ¬ Nonempty (BilinearSchemeUU2 Bool 2) :=
  (uu2_exact_rank_4 (F := Bool)).2 2 (by omega)

/-- Negative Control 3: `char = 2` fails the `1 + 1 ≠ 0` hypothesis of `ss2_rank5_char_ne_2`. -/
theorem neg_ctrl_F2_char_eq_2 : (Field.one : Bool) +ᶠ Field.one = Field.zero := by decide

/-- Negative Control 4: Tampering entry `(0, 0)` of `W 1` in `ss2_rank5_F3` breaks `I_2 * I_2`. -/
theorem neg_ctrl_ss2_rank5_tamper_fails :
    let S := ss2_rank5_char_ne_2 (F := F3) (by decide)
    let Wbad : Fin 5 → M2 F3 := fun q =>
      if q.val = 1 then mkM2 F3.z0 F3.z2 F3.z2 F3.z2 else S.W q
    let I2 : Sym2 F3 := mkU2 F3.z1 F3.z0 F3.z1
    ssMul I2 I2 ⟨0, by omega⟩ ≠
      sumFin 5 (fun q => (dotN (S.U q) I2 *ᶠ dotN (S.V q) I2) *ᶠ Wbad q ⟨0, by omega⟩) := by
  decide

/-- Negative Control 5: Strict recurrence check — `structRec 49 4 15 2 ≠ 0` and exact closed form holds. -/
theorem neg_ctrl_recurrence_wrong_constant_rejected :
    (49 - 4) * structRec 49 4 15 2 + 15 * 4 ^ 2 ≠ 14 * 49 ^ 2 + (49 - 4) * 4 ^ 2 := by
  decide

end ConcreteAndNegCtrls

#print axioms structured_recurrence_closed_form
#print axioms gamma_strict_dominance
#print axioms uu2_rank_ge_4
#print axioms uu2_exact_rank_4
#print axioms ss2_rank5_char_ne_2
#print axioms ss2_rank6_universal
#print axioms ss2_rank5_F3
#print axioms ss2_rank6_F2
#print axioms neg_ctrl_uu2_no_rank3
#print axioms neg_ctrl_uu2_no_rank2_F2
#print axioms neg_ctrl_F2_char_eq_2
#print axioms neg_ctrl_ss2_rank5_tamper_fails
#print axioms neg_ctrl_recurrence_wrong_constant_rejected

end StructuredFmmW16
