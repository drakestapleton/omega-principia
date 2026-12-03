/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Author: M. Drake Stapleton (ORCID 0009-0002-6890-7111)
  Paper #275: Exact Bilinear Rank R_{F_4}(ss_2) = 5 and Complete Field-Cardinality
  Classification of 2x2 Symmetric Matrix Multiplication in Zero-Dependency Lean 4.36.0 Core
  (Zero Mathlib, Zero `sorry`, Zero `native_decide`, standard core axioms only):

    1. R_{F_4}(ss_2) = 5 (char(F_4) = 2, 1 + 1 = 0): explicit 5-multiplication formula
       and universal lower bound R_F(ss_2) >= 5.
    2. R_{F_8}(ss_2) = 5 (char(F_8) = 2, zero cube roots of unity t^2+t+1 != 0).
    3. Universal 1-parameter rank-5 scheme for EVERY field F with |F| >= 3 (exists alpha != 0, 1).
    4. Complete Field-Cardinality Classification over EVERY field F:
         |F| >= 3  ==>  R_F(ss_2) = 5
         |F| =  2  ==>  R_F(ss_2) = 6
       Refines Paper #204: the rank jump from 5 to 6 is a field-cardinality obstruction
       (|F| = 2), NOT a characteristic-2 obstruction.
-/

namespace SS2F4Rank5CardinalityDichotomy

/-! ## 1. Self-Contained Zero-Dependency Abstract Field -/

class Field (F : Type) where
  zero : F
  one  : F
  add  : F → F → F
  neg  : F → F
  mul  : F → F → F
  inv  : F → F
  add_assoc      : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm       : ∀ a b : F, add a b = add b a
  zero_add       : ∀ a : F, add zero a = a
  add_neg        : ∀ a : F, add a (neg a) = zero
  mul_assoc      : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm       : ∀ a b : F, mul a b = mul b a
  one_mul        : ∀ a : F, mul one a = a
  left_distrib   : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  one_ne_zero    : one ≠ zero

infixl:65 " +ᶠ " => Field.add
infixl:70 " *ᶠ " => Field.mul
prefix:75 "-ᶠ"   => Field.neg

section FieldLemmas
variable {F : Type} [Field F]

def fsub (a b : F) : F := a +ᶠ (-ᶠb)
infixl:65 " -ᶠ " => fsub

theorem add_zero_f (a : F) : a +ᶠ Field.zero = a := by
  rw [Field.add_comm, Field.zero_add]

theorem neg_add_f (a : F) : (-ᶠa) +ᶠ a = Field.zero := by
  rw [Field.add_comm, Field.add_neg]

theorem mul_one_f (a : F) : a *ᶠ Field.one = a := by
  rw [Field.mul_comm, Field.one_mul]

theorem right_distrib_f (a b c : F) : (a +ᶠ b) *ᶠ c = a *ᶠ c +ᶠ b *ᶠ c := by
  rw [Field.mul_comm, Field.left_distrib, Field.mul_comm c a, Field.mul_comm c b]

theorem add_left_cancel_f {a b c : F} (h : a +ᶠ b = a +ᶠ c) : b = c := by
  have h1 := congrArg (fun x => (-ᶠa) +ᶠ x) h
  rw [← Field.add_assoc, ← Field.add_assoc, neg_add_f, Field.zero_add, Field.zero_add] at h1
  exact h1

theorem mul_zero_f (a : F) : a *ᶠ Field.zero = Field.zero := by
  have h : a *ᶠ Field.zero +ᶠ a *ᶠ Field.zero = a *ᶠ Field.zero +ᶠ Field.zero := by
    rw [← Field.left_distrib, Field.zero_add, add_zero_f]
  exact add_left_cancel_f h

theorem zero_mul_f (a : F) : Field.zero *ᶠ a = Field.zero := by
  rw [Field.mul_comm, mul_zero_f]

theorem neg_unique_f {a b : F} (h : a +ᶠ b = Field.zero) : b = -ᶠa := by
  apply add_left_cancel_f (a := a); rw [h, Field.add_neg]

theorem neg_neg_f (a : F) : -ᶠ(-ᶠa) = a :=
  (neg_unique_f (neg_add_f a)).symm

theorem neg_zero_f : -ᶠ(Field.zero : F) = Field.zero :=
  (neg_unique_f (Field.zero_add Field.zero)).symm

theorem mul_neg_f (a b : F) : a *ᶠ (-ᶠb) = -ᶠ(a *ᶠ b) :=
  neg_unique_f (by rw [← Field.left_distrib, Field.add_neg, mul_zero_f])

theorem neg_mul_f (a b : F) : (-ᶠa) *ᶠ b = -ᶠ(a *ᶠ b) := by
  rw [Field.mul_comm, mul_neg_f, Field.mul_comm]

theorem neg_add_distrib (a b : F) : -ᶠ(a +ᶠ b) = (-ᶠa) +ᶠ (-ᶠb) :=
  (neg_unique_f (by
    rw [Field.add_assoc, ← Field.add_assoc b (-ᶠa), Field.add_comm b (-ᶠa),
        Field.add_assoc (-ᶠa), Field.add_neg, add_zero_f, Field.add_neg])).symm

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
  · intro h; rcases h with rfl | rfl
    · exact zero_mul_f b
    · exact mul_zero_f a

theorem neg_one_mul_f (a : F) : (-ᶠ(Field.one : F)) *ᶠ a = -ᶠa := by
  rw [neg_mul_f, Field.one_mul]

theorem mul_neg_one_f (a : F) : a *ᶠ (-ᶠ(Field.one : F)) = -ᶠa := by
  rw [mul_neg_f, mul_one_f]

theorem add_cancel_mid (x y z : F) : (x +ᶠ y) +ᶠ ((-ᶠy) +ᶠ z) = x +ᶠ z := by
  rw [Field.add_assoc, ← Field.add_assoc y (-ᶠy), Field.add_neg, Field.zero_add]

theorem eq_of_sub_eq_zero (a b : F) (h : a -ᶠ b = Field.zero) : a = b := by
  have h1 := congrArg (fun x => x +ᶠ b) h
  unfold fsub at h1
  rw [Field.add_assoc, neg_add_f, add_zero_f, Field.zero_add] at h1
  exact h1

theorem sub_self_f (a : F) : a -ᶠ a = Field.zero := Field.add_neg a

/-! ## 2. Finite Sums, `skipIdx`, `insertAt`, and Dual Basis in `F^3` -/

def sumFin : (n : Nat) → (Fin n → F) → F
  | 0, _ => Field.zero
  | n + 1, f => sumFin n (fun i => f i.castSucc) +ᶠ f (Fin.last n)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (Field.zero : F)) = Field.zero := by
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

theorem sumFin2 (f : Fin 2 → F) :
    sumFin 2 f = f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩ := by
  change (Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩ = _
  rw [Field.zero_add]

theorem sumFin3 (f : Fin 3 → F) :
    sumFin 3 f = (f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩ := by
  change ((Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩ = _
  rw [Field.zero_add]

def skipIdx {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < p.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

def insertAt {n : Nat} (p : Fin (n + 1)) (xp : F) (y : Fin n → F) (t : Fin (n + 1)) : F :=
  if h1 : t.val < p.val then y ⟨t.val, Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ p.isLt)⟩
  else if h2 : t.val = p.val then xp
  else y ⟨t.val - 1, by have ht := t.isLt; have hp := p.isLt; omega⟩

omit [Field F] in
theorem skipIdx_ne_self {n : Nat} (p : Fin (n + 1)) (j : Fin n) : skipIdx p j ≠ p := by
  unfold skipIdx; intro h; have hv := congrArg Fin.val h
  by_cases hj : j.val < p.val
  · simp only [hj, ite_true] at hv; omega
  · simp only [hj, ite_false] at hv; omega

omit [Field F] in
theorem skipIdx_injective {n : Nat} (p : Fin (n + 1)) {i j : Fin n}
    (h : skipIdx p i = skipIdx p j) : i = j := by
  unfold skipIdx at h; have hv := congrArg Fin.val h
  by_cases hi : i.val < p.val <;> by_cases hj : j.val < p.val <;>
    simp only [hi, hj, ite_true, ite_false] at hv <;> apply Fin.ext <;> omega

omit [Field F] in
theorem exists_skipIdx {n : Nat} (p t : Fin (n + 1)) (htp : t ≠ p) :
    ∃ j : Fin n, skipIdx p j = t := by
  have htv : t.val ≠ p.val := fun h => htp (Fin.ext h)
  by_cases hlt : t.val < p.val
  · refine ⟨⟨t.val, by have := p.isLt; omega⟩, ?_⟩
    unfold skipIdx; simp only [hlt, ite_true]
  · refine ⟨⟨t.val - 1, by have := t.isLt; omega⟩, ?_⟩
    unfold skipIdx
    have hnot : ¬ (t.val - 1 < p.val) := by omega
    simp only [hnot, ite_false]; apply Fin.ext; dsimp only; omega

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

theorem sumFin_skipIdx (n : Nat) (p : Fin (n + 1)) (f : Fin (n + 1) → F) :
    sumFin (n + 1) f = f p +ᶠ sumFin n (fun j => f (skipIdx p j)) := by
  induction n with
  | zero =>
    have hp0 : p = ⟨0, by omega⟩ := Fin.ext (by have := p.isLt; omega)
    subst hp0; change (Field.zero +ᶠ f ⟨0, by omega⟩) = f ⟨0, by omega⟩ +ᶠ Field.zero
    rw [Field.zero_add, add_zero_f]
  | succ k ih =>
    by_cases hlast : p = Fin.last (k + 1)
    · subst hlast; rw [sumFin, Field.add_comm]; congr 1
      apply sumFin_ext; intro j; congr 1; unfold skipIdx
      have hj : j.val < (Fin.last (k + 1)).val := j.isLt
      simp only [hj, ite_true]; rfl
    · have hp_lt : p.val < k + 1 := by
        have h1 := p.isLt; have h2 : p.val ≠ k + 1 := fun h => hlast (Fin.ext h); omega
      let p' : Fin (k + 1) := ⟨p.val, hp_lt⟩
      have hpc : p'.castSucc = p := Fin.ext rfl
      rw [sumFin, ih p' (fun i => f i.castSucc), hpc, sumFin]
      rw [Field.add_assoc (f p)]; congr 1; congr 1
      · apply sumFin_ext; intro j; congr 1; unfold skipIdx
        have hpv : p'.val = p.val := rfl
        have hjv : j.castSucc.val = j.val := rfl
        by_cases hj : j.val < p'.val
        · have hj2 : j.castSucc.val < p.val := by omega
          simp only [hj, hj2, ite_true]; apply Fin.ext; rfl
        · have hj2 : ¬ j.castSucc.val < p.val := by omega
          simp only [hj, hj2, ite_false]; apply Fin.ext; rfl
      · congr 1; unfold skipIdx
        have hnl : ¬ (Fin.last k).val < p.val := by
          have : (Fin.last k).val = k := rfl; omega
        simp only [hnl, ite_false]; apply Fin.ext; rfl

def dotN {n : Nat} (u v : Fin n → F) : F := sumFin n (fun i => u i *ᶠ v i)

theorem dotN_add_right {n : Nat} (u x y : Fin n → F) :
    dotN u (fun i => x i +ᶠ y i) = dotN u x +ᶠ dotN u y := by
  unfold dotN; rw [← sumFin_add]; apply sumFin_ext; intro i; exact Field.left_distrib _ _ _

theorem dotN_smul_right {n : Nat} (u : Fin n → F) (c : F) (x : Fin n → F) :
    dotN u (fun i => c *ᶠ x i) = c *ᶠ dotN u x := by
  unfold dotN; rw [sumFin_mul_left]; apply sumFin_ext; intro i
  rw [← Field.mul_assoc, Field.mul_comm (u i) c, Field.mul_assoc]

/-! ## 3. Generic Dimension Bound & Linear Algebra Helpers -/

theorem homogeneous_nontrivial :
    ∀ (m n : Nat), m < n →
    ∀ (A : Fin m → Fin n → F),
    ∃ x : Fin n → F, (∃ j : Fin n, x j ≠ Field.zero) ∧
      (∀ i : Fin m, sumFin n (fun j => A i j *ᶠ x j) = Field.zero) := by
  intro m
  induction m with
  | zero =>
    intro n hn A
    refine ⟨fun j => if j.val = 0 then Field.one else Field.zero,
            ⟨⟨0, hn⟩, by simp only [ite_true]; exact Field.one_ne_zero⟩,
            fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro n hn A
    cases n with
    | zero => omega
    | succ n' =>
      by_cases hallz : ∀ j : Fin (n' + 1), A (Fin.last k) j = Field.zero
      · have hlt : k < n' + 1 := by omega
        obtain ⟨x, hnz, hker⟩ := ih (n' + 1) hlt (fun i => A i.castSucc)
        refine ⟨x, hnz, fun i => ?_⟩
        by_cases hil : i.val < k
        · exact hker ⟨i.val, hil⟩
        · have heq : i = Fin.last k := Fin.ext (by have := i.isLt; dsimp only [Fin.last]; omega)
          subst heq
          rw [sumFin_ext _ (fun _ => Field.zero) (fun j => by rw [hallz j, zero_mul_f]), sumFin_zero]
      · have hex : ∃ p : Fin (n' + 1), A (Fin.last k) p ≠ Field.zero :=
          Classical.byContradiction fun h => hallz fun j =>
            Classical.byContradiction fun hne => h ⟨j, hne⟩
        obtain ⟨p, hp⟩ := hex
        let c : Fin n' → F := fun j => -ᶠ(Field.inv (A (Fin.last k) p) *ᶠ A (Fin.last k) (skipIdx p j))
        let A' : Fin k → Fin n' → F := fun i j =>
          A i.castSucc (skipIdx p j) +ᶠ A i.castSucc p *ᶠ c j
        have hlt : k < n' := by omega
        obtain ⟨y, ⟨j0, hj0⟩, hy⟩ := ih n' hlt A'
        let xp : F := sumFin n' (fun j => c j *ᶠ y j)
        let x : Fin (n' + 1) → F := insertAt p xp y
        refine ⟨x, ⟨skipIdx p j0, by dsimp only [x]; rw [insertAt_skipIdx]; exact hj0⟩, fun i => ?_⟩
        rw [sumFin_skipIdx n' p (fun j => A i j *ᶠ x j)]
        dsimp only [x]; rw [insertAt_self]
        have hskip : sumFin n' (fun j => A i (skipIdx p j) *ᶠ insertAt p xp y (skipIdx p j)) =
                     sumFin n' (fun j => A i (skipIdx p j) *ᶠ y j) := by
          apply sumFin_ext; intro j; rw [insertAt_skipIdx]
        rw [hskip]
        by_cases hil : i.val < k
        · let i' : Fin k := ⟨i.val, hil⟩
          have hi' : i'.castSucc = i := Fin.ext rfl
          rw [← hi']; dsimp only [xp]
          rw [sumFin_mul_left, ← sumFin_add]
          have heq := hy i'; dsimp only [A'] at heq; rw [← heq]
          apply sumFin_ext; intro j
          rw [right_distrib_f, Field.add_comm, Field.mul_assoc]
        · have heq : i = Fin.last k := Fin.ext (by have := i.isLt; dsimp only [Fin.last]; omega)
          subst heq; dsimp only [xp]
          rw [sumFin_mul_left, ← sumFin_add]
          rw [sumFin_ext _ (fun _ => Field.zero) (fun j => by
            dsimp only [c]
            rw [← Field.mul_assoc, mul_neg_f, ← Field.mul_assoc, Field.mul_inv_cancel _ hp,
                Field.one_mul, neg_mul_f, neg_add_f]), sumFin_zero]

theorem lin_indep_le_span (d r : Nat) (v : Fin d → Fin r → F)
    (hind : ∀ α : Fin d → F,
      (∀ t : Fin r, sumFin d (fun i => α i *ᶠ v i t) = Field.zero) →
      ∀ i : Fin d, α i = Field.zero) :
    d ≤ r := by
  apply Classical.byContradiction; intro hgt
  have hlt : r < d := by omega
  obtain ⟨α, ⟨i0, hi0⟩, hker⟩ := homogeneous_nontrivial r d hlt (fun t i => v i t)
  have hker' : ∀ t : Fin r, sumFin d (fun i => α i *ᶠ v i t) = Field.zero := by
    intro t; rw [← hker t]; apply sumFin_ext; intro i; exact Field.mul_comm _ _
  exact hi0 (hind α hker' i0)

theorem span_le_dim_of_gen {d r : Nat} (m : Nat)
    (v : Fin d → Fin m → F) (g : Fin r → Fin m → F)
    (hind : ∀ α : Fin d → F,
      (∀ t : Fin m, sumFin d (fun i => α i *ᶠ v i t) = Field.zero) →
      ∀ i : Fin d, α i = Field.zero)
    (hgen : ∀ i : Fin d, ∃ c : Fin r → F, ∀ t : Fin m, v i t = sumFin r (fun q => c q *ᶠ g q t)) :
    d ≤ r := by
  have hc : ∀ i : Fin d, { c : Fin r → F // ∀ t : Fin m, v i t = sumFin r (fun q => c q *ᶠ g q t) } :=
    fun i => Classical.choice (let ⟨c, hc⟩ := hgen i; ⟨⟨c, hc⟩⟩)
  let C : Fin d → Fin r → F := fun i => (hc i).val
  apply lin_indep_le_span d r C
  intro α hα; apply hind α; intro t
  have h1 : sumFin d (fun i => α i *ᶠ v i t) =
            sumFin d (fun i => sumFin r (fun q => (α i *ᶠ C i q) *ᶠ g q t)) := by
    apply sumFin_ext; intro i; rw [(hc i).property t, sumFin_mul_left]
    apply sumFin_ext; intro q; exact (Field.mul_assoc _ _ _).symm
  rw [h1, sumFin_comm]
  rw [sumFin_ext _ (fun _ => Field.zero) (fun q => by
    rw [← sumFin_mul_right, hα q, zero_mul_f]), sumFin_zero]

def countKeep {R : Nat} (keep : Fin R → Bool) : Nat :=
  match R with
  | 0 => 0
  | n + 1 => countKeep (fun i : Fin n => keep i.castSucc) + (if keep (Fin.last n) then 1 else 0)

def keptGen {R m : Nat} (keep : Fin R → Bool) (W : Fin R → Fin m → F) :
    Fin (countKeep keep) → Fin m → F :=
  match R with
  | 0 => fun i => Fin.elim0 i
  | n + 1 =>
    let prev := keptGen (fun i : Fin n => keep i.castSucc) (fun i => W i.castSucc)
    fun j =>
      if h : j.val < countKeep (fun i : Fin n => keep i.castSucc) then prev ⟨j.val, h⟩
      else W (Fin.last n)

theorem sumFin_in_keptGen {R m : Nat} (keep : Fin R → Bool) (W : Fin R → Fin m → F)
    (coeff : Fin R → F) (hkill : ∀ q : Fin R, keep q = false → coeff q = Field.zero) :
    ∃ c : Fin (countKeep keep) → F, ∀ t : Fin m,
      sumFin R (fun q => coeff q *ᶠ W q t) =
      sumFin (countKeep keep) (fun j => c j *ᶠ keptGen keep W j t) := by
  induction R with
  | zero => exact ⟨fun j => Fin.elim0 j, fun _ => rfl⟩
  | succ n ih =>
    let keep' : Fin n → Bool := fun i => keep i.castSucc
    let W' : Fin n → Fin m → F := fun i => W i.castSucc
    let coeff' : Fin n → F := fun i => coeff i.castSucc
    obtain ⟨c', hc'⟩ := ih keep' W' coeff' (fun i hi => hkill i.castSucc hi)
    by_cases hlast : keep (Fin.last n) = true
    · have hck : countKeep keep = countKeep keep' + 1 := by
        change countKeep keep' + (if keep (Fin.last n) then 1 else 0) = countKeep keep' + 1
        rw [hlast]; rfl
      refine ⟨fun j =>
        if h : j.val < countKeep keep' then c' ⟨j.val, h⟩ else coeff (Fin.last n), fun t => ?_⟩
      rw [sumFin, hc' t]
      have hrhs : ∀ (k : Nat) (hk : countKeep keep = k) (f : Fin (countKeep keep) → F),
          sumFin (countKeep keep) f = sumFin k (fun j => f ⟨j.val, hk ▸ j.isLt⟩) := by
        intro k hk; subst hk; intro f; rfl
      rw [hrhs (countKeep keep' + 1) hck, sumFin]; congr 1
      · apply sumFin_ext; intro j
        have hj : j.castSucc.val < countKeep (fun i => keep i.castSucc) := j.isLt
        dsimp only [keptGen, keep', W']; simp only [hj, dite_true]; rfl
      · have hnl : ¬ (countKeep (fun i => keep i.castSucc) < countKeep (fun i => keep i.castSucc)) := Nat.lt_irrefl _
        dsimp only [keptGen, Fin.last, keep', W']; simp only [hnl, dite_false]
    · have hfalse : keep (Fin.last n) = false := by
        cases h : keep (Fin.last n)
        · rfl
        · exact absurd h hlast
      have hck : countKeep keep = countKeep keep' := by
        change countKeep keep' + (if keep (Fin.last n) then 1 else 0) = countKeep keep'
        rw [hfalse]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      refine ⟨fun j => c' ⟨j.val, hck ▸ j.isLt⟩, fun t => ?_⟩
      rw [sumFin, hkill (Fin.last n) hfalse, zero_mul_f, add_zero_f, hc' t]
      have hrhs : ∀ (k : Nat) (hk : countKeep keep = k) (f : Fin (countKeep keep) → F),
          sumFin (countKeep keep) f = sumFin k (fun j => f ⟨j.val, hk ▸ j.isLt⟩) := by
        intro k hk; subst hk; intro f; rfl
      rw [hrhs (countKeep keep') hck]; apply sumFin_ext; intro j
      have hj : j.val < countKeep (fun i => keep i.castSucc) := j.isLt
      dsimp only [keptGen, keep', W']; simp only [hj, dite_true]; rfl

theorem countKeep_zero_of_false : ∀ (n : Nat) (u : Fin n → Bool),
    (∀ i : Fin n, u i = false) → countKeep u = 0 := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ r ihr =>
    intro u hu
    change countKeep (fun i : Fin r => u i.castSucc) + (if u (Fin.last r) then 1 else 0) = 0
    rw [hu (Fin.last r)]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    exact ihr (fun i => u i.castSucc) (fun i => hu i.castSucc)

theorem countKeep_le1_aux : ∀ (n : Nat) (g : Fin n → Bool) (c : Nat),
    (∀ i : Fin n, g i = true → i.val = c) → countKeep g ≤ 1 := by
  intro n; induction n with
  | zero => intro _ _ _; exact Nat.zero_le 1
  | succ m ihm =>
    intro g c hg
    change countKeep (fun i : Fin m => g i.castSucc) + (if g (Fin.last m) then 1 else 0) ≤ 1
    by_cases hm : g (Fin.last m) = true
    · simp only [hm, ite_true]
      have hmc : m = c := hg (Fin.last m) hm
      have h0 := countKeep_zero_of_false m (fun i : Fin m => g i.castSucc) (fun i => by
        cases hgi : g i.castSucc
        · rfl
        · have hic := hg i.castSucc hgi; have hi : i.castSucc.val = i.val := rfl; have := i.isLt; omega)
      omega
    · have hmf : g (Fin.last m) = false := by cases h : g (Fin.last m); rfl; exact absurd h hm
      rw [hmf]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ihm (fun i => g i.castSucc) c (fun i hi => hg i.castSucc hi)

theorem countKeep_le2 {R : Nat} (p q : Fin R) :
    countKeep (fun i : Fin R => (i == p) || (i == q)) ≤ 2 := by
  have h : ∀ (n : Nat) (f : Fin n → Bool) (a b : Nat),
      (∀ i : Fin n, f i = true → i.val = a ∨ i.val = b) → countKeep f ≤ 2 := by
    intro n; induction n with
    | zero => intro _ _ _ _; exact Nat.zero_le 2
    | succ k ih =>
      intro f a b hmem
      change countKeep (fun i : Fin k => f i.castSucc) + (if f (Fin.last k) then 1 else 0) ≤ 2
      by_cases hl : f (Fin.last k) = true
      · simp only [hl, ite_true]
        have hlast_eq : k = a ∨ k = b := hmem (Fin.last k) hl
        rcases hlast_eq with rfl | rfl
        · have hle := countKeep_le1_aux k (fun i : Fin k => f i.castSucc) b (fun i hi => by
            rcases hmem i.castSucc hi with h' | h'
            · have hi' : i.castSucc.val = i.val := rfl; have := i.isLt; omega
            · exact h')
          omega
        · have hle := countKeep_le1_aux k (fun i : Fin k => f i.castSucc) a (fun i hi => by
            rcases hmem i.castSucc hi with h' | h'
            · exact h'
            · have hi' : i.castSucc.val = i.val := rfl; have := i.isLt; omega)
          omega
      · have hlf : f (Fin.last k) = false := by cases h : f (Fin.last k); rfl; exact absurd h hl
        rw [hlf]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        exact ih (fun i => f i.castSucc) a b (fun i hi => hmem i.castSucc hi)
  exact h R _ p.val q.val (fun _i hi => by
    rcases Bool.or_eq_true_iff.mp hi with h1 | h2
    · exact Or.inl (congrArg Fin.val (eq_of_beq h1))
    · exact Or.inr (congrArg Fin.val (eq_of_beq h2)))

theorem countKeep_eq_le1 {R : Nat} (p : Fin R) :
    countKeep (fun i : Fin R => i == p) ≤ 1 :=
  countKeep_le1_aux R _ p.val (fun _i hi => congrArg Fin.val (eq_of_beq hi))

/-! ## 4. Symmetric `2 × 2` Matrix Multiplication `ss_2` & Schemes -/

abbrev Sym2 (F : Type) := Fin 3 → F
abbrev M2 (F : Type) := Fin 4 → F

def mkSym2 (a b c : F) : Sym2 F := fun i =>
  match i.val with | 0 => a | 1 => b | _ => c

def mkM2 (c00 c01 c10 c11 : F) : M2 F := fun i =>
  match i.val with | 0 => c00 | 1 => c01 | 2 => c10 | _ => c11

/-- `ss_2 : Sym_2(F) × Sym_2(F) → M_2(F)`:
    `[[a, b], [b, c]] * [[x, y], [y, z]] = [[ax+by, ay+bz], [bx+cy, by+cz]]`. -/
def ssMul (A B : Sym2 F) : M2 F :=
  let a := A ⟨0, by omega⟩; let b := A ⟨1, by omega⟩; let c := A ⟨2, by omega⟩
  let x := B ⟨0, by omega⟩; let y := B ⟨1, by omega⟩; let z := B ⟨2, by omega⟩
  mkM2 (a *ᶠ x +ᶠ b *ᶠ y) (a *ᶠ y +ᶠ b *ᶠ z) (b *ᶠ x +ᶠ c *ᶠ y) (b *ᶠ y +ᶠ c *ᶠ z)

def detSym2 (A : Sym2 F) : F :=
  A ⟨0, by omega⟩ *ᶠ A ⟨2, by omega⟩ -ᶠ A ⟨1, by omega⟩ *ᶠ A ⟨1, by omega⟩

def polarDetSym2 (A B : Sym2 F) : F :=
  (A ⟨0, by omega⟩ *ᶠ B ⟨2, by omega⟩ +ᶠ A ⟨2, by omega⟩ *ᶠ B ⟨0, by omega⟩) -ᶠ
  (A ⟨1, by omega⟩ *ᶠ B ⟨1, by omega⟩ +ᶠ A ⟨1, by omega⟩ *ᶠ B ⟨1, by omega⟩)

/-- Universal quadratic expansion of `detSym2 (αA + βB)` — valid in ALL characteristics! -/
theorem detSym2_lin_comb (α β : F) (A B : Sym2 F) :
    detSym2 (fun t => α *ᶠ A t +ᶠ β *ᶠ B t) =
    ((α *ᶠ α) *ᶠ detSym2 A +ᶠ (β *ᶠ β) *ᶠ detSym2 B) +ᶠ (α *ᶠ β) *ᶠ polarDetSym2 A B := by
  unfold detSym2 polarDetSym2 fsub
  let a0 := A ⟨0, by omega⟩; let a1 := A ⟨1, by omega⟩; let a2 := A ⟨2, by omega⟩
  let b0 := B ⟨0, by omega⟩; let b1 := B ⟨1, by omega⟩; let b2 := B ⟨2, by omega⟩
  change (α *ᶠ a0 +ᶠ β *ᶠ b0) *ᶠ (α *ᶠ a2 +ᶠ β *ᶠ b2) +ᶠ
         (-ᶠ((α *ᶠ a1 +ᶠ β *ᶠ b1) *ᶠ (α *ᶠ a1 +ᶠ β *ᶠ b1))) =
         ((α *ᶠ α) *ᶠ (a0 *ᶠ a2 +ᶠ -ᶠ(a1 *ᶠ a1)) +ᶠ (β *ᶠ β) *ᶠ (b0 *ᶠ b2 +ᶠ -ᶠ(b1 *ᶠ b1))) +ᶠ
         (α *ᶠ β) *ᶠ ((a0 *ᶠ b2 +ᶠ a2 *ᶠ b0) +ᶠ -ᶠ(a1 *ᶠ b1 +ᶠ a1 *ᶠ b1))
  have hL1 : (α *ᶠ a0 +ᶠ β *ᶠ b0) *ᶠ (α *ᶠ a2 +ᶠ β *ᶠ b2) =
      ((α *ᶠ α) *ᶠ (a0 *ᶠ a2) +ᶠ (β *ᶠ β) *ᶠ (b0 *ᶠ b2)) +ᶠ
      (α *ᶠ β) *ᶠ (a0 *ᶠ b2 +ᶠ a2 *ᶠ b0) := by
    rw [right_distrib_f, Field.left_distrib, Field.left_distrib, Field.left_distrib]
    have t1 : (α *ᶠ a0) *ᶠ (α *ᶠ a2) = (α *ᶠ α) *ᶠ (a0 *ᶠ a2) := by
      rw [Field.mul_assoc, ← Field.mul_assoc a0, Field.mul_comm a0 α, Field.mul_assoc α, ← Field.mul_assoc]
    have t2 : (β *ᶠ b0) *ᶠ (β *ᶠ b2) = (β *ᶠ β) *ᶠ (b0 *ᶠ b2) := by
      rw [Field.mul_assoc, ← Field.mul_assoc b0, Field.mul_comm b0 β, Field.mul_assoc β, ← Field.mul_assoc]
    have t3 : (α *ᶠ a0) *ᶠ (β *ᶠ b2) = (α *ᶠ β) *ᶠ (a0 *ᶠ b2) := by
      rw [Field.mul_assoc, ← Field.mul_assoc a0, Field.mul_comm a0 β, Field.mul_assoc β, ← Field.mul_assoc]
    have t4 : (β *ᶠ b0) *ᶠ (α *ᶠ a2) = (α *ᶠ β) *ᶠ (a2 *ᶠ b0) := by
      rw [Field.mul_assoc, ← Field.mul_assoc b0, Field.mul_comm b0 α, Field.mul_assoc α, ← Field.mul_assoc,
          Field.mul_comm β α, Field.mul_comm b0 a2]
    rw [t1, t2, t3, t4]
    have hre : ∀ X Y Z W : F, (X +ᶠ Y) +ᶠ (Z +ᶠ W) = (X +ᶠ W) +ᶠ (Y +ᶠ Z) := by
      intro X Y Z W
      rw [Field.add_assoc X Y, Field.add_comm Z W, ← Field.add_assoc Y W Z, Field.add_comm Y W,
          Field.add_assoc W Y Z, ← Field.add_assoc X W]
    exact hre _ _ _ _
  have hL2 : -ᶠ((α *ᶠ a1 +ᶠ β *ᶠ b1) *ᶠ (α *ᶠ a1 +ᶠ β *ᶠ b1)) =
      ((α *ᶠ α) *ᶠ (-ᶠ(a1 *ᶠ a1)) +ᶠ (β *ᶠ β) *ᶠ (-ᶠ(b1 *ᶠ b1))) +ᶠ
      (α *ᶠ β) *ᶠ (-ᶠ(a1 *ᶠ b1 +ᶠ a1 *ᶠ b1)) := by
    rw [right_distrib_f, Field.left_distrib, Field.left_distrib]
    have t1 : (α *ᶠ a1) *ᶠ (α *ᶠ a1) = (α *ᶠ α) *ᶠ (a1 *ᶠ a1) := by
      rw [Field.mul_assoc, ← Field.mul_assoc a1, Field.mul_comm a1 α, Field.mul_assoc α, ← Field.mul_assoc]
    have t2 : (β *ᶠ b1) *ᶠ (β *ᶠ b1) = (β *ᶠ β) *ᶠ (b1 *ᶠ b1) := by
      rw [Field.mul_assoc, ← Field.mul_assoc b1, Field.mul_comm b1 β, Field.mul_assoc β, ← Field.mul_assoc]
    have t3 : (α *ᶠ a1) *ᶠ (β *ᶠ b1) = (α *ᶠ β) *ᶠ (a1 *ᶠ b1) := by
      rw [Field.mul_assoc, ← Field.mul_assoc a1, Field.mul_comm a1 β, Field.mul_assoc β, ← Field.mul_assoc]
    have t4 : (β *ᶠ b1) *ᶠ (α *ᶠ a1) = (α *ᶠ β) *ᶠ (a1 *ᶠ b1) := by
      rw [Field.mul_assoc, ← Field.mul_assoc b1, Field.mul_comm b1 α, Field.mul_assoc α, ← Field.mul_assoc,
          Field.mul_comm β α, Field.mul_comm b1 a1]
    rw [t1, t2, t3, t4]
    have hre : ∀ X Y Z W : F, (X +ᶠ Y) +ᶠ (Z +ᶠ W) = (X +ᶠ W) +ᶠ (Y +ᶠ Z) := by
      intro X Y Z W
      rw [Field.add_assoc X Y, Field.add_comm Z W, ← Field.add_assoc Y W Z, Field.add_comm Y W,
          Field.add_assoc W Y Z, ← Field.add_assoc X W]
    rw [hre, neg_add_distrib, neg_add_distrib, ← Field.left_distrib, mul_neg_f, mul_neg_f, mul_neg_f]
  rw [hL1, hL2]
  have hre3 : ∀ A1 B1 C1 A2 B2 C2 : F,
      ((A1 +ᶠ B1) +ᶠ C1) +ᶠ ((A2 +ᶠ B2) +ᶠ C2) = ((A1 +ᶠ A2) +ᶠ (B1 +ᶠ B2)) +ᶠ (C1 +ᶠ C2) := by
    intro A1 B1 C1 A2 B2 C2
    have h2 : ∀ X Y Z W : F, (X +ᶠ Y) +ᶠ (Z +ᶠ W) = (X +ᶠ Z) +ᶠ (Y +ᶠ W) := by
      intro X Y Z W
      rw [Field.add_assoc X Y, ← Field.add_assoc Y Z W, Field.add_comm Y Z,
          Field.add_assoc Z Y W, ← Field.add_assoc X Z]
    rw [h2 (A1 +ᶠ B1) C1 (A2 +ᶠ B2) C2, h2 A1 B1 A2 B2]
  rw [hre3, ← Field.left_distrib, ← Field.left_distrib, ← Field.left_distrib]

structure BilinearSchemeSS2 (F : Type) [Field F] (R : Nat) where
  U : Fin R → Sym2 F
  V : Fin R → Sym2 F
  W : Fin R → M2 F
  correct : ∀ (A B : Sym2 F) (t : Fin 4),
    ssMul A B t = sumFin R (fun q => (dotN (U q) A *ᶠ dotN (V q) B) *ᶠ W q t)

/-! ## 5. Upper Bounds: Universal Rank 6 & `char(F) ≠ 2` Rank 5 -/

/-- **Theorem 1 (Rank-5 Upper Bound for `ss_2` over EVERY Field with `char(F) ≠ 2`):** -/
def ss2_rank5_char_ne_2 (h2 : (Field.one : F) +ᶠ Field.one ≠ Field.zero) :
    BilinearSchemeSS2 F 5 where
  U := fun q => match q.val with
    | 0 => mkSym2 Field.zero Field.one (-ᶠField.one)
    | 1 => mkSym2 Field.one Field.one Field.zero
    | 2 => mkSym2 Field.one Field.zero (-ᶠField.one)
    | 3 => mkSym2 Field.one (-ᶠField.one) Field.zero
    | _ => mkSym2 Field.zero Field.one Field.zero
  V := fun q => match q.val with
    | 0 => mkSym2 Field.zero Field.one (-ᶠField.one)
    | 1 => mkSym2 Field.one Field.one Field.zero
    | 2 => mkSym2 Field.zero Field.one Field.zero
    | 3 => mkSym2 Field.one (-ᶠField.one) Field.zero
    | _ => mkSym2 Field.one Field.zero (-ᶠField.one)
  W := fun q =>
    let h := Field.inv ((Field.one : F) +ᶠ Field.one)
    match q.val with
    | 0 => mkM2 Field.zero Field.zero Field.zero Field.one
    | 1 => mkM2 h h h h
    | 2 => mkM2 Field.zero Field.zero (-ᶠField.one) (-ᶠField.one)
    | 3 => mkM2 h (-ᶠh) (-ᶠh) (-ᶠh)
    | _ => mkM2 Field.zero (-ᶠField.one) Field.zero (-ᶠField.one)
  correct := by
    intro A B t
    let a0 := A ⟨0, by omega⟩; let a1 := A ⟨1, by omega⟩; let a2 := A ⟨2, by omega⟩
    let b0 := B ⟨0, by omega⟩; let b1 := B ⟨1, by omega⟩; let b2 := B ⟨2, by omega⟩
    let h := Field.inv ((Field.one : F) +ᶠ Field.one)
    have hhalf_sum : ∀ x : F, (x +ᶠ x) *ᶠ h = x := by
      intro x
      have hx : x +ᶠ x = x *ᶠ ((Field.one : F) +ᶠ Field.one) := by
        rw [Field.left_distrib, mul_one_f]
      rw [hx, Field.mul_assoc, Field.mul_inv_cancel _ h2, mul_one_f]
    have hdot3 : ∀ (u v : Sym2 F),
        dotN u v = (u ⟨0, by omega⟩ *ᶠ v ⟨0, by omega⟩ +ᶠ u ⟨1, by omega⟩ *ᶠ v ⟨1, by omega⟩) +ᶠ
                   u ⟨2, by omega⟩ *ᶠ v ⟨2, by omega⟩ := fun u v => sumFin3 _
    have hsum5 : ∀ f : Fin 5 → F,
        sumFin 5 f = (((f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ
                      f ⟨3, by omega⟩) +ᶠ f ⟨4, by omega⟩ := by
      intro f
      change ((((Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ
              f ⟨3, by omega⟩) +ᶠ f ⟨4, by omega⟩ = _
      rw [Field.zero_add]
    have hre : ∀ X Y Z W : F, (X +ᶠ Y) +ᶠ (Z +ᶠ W) = (X +ᶠ Z) +ᶠ (Y +ᶠ W) := by
      intro X Y Z W
      rw [Field.add_assoc X Y, ← Field.add_assoc Y Z W, Field.add_comm Y Z,
          Field.add_assoc Z Y W, ← Field.add_assoc X Z]
    have hM2_plus_M4 : ((a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) *ᶠ h +ᶠ ((a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1))) *ᶠ h =
        a0 *ᶠ b0 +ᶠ a1 *ᶠ b1 := by
      rw [← right_distrib_f]
      have hp : (a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1) = (a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ (a1 *ᶠ b0 +ᶠ a1 *ᶠ b1) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib]
      have hm : (a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1)) =
          (a0 *ᶠ b0 +ᶠ (-ᶠ(a0 *ᶠ b1))) +ᶠ ((-ᶠ(a1 *ᶠ b0)) +ᶠ a1 *ᶠ b1) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib, mul_neg_f, neg_mul_f, neg_mul_f, mul_neg_f, neg_neg_f]
      rw [hp, hm, hre]
      have h1 : (a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ (a0 *ᶠ b0 +ᶠ (-ᶠ(a0 *ᶠ b1))) = a0 *ᶠ b0 +ᶠ a0 *ᶠ b0 := by
        rw [Field.add_comm (a0 *ᶠ b0) (-ᶠ(a0 *ᶠ b1)), add_cancel_mid]
      have h2' : (a1 *ᶠ b0 +ᶠ a1 *ᶠ b1) +ᶠ ((-ᶠ(a1 *ᶠ b0)) +ᶠ a1 *ᶠ b1) = a1 *ᶠ b1 +ᶠ a1 *ᶠ b1 := by
        rw [Field.add_comm (a1 *ᶠ b0) (a1 *ᶠ b1), add_cancel_mid]
      rw [h1, h2', hre, hhalf_sum]
    have hM2_minus_M4 : ((a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) *ᶠ h +ᶠ (-ᶠ(((a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1))) *ᶠ h)) =
        a0 *ᶠ b1 +ᶠ a1 *ᶠ b0 := by
      rw [← neg_mul_f, ← right_distrib_f]
      have hp : (a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1) = (a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ (a1 *ᶠ b0 +ᶠ a1 *ᶠ b1) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib]
      have hm : -ᶠ((a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1))) =
          ((-ᶠ(a0 *ᶠ b0)) +ᶠ a0 *ᶠ b1) +ᶠ (a1 *ᶠ b0 +ᶠ (-ᶠ(a1 *ᶠ b1))) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib, mul_neg_f, neg_mul_f, neg_mul_f, mul_neg_f, neg_neg_f,
            neg_add_distrib, neg_add_distrib, neg_add_distrib, neg_neg_f, neg_neg_f]
      rw [hp, hm, hre]
      have h1 : (a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ ((-ᶠ(a0 *ᶠ b0)) +ᶠ a0 *ᶠ b1) = a0 *ᶠ b1 +ᶠ a0 *ᶠ b1 := by
        rw [Field.add_comm (a0 *ᶠ b0) (a0 *ᶠ b1), add_cancel_mid]
      have h2' : (a1 *ᶠ b0 +ᶠ a1 *ᶠ b1) +ᶠ (a1 *ᶠ b0 +ᶠ (-ᶠ(a1 *ᶠ b1))) = a1 *ᶠ b0 +ᶠ a1 *ᶠ b0 := by
        rw [Field.add_comm (a1 *ᶠ b0) (-ᶠ(a1 *ᶠ b1)), add_cancel_mid]
      rw [h1, h2', hre, hhalf_sum]
    rw [hsum5]
    match t with
    | ⟨0, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkSym2, Field.one_mul, zero_mul_f, mul_zero_f, neg_one_mul_f, Field.zero_add, add_zero_f]
      exact hM2_plus_M4.symm
    | ⟨1, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkSym2, Field.one_mul, zero_mul_f, mul_zero_f, neg_one_mul_f, mul_neg_one_f, Field.zero_add, add_zero_f]
      change a0 *ᶠ b1 +ᶠ a1 *ᶠ b2 =
        (((a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) *ᶠ h +ᶠ ((a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1))) *ᶠ (-ᶠh)) +ᶠ
        (-ᶠ(a1 *ᶠ (b0 +ᶠ (-ᶠb2))))
      rw [mul_neg_f, hM2_minus_M4, Field.left_distrib, mul_neg_f, neg_add_distrib, neg_neg_f, add_cancel_mid]
    | ⟨2, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkSym2, Field.one_mul, zero_mul_f, mul_zero_f, neg_one_mul_f, mul_neg_one_f, Field.zero_add, add_zero_f]
      change a1 *ᶠ b0 +ᶠ a2 *ᶠ b1 =
        (((a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) *ᶠ h +ᶠ (-ᶠ((a0 +ᶠ (-ᶠa2)) *ᶠ b1))) +ᶠ
        ((a0 +ᶠ (-ᶠa1)) *ᶠ (b0 +ᶠ (-ᶠb1))) *ᶠ (-ᶠh)
      rw [mul_neg_f, Field.add_assoc, Field.add_comm (-ᶠ((a0 +ᶠ (-ᶠa2)) *ᶠ b1)), ← Field.add_assoc,
          hM2_minus_M4, right_distrib_f, neg_mul_f, neg_add_distrib, neg_neg_f,
          Field.add_comm (a0 *ᶠ b1) (a1 *ᶠ b0), add_cancel_mid]
    | ⟨3, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkSym2, Field.one_mul, zero_mul_f, mul_one_f, neg_one_mul_f, mul_neg_one_f, Field.zero_add, add_zero_f]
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

/-- **Theorem 2 (Universal Division-Free Rank-6 Scheme for `ss_2` — Valid in ALL Characteristics):** -/
def ss2_rank6_universal : BilinearSchemeSS2 F 6 where
  U := fun q => match q.val with
    | 0 => mkSym2 Field.one Field.zero Field.zero
    | 1 => mkSym2 Field.zero Field.one Field.zero
    | 2 => mkSym2 Field.zero Field.zero Field.one
    | 3 => mkSym2 Field.one Field.one Field.zero
    | 4 => mkSym2 Field.zero Field.one Field.one
    | _ => mkSym2 Field.one Field.zero (-ᶠField.one)
  V := fun q => match q.val with
    | 0 => mkSym2 Field.one Field.zero Field.zero
    | 1 => mkSym2 Field.zero Field.one Field.zero
    | 2 => mkSym2 Field.zero Field.zero Field.one
    | 3 => mkSym2 Field.one Field.one Field.zero
    | 4 => mkSym2 Field.zero Field.one Field.one
    | _ => mkSym2 Field.zero Field.one Field.zero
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
                   u ⟨2, by omega⟩ *ᶠ v ⟨2, by omega⟩ := fun u v => sumFin3 _
    have hsum6 : ∀ f : Fin 6 → F,
        sumFin 6 f = ((((f ⟨0, by omega⟩ +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ
                       f ⟨3, by omega⟩) +ᶠ f ⟨4, by omega⟩) +ᶠ f ⟨5, by omega⟩ := by
      intro f
      change (((((Field.zero +ᶠ f ⟨0, by omega⟩) +ᶠ f ⟨1, by omega⟩) +ᶠ f ⟨2, by omega⟩) +ᶠ
                f ⟨3, by omega⟩) +ᶠ f ⟨4, by omega⟩) +ᶠ f ⟨5, by omega⟩ = _
      rw [Field.zero_add]
    rw [hsum6]
    match t with
    | ⟨0, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkSym2, Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, Field.zero_add, add_zero_f]
    | ⟨1, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkSym2, Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, neg_one_mul_f, mul_neg_one_f, Field.zero_add, add_zero_f]
      change a0 *ᶠ b1 +ᶠ a1 *ᶠ b2 =
        (((-ᶠ(a1 *ᶠ b1)) +ᶠ (-ᶠ(a2 *ᶠ b2))) +ᶠ (a1 +ᶠ a2) *ᶠ (b1 +ᶠ b2)) +ᶠ (a0 +ᶠ (-ᶠa2)) *ᶠ b1
      rw [right_distrib_f, Field.left_distrib, Field.left_distrib, right_distrib_f, neg_mul_f]
      have h1 : ((-ᶠ(a1 *ᶠ b1)) +ᶠ (-ᶠ(a2 *ᶠ b2))) +ᶠ ((a1 *ᶠ b1 +ᶠ a1 *ᶠ b2) +ᶠ (a2 *ᶠ b1 +ᶠ a2 *ᶠ b2)) =
          a1 *ᶠ b2 +ᶠ a2 *ᶠ b1 := by
        rw [Field.add_comm (-ᶠ(a1 *ᶠ b1)) (-ᶠ(a2 *ᶠ b2)),
            Field.add_assoc (-ᶠ(a2 *ᶠ b2)) (-ᶠ(a1 *ᶠ b1)),
            ← Field.add_assoc (-ᶠ(a1 *ᶠ b1)) (a1 *ᶠ b1 +ᶠ a1 *ᶠ b2),
            ← Field.add_assoc (-ᶠ(a1 *ᶠ b1)) (a1 *ᶠ b1), neg_add_f, Field.zero_add,
            ← Field.add_assoc (-ᶠ(a2 *ᶠ b2)) (a1 *ᶠ b2),
            Field.add_comm (a2 *ᶠ b1) (a2 *ᶠ b2),
            Field.add_comm (-ᶠ(a2 *ᶠ b2)) (a1 *ᶠ b2),
            Field.add_assoc (a1 *ᶠ b2) (-ᶠ(a2 *ᶠ b2)),
            ← Field.add_assoc (-ᶠ(a2 *ᶠ b2)) (a2 *ᶠ b2), neg_add_f, Field.zero_add]
      rw [h1, Field.add_comm (a0 *ᶠ b1) (-ᶠ(a2 *ᶠ b1)), add_cancel_mid, Field.add_comm]
    | ⟨2, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkSym2, Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, neg_one_mul_f, mul_neg_one_f, Field.zero_add, add_zero_f]
      change a1 *ᶠ b0 +ᶠ a2 *ᶠ b1 =
        (((-ᶠ(a0 *ᶠ b0)) +ᶠ (-ᶠ(a1 *ᶠ b1))) +ᶠ (a0 +ᶠ a1) *ᶠ (b0 +ᶠ b1)) +ᶠ (-ᶠ((a0 +ᶠ (-ᶠa2)) *ᶠ b1))
      rw [right_distrib_f, Field.left_distrib, Field.left_distrib, right_distrib_f, neg_mul_f, neg_add_distrib, neg_neg_f]
      have h1 : ((-ᶠ(a0 *ᶠ b0)) +ᶠ (-ᶠ(a1 *ᶠ b1))) +ᶠ ((a0 *ᶠ b0 +ᶠ a0 *ᶠ b1) +ᶠ (a1 *ᶠ b0 +ᶠ a1 *ᶠ b1)) =
          a0 *ᶠ b1 +ᶠ a1 *ᶠ b0 := by
        rw [Field.add_comm (-ᶠ(a0 *ᶠ b0)) (-ᶠ(a1 *ᶠ b1)),
            Field.add_assoc (-ᶠ(a1 *ᶠ b1)) (-ᶠ(a0 *ᶠ b0)),
            ← Field.add_assoc (-ᶠ(a0 *ᶠ b0)) (a0 *ᶠ b0 +ᶠ a0 *ᶠ b1),
            ← Field.add_assoc (-ᶠ(a0 *ᶠ b0)) (a0 *ᶠ b0), neg_add_f, Field.zero_add,
            ← Field.add_assoc (-ᶠ(a1 *ᶠ b1)) (a0 *ᶠ b1),
            Field.add_comm (a1 *ᶠ b0) (a1 *ᶠ b1),
            Field.add_comm (-ᶠ(a1 *ᶠ b1)) (a0 *ᶠ b1),
            Field.add_assoc (a0 *ᶠ b1) (-ᶠ(a1 *ᶠ b1)),
            ← Field.add_assoc (-ᶠ(a1 *ᶠ b1)) (a1 *ᶠ b1), neg_add_f, Field.zero_add]
      rw [h1, Field.add_comm (a0 *ᶠ b1) (a1 *ᶠ b0), add_cancel_mid]
    | ⟨3, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkSym2, Field.one_mul, zero_mul_f, mul_zero_f, mul_one_f, Field.zero_add, add_zero_f]

/-! ## 6. Universal Lower Bound `R_F(ss_2) ≥ 5` Over EVERY Field `F` -/

def stdBasis3 (k : Fin 3) : Sym2 F := fun i => if i = k then Field.one else Field.zero

/-- Invertible `A ∈ Sym_2(F)` (`detSym2 A ≠ 0`) forces `≥ 3` active terms. -/
theorem ss2_invertible_sub_lb {R : Nat} (S : BilinearSchemeSS2 F R)
    (A : Sym2 F) (hdet : detSym2 A ≠ Field.zero)
    (keep : Fin R → Bool) (hkill : ∀ q : Fin R, keep q = false → dotN (S.U q) A = Field.zero) :
    3 ≤ countKeep keep := by
  apply span_le_dim_of_gen 4 (fun i => ssMul A (stdBasis3 i)) (keptGen keep S.W)
  · intro α hα
    -- `B := (α 0, α 1, α 2)` satisfies `A * B = 0`; since `det A ≠ 0`, `B = 0`!
    let a := A ⟨0, by omega⟩; let b := A ⟨1, by omega⟩; let c := A ⟨2, by omega⟩
    let x := α ⟨0, by omega⟩; let y := α ⟨1, by omega⟩; let z := α ⟨2, by omega⟩
    have h0 : a *ᶠ x +ᶠ b *ᶠ y = Field.zero := by
      have h := hα ⟨0, by omega⟩; rw [sumFin3] at h
      have hs0 : ssMul A (stdBasis3 ⟨0, by omega⟩) ⟨0, by omega⟩ = a := by
        change a *ᶠ Field.one +ᶠ b *ᶠ Field.zero = a; rw [mul_one_f, mul_zero_f, add_zero_f]
      have hs1 : ssMul A (stdBasis3 ⟨1, by omega⟩) ⟨0, by omega⟩ = b := by
        change a *ᶠ Field.zero +ᶠ b *ᶠ Field.one = b; rw [mul_zero_f, mul_one_f, Field.zero_add]
      have hs2 : ssMul A (stdBasis3 ⟨2, by omega⟩) ⟨0, by omega⟩ = Field.zero := by
        change a *ᶠ Field.zero +ᶠ b *ᶠ Field.zero = Field.zero; rw [mul_zero_f, mul_zero_f, Field.zero_add]
      rw [hs0, hs1, hs2, mul_zero_f, add_zero_f, Field.mul_comm x a, Field.mul_comm y b] at h; exact h
    have h1 : a *ᶠ y +ᶠ b *ᶠ z = Field.zero := by
      have h := hα ⟨1, by omega⟩; rw [sumFin3] at h
      have hs0 : ssMul A (stdBasis3 ⟨0, by omega⟩) ⟨1, by omega⟩ = Field.zero := by
        change a *ᶠ Field.zero +ᶠ b *ᶠ Field.zero = Field.zero; rw [mul_zero_f, mul_zero_f, Field.zero_add]
      have hs1 : ssMul A (stdBasis3 ⟨1, by omega⟩) ⟨1, by omega⟩ = a := by
        change a *ᶠ Field.one +ᶠ b *ᶠ Field.zero = a; rw [mul_one_f, mul_zero_f, add_zero_f]
      have hs2 : ssMul A (stdBasis3 ⟨2, by omega⟩) ⟨1, by omega⟩ = b := by
        change a *ᶠ Field.zero +ᶠ b *ᶠ Field.one = b; rw [mul_zero_f, mul_one_f, Field.zero_add]
      rw [hs0, hs1, hs2, mul_zero_f, Field.zero_add, Field.mul_comm y a, Field.mul_comm z b] at h; exact h
    have h2 : b *ᶠ x +ᶠ c *ᶠ y = Field.zero := by
      have h := hα ⟨2, by omega⟩; rw [sumFin3] at h
      have hs0 : ssMul A (stdBasis3 ⟨0, by omega⟩) ⟨2, by omega⟩ = b := by
        change b *ᶠ Field.one +ᶠ c *ᶠ Field.zero = b; rw [mul_one_f, mul_zero_f, add_zero_f]
      have hs1 : ssMul A (stdBasis3 ⟨1, by omega⟩) ⟨2, by omega⟩ = c := by
        change b *ᶠ Field.zero +ᶠ c *ᶠ Field.one = c; rw [mul_zero_f, mul_one_f, Field.zero_add]
      have hs2 : ssMul A (stdBasis3 ⟨2, by omega⟩) ⟨2, by omega⟩ = Field.zero := by
        change b *ᶠ Field.zero +ᶠ c *ᶠ Field.zero = Field.zero; rw [mul_zero_f, mul_zero_f, Field.zero_add]
      rw [hs0, hs1, hs2, mul_zero_f, add_zero_f, Field.mul_comm x b, Field.mul_comm y c] at h; exact h
    have h3 : b *ᶠ y +ᶠ c *ᶠ z = Field.zero := by
      have h := hα ⟨3, by omega⟩; rw [sumFin3] at h
      have hs0 : ssMul A (stdBasis3 ⟨0, by omega⟩) ⟨3, by omega⟩ = Field.zero := by
        change b *ᶠ Field.zero +ᶠ c *ᶠ Field.zero = Field.zero; rw [mul_zero_f, mul_zero_f, Field.zero_add]
      have hs1 : ssMul A (stdBasis3 ⟨1, by omega⟩) ⟨3, by omega⟩ = b := by
        change b *ᶠ Field.one +ᶠ c *ᶠ Field.zero = b; rw [mul_one_f, mul_zero_f, add_zero_f]
      have hs2 : ssMul A (stdBasis3 ⟨2, by omega⟩) ⟨3, by omega⟩ = c := by
        change b *ᶠ Field.zero +ᶠ c *ᶠ Field.one = c; rw [mul_zero_f, mul_one_f, Field.zero_add]
      rw [hs0, hs1, hs2, mul_zero_f, Field.zero_add, Field.mul_comm y b, Field.mul_comm z c] at h; exact h
    have hx : x = Field.zero := by
      have heq : detSym2 A *ᶠ x = Field.zero := by
        unfold detSym2 fsub; rw [right_distrib_f, neg_mul_f]
        have hc0 : c *ᶠ (a *ᶠ x +ᶠ b *ᶠ y) = Field.zero := by rw [h0, mul_zero_f]
        have hb2 : b *ᶠ (b *ᶠ x +ᶠ c *ᶠ y) = Field.zero := by rw [h2, mul_zero_f]
        rw [Field.left_distrib] at hc0 hb2
        have hsub : (c *ᶠ (a *ᶠ x) +ᶠ c *ᶠ (b *ᶠ y)) +ᶠ (-ᶠ(b *ᶠ (b *ᶠ x) +ᶠ b *ᶠ (c *ᶠ y))) = Field.zero := by
          rw [hc0, hb2, neg_zero_f, Field.zero_add]
        rw [neg_add_distrib] at hsub
        have hcb : c *ᶠ (b *ᶠ y) = b *ᶠ (c *ᶠ y) := by
          rw [← Field.mul_assoc, Field.mul_comm c b, Field.mul_assoc]
        rw [hcb, Field.add_assoc (c *ᶠ (a *ᶠ x)), Field.add_comm (-ᶠ(b *ᶠ (b *ᶠ x))),
            ← Field.add_assoc (b *ᶠ (c *ᶠ y)), Field.add_neg, Field.zero_add] at hsub
        change (a *ᶠ c) *ᶠ x +ᶠ -ᶠ((b *ᶠ b) *ᶠ x) = Field.zero
        rw [Field.mul_comm a c, Field.mul_assoc, Field.mul_assoc]
        exact hsub
      exact ((mul_eq_zero_iff _ _).mp heq).elim (fun hd => absurd hd hdet) id
    have hy : y = Field.zero := by
      have heq : detSym2 A *ᶠ y = Field.zero := by
        unfold detSym2 fsub; rw [right_distrib_f, neg_mul_f]
        have ha2 : a *ᶠ (b *ᶠ x +ᶠ c *ᶠ y) = Field.zero := by rw [h2, mul_zero_f]
        have hb0 : b *ᶠ (a *ᶠ x +ᶠ b *ᶠ y) = Field.zero := by rw [h0, mul_zero_f]
        rw [Field.left_distrib] at ha2 hb0
        have hsub : (a *ᶠ (b *ᶠ x) +ᶠ a *ᶠ (c *ᶠ y)) +ᶠ (-ᶠ(b *ᶠ (a *ᶠ x) +ᶠ b *ᶠ (b *ᶠ y))) = Field.zero := by
          rw [ha2, hb0, neg_zero_f, Field.zero_add]
        rw [neg_add_distrib] at hsub
        have hab : a *ᶠ (b *ᶠ x) = b *ᶠ (a *ᶠ x) := by
          rw [← Field.mul_assoc, Field.mul_comm a b, Field.mul_assoc]
        rw [hab, Field.add_comm (b *ᶠ (a *ᶠ x)) (a *ᶠ (c *ᶠ y)),
            Field.add_assoc (a *ᶠ (c *ᶠ y)), ← Field.add_assoc (b *ᶠ (a *ᶠ x)),
            Field.add_neg, Field.zero_add] at hsub
        rw [Field.mul_assoc, Field.mul_assoc]
        exact hsub
      exact ((mul_eq_zero_iff _ _).mp heq).elim (fun hd => absurd hd hdet) id
    have hz : z = Field.zero := by
      have heq : detSym2 A *ᶠ z = Field.zero := by
        unfold detSym2 fsub; rw [right_distrib_f, neg_mul_f]
        have ha3 : a *ᶠ (b *ᶠ y +ᶠ c *ᶠ z) = Field.zero := by rw [h3, mul_zero_f]
        have hb1 : b *ᶠ (a *ᶠ y +ᶠ b *ᶠ z) = Field.zero := by rw [h1, mul_zero_f]
        rw [Field.left_distrib] at ha3 hb1
        have hsub : (a *ᶠ (b *ᶠ y) +ᶠ a *ᶠ (c *ᶠ z)) +ᶠ (-ᶠ(b *ᶠ (a *ᶠ y) +ᶠ b *ᶠ (b *ᶠ z))) = Field.zero := by
          rw [ha3, hb1, neg_zero_f, Field.zero_add]
        rw [neg_add_distrib] at hsub
        have hab : a *ᶠ (b *ᶠ y) = b *ᶠ (a *ᶠ y) := by
          rw [← Field.mul_assoc, Field.mul_comm a b, Field.mul_assoc]
        rw [hab, Field.add_comm (b *ᶠ (a *ᶠ y)) (a *ᶠ (c *ᶠ z)),
            Field.add_assoc (a *ᶠ (c *ᶠ z)), ← Field.add_assoc (b *ᶠ (a *ᶠ y)),
            Field.add_neg, Field.zero_add] at hsub
        rw [Field.mul_assoc, Field.mul_assoc]
        exact hsub
      exact ((mul_eq_zero_iff _ _).mp heq).elim (fun hd => absurd hd hdet) id
    intro i; match i with | ⟨0, _⟩ => exact hx | ⟨1, _⟩ => exact hy | ⟨2, _⟩ => exact hz
  · intro i
    obtain ⟨c, hc⟩ := sumFin_in_keptGen keep S.W
      (fun q => dotN (S.U q) A *ᶠ dotN (S.V q) (stdBasis3 i))
      (fun q hq => by rw [hkill q hq, zero_mul_f])
    exact ⟨c, fun t => by rw [S.correct A (stdBasis3 i) t, hc t]⟩

/-- Any nonzero `A ∈ Sym_2(F)` forces `≥ 2` active terms! -/
theorem ss2_nonzero_sub_lb {R : Nat} (S : BilinearSchemeSS2 F R)
    (A : Sym2 F) (hAnz : ∃ t : Fin 3, A t ≠ Field.zero)
    (keep : Fin R → Bool) (hkill : ∀ q : Fin R, keep q = false → dotN (S.U q) A = Field.zero) :
    2 ≤ countKeep keep := by
  obtain ⟨t0, ht0⟩ := hAnz
  -- Choose 2 basis elements `B0, B1 ∈ Sym_2(F)` whose images `ssMul A B0`, `ssMul A B1` are lin indep:
  -- If `a ≠ 0` or `b ≠ 0`, `E_00` & `E_01+E_10` or `E_01+E_10` & `E_11` work!
  have h2ind : ∃ B0 B1 : Sym2 F, ∀ α : Fin 2 → F,
      (∀ t : Fin 4, sumFin 2 (fun i => α i *ᶠ ssMul A (if i.val = 0 then B0 else B1) t) = Field.zero) →
      ∀ i : Fin 2, α i = Field.zero := by
    match t0 with
    | ⟨0, _⟩ =>
      refine ⟨stdBasis3 ⟨0, by omega⟩, stdBasis3 ⟨1, by omega⟩, fun α hα => ?_⟩
      have h0 := hα ⟨0, by omega⟩; have h1 := hα ⟨1, by omega⟩
      rw [sumFin2] at h0 h1
      have hs00 : ssMul A (stdBasis3 ⟨0, by omega⟩) ⟨0, by omega⟩ = A ⟨0, by omega⟩ := by
        change A ⟨0, by omega⟩ *ᶠ Field.one +ᶠ A ⟨1, by omega⟩ *ᶠ Field.zero = _; rw [mul_one_f, mul_zero_f, add_zero_f]
      have hs10 : ssMul A (stdBasis3 ⟨1, by omega⟩) ⟨0, by omega⟩ = A ⟨1, by omega⟩ := by
        change A ⟨0, by omega⟩ *ᶠ Field.zero +ᶠ A ⟨1, by omega⟩ *ᶠ Field.one = _; rw [mul_zero_f, mul_one_f, Field.zero_add]
      have hs01 : ssMul A (stdBasis3 ⟨0, by omega⟩) ⟨1, by omega⟩ = Field.zero := by
        change A ⟨0, by omega⟩ *ᶠ Field.zero +ᶠ A ⟨1, by omega⟩ *ᶠ Field.zero = _; rw [mul_zero_f, mul_zero_f, Field.zero_add]
      have hs11 : ssMul A (stdBasis3 ⟨1, by omega⟩) ⟨1, by omega⟩ = A ⟨0, by omega⟩ := by
        change A ⟨0, by omega⟩ *ᶠ Field.one +ᶠ A ⟨1, by omega⟩ *ᶠ Field.zero = _; rw [mul_one_f, mul_zero_f, add_zero_f]
      dsimp only at h0 h1
      simp only [ite_true, (show (1 : Nat) ≠ 0 by decide), ite_false] at h0 h1
      rw [hs00, hs10] at h0; rw [hs01, hs11, mul_zero_f, Field.zero_add] at h1
      have hα1 : α ⟨1, by omega⟩ = Field.zero :=
        ((mul_eq_zero_iff _ _).mp h1).elim id (fun h => absurd h ht0)
      rw [hα1, zero_mul_f, add_zero_f] at h0
      have hα0 : α ⟨0, by omega⟩ = Field.zero :=
        ((mul_eq_zero_iff _ _).mp h0).elim id (fun h => absurd h ht0)
      intro i; match i with | ⟨0, _⟩ => exact hα0 | ⟨1, _⟩ => exact hα1
    | ⟨1, _⟩ =>
      refine ⟨stdBasis3 ⟨0, by omega⟩, stdBasis3 ⟨2, by omega⟩, fun α hα => ?_⟩
      have h1 := hα ⟨1, by omega⟩; have h2 := hα ⟨2, by omega⟩
      rw [sumFin2] at h1 h2
      have hs01 : ssMul A (stdBasis3 ⟨0, by omega⟩) ⟨1, by omega⟩ = Field.zero := by
        change A ⟨0, by omega⟩ *ᶠ Field.zero +ᶠ A ⟨1, by omega⟩ *ᶠ Field.zero = _; rw [mul_zero_f, mul_zero_f, Field.zero_add]
      have hs21 : ssMul A (stdBasis3 ⟨2, by omega⟩) ⟨1, by omega⟩ = A ⟨1, by omega⟩ := by
        change A ⟨0, by omega⟩ *ᶠ Field.zero +ᶠ A ⟨1, by omega⟩ *ᶠ Field.one = _; rw [mul_zero_f, mul_one_f, Field.zero_add]
      have hs02 : ssMul A (stdBasis3 ⟨0, by omega⟩) ⟨2, by omega⟩ = A ⟨1, by omega⟩ := by
        change A ⟨1, by omega⟩ *ᶠ Field.one +ᶠ A ⟨2, by omega⟩ *ᶠ Field.zero = _; rw [mul_one_f, mul_zero_f, add_zero_f]
      have hs22 : ssMul A (stdBasis3 ⟨2, by omega⟩) ⟨2, by omega⟩ = Field.zero := by
        change A ⟨1, by omega⟩ *ᶠ Field.zero +ᶠ A ⟨2, by omega⟩ *ᶠ Field.zero = _; rw [mul_zero_f, mul_zero_f, Field.zero_add]
      dsimp only at h1 h2
      simp only [ite_true, (show (1 : Nat) ≠ 0 by decide), ite_false] at h1 h2
      rw [hs01, hs21, mul_zero_f, Field.zero_add] at h1; rw [hs02, hs22, mul_zero_f, add_zero_f] at h2
      have hα1 : α ⟨1, by omega⟩ = Field.zero :=
        ((mul_eq_zero_iff _ _).mp h1).elim id (fun h => absurd h ht0)
      have hα0 : α ⟨0, by omega⟩ = Field.zero :=
        ((mul_eq_zero_iff _ _).mp h2).elim id (fun h => absurd h ht0)
      intro i; match i with | ⟨0, _⟩ => exact hα0 | ⟨1, _⟩ => exact hα1
    | ⟨2, _⟩ =>
      refine ⟨stdBasis3 ⟨1, by omega⟩, stdBasis3 ⟨2, by omega⟩, fun α hα => ?_⟩
      have h2 := hα ⟨2, by omega⟩; have h3 := hα ⟨3, by omega⟩
      rw [sumFin2] at h2 h3
      have hs12 : ssMul A (stdBasis3 ⟨1, by omega⟩) ⟨2, by omega⟩ = A ⟨2, by omega⟩ := by
        change A ⟨1, by omega⟩ *ᶠ Field.zero +ᶠ A ⟨2, by omega⟩ *ᶠ Field.one = _; rw [mul_zero_f, mul_one_f, Field.zero_add]
      have hs22 : ssMul A (stdBasis3 ⟨2, by omega⟩) ⟨2, by omega⟩ = Field.zero := by
        change A ⟨1, by omega⟩ *ᶠ Field.zero +ᶠ A ⟨2, by omega⟩ *ᶠ Field.zero = _; rw [mul_zero_f, mul_zero_f, Field.zero_add]
      have hs13 : ssMul A (stdBasis3 ⟨1, by omega⟩) ⟨3, by omega⟩ = A ⟨1, by omega⟩ := by
        change A ⟨1, by omega⟩ *ᶠ Field.one +ᶠ A ⟨2, by omega⟩ *ᶠ Field.zero = _; rw [mul_one_f, mul_zero_f, add_zero_f]
      have hs23 : ssMul A (stdBasis3 ⟨2, by omega⟩) ⟨3, by omega⟩ = A ⟨2, by omega⟩ := by
        change A ⟨1, by omega⟩ *ᶠ Field.zero +ᶠ A ⟨2, by omega⟩ *ᶠ Field.one = _; rw [mul_zero_f, mul_one_f, Field.zero_add]
      dsimp only at h2 h3
      simp only [ite_true, (show (1 : Nat) ≠ 0 by decide), ite_false] at h2 h3
      rw [hs12, hs22, mul_zero_f, add_zero_f] at h2; rw [hs13, hs23] at h3
      have hα0 : α ⟨0, by omega⟩ = Field.zero :=
        ((mul_eq_zero_iff _ _).mp h2).elim id (fun h => absurd h ht0)
      rw [hα0, zero_mul_f, Field.zero_add] at h3
      have hα1 : α ⟨1, by omega⟩ = Field.zero :=
        ((mul_eq_zero_iff _ _).mp h3).elim id (fun h => absurd h ht0)
      intro i; match i with | ⟨0, _⟩ => exact hα0 | ⟨1, _⟩ => exact hα1
  obtain ⟨B0, B1, hind⟩ := h2ind
  apply span_le_dim_of_gen 4 (fun i : Fin 2 => ssMul A (if i.val = 0 then B0 else B1)) (keptGen keep S.W) hind
  intro i
  let Bi := if i.val = 0 then B0 else B1
  obtain ⟨c, hc⟩ := sumFin_in_keptGen keep S.W
    (fun q => dotN (S.U q) A *ᶠ dotN (S.V q) Bi)
    (fun q hq => by rw [hkill q hq, zero_mul_f])
  exact ⟨c, fun t => by rw [S.correct A Bi t, hc t]⟩

/-- Extract 3 linearly independent `U`-vectors from ANY `ss_2` scheme of rank `R`. -/
theorem extract_3_indep_U {R : Nat} (S : BilinearSchemeSS2 F R) :
    ∃ (idx : Fin 3 → Fin R),
      (∀ i j : Fin 3, idx i = idx j → i = j) ∧
      (∀ α : Fin 3 → F,
        (∀ t : Fin 3, sumFin 3 (fun i => α i *ᶠ S.U (idx i) t) = Field.zero) →
        ∀ i : Fin 3, α i = Field.zero) := by
  have hspan : ∀ A : Sym2 F, (∀ q : Fin R, dotN (S.U q) A = Field.zero) →
      ∀ t : Fin 3, A t = Field.zero := by
    intro A hA
    apply Classical.byContradiction; intro hnot
    have hnz : ∃ t : Fin 3, A t ≠ Field.zero :=
      Classical.byContradiction fun h => hnot fun t =>
        Classical.byContradiction fun hne => h ⟨t, hne⟩
    have hlb := ss2_nonzero_sub_lb S A hnz (fun _ => false) (fun q _ => hA q)
    have h0 : countKeep (fun _ : Fin R => false) = 0 := by
      clear hlb hnz hnot hA A S
      induction R with
      | zero => rfl
      | succ k ih =>
        change countKeep (fun _ : Fin k => false) + (if false then 1 else 0) = 0
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact ih
    omega
  -- Pick `q0` with `S.U q0 ≠ 0`
  have hex0 : ∃ q0 : Fin R, ∃ t : Fin 3, S.U q0 t ≠ Field.zero := by
    apply Classical.byContradiction; intro h
    have hall : ∀ q : Fin R, ∀ t : Fin 3, S.U q t = Field.zero := fun q t =>
      Classical.byContradiction fun hne => h ⟨q, t, hne⟩
    have hI := hspan (mkSym2 Field.one Field.zero Field.one) (fun q => by
      unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun t => by rw [hall q t, zero_mul_f]), sumFin_zero])
    exact Field.one_ne_zero (hI ⟨0, by omega⟩)
  obtain ⟨q0, t0, ht0⟩ := hex0
  -- Pick `q1` linearly independent from `q0`
  have hex1 : ∃ q1 : Fin R, ¬ (∃ c : F, ∀ t : Fin 3, S.U q1 t = c *ᶠ S.U q0 t) := by
    apply Classical.byContradiction; intro hall
    have hdep : ∀ q : Fin R, ∃ c : F, ∀ t : Fin 3, S.U q t = c *ᶠ S.U q0 t := fun q =>
      Classical.byContradiction fun hne => hall ⟨q, hne⟩
    obtain ⟨A, ⟨tA, htA⟩, hker⟩ := homogeneous_nontrivial 1 3 (by omega) (fun _ t => S.U q0 t)
    have h0A : dotN (S.U q0) A = Field.zero := hker ⟨0, by omega⟩
    have hkill : ∀ q : Fin R, dotN (S.U q) A = Field.zero := by
      intro q; obtain ⟨c, hc⟩ := hdep q
      have : dotN (S.U q) A = c *ᶠ dotN (S.U q0) A := by
        unfold dotN; rw [sumFin_mul_left]; apply sumFin_ext; intro t
        rw [hc t, Field.mul_assoc]
      rw [this, h0A, mul_zero_f]
    exact htA (hspan A hkill tA)
  obtain ⟨q1, hq1⟩ := hex1
  have hind2 : ∀ α β : F,
      (∀ t : Fin 3, α *ᶠ S.U q0 t +ᶠ β *ᶠ S.U q1 t = Field.zero) →
      α = Field.zero ∧ β = Field.zero := by
    intro α β hlin
    by_cases hβ : β = Field.zero
    · subst hβ
      have h0 := hlin t0; rw [zero_mul_f, add_zero_f] at h0
      exact ⟨((mul_eq_zero_iff _ _).mp h0).elim id (fun h => absurd h ht0), rfl⟩
    · exfalso; apply hq1; refine ⟨-ᶠ(Field.inv β *ᶠ α), fun t => ?_⟩
      have ht := hlin t
      have h1 := congrArg (fun x => Field.inv β *ᶠ x) ht
      rw [Field.left_distrib, mul_zero_f, ← Field.mul_assoc, ← Field.mul_assoc, inv_mul_cancel_f β hβ, Field.one_mul] at h1
      have h2 := neg_unique_f h1; rw [neg_mul_f]; exact h2
  -- Pick `q2` linearly independent from `q0, q1`
  have hex2 : ∃ q2 : Fin R, ¬ (∃ c0 c1 : F, ∀ t : Fin 3, S.U q2 t = c0 *ᶠ S.U q0 t +ᶠ c1 *ᶠ S.U q1 t) := by
    apply Classical.byContradiction; intro hall
    have hdep : ∀ q : Fin R, ∃ c0 c1 : F, ∀ t : Fin 3, S.U q t = c0 *ᶠ S.U q0 t +ᶠ c1 *ᶠ S.U q1 t := fun q =>
      Classical.byContradiction fun hne => hall ⟨q, hne⟩
    obtain ⟨A, ⟨tA, htA⟩, hker⟩ := homogeneous_nontrivial 2 3 (by omega)
      (fun i t => if i.val = 0 then S.U q0 t else S.U q1 t)
    have h0A : dotN (S.U q0) A = Field.zero := hker ⟨0, by omega⟩
    have h1A : dotN (S.U q1) A = Field.zero := hker ⟨1, by omega⟩
    have hkill : ∀ q : Fin R, dotN (S.U q) A = Field.zero := by
      intro q; obtain ⟨c0, c1, hc⟩ := hdep q
      have : dotN (S.U q) A = c0 *ᶠ dotN (S.U q0) A +ᶠ c1 *ᶠ dotN (S.U q1) A := by
        unfold dotN; rw [sumFin_mul_left, sumFin_mul_left, ← sumFin_add]
        apply sumFin_ext; intro t; rw [hc t, right_distrib_f, Field.mul_assoc, Field.mul_assoc]
      rw [this, h0A, h1A, mul_zero_f, mul_zero_f, Field.zero_add]
    exact htA (hspan A hkill tA)
  obtain ⟨q2, hq2⟩ := hex2
  let idx : Fin 3 → Fin R := fun i => match i.val with | 0 => q0 | 1 => q1 | _ => q2
  have hind3 : ∀ α : Fin 3 → F,
      (∀ t : Fin 3, sumFin 3 (fun i => α i *ᶠ S.U (idx i) t) = Field.zero) →
      ∀ i : Fin 3, α i = Field.zero := by
    intro α hα
    by_cases h2 : α ⟨2, by omega⟩ = Field.zero
    · have h01 : ∀ t : Fin 3, α ⟨0, by omega⟩ *ᶠ S.U q0 t +ᶠ α ⟨1, by omega⟩ *ᶠ S.U q1 t = Field.zero := by
        intro t; have ht := hα t; rw [sumFin3] at ht
        dsimp only [idx] at ht; rw [h2, zero_mul_f, add_zero_f] at ht; exact ht
      obtain ⟨h0, h1⟩ := hind2 _ _ h01
      intro i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2
    · exfalso; apply hq2
      refine ⟨-ᶠ(Field.inv (α ⟨2, by omega⟩) *ᶠ α ⟨0, by omega⟩),
              -ᶠ(Field.inv (α ⟨2, by omega⟩) *ᶠ α ⟨1, by omega⟩), fun t => ?_⟩
      have ht := hα t; rw [sumFin3] at ht; dsimp only [idx] at ht
      have h1 := congrArg (fun x => Field.inv (α ⟨2, by omega⟩) *ᶠ x) ht
      rw [Field.left_distrib, Field.left_distrib, mul_zero_f,
          ← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc,
          inv_mul_cancel_f _ h2, Field.one_mul] at h1
      have h2' := neg_unique_f h1
      rw [neg_add_distrib, ← neg_mul_f (Field.inv (α ⟨2, by omega⟩) *ᶠ α ⟨0, by omega⟩),
          ← neg_mul_f (Field.inv (α ⟨2, by omega⟩) *ᶠ α ⟨1, by omega⟩)] at h2'
      exact h2'
  have hinj : ∀ i j : Fin 3, idx i = idx j → i = j := by
    intro i j hij
    apply Classical.byContradiction; intro hne
    let α : Fin 3 → F := fun k =>
      if k = i then Field.one else if k = j then (-ᶠField.one) else Field.zero
    have hzero : ∀ t : Fin 3, sumFin 3 (fun k => α k *ᶠ S.U (idx k) t) = Field.zero := by
      intro t; rw [sumFin_skipIdx 2 i]
      obtain ⟨j', hj'⟩ := exists_skipIdx i j (Ne.symm hne)
      rw [sumFin_skipIdx 1 j' (fun m => α (skipIdx i m) *ᶠ S.U (idx (skipIdx i m)) t), hj']
      have hlast0 : sumFin 1 (fun m => α (skipIdx i (skipIdx j' m)) *ᶠ S.U (idx (skipIdx i (skipIdx j' m))) t) = Field.zero := by
        change Field.zero +ᶠ α (skipIdx i (skipIdx j' ⟨0, by omega⟩)) *ᶠ S.U _ t = Field.zero
        rw [Field.zero_add]
        have hn1 : skipIdx i (skipIdx j' ⟨0, by omega⟩) ≠ i := skipIdx_ne_self i _
        have hn2 : skipIdx i (skipIdx j' ⟨0, by omega⟩) ≠ j := fun h =>
          skipIdx_ne_self j' _ (skipIdx_injective i (h.trans hj'.symm))
        dsimp only [α]; simp only [hn1, hn2, ite_false, zero_mul_f]
      rw [hlast0, add_zero_f]
      have hαi : α i = Field.one := by dsimp only [α]; simp only [ite_true]
      have hαj : α j = -ᶠField.one := by
        dsimp only [α]; simp only [Ne.symm hne, ite_false, ite_true]
      rw [hαi, hαj, hij, Field.one_mul, neg_one_mul_f, Field.add_neg]
    have hi0 := hind3 α hzero i
    dsimp only [α] at hi0; simp only [ite_true] at hi0
    exact Field.one_ne_zero hi0
  exact ⟨idx, hinj, hind3⟩

/-- Exact dual basis `E : Fin 3 → Sym2 F` for any 3 linearly independent vectors `U : Fin 3 → Sym2 F`. -/
theorem dual_basis_3 (U : Fin 3 → Sym2 F)
    (hind : ∀ α : Fin 3 → F,
      (∀ t : Fin 3, sumFin 3 (fun i => α i *ᶠ U i t) = Field.zero) →
      ∀ i : Fin 3, α i = Field.zero) :
    ∃ E : Fin 3 → Sym2 F, ∀ i j : Fin 3,
      dotN (U i) (E j) = if i = j then Field.one else Field.zero := by
  have hsingle : ∀ j : Fin 3, ∃ Ej : Sym2 F, ∀ i : Fin 3,
      dotN (U i) Ej = if i = j then Field.one else Field.zero := by
    intro j
    obtain ⟨E0, ⟨p, hp⟩, hkill⟩ := homogeneous_nontrivial 2 3 (by omega)
      (fun i t => U (skipIdx j i) t)
    have hdiag : dotN (U j) E0 ≠ Field.zero := by
      intro hzj
      have hall : ∀ i : Fin 3, dotN (U i) E0 = Field.zero := by
        intro i; by_cases hij : i = j
        · subst hij; exact hzj
        · obtain ⟨k, hk⟩ := exists_skipIdx j i hij; rw [← hk]; exact hkill k
      let w : Fin 2 → Sym2 F := fun k =>
        insertAt p (-ᶠ(Field.inv (E0 p) *ᶠ E0 (skipIdx p k)))
          (fun m => if m.val = k.val then Field.one else Field.zero)
      have hle : 3 ≤ 2 := span_le_dim_of_gen 3 U w hind (fun i => by
        refine ⟨fun k => U i (skipIdx p k), fun t => ?_⟩
        by_cases htp : t = p
        · subst htp
          have h1 := hall i; unfold dotN at h1
          rw [sumFin_skipIdx 2 t (fun s => U i s *ᶠ E0 s)] at h1
          have h2 := congrArg (fun x => Field.inv (E0 t) *ᶠ x) h1
          rw [Field.left_distrib, mul_zero_f, ← Field.mul_assoc,
              Field.mul_comm (Field.inv (E0 t)) (U i t), Field.mul_assoc,
              inv_mul_cancel_f _ hp, mul_one_f] at h2
          rw [Field.add_comm] at h2
          have h3 := neg_unique_f h2
          rw [h3, sumFin_mul_left]
          have hneg : -ᶠ(sumFin 2 (fun k => Field.inv (E0 t) *ᶠ (U i (skipIdx t k) *ᶠ E0 (skipIdx t k)))) =
                      sumFin 2 (fun k => -ᶠ(Field.inv (E0 t) *ᶠ (U i (skipIdx t k) *ᶠ E0 (skipIdx t k)))) := by
            rw [sumFin2, sumFin2, neg_add_distrib]
          rw [hneg]; apply sumFin_ext; intro k; dsimp only [w]; rw [insertAt_self, mul_neg_f]
          congr 1; rw [← Field.mul_assoc, Field.mul_comm (Field.inv (E0 t)), Field.mul_assoc]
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
      rw [← hk]; unfold dotN; rw [hkill k, mul_zero_f]
  obtain ⟨E0, hE0⟩ := hsingle ⟨0, by omega⟩
  obtain ⟨E1, hE1⟩ := hsingle ⟨1, by omega⟩
  obtain ⟨E2, hE2⟩ := hsingle ⟨2, by omega⟩
  refine ⟨fun j => match j.val with | 0 => E0 | 1 => E1 | _ => E2, fun i j => ?_⟩
  match j with | ⟨0, _⟩ => exact hE0 i | ⟨1, _⟩ => exact hE1 i | ⟨2, _⟩ => exact hE2 i

/-- Every vector `A ∈ Sym2 F` expands in a dual basis `E` as `A = ∑_j dotN (U j) A * E j`. -/
theorem expand_in_dual_basis (U E : Fin 3 → Sym2 F)
    (hdual : ∀ i j : Fin 3, dotN (U i) (E j) = if i = j then Field.one else Field.zero)
    (hUind : ∀ α : Fin 3 → F,
      (∀ t : Fin 3, sumFin 3 (fun i => α i *ᶠ U i t) = Field.zero) →
      ∀ i : Fin 3, α i = Field.zero)
    (A : Sym2 F) (t : Fin 3) :
    A t = sumFin 3 (fun j => dotN (U j) A *ᶠ E j t) := by
  let D : Sym2 F := fun s => A s -ᶠ sumFin 3 (fun j => dotN (U j) A *ᶠ E j s)
  have hDkill : ∀ i : Fin 3, dotN (U i) D = Field.zero := by
    intro i; unfold dotN D fsub
    rw [sumFin_ext _ (fun s => U i s *ᶠ A s +ᶠ -ᶠ(U i s *ᶠ sumFin 3 (fun j => dotN (U j) A *ᶠ E j s)))
          (fun s => by rw [Field.left_distrib, mul_neg_f]), sumFin_add]
    have hneg : sumFin 3 (fun s => -ᶠ(U i s *ᶠ sumFin 3 (fun j => dotN (U j) A *ᶠ E j s))) =
                -ᶠ(sumFin 3 (fun s => U i s *ᶠ sumFin 3 (fun j => dotN (U j) A *ᶠ E j s))) := by
      have hsn : ∀ (n : Nat) (f : Fin n → F), sumFin n (fun s => -ᶠ(f s)) = -ᶠ(sumFin n f) := by
        intro n; induction n with
        | zero => intro _; simp only [sumFin, neg_zero_f]
        | succ k ih => intro f; simp only [sumFin, ih, neg_add_distrib]
      exact hsn 3 _
    rw [hneg]
    have hinner : sumFin 3 (fun s => U i s *ᶠ sumFin 3 (fun j => dotN (U j) A *ᶠ E j s)) = dotN (U i) A := by
      have h1 : sumFin 3 (fun s => U i s *ᶠ sumFin 3 (fun j => dotN (U j) A *ᶠ E j s)) =
                sumFin 3 (fun s => sumFin 3 (fun j => dotN (U j) A *ᶠ (U i s *ᶠ E j s))) := by
        apply sumFin_ext; intro s; rw [sumFin_mul_left]; apply sumFin_ext; intro j
        rw [← Field.mul_assoc, Field.mul_comm (U i s), Field.mul_assoc]
      rw [h1, sumFin_comm]
      have h2 : sumFin 3 (fun j => sumFin 3 (fun s => dotN (U j) A *ᶠ (U i s *ᶠ E j s))) =
                sumFin 3 (fun j => if i = j then dotN (U j) A else Field.zero) := by
        apply sumFin_ext; intro j; rw [← sumFin_mul_left]; change dotN (U j) A *ᶠ dotN (U i) (E j) = _
        rw [hdual i j]
        by_cases hij : i = j
        · simp only [hij, ite_true, mul_one_f]
        · simp only [hij, ite_false, mul_zero_f]
      rw [h2, sumFin_skipIdx 2 i]
      simp only [ite_true]
      rw [sumFin_ext _ (fun _ => Field.zero) (fun k => by
            have hne := skipIdx_ne_self i k
            simp only [Ne.symm hne, ite_false]), sumFin_zero, add_zero_f]
    rw [hinner]; exact Field.add_neg _
  -- Since `U 0, U 1, U 2` are linearly independent in `F^3`, `dotN (U i) D = 0` for all `i` implies `D = 0`!
  have hD0 : ∀ s : Fin 3, D s = Field.zero := by
    apply Classical.byContradiction; intro hnot
    have hex : ∃ p : Fin 3, D p ≠ Field.zero :=
      Classical.byContradiction fun h => hnot fun s =>
        Classical.byContradiction fun hne => h ⟨s, hne⟩
    obtain ⟨p, hp⟩ := hex
    let w : Fin 2 → Sym2 F := fun k =>
      insertAt p (-ᶠ(Field.inv (D p) *ᶠ D (skipIdx p k)))
        (fun m => if m.val = k.val then Field.one else Field.zero)
    have hle : 3 ≤ 2 := span_le_dim_of_gen 3 U w hUind (fun i => by
      refine ⟨fun k => U i (skipIdx p k), fun s => ?_⟩
      by_cases hsp : s = p
      · subst hsp
        have h1 := hDkill i; unfold dotN at h1
        rw [sumFin_skipIdx 2 s (fun r => U i r *ᶠ D r)] at h1
        have h2 := congrArg (fun x => Field.inv (D s) *ᶠ x) h1
        rw [Field.left_distrib, mul_zero_f, ← Field.mul_assoc,
            Field.mul_comm (Field.inv (D s)) (U i s), Field.mul_assoc,
            inv_mul_cancel_f _ hp, mul_one_f, Field.add_comm] at h2
        have h3 := neg_unique_f h2
        rw [h3, sumFin_mul_left, sumFin2, sumFin2, neg_add_distrib]
        dsimp only [w]; rw [insertAt_self, insertAt_self, mul_neg_f, mul_neg_f]
        congr 1 <;> (congr 1; rw [← Field.mul_assoc, Field.mul_comm (Field.inv (D s)), Field.mul_assoc])
      · obtain ⟨m, rfl⟩ := exists_skipIdx p s hsp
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
  exact eq_of_sub_eq_zero _ _ (hD0 t)

/-- **Theorem 3 (Universal Lower Bound `R_F(ss_2) ≥ 5` Over EVERY Field `F` of ANY Characteristic):**
    Proof via dual basis `E_0, E_1, E_2` + polar determinant form `det(x E_0 + y E_1 + z E_2) = 0`,
    contradicting `det(I) = 1 ≠ 0`! -/
theorem ss2_no_rank_4 : ¬ Nonempty (BilinearSchemeSS2 F 4) := by
  rintro ⟨S⟩
  obtain ⟨idx, hinj, hind⟩ := extract_3_indep_U S
  obtain ⟨E, hdual⟩ := dual_basis_3 (fun i => S.U (idx i)) hind
  -- Find the unique remaining index `q3 : Fin 4` outside `{idx 0, idx 1, idx 2}`
  have hex_q3 : ∃ q3 : Fin 4, q3 ≠ idx ⟨0, by omega⟩ ∧ q3 ≠ idx ⟨1, by omega⟩ ∧ q3 ≠ idx ⟨2, by omega⟩ := by
    have h01 : (idx ⟨0, by omega⟩).val ≠ (idx ⟨1, by omega⟩).val :=
      fun h => absurd (hinj _ _ (Fin.ext h)) (by decide)
    have h02 : (idx ⟨0, by omega⟩).val ≠ (idx ⟨2, by omega⟩).val :=
      fun h => absurd (hinj _ _ (Fin.ext h)) (by decide)
    have h12 : (idx ⟨1, by omega⟩).val ≠ (idx ⟨2, by omega⟩).val :=
      fun h => absurd (hinj _ _ (Fin.ext h)) (by decide)
    have hlt0 := (idx ⟨0, by omega⟩).isLt
    have hlt1 := (idx ⟨1, by omega⟩).isLt
    have hlt2 := (idx ⟨2, by omega⟩).isLt
    let v3 := 6 - (idx ⟨0, by omega⟩).val - (idx ⟨1, by omega⟩).val - (idx ⟨2, by omega⟩).val
    have hv3 : v3 < 4 := by omega
    refine ⟨⟨v3, hv3⟩, ?_, ?_, ?_⟩
    · intro h; have hv := congrArg Fin.val h; dsimp only [v3] at hv; omega
    · intro h; have hv := congrArg Fin.val h; dsimp only [v3] at hv; omega
    · intro h; have hv := congrArg Fin.val h; dsimp only [v3] at hv; omega
  obtain ⟨q3, hq30, hq31, hq32⟩ := hex_q3
  have hcover : ∀ q : Fin 4, q = idx ⟨0, by omega⟩ ∨ q = idx ⟨1, by omega⟩ ∨ q = idx ⟨2, by omega⟩ ∨ q = q3 := by
    intro q
    by_cases h0 : q = idx ⟨0, by omega⟩; · exact Or.inl h0
    by_cases h1 : q = idx ⟨1, by omega⟩; · exact Or.inr (Or.inl h1)
    by_cases h2 : q = idx ⟨2, by omega⟩; · exact Or.inr (Or.inr (Or.inl h2))
    right; right; right; apply Fin.ext
    have h0v : q.val ≠ (idx ⟨0, by omega⟩).val := fun h => h0 (Fin.ext h)
    have h1v : q.val ≠ (idx ⟨1, by omega⟩).val := fun h => h1 (Fin.ext h)
    have h2v : q.val ≠ (idx ⟨2, by omega⟩).val := fun h => h2 (Fin.ext h)
    have h01 : (idx ⟨0, by omega⟩).val ≠ (idx ⟨1, by omega⟩).val :=
      fun h => absurd (hinj _ _ (Fin.ext h)) (by decide)
    have h02 : (idx ⟨0, by omega⟩).val ≠ (idx ⟨2, by omega⟩).val :=
      fun h => absurd (hinj _ _ (Fin.ext h)) (by decide)
    have h12 : (idx ⟨1, by omega⟩).val ≠ (idx ⟨2, by omega⟩).val :=
      fun h => absurd (hinj _ _ (Fin.ext h)) (by decide)
    have hq0 : q3.val ≠ (idx ⟨0, by omega⟩).val := fun h => hq30 (Fin.ext h)
    have hq1 : q3.val ≠ (idx ⟨1, by omega⟩).val := fun h => hq31 (Fin.ext h)
    have hq2 : q3.val ≠ (idx ⟨2, by omega⟩).val := fun h => hq32 (Fin.ext h)
    omega
  -- Each `E j` is nonzero, kills `idx i` (`i ≠ j`), hence is singular (`detSym2 (E j) = 0`) and active on `q3`!
  have hEnz : ∀ j : Fin 3, ∃ t : Fin 3, E j t ≠ Field.zero := fun j =>
    Classical.byContradiction fun h => by
      have hz : ∀ t : Fin 3, E j t = Field.zero := fun t => Classical.byContradiction fun hne => h ⟨t, hne⟩
      have h1 := hdual j j; simp only [ite_true] at h1
      unfold dotN at h1; rw [sumFin_ext _ (fun _ => Field.zero) (fun t => by rw [hz t, mul_zero_f]), sumFin_zero] at h1
      exact Field.one_ne_zero h1.symm
  have hE_kill_idx : ∀ i j : Fin 3, i ≠ j → dotN (S.U (idx i)) (E j) = Field.zero := by
    intro i j hij; rw [hdual i j]; simp only [hij, ite_false]
  have hE_det0 : ∀ j : Fin 3, detSym2 (E j) = Field.zero := by
    intro j; apply Classical.byContradiction; intro hdet
    have hlb := ss2_invertible_sub_lb S (E j) hdet (fun q => (q == idx j) || (q == q3)) (fun q hq => by
      have hn1 : q ≠ idx j := fun h => by simp only [h, beq_self_eq_true, Bool.true_or] at hq; exact Bool.noConfusion hq
      have hn2 : q ≠ q3 := fun h => by simp only [h, beq_self_eq_true, Bool.or_true] at hq; exact Bool.noConfusion hq
      rcases hcover q with rfl | rfl | rfl | rfl
      · exact hE_kill_idx ⟨0, by omega⟩ j (fun h => hn1 (congrArg idx h))
      · exact hE_kill_idx ⟨1, by omega⟩ j (fun h => hn1 (congrArg idx h))
      · exact hE_kill_idx ⟨2, by omega⟩ j (fun h => hn1 (congrArg idx h))
      · exact absurd rfl hn2)
    have hle := countKeep_le2 (idx j) q3; omega
  have hE_act_q3 : ∀ j : Fin 3, dotN (S.U q3) (E j) ≠ Field.zero := by
    intro j hzq
    have hlb := ss2_nonzero_sub_lb S (E j) (hEnz j) (fun q => q == idx j) (fun q hq => by
      have hn1 : q ≠ idx j := fun h => by simp only [h, beq_self_eq_true] at hq; exact Bool.noConfusion hq
      rcases hcover q with rfl | rfl | rfl | rfl
      · exact hE_kill_idx ⟨0, by omega⟩ j (fun h => hn1 (congrArg idx h))
      · exact hE_kill_idx ⟨1, by omega⟩ j (fun h => hn1 (congrArg idx h))
      · exact hE_kill_idx ⟨2, by omega⟩ j (fun h => hn1 (congrArg idx h))
      · exact hzq)
    have hle := countKeep_eq_le1 (idx j); omega
  -- For EVERY distinct pair `(i, j : Fin 3)`, `polarDetSym2 (E i) (E j) = 0`!
  have hpolar0 : ∀ i j : Fin 3, i ≠ j → polarDetSym2 (E i) (E j) = Field.zero := by
    intro i j hij
    let α := dotN (S.U q3) (E j)
    let β := -ᶠ(dotN (S.U q3) (E i))
    have hα : α ≠ Field.zero := hE_act_q3 j
    have hβ : β ≠ Field.zero := fun h => hE_act_q3 i (by have h' := congrArg (fun x => -ᶠx) h; rw [neg_neg_f, neg_zero_f] at h'; exact h')
    let A : Sym2 F := fun t => α *ᶠ E i t +ᶠ β *ᶠ E j t
    -- `A` kills `q3` and kills the 3rd index `idx k` (`k ≠ i, k ≠ j`), so `A` has `≤ 2` active terms → `detSym2 A = 0`!
    have hAdet0 : detSym2 A = Field.zero := by
      apply Classical.byContradiction; intro hdet
      have hlb := ss2_invertible_sub_lb S A hdet (fun q => (q == idx i) || (q == idx j)) (fun q hq => by
        have hni : q ≠ idx i := fun h => by simp only [h, beq_self_eq_true, Bool.true_or] at hq; exact Bool.noConfusion hq
        have hnj : q ≠ idx j := fun h => by simp only [h, beq_self_eq_true, Bool.or_true] at hq; exact Bool.noConfusion hq
        dsimp only [A]; rw [dotN_add_right, dotN_smul_right, dotN_smul_right]
        rcases hcover q with rfl | rfl | rfl | rfl
        · rw [hE_kill_idx ⟨0, by omega⟩ i (fun h => hni (congrArg idx h)),
              hE_kill_idx ⟨0, by omega⟩ j (fun h => hnj (congrArg idx h)), mul_zero_f, mul_zero_f, Field.zero_add]
        · rw [hE_kill_idx ⟨1, by omega⟩ i (fun h => hni (congrArg idx h)),
              hE_kill_idx ⟨1, by omega⟩ j (fun h => hnj (congrArg idx h)), mul_zero_f, mul_zero_f, Field.zero_add]
        · rw [hE_kill_idx ⟨2, by omega⟩ i (fun h => hni (congrArg idx h)),
              hE_kill_idx ⟨2, by omega⟩ j (fun h => hnj (congrArg idx h)), mul_zero_f, mul_zero_f, Field.zero_add]
        · dsimp only [α, β]; rw [neg_mul_f, Field.mul_comm (dotN (S.U q) (E j)), Field.add_neg])
      have hle := countKeep_le2 (idx i) (idx j); omega
    rw [detSym2_lin_comb α β (E i) (E j), hE_det0 i, hE_det0 j, mul_zero_f, mul_zero_f, Field.zero_add, Field.zero_add] at hAdet0
    have hαβ : α *ᶠ β ≠ Field.zero := fun h => ((mul_eq_zero_iff _ _).mp h).elim hα hβ
    exact ((mul_eq_zero_iff _ _).mp hAdet0).elim (fun h => absurd h hαβ) id
  -- Now expand `I = (1, 0, 1)` in the dual basis `E`: `I = x E_0 + y E_1 + z E_2`, so `det(I) = 0`!
  let I : Sym2 F := mkSym2 Field.one Field.zero Field.one
  let c0 := dotN (S.U (idx ⟨0, by omega⟩)) I
  let c1 := dotN (S.U (idx ⟨1, by omega⟩)) I
  let c2 := dotN (S.U (idx ⟨2, by omega⟩)) I
  have hI_eq : I = (fun t => Field.one *ᶠ (c0 *ᶠ E ⟨0, by omega⟩ t +ᶠ c1 *ᶠ E ⟨1, by omega⟩ t) +ᶠ c2 *ᶠ E ⟨2, by omega⟩ t) := by
    funext t
    rw [expand_in_dual_basis (fun i => S.U (idx i)) E hdual hind I t, sumFin3, Field.one_mul]
  have hdet01 : detSym2 (fun t => c0 *ᶠ E ⟨0, by omega⟩ t +ᶠ c1 *ᶠ E ⟨1, by omega⟩ t) = Field.zero := by
    rw [detSym2_lin_comb, hE_det0, hE_det0, hpolar0 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide),
        mul_zero_f, mul_zero_f, mul_zero_f, Field.zero_add, Field.zero_add]
  have hpolar01_2 : polarDetSym2 (fun t => c0 *ᶠ E ⟨0, by omega⟩ t +ᶠ c1 *ᶠ E ⟨1, by omega⟩ t) (E ⟨2, by omega⟩) = Field.zero := by
    have hlin : polarDetSym2 (fun t => c0 *ᶠ E ⟨0, by omega⟩ t +ᶠ c1 *ᶠ E ⟨1, by omega⟩ t) (E ⟨2, by omega⟩) =
        c0 *ᶠ polarDetSym2 (E ⟨0, by omega⟩) (E ⟨2, by omega⟩) +ᶠ
        c1 *ᶠ polarDetSym2 (E ⟨1, by omega⟩) (E ⟨2, by omega⟩) := by
      unfold polarDetSym2 fsub
      rw [right_distrib_f, right_distrib_f, right_distrib_f,
          Field.left_distrib, Field.left_distrib, Field.left_distrib, Field.left_distrib,
          mul_neg_f, mul_neg_f, Field.left_distrib, Field.left_distrib,
          neg_add_distrib, neg_add_distrib]
      have hre : ∀ A1 B1 C1 D1 A2 B2 C2 D2 : F,
          ((A1 +ᶠ A2) +ᶠ (B1 +ᶠ B2)) +ᶠ (((-ᶠC1) +ᶠ (-ᶠC2)) +ᶠ ((-ᶠD1) +ᶠ (-ᶠD2))) =
          ((A1 +ᶠ B1) +ᶠ (-ᶠ(C1 +ᶠ D1))) +ᶠ ((A2 +ᶠ B2) +ᶠ (-ᶠ(C2 +ᶠ D2))) := by
        intro A1 B1 C1 D1 A2 B2 C2 D2
        have h2 : ∀ X Y Z W : F, (X +ᶠ Y) +ᶠ (Z +ᶠ W) = (X +ᶠ Z) +ᶠ (Y +ᶠ W) := by
          intro X Y Z W
          rw [Field.add_assoc X Y, ← Field.add_assoc Y Z W, Field.add_comm Y Z,
              Field.add_assoc Z Y W, ← Field.add_assoc X Z]
        rw [neg_add_distrib, neg_add_distrib, h2 A1 A2 B1 B2, h2 (-ᶠC1) (-ᶠC2) (-ᶠD1) (-ᶠD2),
            h2 (A1 +ᶠ B1) (A2 +ᶠ B2) ((-ᶠC1) +ᶠ (-ᶠD1)) ((-ᶠC2) +ᶠ (-ᶠD2))]
      rw [Field.mul_assoc, Field.mul_assoc, Field.mul_assoc, Field.mul_assoc,
          Field.mul_assoc, Field.mul_assoc]
      exact hre _ _ _ _ _ _ _ _
    rw [hlin, hpolar0 ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide),
        hpolar0 ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide), mul_zero_f, mul_zero_f, Field.zero_add]
  have hdetI0 : detSym2 I = Field.zero := by
    rw [hI_eq, detSym2_lin_comb, hdet01, hE_det0, hpolar01_2,
        mul_zero_f, mul_zero_f, mul_zero_f, Field.zero_add, Field.zero_add]
  have hdetI1 : detSym2 I = Field.one := by
    change Field.one *ᶠ Field.one +ᶠ -ᶠ(Field.zero *ᶠ Field.zero) = Field.one
    rw [mul_one_f, mul_zero_f, neg_zero_f, add_zero_f]
  exact Field.one_ne_zero (hdetI1.symm.trans hdetI0)

theorem ss2_rank_ge_5 {R : Nat} (S : BilinearSchemeSS2 F R) : 5 ≤ R := by
  apply Classical.byContradiction; intro hlt
  have hle : R ≤ 4 := by omega
  let S4 : BilinearSchemeSS2 F 4 := {
    U := fun q => if h : q.val < R then S.U ⟨q.val, h⟩ else (fun _ => Field.zero)
    V := fun q => if h : q.val < R then S.V ⟨q.val, h⟩ else (fun _ => Field.zero)
    W := fun q => if h : q.val < R then S.W ⟨q.val, h⟩ else (fun _ => Field.zero)
    correct := by
      intro A B t; rw [S.correct A B t]
      have hpad : ∀ (k : Nat) (hk : R ≤ k),
          sumFin R (fun q => (dotN (S.U q) A *ᶠ dotN (S.V q) B) *ᶠ S.W q t) =
          sumFin k (fun q =>
            (dotN (if h : q.val < R then S.U ⟨q.val, h⟩ else fun _ => Field.zero) A *ᶠ
             dotN (if h : q.val < R then S.V ⟨q.val, h⟩ else fun _ => Field.zero) B) *ᶠ
            (if h : q.val < R then S.W ⟨q.val, h⟩ else fun _ => Field.zero) t) := by
        intro k hk
        induction k with
        | zero =>
          have hR0 : R = 0 := by omega
          subst hR0; rfl
        | succ m ihm =>
          by_cases hm : R ≤ m
          · rw [ihm hm, sumFin]
            have hnl : ¬ (Fin.last m).val < R := by change ¬ m < R; omega
            simp only [hnl, dite_false, mul_zero_f, add_zero_f]
            apply sumFin_ext; intro i; rfl
          · have hReq : R = m + 1 := by omega
            subst hReq; apply sumFin_ext; intro q; simp only [q.isLt, dite_true]
      exact hpad 4 hle
  }
  exact ss2_no_rank_4 ⟨S4⟩

/-- **Theorem 4 (Exact Rank `R_F(ss_2) = 5` Over EVERY Field `F` with `char(F) ≠ 2`):** -/
theorem ss2_exact_rank_char_ne_2 (h2 : (Field.one : F) +ᶠ Field.one ≠ Field.zero) :
    Nonempty (BilinearSchemeSS2 F 5) ∧ ∀ r : Nat, r < 5 → ¬ Nonempty (BilinearSchemeSS2 F r) :=
  ⟨⟨ss2_rank5_char_ne_2 h2⟩, fun r hr ⟨S⟩ => by have h := ss2_rank_ge_5 S; omega⟩

end FieldLemmas

/-! ## 7. Concrete Field Instances: `F_2` (`Bool`) and `F_3` -/

instance instFieldBool : Field Bool where
  zero := false
  one  := true
  add  := xor
  neg  := id
  mul  := and
  inv  := id
  add_assoc      := by decide
  add_comm       := by decide
  zero_add       := by decide
  add_neg        := by decide
  mul_assoc      := by decide
  mul_comm       := by decide
  one_mul        := by decide
  left_distrib   := by decide
  mul_inv_cancel := by decide
  one_ne_zero    := by decide

inductive F3 where | z0 | z1 | z2 deriving DecidableEq

def f3Add : F3 → F3 → F3
  | .z0, x => x | x, .z0 => x
  | .z1, .z1 => .z2 | .z1, .z2 => .z0
  | .z2, .z1 => .z0 | .z2, .z2 => .z1

def f3Neg : F3 → F3 | .z0 => .z0 | .z1 => .z2 | .z2 => .z1

def f3Mul : F3 → F3 → F3
  | .z0, _ => .z0 | _, .z0 => .z0
  | .z1, x => x | x, .z1 => x
  | .z2, .z2 => .z1

def f3Inv : F3 → F3 | .z0 => .z0 | .z1 => .z1 | .z2 => .z2

instance instFieldF3 : Field F3 where
  zero := .z0
  one  := .z1
  add  := f3Add
  neg  := f3Neg
  mul  := f3Mul
  inv  := f3Inv
  add_assoc      := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm       := by intro a b; cases a <;> cases b <;> rfl
  zero_add       := by intro a; cases a <;> rfl
  add_neg        := by intro a; cases a <;> rfl
  mul_assoc      := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm       := by intro a b; cases a <;> cases b <;> rfl
  one_mul        := by intro a; cases a <;> rfl
  left_distrib   := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_inv_cancel := by intro a ha; cases a; exact absurd rfl ha; rfl; rfl
  one_ne_zero    := by intro h; exact F3.noConfusion h

/-! ## 8. Strict Characteristic-2 Obstruction: `R_{F_2}(ss_2) = 6` (Zero `native_decide`!) -/

section F2Obstruction

/-- Encode a `4 × 3` matrix over `F_2` (`M2 Bool ⊗ Sym2 Bool`) as a 12-bit `Nat`. -/
def bitOf (b : Bool) (pos : Nat) : Nat := if b then 1 <<< pos else 0

def matOfVW (v : Sym2 Bool) (w : M2 Bool) : Nat :=
  let vbits := bitOf (v ⟨0, by omega⟩) 0 ||| bitOf (v ⟨1, by omega⟩) 1 ||| bitOf (v ⟨2, by omega⟩) 2
  (if w ⟨0, by omega⟩ then vbits else 0) |||
  (if w ⟨1, by omega⟩ then vbits <<< 3 else 0) |||
  (if w ⟨2, by omega⟩ then vbits <<< 6 else 0) |||
  (if w ⟨3, by omega⟩ then vbits <<< 9 else 0)

def rank1Mat (wMask vMask : Nat) : Nat :=
  (if (wMask &&& 1) ≠ 0 then vMask else 0) |||
  (if (wMask &&& 2) ≠ 0 then vMask <<< 3 else 0) |||
  (if (wMask &&& 4) ≠ 0 then vMask <<< 6 else 0) |||
  (if (wMask &&& 8) ≠ 0 then vMask <<< 9 else 0)

def allR1 : List Nat :=
  ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).flatMap fun w =>
    ([1, 2, 3, 4, 5, 6, 7]).map fun v => rank1Mat w v

def isR1 (x : Nat) : Bool := allR1.contains x

def M_slice (k : Nat) : Nat :=
  match k with | 0 => 17 | 1 => 1122 | _ => 2176

def M_span : List Nat := [0, 17, 1122, 1139, 2176, 2193, 3298, 3315]

def canon (x : Nat) : Nat :=
  M_span.foldl (fun acc m => let y := x ^^^ m; if y < acc then y else acc) 4096

def cosetCount (c : Nat) : Nat :=
  (M_span.filter (fun m => isR1 (c ^^^ m))).length

def heavyCosets : List Nat := [1, 3, 9, 128, 195, 226, 325, 384, 680]

/-- 12-bit parity inner product `dot2 f x` over `F_2` via recursive `Nat.testBit`. -/
def dot2Aux : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, f, x => xor ((f &&& x).testBit k) (dot2Aux k f x)

def dot2 (f x : Nat) : Bool := dot2Aux 12 f x

/-- Explicit 36-entry dual functional certificate table `(f, k_hit)` for every unordered pair of heavy cosets. -/
def dualWitness (c1 c2 : Nat) : Nat × Nat :=
  let (a, b) := if c1 < c2 then (c1, c2) else (c2, c1)
  match a, b with
  | 1, 3     => (32, 1)  | 1, 9     => (2, 1)   | 1, 128   => (2, 1)
  | 1, 195   => (130, 1) | 1, 226   => (2, 1)   | 1, 325   => (130, 1)
  | 1, 384   => (2, 1)   | 1, 680   => (130, 1) | 3, 9     => (27, 1)
  | 3, 128   => (19, 1)  | 3, 195   => (192, 1) | 3, 226   => (19, 1)
  | 3, 325   => (151, 1) | 3, 384   => (19, 1)  | 3, 680   => (147, 1)
  | 9, 128   => (2, 1)   | 9, 195   => (130, 1) | 9, 226   => (2, 1)
  | 9, 325   => (130, 1) | 9, 384   => (2, 1)   | 9, 680   => (130, 1)
  | 128, 195 => (3, 0)   | 128, 226 => (1, 0)   | 128, 325 => (7, 0)
  | 128, 384 => (1, 0)   | 128, 680 => (3, 0)   | 195, 226 => (3, 0)
  | 195, 325 => (7, 0)   | 195, 384 => (3, 0)   | 195, 680 => (3, 0)
  | 226, 325 => (7, 0)   | 226, 384 => (1, 0)   | 226, 680 => (3, 0)
  | 325, 384 => (7, 0)   | 325, 680 => (7, 0)   | 384, 680 => (3, 0)
  | _, _     => (0, 0)

theorem xor_rearr (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem dot2_zero (f : Nat) : dot2 f 0 = false := by
  have h : ∀ k : Nat, dot2Aux k f 0 = false := by
    intro k; induction k with
    | zero => rfl
    | succ m ih => simp only [dot2Aux, Nat.and_zero, Nat.zero_testBit, ih]; rfl
  exact h 12

theorem dot2_xor (f x y : Nat) : dot2 f (x ^^^ y) = xor (dot2 f x) (dot2 f y) := by
  have h : ∀ k : Nat, dot2Aux k f (x ^^^ y) = xor (dot2Aux k f x) (dot2Aux k f y) := by
    intro k; induction k with
    | zero => rfl
    | succ m ih =>
      simp only [dot2Aux, ih, Nat.testBit_and, Nat.testBit_xor]
      have hb : (f.testBit m && xor (x.testBit m) (y.testBit m)) =
          xor (f.testBit m && x.testBit m) (f.testBit m && y.testBit m) := by
        cases f.testBit m <;> cases x.testBit m <;> cases y.testBit m <;> rfl
      rw [hb, xor_rearr]
  exact h 12

def xorSum5 (f : Fin 5 → Nat) : Nat :=
  (((f ⟨0, by omega⟩ ^^^ f ⟨1, by omega⟩) ^^^ f ⟨2, by omega⟩) ^^^ f ⟨3, by omega⟩) ^^^ f ⟨4, by omega⟩

theorem dot2_xorSum5 (w : Nat) (f : Fin 5 → Nat)
    (h0 : ∀ q : Fin 5, dot2 w (f q) = false) : dot2 w (xorSum5 f) = false := by
  unfold xorSum5
  simp only [dot2_xor, h0]; rfl

theorem matOfVW_zero_or_R1 (v : Sym2 Bool) (w : M2 Bool) :
    matOfVW v w = 0 ∨ isR1 (matOfVW v w) = true := by
  have h : ∀ v0 v1 v2 w0 w1 w2 w3 : Bool,
      let x := matOfVW (mkSym2 v0 v1 v2) (mkM2 w0 w1 w2 w3)
      x = 0 ∨ isR1 x = true := by decide
  have hv : v = mkSym2 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  have hw : w = mkM2 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩) (w ⟨3, by omega⟩) := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  rw [hv, hw]; exact h _ _ _ _ _ _ _

theorem matOfVW_eq_zero_iff (v : Sym2 Bool) (w : M2 Bool) :
    matOfVW v w = 0 ↔ (∀ j : Fin 3, v j = false) ∨ (∀ t : Fin 4, w t = false) := by
  have h : ∀ v0 v1 v2 w0 w1 w2 w3 : Bool,
      matOfVW (mkSym2 v0 v1 v2) (mkM2 w0 w1 w2 w3) = 0 ↔
      (v0 = false ∧ v1 = false ∧ v2 = false) ∨ (w0 = false ∧ w1 = false ∧ w2 = false ∧ w3 = false) := by decide
  have hv : v = mkSym2 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  have hw : w = mkM2 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩) (w ⟨3, by omega⟩) := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  have h0 := h (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩)
               (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩) (w ⟨3, by omega⟩)
  rw [← hv, ← hw] at h0
  rw [h0]; constructor
  · rintro (⟨ha, hb, hc⟩ | ⟨h0', h1', h2', h3'⟩)
    · left; intro j; match j with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb | ⟨2, _⟩ => exact hc
    · right; intro t; match t with | ⟨0, _⟩ => exact h0' | ⟨1, _⟩ => exact h1' | ⟨2, _⟩ => exact h2' | ⟨3, _⟩ => exact h3'
  · rintro (hv0 | hw0)
    · left; exact ⟨hv0 ⟨0, by omega⟩, hv0 ⟨1, by omega⟩, hv0 ⟨2, by omega⟩⟩
    · right; exact ⟨hw0 ⟨0, by omega⟩, hw0 ⟨1, by omega⟩, hw0 ⟨2, by omega⟩, hw0 ⟨3, by omega⟩⟩

theorem matOfVW_testBit (v : Sym2 Bool) (w : M2 Bool) (j : Fin 3) (t : Fin 4) :
    (matOfVW v w).testBit (t.val * 3 + j.val) = (v j && w t) := by
  have h : ∀ v0 v1 v2 w0 w1 w2 w3 : Bool, ∀ j : Fin 3, ∀ t : Fin 4,
      (matOfVW (mkSym2 v0 v1 v2) (mkM2 w0 w1 w2 w3)).testBit (t.val * 3 + j.val) =
      (mkSym2 v0 v1 v2 j && mkM2 w0 w1 w2 w3 t) := by decide
  have hv : v = mkSym2 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  have hw : w = mkM2 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩) (w ⟨3, by omega⟩) := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  rw [hv, hw]; exact h _ _ _ _ _ _ _ j t

theorem matOfVW_lt_4096 (v : Sym2 Bool) (w : M2 Bool) : matOfVW v w < 4096 := by
  have h : ∀ v0 v1 v2 w0 w1 w2 w3 : Bool, matOfVW (mkSym2 v0 v1 v2) (mkM2 w0 w1 w2 w3) < 4096 := by decide
  have hv : v = mkSym2 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  have hw : w = mkM2 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩) (w ⟨3, by omega⟩) := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  rw [hv, hw]; exact h _ _ _ _ _ _ _

theorem matOfVW_inj_nonzero {v1 v2 : Sym2 Bool} {w1 w2 : M2 Bool}
    (hnz : matOfVW v1 w1 ≠ 0) (heq : matOfVW v1 w1 = matOfVW v2 w2) :
    v1 = v2 ∧ w1 = w2 := by
  have h1 : ¬ ((∀ j : Fin 3, v1 j = false) ∨ (∀ t : Fin 4, w1 t = false)) :=
    fun h => hnz ((matOfVW_eq_zero_iff v1 w1).mpr h)
  have hv1 : ∃ j0 : Fin 3, v1 j0 = true := Classical.byContradiction fun h => h1 (Or.inl fun j => by
    cases hj : v1 j
    · rfl
    · exact absurd ⟨j, hj⟩ h)
  have hw1 : ∃ t0 : Fin 4, w1 t0 = true := Classical.byContradiction fun h => h1 (Or.inr fun t => by
    cases ht : w1 t
    · rfl
    · exact absurd ⟨t, ht⟩ h)
  obtain ⟨j0, hj0⟩ := hv1; obtain ⟨t0, ht0⟩ := hw1
  have hbit : ∀ j t, (v1 j && w1 t) = (v2 j && w2 t) := fun j t => by
    rw [← matOfVW_testBit, heq, matOfVW_testBit]
  have h00 : (v2 j0 && w2 t0) = true := by rw [← hbit j0 t0, hj0, ht0]; rfl
  have hv2_j0 : v2 j0 = true := by cases h : v2 j0; rw [h] at h00; exact Bool.noConfusion h00; rfl
  have hw2_t0 : w2 t0 = true := by cases h : w2 t0; rw [h, Bool.and_false] at h00; exact Bool.noConfusion h00; rfl
  constructor
  · funext j; have := hbit j t0; rw [ht0, hw2_t0, Bool.and_true, Bool.and_true] at this; exact this
  · funext t; have := hbit j0 t; rw [hj0, hv2_j0, Bool.true_and, Bool.true_and] at this; exact this

/-- 12-bit slice matrix of `ssMul A ·` for `A : Sym2 Bool`. -/
def ssMat (A : Sym2 Bool) : Nat :=
  (if A ⟨0, by omega⟩ then 17 else 0) ^^^
  (if A ⟨1, by omega⟩ then 1122 else 0) ^^^
  (if A ⟨2, by omega⟩ then 2176 else 0)

theorem ssMat_testBit (A : Sym2 Bool) (j : Fin 3) (t : Fin 4) :
    (ssMat A).testBit (t.val * 3 + j.val) = ssMul A (stdBasis3 j) t := by
  have h : ∀ a0 a1 a2 : Bool, ∀ j : Fin 3, ∀ t : Fin 4,
      (ssMat (mkSym2 a0 a1 a2)).testBit (t.val * 3 + j.val) = ssMul (mkSym2 a0 a1 a2) (stdBasis3 j) t := by decide
  have hA : A = mkSym2 (A ⟨0, by omega⟩) (A ⟨1, by omega⟩) (A ⟨2, by omega⟩) := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  rw [hA]; exact h _ _ _ j t

theorem ssMat_lt_4096 (A : Sym2 Bool) : ssMat A < 4096 := by
  have h : ∀ a0 a1 a2 : Bool, ssMat (mkSym2 a0 a1 a2) < 4096 := by decide
  have hA : A = mkSym2 (A ⟨0, by omega⟩) (A ⟨1, by omega⟩) (A ⟨2, by omega⟩) := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  rw [hA]; exact h _ _ _

theorem ssMat_in_Mspan (A : Sym2 Bool) : M_span.contains (ssMat A) = true := by
  have h : ∀ a0 a1 a2 : Bool, M_span.contains (ssMat (mkSym2 a0 a1 a2)) = true := by decide
  have hA : A = mkSym2 (A ⟨0, by omega⟩) (A ⟨1, by omega⟩) (A ⟨2, by omega⟩) := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  rw [hA]; exact h _ _ _

theorem ssMat_stdBasis (k : Fin 3) : ssMat (stdBasis3 k) = M_slice k.val := by
  have h : ∀ k : Fin 3, ssMat (stdBasis3 k) = M_slice k.val := by decide
  exact h k

theorem ssMat_eq_xorSum5 (S : BilinearSchemeSS2 Bool 5) (A : Sym2 Bool) :
    ssMat A = xorSum5 (fun q => if dotN (S.U q) A then matOfVW (S.V q) (S.W q) else 0) := by
  apply Nat.eq_of_testBit_eq; intro p
  by_cases hp : p < 12
  · let t : Fin 4 := ⟨p / 3, by omega⟩
    let j : Fin 3 := ⟨p % 3, by omega⟩
    have hp_eq : p = t.val * 3 + j.val := by dsimp only [t, j]; omega
    rw [hp_eq, ssMat_testBit A j t, S.correct A (stdBasis3 j) t]
    have hbit_q : ∀ q : Fin 5,
        (if dotN (S.U q) A then matOfVW (S.V q) (S.W q) else 0).testBit (t.val * 3 + j.val) =
        ((dotN (S.U q) A *ᶠ dotN (S.V q) (stdBasis3 j)) *ᶠ S.W q t) := by
      intro q
      have hdv : dotN (S.V q) (stdBasis3 j) = S.V q j := by
        have h : ∀ v0 v1 v2 : Bool, ∀ j : Fin 3,
            dotN (mkSym2 v0 v1 v2) (stdBasis3 j) = mkSym2 v0 v1 v2 j := by decide
        have hv : S.V q = mkSym2 (S.V q ⟨0, by omega⟩) (S.V q ⟨1, by omega⟩) (S.V q ⟨2, by omega⟩) := by
          funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
        rw [hv]; exact h _ _ _ j
      rw [hdv]
      cases hdu : dotN (S.U q) A
      · simp only [Bool.false_eq_true, ite_false, Nat.zero_testBit]; rfl
      · simp only [ite_true, matOfVW_testBit]; cases S.V q j <;> cases S.W q t <;> rfl
    unfold xorSum5; simp only [Nat.testBit_xor, hbit_q]
    have hsum5_bool : ∀ f : Fin 5 → Bool,
        sumFin 5 f = xor (xor (xor (xor (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩)) (f ⟨3, by omega⟩)) (f ⟨4, by omega⟩) := by
      intro f
      change xor (xor (xor (xor (xor false (f ⟨0, by omega⟩)) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩)) (f ⟨3, by omega⟩)) (f ⟨4, by omega⟩) = _
      rw [Bool.false_xor]
    rw [hsum5_bool]
  · have hge : 12 ≤ p := by omega
    have hpow : 4096 ≤ 2 ^ p := by
      have : (2 : Nat) ^ 12 = 4096 := rfl
      rw [← this]; exact Nat.pow_le_pow_right (by omega) hge
    have h1 : (ssMat A).testBit p = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (ssMat_lt_4096 A) hpow)
    have hq_lt : ∀ q : Fin 5, (if dotN (S.U q) A then matOfVW (S.V q) (S.W q) else 0).testBit p = false := by
      intro q; cases dotN (S.U q) A
      · simp only [Bool.false_eq_true, ite_false, Nat.zero_testBit]
      · simp only [ite_true]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (matOfVW_lt_4096 _ _) hpow)
    rw [h1]; unfold xorSum5; simp only [Nat.testBit_xor, hq_lt]; rfl

-- Kernel-verified finite coset & dual-functional lemmas (ZERO `native_decide`, instant `< 0.2s`!)
theorem cosetCount_zero : cosetCount 0 = 0 := by decide

theorem allR1_cosetCount_le2 :
    allR1.all (fun x => decide (cosetCount (canon x) ≤ 2)) = true := by decide

theorem allR1_canon_ne_zero :
    allR1.all (fun x => decide (canon x ≠ 0)) = true := by decide

theorem allR1_heavy_mem :
    allR1.all (fun x => if cosetCount (canon x) == 2 then heavyCosets.contains (canon x) else true) = true := by decide

theorem allR1_canon_in_Mspan_coset :
    allR1.all (fun x => M_span.any (fun m => decide (x = canon x ^^^ m))) = true := by decide

theorem Mspan_xor_closed :
    M_span.all (fun m1 => M_span.all (fun m2 => M_span.contains (m1 ^^^ m2))) = true := by decide

theorem canon_xor_Mspan_any (x : Nat) (m : Nat) (hm : m ∈ M_span) :
    canon (x ^^^ m) = canon x := by
  -- Both `canon (x ^^^ m)` and `canon x` take the minimum over `{x ^^^ m' | m' ∈ M_span}` because `m' ↦ m ^^^ m'` permutes `M_span`!
  have hfold_min : ∀ (l : List Nat) (init : Nat) (y : Nat),
      (l.foldl (fun acc v => let z := y ^^^ v; if z < acc then z else acc) init) ≤ init ∧
      (∀ v ∈ l, l.foldl (fun acc w => let z := y ^^^ w; if z < acc then z else acc) init ≤ y ^^^ v) ∧
      (l.foldl (fun acc v => let z := y ^^^ v; if z < acc then z else acc) init = init ∨
       ∃ v ∈ l, l.foldl (fun acc w => let z := y ^^^ w; if z < acc then z else acc) init = y ^^^ v) := by
    intro l
    induction l with
    | nil => intro init y; exact ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, Or.inl rfl⟩
    | cons a t ih =>
      intro init y
      let init' := if y ^^^ a < init then y ^^^ a else init
      obtain ⟨h1, h2, h3⟩ := ih init' y
      have hle_init : init' ≤ init := by dsimp only [init']; split <;> omega
      have hle_a : init' ≤ y ^^^ a := by dsimp only [init']; split <;> omega
      refine ⟨Nat.le_trans h1 hle_init, fun v hv => ?_, ?_⟩
      · rcases List.mem_cons.mp hv with rfl | ht
        · exact Nat.le_trans h1 hle_a
        · exact h2 v ht
      · rcases h3 with h3 | ⟨v, hv, heq⟩
        · by_cases hlt : y ^^^ a < init
          · have h3' : t.foldl (fun acc v => let z := y ^^^ v; if z < acc then z else acc) init' = y ^^^ a := by
              rw [h3]; dsimp only [init']; simp only [hlt, ite_true]
            exact Or.inr ⟨a, List.mem_cons_self, h3'⟩
          · have h3' : t.foldl (fun acc v => let z := y ^^^ v; if z < acc then z else acc) init' = init := by
              rw [h3]; dsimp only [init']; simp only [hlt, ite_false]
            exact Or.inl h3'
        · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, heq⟩
  have hxor_assoc_id : ∀ a b c : Nat, (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := fun a b c => by
    apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_xor]
    cases a.testBit p <;> cases b.testBit p <;> cases c.testBit p <;> rfl
  obtain ⟨hl1, hl2, hl3⟩ := hfold_min M_span 4096 (x ^^^ m)
  obtain ⟨hr1, hr2, hr3⟩ := hfold_min M_span 4096 x
  have hle_lr : canon (x ^^^ m) ≤ canon x := by
    unfold canon
    rcases hr3 with hr | ⟨v, hv, hveq⟩
    · rw [hr]; exact hl1
    · rw [hveq]
      have hmv : m ^^^ v ∈ M_span := List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp Mspan_xor_closed m hm) v hv)
      have hle := hl2 (m ^^^ v) hmv
      have heq : (x ^^^ m) ^^^ (m ^^^ v) = x ^^^ v := by
        apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_xor]
        cases x.testBit p <;> cases m.testBit p <;> cases v.testBit p <;> rfl
      rw [heq] at hle; exact hle
  have hle_rl : canon x ≤ canon (x ^^^ m) := by
    unfold canon
    rcases hl3 with hl | ⟨v, hv, hveq⟩
    · rw [hl]; exact hr1
    · rw [hveq]
      have hmv : m ^^^ v ∈ M_span := List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp Mspan_xor_closed m hm) v hv)
      have hle := hr2 (m ^^^ v) hmv
      rw [← hxor_assoc_id] at hle; exact hle
  omega

theorem canon_in_Mspan_coset (x : Nat) (hx : x < 4096) : ∃ m ∈ M_span, canon x = x ^^^ m := by
  have hfold : ∀ (l : List Nat) (init : Nat),
      (∃ m ∈ M_span, init = x ^^^ m) ∨ init = 4096 →
      l.foldl (fun acc v => let z := x ^^^ v; if z < acc then z else acc) init < 4096 →
      (∀ v ∈ l, v ∈ M_span) →
      ∃ m ∈ M_span, l.foldl (fun acc v => let z := x ^^^ v; if z < acc then z else acc) init = x ^^^ m := by
    intro l; induction l with
    | nil =>
      intro init hi hlt _; rcases hi with h | rfl
      · exact h
      · exact absurd hlt (Nat.lt_irrefl 4096)
    | cons a t ih =>
      intro init hi hlt hsub
      apply ih (if x ^^^ a < init then x ^^^ a else init)
      · split
        · exact Or.inl ⟨a, hsub a List.mem_cons_self, rfl⟩
        · exact hi
      · exact hlt
      · intro v hv; exact hsub v (List.mem_cons_of_mem _ hv)
  have hlt : canon x < 4096 := by
    have h0 : (0 : Nat) ∈ M_span := by simp [M_span]
    have hfold_le : ∀ (l : List Nat) (init : Nat),
        ∀ v ∈ l, l.foldl (fun acc w => let z := x ^^^ w; if z < acc then z else acc) init ≤ x ^^^ v := by
      intro l; induction l with
      | nil => intro _ _ h; exact absurd h List.not_mem_nil
      | cons a t ih =>
        intro init v hv
        rcases List.mem_cons.mp hv with rfl | ht
        · have h1 : ∀ (l' : List Nat) (i' : Nat), l'.foldl (fun acc w => let z := x ^^^ w; if z < acc then z else acc) i' ≤ i' := by
            intro l'; induction l' with
            | nil => intro _; exact Nat.le_refl _
            | cons b s ihs =>
              intro i'; apply Nat.le_trans (ihs _); dsimp only
              by_cases hlt' : x ^^^ b < i'
              · simp only [hlt', ite_true]; omega
              · simp only [hlt', ite_false]; exact Nat.le_refl _
          apply Nat.le_trans (h1 t _)
          change (if x ^^^ v < init then x ^^^ v else init) ≤ x ^^^ v
          by_cases hlt' : x ^^^ v < init
          · simp only [hlt', ite_true]; exact Nat.le_refl _
          · simp only [hlt', ite_false]; omega
        · exact ih _ v ht
    have hle := hfold_le M_span 4096 0 h0
    rw [Nat.xor_zero] at hle; exact Nat.lt_of_le_of_lt hle hx
  exact hfold M_span 4096 (Or.inr rfl) hlt (fun _ h => h)

theorem canon_lt_4096 (x : Nat) (hx : x < 4096) : canon x < 4096 := by
  obtain ⟨m, hm, heq⟩ := canon_in_Mspan_coset x hx
  rw [heq]
  have hm_lt : m < 4096 := by
    have : M_span.all (fun v => decide (v < 4096)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this m hm)
  exact Nat.xor_lt_two_pow (n := 12) hx hm_lt

theorem canon_xor_pair (x y m : Nat) (hx : x < 4096) (hy : y < 4096) (hm : m ∈ M_span) :
    canon ((x ^^^ y) ^^^ m) = canon (canon x ^^^ canon y) := by
  obtain ⟨mx, hmx, hcx⟩ := canon_in_Mspan_coset x hx
  obtain ⟨my, hmy, hcy⟩ := canon_in_Mspan_coset y hy
  have hmxy : mx ^^^ my ∈ M_span :=
    List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp Mspan_xor_closed mx hmx) my hmy)
  rw [canon_xor_Mspan_any (x ^^^ y) m hm, hcx, hcy]
  have heq : (x ^^^ mx) ^^^ (y ^^^ my) = (x ^^^ y) ^^^ (mx ^^^ my) := by
    apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_xor]
    cases x.testBit p <;> cases y.testBit p <;> cases mx.testBit p <;> cases my.testBit p <;> rfl
  rw [heq, canon_xor_Mspan_any (x ^^^ y) (mx ^^^ my) hmxy]

theorem heavy_dualWitness_sound :
    heavyCosets.all (fun c1 => heavyCosets.all (fun c2 =>
      if c1 == c2 then true else
      let (f, k) := dualWitness c1 c2
      let c3 := canon (c1 ^^^ c2)
      dot2 f (M_slice k) &&
      allR1.all (fun x =>
        let cx := canon x
        if cx == c1 || cx == c2 || cx == c3 then !(dot2 f x) else true))) = true := by decide

theorem canon_Mspan_eq_zero :
    M_span.all (fun m => decide (canon m = 0)) = true := by decide

theorem canon_zero_of_eq (x : Nat) : canon (x ^^^ x) = 0 := by
  rw [Nat.xor_self]; decide

theorem canon_idemp (x : Nat) (hx : x < 4096) : canon (canon x) = canon x := by
  obtain ⟨m, hm, hcx⟩ := canon_in_Mspan_coset x hx
  have h1 := canon_xor_Mspan_any x m hm
  rw [← hcx] at h1; exact h1

theorem xorSum5_3_bool (a b c : Fin 5) (va vb vc : Bool) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let f : Fin 5 → Bool := fun q => if q = a then va else if q = b then vb else if q = c then vc else false
    xor (xor (xor (xor (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩)) (f ⟨3, by omega⟩)) (f ⟨4, by omega⟩) =
    xor (xor va vb) vc := by
  have h : ∀ (a b c : Fin 5) (va vb vc : Bool), a ≠ b → a ≠ c → b ≠ c →
      let f : Fin 5 → Bool := fun q => if q = a then va else if q = b then vb else if q = c then vc else false
      xor (xor (xor (xor (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩)) (f ⟨3, by omega⟩)) (f ⟨4, by omega⟩) =
      xor (xor va vb) vc := by decide
  exact h a b c va vb vc hab hac hbc

theorem canon_cancel_left (a b : Nat) (ha : a < 4096) (hb : b < 4096) :
    canon (canon a ^^^ canon (canon a ^^^ canon b)) = canon b := by
  have hca : canon a < 4096 := canon_lt_4096 a ha
  have hcb : canon b < 4096 := canon_lt_4096 b hb
  obtain ⟨m, hm, hcm⟩ := canon_in_Mspan_coset (canon a ^^^ canon b) (Nat.xor_lt_two_pow (n := 12) hca hcb)
  rw [hcm]
  have heq : canon a ^^^ ((canon a ^^^ canon b) ^^^ m) = canon b ^^^ m := by
    apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_xor]
    cases (canon a).testBit p <;> cases (canon b).testBit p <;> cases m.testBit p <;> rfl
  rw [heq, canon_xor_Mspan_any (canon b) m hm, canon_idemp b hb]

theorem canon_cancel_right (a b : Nat) (ha : a < 4096) (hb : b < 4096) :
    canon (canon b ^^^ canon (canon a ^^^ canon b)) = canon a := by
  have hcomm : canon a ^^^ canon b = canon b ^^^ canon a := by
    apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_xor]
    cases (canon a).testBit p <;> cases (canon b).testBit p <;> rfl
  rw [hcomm]; exact canon_cancel_left b a hb ha

theorem list_nodup_filter {α : Type} (p : α → Bool) : ∀ (l : List α), l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases p a
    · exact list_nodup_filter p t ht
    · exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, list_nodup_filter p t ht⟩

theorem fin5_complement3 (idx : Fin 3 → Fin 5) (hinj : ∀ i j : Fin 3, idx i = idx j → i = j) :
    ∃ q3 q4 : Fin 5, q3 ≠ q4 ∧
      q3 ≠ idx ⟨0, by omega⟩ ∧ q3 ≠ idx ⟨1, by omega⟩ ∧ q3 ≠ idx ⟨2, by omega⟩ ∧
      q4 ≠ idx ⟨0, by omega⟩ ∧ q4 ≠ idx ⟨1, by omega⟩ ∧ q4 ≠ idx ⟨2, by omega⟩ ∧
      (∀ q : Fin 5, q = idx ⟨0, by omega⟩ ∨ q = idx ⟨1, by omega⟩ ∨ q = idx ⟨2, by omega⟩ ∨ q = q3 ∨ q = q4) := by
  let a := idx ⟨0, by omega⟩; let b := idx ⟨1, by omega⟩; let c := idx ⟨2, by omega⟩
  have h : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      ∃ q3 q4 : Fin 5, q3 ≠ q4 ∧ q3 ≠ a ∧ q3 ≠ b ∧ q3 ≠ c ∧ q4 ≠ a ∧ q4 ≠ b ∧ q4 ≠ c ∧
      (∀ q : Fin 5, q = a ∨ q = b ∨ q = c ∨ q = q3 ∨ q = q4) := by
    intro a b c hab hac hbc
    have hlist : ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : List (Fin 5)).all
        (fun a => ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : List (Fin 5)).all
        (fun b => ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : List (Fin 5)).all
        (fun c => if a == b || a == c || b == c then true else
          let rem := ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : List (Fin 5)).filter
            (fun q => q != a && q != b && q != c)
          rem.length == 2))) = true := by decide
    let all5 : List (Fin 5) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]
    have hmem5 : ∀ x : Fin 5, x ∈ all5 := fun x => by
      match x with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp [all5]
    have hrem : (all5.filter (fun q => q != a && q != b && q != c)).length = 2 := by
      have h1 := List.all_eq_true.mp hlist a (hmem5 a)
      have h2 := List.all_eq_true.mp h1 b (hmem5 b)
      have h3 := List.all_eq_true.mp h2 c (hmem5 c)
      have hne_b : (a == b || a == c || b == c) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨⟨hab, hac⟩, hbc⟩
      rw [hne_b] at h3; exact eq_of_beq h3
    match hm : all5.filter (fun q => q != a && q != b && q != c) with
    | [q3, q4] =>
      have hq3_in : q3 ∈ all5.filter (fun q => q != a && q != b && q != c) := by rw [hm]; simp
      have hq4_in : q4 ∈ all5.filter (fun q => q != a && q != b && q != c) := by rw [hm]; simp
      have hq3p := (List.mem_filter.mp hq3_in).2
      have hq4p := (List.mem_filter.mp hq4_in).2
      simp only [Bool.and_eq_true, bne_iff_ne] at hq3p hq4p
      have hnd : (all5.filter (fun q => q != a && q != b && q != c)).Nodup :=
        list_nodup_filter _ all5 (by decide)
      rw [hm] at hnd
      have hq34 : q3 ≠ q4 := by
        intro heq; subst heq; exact (List.nodup_cons.mp hnd).1 (by simp)
      refine ⟨q3, q4, hq34, hq3p.1.1, hq3p.1.2, hq3p.2, hq4p.1.1, hq4p.1.2, hq4p.2, fun q => ?_⟩
      by_cases ha : q = a; · exact Or.inl ha
      by_cases hb : q = b; · exact Or.inr (Or.inl hb)
      by_cases hc : q = c; · exact Or.inr (Or.inr (Or.inl hc))
      have hqin : q ∈ all5.filter (fun q => q != a && q != b && q != c) :=
        List.mem_filter.mpr ⟨hmem5 q, by simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨⟨ha, hb⟩, hc⟩⟩
      rw [hm] at hqin; simp only [List.mem_cons, List.not_mem_nil, or_false] at hqin
      rcases hqin with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    | [] | [_] | _ :: _ :: _ :: _ => rw [hm] at hrem; simp at hrem
  exact h a b c (fun heq => absurd (hinj _ _ heq) (by decide))
                (fun heq => absurd (hinj _ _ heq) (by decide))
                (fun heq => absurd (hinj _ _ heq) (by decide))

/-- **Theorem 5 (Strict Characteristic-2 Obstruction: `¬ Nonempty (BilinearSchemeSS2 Bool 5)`):**
    Zero `native_decide`, zero Mathlib, 100% kernel-verified via dual-basis coset reduction
    to the 9 heavy cosets and 36 explicit 12-bit dual functionals! -/
theorem ss2_no_rank_5_F2 : ¬ Nonempty (BilinearSchemeSS2 Bool 5) := by
  rintro ⟨S⟩
  let R : Fin 5 → Nat := fun q => matOfVW (S.V q) (S.W q)
  -- 1. Every `R q ≠ 0` (else dropping term `q` gives rank 4, contradicting `ss2_no_rank_4`)
  have hR_nz : ∀ q : Fin 5, R q ≠ 0 := by
    intro q hqz
    have hvw := (matOfVW_eq_zero_iff (S.V q) (S.W q)).mp hqz
    let S4 : BilinearSchemeSS2 Bool 4 := {
      U := fun j => S.U (skipIdx q j)
      V := fun j => S.V (skipIdx q j)
      W := fun j => S.W (skipIdx q j)
      correct := by
        intro A B t; rw [S.correct A B t, sumFin_skipIdx 4 q]
        have hterm0 : (dotN (S.U q) A *ᶠ dotN (S.V q) B) *ᶠ S.W q t = Field.zero := by
          rcases hvw with hv0 | hw0
          · have hdv0 : dotN (S.V q) B = Field.zero := by
              unfold dotN; rw [sumFin_ext _ (fun _ => Field.zero) (fun i => by rw [hv0 i]; rfl), sumFin_zero]
            rw [hdv0, mul_zero_f, zero_mul_f]
          · change (dotN (S.U q) A *ᶠ dotN (S.V q) B) *ᶠ S.W q t = false
            rw [hw0 t]; exact Bool.and_false _
        rw [hterm0, Field.zero_add]
    }
    exact ss2_no_rank_4 ⟨S4⟩
  have hR_in : ∀ q : Fin 5, R q ∈ allR1 := fun q =>
    List.contains_iff_mem.mp ((matOfVW_zero_or_R1 (S.V q) (S.W q)).elim (fun h => absurd h (hR_nz q)) id)
  have hR_lt : ∀ q : Fin 5, R q < 4096 := fun q => matOfVW_lt_4096 (S.V q) (S.W q)
  -- 2. All 5 `R q` are pairwise distinct (else merging `p` and `q` gives rank 4, contradicting `ss2_no_rank_4`)
  have hR_inj : ∀ p q : Fin 5, R p = R q → p = q := by
    intro p q hpq
    apply Classical.byContradiction; intro hne
    obtain ⟨hV, hW⟩ := matOfVW_inj_nonzero (hR_nz p) hpq
    obtain ⟨p', hp'⟩ := exists_skipIdx q p hne
    let S4 : BilinearSchemeSS2 Bool 4 := {
      U := fun j => if j = p' then (fun s => S.U p s +ᶠ S.U q s) else S.U (skipIdx q j)
      V := fun j => S.V (skipIdx q j)
      W := fun j => S.W (skipIdx q j)
      correct := by
        intro A B t; rw [S.correct A B t, sumFin_skipIdx 4 q, sumFin_skipIdx 3 p' (fun j => _),
            sumFin_skipIdx 3 p' (fun j => _)]
        have hmerge : (dotN (if p' = p' then fun s => S.U p s +ᶠ S.U q s else S.U (skipIdx q p')) A *ᶠ
            dotN (S.V (skipIdx q p')) B) *ᶠ S.W (skipIdx q p') t =
            (dotN (S.U q) A *ᶠ dotN (S.V q) B) *ᶠ S.W q t +ᶠ
            (dotN (S.U p) A *ᶠ dotN (S.V p) B) *ᶠ S.W p t := by
          simp only [ite_true, hp', hV, hW]
          have hdu : dotN (fun s => S.U p s +ᶠ S.U q s) A = dotN (S.U p) A +ᶠ dotN (S.U q) A := by
            unfold dotN; rw [← sumFin_add]; apply sumFin_ext; intro s; exact right_distrib_f _ _ _
          rw [hdu, right_distrib_f, right_distrib_f, Field.add_comm]
        rw [hmerge, Field.add_assoc]; congr 1; congr 1
        · rw [hp']
        · apply sumFin_ext; intro m
          have hm : skipIdx p' m ≠ p' := skipIdx_ne_self p' m
          simp only [hm, ite_false]
    }
    exact ss2_no_rank_4 ⟨S4⟩
  -- 3. Dual-basis coset reduction: every `R q` has `canon (R q) ∈ {c1, c2, c3}`!
  obtain ⟨idx, hinj, hind⟩ := extract_3_indep_U S
  obtain ⟨E, hdual⟩ := dual_basis_3 (fun i => S.U (idx i)) hind
  obtain ⟨q3, q4, hq34, hq30, hq31, hq32, hq40, hq41, hq42, hcover⟩ := fin5_complement3 idx hinj
  let c1 := canon (R q3)
  let c2 := canon (R q4)
  let c3 := canon (c1 ^^^ c2)
  have hcanon_in3 : ∀ q : Fin 5, canon (R q) = c1 ∨ canon (R q) = c2 ∨ canon (R q) = c3 := by
    have hidx_coset : ∀ j : Fin 3, canon (R (idx j)) = c1 ∨ canon (R (idx j)) = c2 ∨ canon (R (idx j)) = c3 := by
      intro j
      have hsum := ssMat_eq_xorSum5 S (E j)
      have hterm_eq : ∀ q : Fin 5,
          (if dotN (S.U q) (E j) then R q else 0) =
          (if q = idx j then R (idx j)
           else if q = q3 then (if dotN (S.U q3) (E j) then R q3 else 0)
           else if q = q4 then (if dotN (S.U q4) (E j) then R q4 else 0)
           else 0) := by
        intro q
        rcases hcover q with rfl | rfl | rfl | rfl | rfl
        · by_cases h0 : (⟨0, by omega⟩ : Fin 3) = j
          · rw [← h0, hdual ⟨0, by omega⟩ ⟨0, by omega⟩]; simp only [ite_true]; rfl
          · have hne : idx ⟨0, by omega⟩ ≠ idx j := fun h => h0 (hinj _ _ h)
            have h0d : dotN (S.U (idx ⟨0, by omega⟩)) (E j) = false := by rw [hdual ⟨0, by omega⟩ j]; simp only [h0, ite_false]; rfl
            rw [h0d]; simp only [Bool.false_eq_true, hne, Ne.symm hq30, Ne.symm hq40, ite_false]
        · by_cases h1 : (⟨1, by omega⟩ : Fin 3) = j
          · rw [← h1, hdual ⟨1, by omega⟩ ⟨1, by omega⟩]; simp only [ite_true]; rfl
          · have hne : idx ⟨1, by omega⟩ ≠ idx j := fun h => h1 (hinj _ _ h)
            have h1d : dotN (S.U (idx ⟨1, by omega⟩)) (E j) = false := by rw [hdual ⟨1, by omega⟩ j]; simp only [h1, ite_false]; rfl
            rw [h1d]; simp only [Bool.false_eq_true, hne, Ne.symm hq31, Ne.symm hq41, ite_false]
        · by_cases h2 : (⟨2, by omega⟩ : Fin 3) = j
          · rw [← h2, hdual ⟨2, by omega⟩ ⟨2, by omega⟩]; simp only [ite_true]; rfl
          · have hne : idx ⟨2, by omega⟩ ≠ idx j := fun h => h2 (hinj _ _ h)
            have h2d : dotN (S.U (idx ⟨2, by omega⟩)) (E j) = false := by rw [hdual ⟨2, by omega⟩ j]; simp only [h2, ite_false]; rfl
            rw [h2d]; simp only [Bool.false_eq_true, hne, Ne.symm hq32, Ne.symm hq42, ite_false]
        · have hnj : q ≠ idx j := by match j with | ⟨0, _⟩ => exact hq30 | ⟨1, _⟩ => exact hq31 | ⟨2, _⟩ => exact hq32
          simp only [hnj, ite_false, ite_true]
        · have hnj : q ≠ idx j := by match j with | ⟨0, _⟩ => exact hq40 | ⟨1, _⟩ => exact hq41 | ⟨2, _⟩ => exact hq42
          simp only [hnj, Ne.symm hq34, ite_false, ite_true]
      have hxor_eval : ∀ (a b c : Fin 5) (va vb vc : Nat), a ≠ b → a ≠ c → b ≠ c →
          xorSum5 (fun q => if q = a then va else if q = b then vb else if q = c then vc else 0) =
          va ^^^ vb ^^^ vc := by
        intro a b c va vb vc hab hac hbc
        apply Nat.eq_of_testBit_eq; intro p
        unfold xorSum5; simp only [Nat.testBit_xor]
        have h1 : ∀ q : Fin 5, (if q = a then va else if q = b then vb else if q = c then vc else 0).testBit p =
            (if q = a then va.testBit p else if q = b then vb.testBit p else if q = c then vc.testBit p else false) := by
          intro q
          by_cases h1' : q = a
          · simp only [h1', ite_true]
          · simp only [h1', ite_false]
            by_cases h2' : q = b
            · simp only [h2', ite_true]
            · simp only [h2', ite_false]
              by_cases h3' : q = c
              · simp only [h3', ite_true]
              · simp only [h3', ite_false, Nat.zero_testBit]
        simp only [h1]; exact xorSum5_3_bool a b c (va.testBit p) (vb.testBit p) (vc.testBit p) hab hac hbc
      have hnj3 : idx j ≠ q3 := by match j with | ⟨0, _⟩ => exact Ne.symm hq30 | ⟨1, _⟩ => exact Ne.symm hq31 | ⟨2, _⟩ => exact Ne.symm hq32
      have hnj4 : idx j ≠ q4 := by match j with | ⟨0, _⟩ => exact Ne.symm hq40 | ⟨1, _⟩ => exact Ne.symm hq41 | ⟨2, _⟩ => exact Ne.symm hq42
      have hfun_eq : (fun q => if dotN (S.U q) (E j) then R q else 0) =
          (fun q => if q = idx j then R (idx j)
                    else if q = q3 then (if dotN (S.U q3) (E j) then R q3 else 0)
                    else if q = q4 then (if dotN (S.U q4) (E j) then R q4 else 0) else 0) := funext hterm_eq
      rw [hfun_eq, hxor_eval _ _ _ _ _ _ hnj3 hnj4 hq34] at hsum
      have hRj_eq : R (idx j) = ((if dotN (S.U q3) (E j) then R q3 else 0) ^^^
                                 (if dotN (S.U q4) (E j) then R q4 else 0)) ^^^ ssMat (E j) := by
        rw [hsum]; apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_xor]
        cases (R (idx j)).testBit p <;>
        cases (if dotN (S.U q3) (E j) then R q3 else 0).testBit p <;>
        cases (if dotN (S.U q4) (E j) then R q4 else 0).testBit p <;> rfl
      have hMmem : ssMat (E j) ∈ M_span := List.contains_iff_mem.mp (ssMat_in_Mspan (E j))
      cases hb3 : dotN (S.U q3) (E j) <;> cases hb4 : dotN (S.U q4) (E j)
      · rw [hb3, hb4] at hRj_eq; simp only [Bool.false_eq_true, ite_false, Nat.zero_xor] at hRj_eq
        have hz0 : canon (R (idx j)) = 0 := by
          rw [hRj_eq]; exact of_decide_eq_true (List.all_eq_true.mp canon_Mspan_eq_zero _ hMmem)
        have hnz0 : canon (R (idx j)) ≠ 0 :=
          of_decide_eq_true (List.all_eq_true.mp allR1_canon_ne_zero _ (hR_in (idx j)))
        exact absurd hz0 hnz0
      · rw [hb3, hb4] at hRj_eq; simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_xor] at hRj_eq
        right; left; rw [hRj_eq]; exact canon_xor_Mspan_any (R q4) _ hMmem
      · rw [hb3, hb4] at hRj_eq; simp only [Bool.false_eq_true, ite_false, ite_true, Nat.xor_zero] at hRj_eq
        left; rw [hRj_eq]; exact canon_xor_Mspan_any (R q3) _ hMmem
      · rw [hb3, hb4] at hRj_eq; simp only [ite_true] at hRj_eq
        right; right; rw [hRj_eq]; exact canon_xor_pair (R q3) (R q4) _ (hR_lt q3) (hR_lt q4) hMmem
    intro q
    rcases hcover q with rfl | rfl | rfl | rfl | rfl
    · exact hidx_coset ⟨0, by omega⟩
    · exact hidx_coset ⟨1, by omega⟩
    · exact hidx_coset ⟨2, by omega⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  -- 4. Count distinct elements in each coset `c ∈ {c1, c2, c3}`: `|{q : canon (R q) = c}| ≤ cosetCount c`!
  have hcount_le : ∀ c : Nat,
      (([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : List (Fin 5)).filter
        (fun q => canon (R q) == c)).length ≤ cosetCount c := by
    intro c
    let qs := ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] : List (Fin 5)).filter
      (fun q => canon (R q) == c)
    let f : Fin 5 → Nat := fun q => R q ^^^ c
    have hf_mem : ∀ q ∈ qs, f q ∈ M_span.filter (fun m => isR1 (c ^^^ m)) := by
      intro q hq
      have hcq : canon (R q) = c := eq_of_beq (List.mem_filter.mp hq).2
      have hRmem := hR_in q
      have hex_m := List.any_eq_true.mp (List.all_eq_true.mp allR1_canon_in_Mspan_coset (R q) hRmem)
      obtain ⟨m, hm_in, hm_eq⟩ := hex_m
      have hm_eq' : R q = c ^^^ m := by rw [← hcq]; exact of_decide_eq_true hm_eq
      have hfq : f q = m := by
        dsimp only [f]; rw [hm_eq']; apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_xor]
        cases c.testBit p <;> cases m.testBit p <;> rfl
      rw [hfq]; apply List.mem_filter.mpr; refine ⟨hm_in, ?_⟩
      rw [← hm_eq']; exact List.contains_iff_mem.mpr hRmem
    have hf_inj : ∀ q1 q2 : Fin 5, f q1 = f q2 → q1 = q2 := by
      intro q1 q2 heq; apply hR_inj; dsimp only [f] at heq
      apply Nat.eq_of_testBit_eq; intro p
      have h := congrArg (fun n => n.testBit p) heq; simp only [Nat.testBit_xor] at h
      cases h1 : (R q1).testBit p <;> cases h2 : (R q2).testBit p <;> cases hc : c.testBit p <;>
        rw [h1, h2, hc] at h <;> first | rfl | exact Bool.noConfusion h
    have hmap_nd : ∀ (l : List (Fin 5)), l.Nodup → (l.map f).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hnd'
        obtain ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd'
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih ht_nd⟩
        obtain ⟨b, hb_in, hfb⟩ := List.mem_map.mp hmem
        have hab := hf_inj b a hfb; subst hab; exact ha_not hb_in
    have hnd : (qs.map f).Nodup := hmap_nd qs (list_nodup_filter _ _ (by decide))
    have hsub : ∀ x ∈ qs.map f, x ∈ M_span.filter (fun m => isR1 (c ^^^ m)) := by
      intro x hx; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hf_mem q hq
    have hle_nd : ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
      intro l1; induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a t ih =>
        intro l2 hnd' hsub'
        obtain ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd'
        have ha_in : a ∈ l2 := hsub' a List.mem_cons_self
        have hlen := ih (l2.erase a) ht_nd (fun x hx =>
          (List.mem_erase_of_ne (fun h => by subst h; exact ha_not hx)).mpr (hsub' x (List.mem_cons_of_mem _ hx)))
        have herase : (l2.erase a).length + 1 = l2.length := by
          rw [List.length_erase_of_mem ha_in]; have : 0 < l2.length := List.length_pos_of_mem ha_in; omega
        simp only [List.length_cons]; omega
    have hres := hle_nd (qs.map f) (M_span.filter (fun m => isR1 (c ^^^ m))) hnd hsub
    rw [List.length_map] at hres; exact hres
  -- 5. Sum of the 3 coset counts is `≥ 5`, each is `≤ 2`, so at least TWO of `{c1, c2, c3}` are distinct heavy cosets!
  let all5 : List (Fin 5) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]
  have h5_le : 5 ≤ (all5.filter (fun q => canon (R q) == c1)).length +
                   (all5.filter (fun q => canon (R q) == c2)).length +
                   (all5.filter (fun q => canon (R q) == c3)).length := by
    have hgen : ∀ (l : List (Fin 5)),
        (∀ q ∈ l, canon (R q) = c1 ∨ canon (R q) = c2 ∨ canon (R q) = c3) →
        l.length ≤ (l.filter (fun q => canon (R q) == c1)).length +
                   (l.filter (fun q => canon (R q) == c2)).length +
                   (l.filter (fun q => canon (R q) == c3)).length := by
      intro l; induction l with
      | nil => intro _; exact Nat.zero_le _
      | cons a t ih =>
        intro hmem
        have ht := ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
        have hfl : ∀ (x : Nat), (t.filter (fun q => canon (R q) == x)).length ≤
            ((a :: t).filter (fun q => canon (R q) == x)).length := by
          intro x; simp only [List.filter_cons]; cases (canon (R a) == x) <;> simp
        have hf1 := hfl c1; have hf2 := hfl c2; have hf3 := hfl c3
        rcases hmem a List.mem_cons_self with h1 | h2 | h3
        · have he1 : ((a :: t).filter (fun q => canon (R q) == c1)).length = (t.filter (fun q => canon (R q) == c1)).length + 1 := by
            simp only [List.filter_cons, h1, beq_self_eq_true, ite_true, List.length_cons]
          simp only [List.length_cons]; omega
        · have he2 : ((a :: t).filter (fun q => canon (R q) == c2)).length = (t.filter (fun q => canon (R q) == c2)).length + 1 := by
            simp only [List.filter_cons, h2, beq_self_eq_true, ite_true, List.length_cons]
          simp only [List.length_cons]; omega
        · have he3 : ((a :: t).filter (fun q => canon (R q) == c3)).length = (t.filter (fun q => canon (R q) == c3)).length + 1 := by
            simp only [List.filter_cons, h3, beq_self_eq_true, ite_true, List.length_cons]
          simp only [List.length_cons]; omega
    exact hgen all5 (fun q _ => hcanon_in3 q)
  have hle1 : cosetCount c1 ≤ 2 := of_decide_eq_true (List.all_eq_true.mp allR1_cosetCount_le2 _ (hR_in q3))
  have hle2 : cosetCount c2 ≤ 2 := of_decide_eq_true (List.all_eq_true.mp allR1_cosetCount_le2 _ (hR_in q4))
  have hc1_ge : (all5.filter (fun q => canon (R q) == c1)).length ≤ cosetCount c1 := hcount_le c1
  have hc2_ge : (all5.filter (fun q => canon (R q) == c2)).length ≤ cosetCount c2 := hcount_le c2
  have hc3_ge : (all5.filter (fun q => canon (R q) == c3)).length ≤ cosetCount c3 := hcount_le c3
  have hle3 : cosetCount c3 ≤ 2 := by
    by_cases hex3 : ∃ q : Fin 5, canon (R q) = c3
    · obtain ⟨q, hq⟩ := hex3; rw [← hq]
      exact of_decide_eq_true (List.all_eq_true.mp allR1_cosetCount_le2 _ (hR_in q))
    · have hfilt0 : (all5.filter (fun q => canon (R q) == c3)).length = 0 := by
        have : all5.filter (fun q => canon (R q) == c3) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro q _
          exact fun h => hex3 ⟨q, eq_of_beq h⟩
        rw [this]; rfl
      omega
  have hsum_ge5 : 5 ≤ cosetCount c1 + cosetCount c2 + cosetCount c3 := by omega
  have hkill_heavy : ∀ h1 h2 : Nat, h1 ∈ heavyCosets → h2 ∈ heavyCosets → h1 ≠ h2 →
      (∀ q : Fin 5, canon (R q) = h1 ∨ canon (R q) = h2 ∨ canon (R q) = canon (h1 ^^^ h2)) → False := by
    intro h1 h2 hh1 hh2 hne hcov
    have hsound := List.all_eq_true.mp (List.all_eq_true.mp heavy_dualWitness_sound h1 hh1) h2 hh2
    have hne_b : (h1 == h2) = false := beq_eq_false_iff_ne.mpr hne
    rw [hne_b] at hsound; simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hsound
    let f := (dualWitness h1 h2).1
    let k := (dualWitness h1 h2).2
    have hhit : dot2 f (M_slice k) = true := hsound.1
    have hkill_all : ∀ q : Fin 5, dot2 f (R q) = false := by
      intro q
      have hx := List.all_eq_true.mp hsound.2 (R q) (hR_in q)
      have hcond : (canon (R q) == h1 || canon (R q) == h2 || canon (R q) == canon (h1 ^^^ h2)) = true := by
        rcases hcov q with h | h | h <;> simp [h]
      rw [hcond] at hx; simp only [ite_true, Bool.not_eq_true'] at hx; exact hx
    have hk_lt : k < 3 := by
      have : heavyCosets.all (fun a => heavyCosets.all (fun b => decide ((dualWitness a b).2 < 3))) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp this h1 hh1) h2 hh2)
    have hMk : M_slice k = xorSum5 (fun q => if dotN (S.U q) (stdBasis3 ⟨k, hk_lt⟩) then R q else 0) := by
      rw [← ssMat_stdBasis ⟨k, hk_lt⟩, ssMat_eq_xorSum5 S (stdBasis3 ⟨k, hk_lt⟩)]
    have hzero : dot2 f (M_slice k) = false := by
      rw [hMk]; apply dot2_xorSum5; intro q
      cases dotN (S.U q) (stdBasis3 ⟨k, hk_lt⟩)
      · simp only [Bool.false_eq_true, ite_false, dot2_zero]
      · simp only [ite_true]; exact hkill_all q
    rw [hzero] at hhit; exact Bool.noConfusion hhit
  have hc12_ne : c1 ≠ c2 := by
    intro heq
    have hc3_0 : c3 = 0 := by dsimp only [c3]; rw [heq, Nat.xor_self]; decide
    rw [hc3_0, cosetCount_zero] at hsum_ge5; omega
  have hc13_ne : c1 ≠ c3 := by
    intro heq
    have h2 : c2 ≠ 0 := of_decide_eq_true (List.all_eq_true.mp allR1_canon_ne_zero _ (hR_in q4))
    have h0 : c2 = 0 := by
      have hcan := canon_cancel_left (R q3) (R q4) (hR_lt q3) (hR_lt q4)
      change canon (c1 ^^^ c3) = c2 at hcan
      rw [← heq, Nat.xor_self] at hcan
      have hcz : canon 0 = 0 := by decide
      rw [hcz] at hcan; exact hcan.symm
    exact h2 h0
  have hc23_ne : c2 ≠ c3 := by
    intro heq
    have h1 : c1 ≠ 0 := of_decide_eq_true (List.all_eq_true.mp allR1_canon_ne_zero _ (hR_in q3))
    have h0 : c1 = 0 := by
      have hcan := canon_cancel_right (R q3) (R q4) (hR_lt q3) (hR_lt q4)
      change canon (c2 ^^^ c3) = c1 at hcan
      rw [← heq, Nat.xor_self] at hcan
      have hcz : canon 0 = 0 := by decide
      rw [hcz] at hcan; exact hcan.symm
    exact h1 h0
  have hmem_heavy : ∀ (q : Fin 5), cosetCount (canon (R q)) = 2 → canon (R q) ∈ heavyCosets := by
    intro q h2
    have h := List.all_eq_true.mp allR1_heavy_mem (R q) (hR_in q)
    rw [h2] at h; simp only [beq_self_eq_true, ite_true] at h
    exact List.contains_iff_mem.mp h
  by_cases h12 : cosetCount c1 = 2 ∧ cosetCount c2 = 2
  · exact hkill_heavy c1 c2 (hmem_heavy q3 h12.1) (hmem_heavy q4 h12.2) hc12_ne hcanon_in3
  · have h3_eq2 : cosetCount c3 = 2 := by omega
    have hex3 : ∃ q : Fin 5, canon (R q) = c3 := by
      apply Classical.byContradiction; intro hno
      have hfilt0 : (all5.filter (fun q => canon (R q) == c3)).length = 0 := by
        have : all5.filter (fun q => canon (R q) == c3) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro q _
          exact fun h => hno ⟨q, eq_of_beq h⟩
        rw [this]; rfl
      omega
    obtain ⟨q_c3, hqc3⟩ := hex3
    have hc3_heavy : c3 ∈ heavyCosets := by rw [← hqc3]; exact hmem_heavy q_c3 (by rw [hqc3]; exact h3_eq2)
    by_cases h1_eq2 : cosetCount c1 = 2
    · have hc1_heavy : c1 ∈ heavyCosets := hmem_heavy q3 h1_eq2
      have hsym : canon (c1 ^^^ c3) = c2 := canon_cancel_left (R q3) (R q4) (hR_lt q3) (hR_lt q4)
      exact hkill_heavy c1 c3 hc1_heavy hc3_heavy hc13_ne (fun q => by
        rcases hcanon_in3 q with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (h.trans hsym.symm))
        · exact Or.inr (Or.inl h))
    · have h2_eq2 : cosetCount c2 = 2 := by omega
      have hc2_heavy : c2 ∈ heavyCosets := hmem_heavy q4 h2_eq2
      have hsym : canon (c2 ^^^ c3) = c1 := canon_cancel_right (R q3) (R q4) (hR_lt q3) (hR_lt q4)
      exact hkill_heavy c2 c3 hc2_heavy hc3_heavy hc23_ne (fun q => by
        rcases hcanon_in3 q with h | h | h
        · exact Or.inr (Or.inr (h.trans hsym.symm))
        · exact Or.inl h
        · exact Or.inr (Or.inl h))

theorem ss2_rank_ge_6_F2 {R : Nat} (S : BilinearSchemeSS2 Bool R) : 6 ≤ R := by
  apply Classical.byContradiction; intro hlt
  have hle : R ≤ 5 := by omega
  let S5 : BilinearSchemeSS2 Bool 5 := {
    U := fun q => if h : q.val < R then S.U ⟨q.val, h⟩ else (fun _ => Field.zero)
    V := fun q => if h : q.val < R then S.V ⟨q.val, h⟩ else (fun _ => Field.zero)
    W := fun q => if h : q.val < R then S.W ⟨q.val, h⟩ else (fun _ => Field.zero)
    correct := by
      intro A B t; rw [S.correct A B t]
      have hpad : ∀ (k : Nat) (hk : R ≤ k),
          sumFin R (fun q => (dotN (S.U q) A *ᶠ dotN (S.V q) B) *ᶠ S.W q t) =
          sumFin k (fun q =>
            (dotN (if h : q.val < R then S.U ⟨q.val, h⟩ else fun _ => Field.zero) A *ᶠ
             dotN (if h : q.val < R then S.V ⟨q.val, h⟩ else fun _ => Field.zero) B) *ᶠ
            (if h : q.val < R then S.W ⟨q.val, h⟩ else fun _ => Field.zero) t) := by
        intro k hk
        induction k with
        | zero =>
          have hR0 : R = 0 := by omega
          subst hR0; rfl
        | succ m ihm =>
          by_cases hm : R ≤ m
          · rw [ihm hm, sumFin]
            have hnl : ¬ (Fin.last m).val < R := by change ¬ m < R; omega
            simp only [hnl, dite_false, mul_zero_f, add_zero_f]
            apply sumFin_ext; intro i; rfl
          · have hReq : R = m + 1 := by omega
            subst hReq; apply sumFin_ext; intro q; simp only [q.isLt, dite_true]
      exact hpad 5 hle
  }
  exact ss2_no_rank_5_F2 ⟨S5⟩

end F2Obstruction

/-! ## 9. Universal Rank-5 Upper Bound Over EVERY Field `F` with `|F| ≥ 3` (`∃ α, α ≠ 0 ∧ α ≠ 1`) -/

section UniversalRank5

variable {F : Type} [Field F]

private theorem add_re4 (X Y Z W : F) : (X +ᶠ Y) +ᶠ (Z +ᶠ W) = (X +ᶠ Z) +ᶠ (Y +ᶠ W) := by
  rw [Field.add_assoc X Y, ← Field.add_assoc Y Z W, Field.add_comm Y Z,
      Field.add_assoc Z Y W, ← Field.add_assoc X Z]

private theorem add_re4_swap (X Y Z W : F) : (X +ᶠ Y) +ᶠ (Z +ᶠ W) = (X +ᶠ W) +ᶠ (Y +ᶠ Z) := by
  rw [Field.add_comm Z W]; exact add_re4 X Y W Z

private theorem mul_sub_left (x y z : F) : x *ᶠ (y -ᶠ z) = x *ᶠ y -ᶠ x *ᶠ z := by
  unfold fsub; rw [Field.left_distrib, mul_neg_f]

private theorem mul_sub_right (x y z : F) : (x -ᶠ y) *ᶠ z = x *ᶠ z -ᶠ y *ᶠ z := by
  unfold fsub; rw [right_distrib_f, neg_mul_f]

private theorem sub_ne_zero_of_ne {x y : F} (h : x ≠ y) : x -ᶠ y ≠ Field.zero :=
  fun hz => h (eq_of_sub_eq_zero x y hz)

private theorem inv_cancel_prod_right (x c : F) (hc : c ≠ Field.zero) :
    (c *ᶠ x) *ᶠ Field.inv c = x := by
  rw [Field.mul_comm c x, Field.mul_assoc, Field.mul_inv_cancel c hc, mul_one_f]

private theorem neg_mul_neg_f (x y : F) : (-ᶠx) *ᶠ (-ᶠy) = x *ᶠ y := by
  rw [neg_mul_f, mul_neg_f, neg_neg_f]

/-- **Universal 1-Parameter Rank-5 Scheme (`ss2_rank5_of_ne_zero_one`):**
    Valid over EVERY field `F` of ANY characteristic (including `char(F) = 2`) that contains
    an element `α ∉ {0, 1}` (equivalently `|F| ≥ 3`).
    With `s = (α - 1)⁻¹` and `r = α⁻¹`:
    - `Q0 = (-a + b)(d + α e)`
    - `Q1 = (α a - b)(d + e)`
    - `Q2 = (-α b + c)(e + f)`
    - `Q3 = (-b + c)(e + α f)`
    - `Q4 = b (d + (α + 1) e + α f)`
    - `c00 = s Q0 + s Q1 = a d + b e`
    - `c01 = (-s) Q0 + (-r s) Q1 + r Q4 = a e + b f`
    - `c10 = (α s) Q2 + (-s) Q3 + Q4 = b d + c e`
    - `c11 = (-s) Q2 + s Q3 = b e + c f` -/
def ss2_rank5_of_ne_zero_one (α : F) (h0 : α ≠ Field.zero) (h1 : α ≠ Field.one) :
    BilinearSchemeSS2 F 5 where
  U := fun q => match q.val with
    | 0 => mkSym2 (-ᶠField.one) Field.one Field.zero
    | 1 => mkSym2 α (-ᶠField.one) Field.zero
    | 2 => mkSym2 Field.zero (-ᶠα) Field.one
    | 3 => mkSym2 Field.zero (-ᶠField.one) Field.one
    | _ => mkSym2 Field.zero Field.one Field.zero
  V := fun q => match q.val with
    | 0 => mkSym2 Field.one α Field.zero
    | 1 => mkSym2 Field.one Field.one Field.zero
    | 2 => mkSym2 Field.zero Field.one Field.one
    | 3 => mkSym2 Field.zero Field.one α
    | _ => mkSym2 Field.one (α +ᶠ Field.one) α
  W := fun q =>
    let s := Field.inv (α -ᶠ Field.one)
    let r := Field.inv α
    match q.val with
    | 0 => mkM2 s (-ᶠs) Field.zero Field.zero
    | 1 => mkM2 s (-ᶠ(r *ᶠ s)) Field.zero Field.zero
    | 2 => mkM2 Field.zero Field.zero (α *ᶠ s) (-ᶠs)
    | 3 => mkM2 Field.zero Field.zero (-ᶠs) s
    | _ => mkM2 Field.zero r Field.one Field.zero
  correct := by
    intro A B t
    let a := A ⟨0, by omega⟩; let b := A ⟨1, by omega⟩; let c := A ⟨2, by omega⟩
    let d := B ⟨0, by omega⟩; let e := B ⟨1, by omega⟩; let f := B ⟨2, by omega⟩
    let am1 := α -ᶠ Field.one
    have ham1 : am1 ≠ Field.zero := sub_ne_zero_of_ne h1
    let s := Field.inv am1
    let r := Field.inv α
    have hdot3 : ∀ (u v : Sym2 F),
        dotN u v = (u ⟨0, by omega⟩ *ᶠ v ⟨0, by omega⟩ +ᶠ u ⟨1, by omega⟩ *ᶠ v ⟨1, by omega⟩) +ᶠ
                   u ⟨2, by omega⟩ *ᶠ v ⟨2, by omega⟩ := fun u v => sumFin3 _
    have hsum5 : ∀ g : Fin 5 → F,
        sumFin 5 g = (((g ⟨0, by omega⟩ +ᶠ g ⟨1, by omega⟩) +ᶠ g ⟨2, by omega⟩) +ᶠ
                      g ⟨3, by omega⟩) +ᶠ g ⟨4, by omega⟩ := by
      intro g
      change ((((Field.zero +ᶠ g ⟨0, by omega⟩) +ᶠ g ⟨1, by omega⟩) +ᶠ g ⟨2, by omega⟩) +ᶠ
              g ⟨3, by omega⟩) +ᶠ g ⟨4, by omega⟩ = _
      rw [Field.zero_add]
    rw [hsum5]
    match t with
    | ⟨0, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkSym2, Field.one_mul, zero_mul_f, mul_zero_f,
                 neg_one_mul_f, Field.zero_add, add_zero_f]
      change a *ᶠ d +ᶠ b *ᶠ e =
        ((-ᶠa +ᶠ b) *ᶠ (d +ᶠ α *ᶠ e)) *ᶠ s +ᶠ ((α *ᶠ a +ᶠ -ᶠb) *ᶠ (d +ᶠ e)) *ᶠ s
      rw [← right_distrib_f]
      have hQ0 : (-ᶠa +ᶠ b) *ᶠ (d +ᶠ α *ᶠ e) =
          ((-ᶠ(a *ᶠ d)) +ᶠ (-ᶠ(α *ᶠ (a *ᶠ e)))) +ᶠ (b *ᶠ d +ᶠ α *ᶠ (b *ᶠ e)) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib,
            neg_mul_f, neg_mul_f, ← Field.mul_assoc a α e, Field.mul_comm a α, Field.mul_assoc α a e,
            ← Field.mul_assoc b α e, Field.mul_comm b α, Field.mul_assoc α b e]
      have hQ1 : (α *ᶠ a +ᶠ -ᶠb) *ᶠ (d +ᶠ e) =
          (α *ᶠ (a *ᶠ d) +ᶠ α *ᶠ (a *ᶠ e)) +ᶠ ((-ᶠ(b *ᶠ d)) +ᶠ (-ᶠ(b *ᶠ e))) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib,
            Field.mul_assoc, Field.mul_assoc, neg_mul_f, neg_mul_f]
      rw [hQ0, hQ1, add_re4]
      have h1' : ((-ᶠ(a *ᶠ d)) +ᶠ (-ᶠ(α *ᶠ (a *ᶠ e)))) +ᶠ (α *ᶠ (a *ᶠ d) +ᶠ α *ᶠ (a *ᶠ e)) =
          am1 *ᶠ (a *ᶠ d) := by
        rw [add_re4, neg_add_f, add_zero_f, Field.add_comm (-ᶠ(a *ᶠ d))]
        change α *ᶠ (a *ᶠ d) +ᶠ -ᶠ(a *ᶠ d) = (α +ᶠ -ᶠField.one) *ᶠ (a *ᶠ d)
        rw [right_distrib_f, neg_one_mul_f]
      have h2' : (b *ᶠ d +ᶠ α *ᶠ (b *ᶠ e)) +ᶠ ((-ᶠ(b *ᶠ d)) +ᶠ (-ᶠ(b *ᶠ e))) =
          am1 *ᶠ (b *ᶠ e) := by
        rw [add_re4, Field.add_neg, Field.zero_add]
        change α *ᶠ (b *ᶠ e) +ᶠ -ᶠ(b *ᶠ e) = (α +ᶠ -ᶠField.one) *ᶠ (b *ᶠ e)
        rw [right_distrib_f, neg_one_mul_f]
      rw [h1', h2', ← Field.left_distrib, inv_cancel_prod_right _ am1 ham1]
    | ⟨1, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkSym2, Field.one_mul, zero_mul_f, mul_zero_f,
                 neg_one_mul_f, Field.zero_add, add_zero_f]
      change a *ᶠ e +ᶠ b *ᶠ f =
        (((-ᶠa +ᶠ b) *ᶠ (d +ᶠ α *ᶠ e)) *ᶠ (-ᶠs) +ᶠ
         ((α *ᶠ a +ᶠ -ᶠb) *ᶠ (d +ᶠ e)) *ᶠ (-ᶠ(r *ᶠ s))) +ᶠ
        (b *ᶠ ((d +ᶠ (α +ᶠ Field.one) *ᶠ e) +ᶠ α *ᶠ f)) *ᶠ r
      have hcomb : ((-ᶠa +ᶠ b) *ᶠ (d +ᶠ α *ᶠ e)) *ᶠ (-ᶠs) +ᶠ
          ((α *ᶠ a +ᶠ -ᶠb) *ᶠ (d +ᶠ e)) *ᶠ (-ᶠ(r *ᶠ s)) =
          (-ᶠ(α *ᶠ ((-ᶠa +ᶠ b) *ᶠ (d +ᶠ α *ᶠ e)) +ᶠ (α *ᶠ a +ᶠ -ᶠb) *ᶠ (d +ᶠ e))) *ᶠ (r *ᶠ s) := by
        let Q0 := (-ᶠa +ᶠ b) *ᶠ (d +ᶠ α *ᶠ e)
        let Q1 := (α *ᶠ a +ᶠ -ᶠb) *ᶠ (d +ᶠ e)
        change Q0 *ᶠ (-ᶠs) +ᶠ Q1 *ᶠ (-ᶠ(r *ᶠ s)) = (-ᶠ(α *ᶠ Q0 +ᶠ Q1)) *ᶠ (r *ᶠ s)
        rw [neg_mul_f, right_distrib_f, neg_add_distrib, mul_neg_f, mul_neg_f]
        congr 1; congr 1
        rw [Field.mul_comm α Q0, Field.mul_assoc Q0, ← Field.mul_assoc α r s,
            Field.mul_inv_cancel α h0, Field.one_mul]
      rw [hcomb]
      have hinner : α *ᶠ ((-ᶠa +ᶠ b) *ᶠ (d +ᶠ α *ᶠ e)) +ᶠ (α *ᶠ a +ᶠ -ᶠb) *ᶠ (d +ᶠ e) =
          am1 *ᶠ ((-ᶠ(α *ᶠ (a *ᶠ e))) +ᶠ (b *ᶠ d +ᶠ (α +ᶠ Field.one) *ᶠ (b *ᶠ e))) := by
        have hA : α *ᶠ ((-ᶠa +ᶠ b) *ᶠ (d +ᶠ α *ᶠ e)) =
            ((-ᶠ(α *ᶠ (a *ᶠ d))) +ᶠ (-ᶠ((α *ᶠ α) *ᶠ (a *ᶠ e)))) +ᶠ
            (α *ᶠ (b *ᶠ d) +ᶠ (α *ᶠ α) *ᶠ (b *ᶠ e)) := by
          rw [right_distrib_f, Field.left_distrib, Field.left_distrib,
              Field.left_distrib, Field.left_distrib, Field.left_distrib,
              neg_mul_f, neg_mul_f, mul_neg_f, mul_neg_f]
          have t1 : α *ᶠ (a *ᶠ (α *ᶠ e)) = (α *ᶠ α) *ᶠ (a *ᶠ e) := by
            rw [← Field.mul_assoc a α e, Field.mul_comm a α, Field.mul_assoc α a e, ← Field.mul_assoc]
          have t2 : α *ᶠ (b *ᶠ (α *ᶠ e)) = (α *ᶠ α) *ᶠ (b *ᶠ e) := by
            rw [← Field.mul_assoc b α e, Field.mul_comm b α, Field.mul_assoc α b e, ← Field.mul_assoc]
          rw [t1, t2]
        have hB : (α *ᶠ a +ᶠ -ᶠb) *ᶠ (d +ᶠ e) =
            (α *ᶠ (a *ᶠ d) +ᶠ α *ᶠ (a *ᶠ e)) +ᶠ ((-ᶠ(b *ᶠ d)) +ᶠ (-ᶠ(b *ᶠ e))) := by
          rw [right_distrib_f, Field.left_distrib, Field.left_distrib,
              Field.mul_assoc, Field.mul_assoc, neg_mul_f, neg_mul_f]
        rw [hA, hB, add_re4]
        have hP1 : ((-ᶠ(α *ᶠ (a *ᶠ d))) +ᶠ (-ᶠ((α *ᶠ α) *ᶠ (a *ᶠ e)))) +ᶠ
            (α *ᶠ (a *ᶠ d) +ᶠ α *ᶠ (a *ᶠ e)) = am1 *ᶠ (-ᶠ(α *ᶠ (a *ᶠ e))) := by
          rw [add_re4, neg_add_f, Field.zero_add, mul_neg_f]
          change -ᶠ((α *ᶠ α) *ᶠ (a *ᶠ e)) +ᶠ α *ᶠ (a *ᶠ e) = -ᶠ((α +ᶠ -ᶠField.one) *ᶠ (α *ᶠ (a *ᶠ e)))
          rw [right_distrib_f, neg_one_mul_f, neg_add_distrib, neg_neg_f, Field.mul_assoc]
        have hP2 : (α *ᶠ (b *ᶠ d) +ᶠ (α *ᶠ α) *ᶠ (b *ᶠ e)) +ᶠ ((-ᶠ(b *ᶠ d)) +ᶠ (-ᶠ(b *ᶠ e))) =
            am1 *ᶠ (b *ᶠ d +ᶠ (α +ᶠ Field.one) *ᶠ (b *ᶠ e)) := by
          rw [add_re4]
          have hd : α *ᶠ (b *ᶠ d) +ᶠ -ᶠ(b *ᶠ d) = am1 *ᶠ (b *ᶠ d) := by
            change α *ᶠ (b *ᶠ d) +ᶠ -ᶠ(b *ᶠ d) = (α +ᶠ -ᶠField.one) *ᶠ (b *ᶠ d)
            rw [right_distrib_f, neg_one_mul_f]
          have he : (α *ᶠ α) *ᶠ (b *ᶠ e) +ᶠ -ᶠ(b *ᶠ e) = am1 *ᶠ ((α +ᶠ Field.one) *ᶠ (b *ᶠ e)) := by
            have hdiff : am1 *ᶠ (α +ᶠ Field.one) = α *ᶠ α +ᶠ -ᶠField.one := by
              change (α +ᶠ -ᶠField.one) *ᶠ (α +ᶠ Field.one) = α *ᶠ α +ᶠ -ᶠField.one
              rw [right_distrib_f, Field.left_distrib, Field.left_distrib, mul_one_f,
                  neg_one_mul_f, neg_one_mul_f, Field.add_assoc (α *ᶠ α),
                  ← Field.add_assoc α (-ᶠα), Field.add_neg, Field.zero_add]
            rw [← Field.mul_assoc am1, hdiff, right_distrib_f, neg_one_mul_f]
          rw [hd, he, Field.left_distrib]
        rw [hP1, hP2, ← Field.left_distrib]
      rw [hinner]
      have hcancel : (-ᶠ(am1 *ᶠ ((-ᶠ(α *ᶠ (a *ᶠ e))) +ᶠ (b *ᶠ d +ᶠ (α +ᶠ Field.one) *ᶠ (b *ᶠ e))))) *ᶠ (r *ᶠ s) =
          (-ᶠ((-ᶠ(α *ᶠ (a *ᶠ e))) +ᶠ (b *ᶠ d +ᶠ (α +ᶠ Field.one) *ᶠ (b *ᶠ e)))) *ᶠ r := by
        rw [neg_mul_f, neg_mul_f]; congr 1
        rw [Field.mul_comm am1, Field.mul_assoc, Field.mul_comm am1 (r *ᶠ s),
            Field.mul_assoc r s am1, Field.mul_comm s am1, Field.mul_inv_cancel am1 ham1, mul_one_f]
      rw [hcancel]
      rw [neg_add_distrib, neg_neg_f, right_distrib_f, inv_cancel_prod_right (a *ᶠ e) α h0]
      have hQ4r : (b *ᶠ ((d +ᶠ (α +ᶠ Field.one) *ᶠ e) +ᶠ α *ᶠ f)) *ᶠ r =
          (b *ᶠ d +ᶠ (α +ᶠ Field.one) *ᶠ (b *ᶠ e)) *ᶠ r +ᶠ b *ᶠ f := by
        rw [Field.left_distrib, Field.left_distrib, right_distrib_f]
        congr 1
        · congr 1; congr 1
          rw [← Field.mul_assoc b, Field.mul_comm b (α +ᶠ Field.one), Field.mul_assoc]
        · rw [← Field.mul_assoc b α f, Field.mul_comm b α, Field.mul_assoc α b f,
              inv_cancel_prod_right (b *ᶠ f) α h0]
      rw [hQ4r, neg_mul_f, Field.add_assoc (a *ᶠ e),
          ← Field.add_assoc (-ᶠ((b *ᶠ d +ᶠ (α +ᶠ Field.one) *ᶠ (b *ᶠ e)) *ᶠ r)),
          neg_add_f, Field.zero_add]
    | ⟨2, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkSym2, Field.one_mul, mul_one_f, zero_mul_f, mul_zero_f,
                 neg_one_mul_f, Field.zero_add, add_zero_f]
      change b *ᶠ d +ᶠ c *ᶠ e =
        ((((-ᶠα) *ᶠ b +ᶠ c) *ᶠ (e +ᶠ f)) *ᶠ (α *ᶠ s) +ᶠ
         ((-ᶠb +ᶠ c) *ᶠ (e +ᶠ α *ᶠ f)) *ᶠ (-ᶠs)) +ᶠ
        b *ᶠ ((d +ᶠ (α +ᶠ Field.one) *ᶠ e) +ᶠ α *ᶠ f)
      have hcomb : (((-ᶠα) *ᶠ b +ᶠ c) *ᶠ (e +ᶠ f)) *ᶠ (α *ᶠ s) +ᶠ
          ((-ᶠb +ᶠ c) *ᶠ (e +ᶠ α *ᶠ f)) *ᶠ (-ᶠs) =
          (α *ᶠ (((-ᶠα) *ᶠ b +ᶠ c) *ᶠ (e +ᶠ f)) +ᶠ -ᶠ((-ᶠb +ᶠ c) *ᶠ (e +ᶠ α *ᶠ f))) *ᶠ s := by
        let Q2 := ((-ᶠα) *ᶠ b +ᶠ c) *ᶠ (e +ᶠ f)
        let Q3 := (-ᶠb +ᶠ c) *ᶠ (e +ᶠ α *ᶠ f)
        change Q2 *ᶠ (α *ᶠ s) +ᶠ Q3 *ᶠ (-ᶠs) = (α *ᶠ Q2 +ᶠ -ᶠQ3) *ᶠ s
        rw [right_distrib_f, neg_mul_f, mul_neg_f]
        congr 1
        rw [← Field.mul_assoc, Field.mul_comm Q2 α]
      rw [hcomb]
      have hinner : α *ᶠ (((-ᶠα) *ᶠ b +ᶠ c) *ᶠ (e +ᶠ f)) +ᶠ -ᶠ((-ᶠb +ᶠ c) *ᶠ (e +ᶠ α *ᶠ f)) =
          am1 *ᶠ (c *ᶠ e +ᶠ (-ᶠ((α +ᶠ Field.one) *ᶠ (b *ᶠ e) +ᶠ α *ᶠ (b *ᶠ f)))) := by
        have hA : α *ᶠ (((-ᶠα) *ᶠ b +ᶠ c) *ᶠ (e +ᶠ f)) =
            ((-ᶠ((α *ᶠ α) *ᶠ (b *ᶠ e))) +ᶠ (-ᶠ((α *ᶠ α) *ᶠ (b *ᶠ f)))) +ᶠ
            (α *ᶠ (c *ᶠ e) +ᶠ α *ᶠ (c *ᶠ f)) := by
          rw [right_distrib_f, Field.left_distrib, Field.left_distrib,
              Field.left_distrib, Field.left_distrib, Field.left_distrib,
              neg_mul_f, neg_mul_f, neg_mul_f, mul_neg_f, mul_neg_f,
              Field.mul_assoc α b e, Field.mul_assoc α b f, ← Field.mul_assoc α α (b *ᶠ e), ← Field.mul_assoc α α (b *ᶠ f)]
        have hB : -ᶠ((-ᶠb +ᶠ c) *ᶠ (e +ᶠ α *ᶠ f)) =
            (b *ᶠ e +ᶠ α *ᶠ (b *ᶠ f)) +ᶠ ((-ᶠ(c *ᶠ e)) +ᶠ (-ᶠ(α *ᶠ (c *ᶠ f)))) := by
          rw [right_distrib_f, Field.left_distrib, Field.left_distrib,
              neg_mul_f, neg_mul_f, neg_add_distrib, neg_add_distrib, neg_add_distrib,
              neg_neg_f, neg_neg_f,
              ← Field.mul_assoc b α f, Field.mul_comm b α, Field.mul_assoc α b f,
              ← Field.mul_assoc c α f, Field.mul_comm c α, Field.mul_assoc α c f]
        rw [hA, hB, add_re4]
        have hP1 : ((-ᶠ((α *ᶠ α) *ᶠ (b *ᶠ e))) +ᶠ (-ᶠ((α *ᶠ α) *ᶠ (b *ᶠ f)))) +ᶠ
            (b *ᶠ e +ᶠ α *ᶠ (b *ᶠ f)) =
            am1 *ᶠ (-ᶠ((α +ᶠ Field.one) *ᶠ (b *ᶠ e) +ᶠ α *ᶠ (b *ᶠ f))) := by
          rw [add_re4, neg_add_distrib, Field.left_distrib, mul_neg_f, mul_neg_f]
          congr 1
          · have hdiff : am1 *ᶠ (α +ᶠ Field.one) = α *ᶠ α +ᶠ -ᶠField.one := by
              change (α +ᶠ -ᶠField.one) *ᶠ (α +ᶠ Field.one) = α *ᶠ α +ᶠ -ᶠField.one
              rw [right_distrib_f, Field.left_distrib, Field.left_distrib, mul_one_f,
                  neg_one_mul_f, neg_one_mul_f, Field.add_assoc (α *ᶠ α),
                  ← Field.add_assoc α (-ᶠα), Field.add_neg, Field.zero_add]
            rw [← Field.mul_assoc am1, hdiff, right_distrib_f, neg_one_mul_f,
                neg_add_distrib, neg_neg_f]
          · change (-ᶠ((α *ᶠ α) *ᶠ (b *ᶠ f))) +ᶠ α *ᶠ (b *ᶠ f) =
                   -ᶠ((α +ᶠ -ᶠField.one) *ᶠ (α *ᶠ (b *ᶠ f)))
            rw [right_distrib_f, neg_one_mul_f, neg_add_distrib, neg_neg_f, Field.mul_assoc]
        have hP2 : (α *ᶠ (c *ᶠ e) +ᶠ α *ᶠ (c *ᶠ f)) +ᶠ ((-ᶠ(c *ᶠ e)) +ᶠ (-ᶠ(α *ᶠ (c *ᶠ f)))) =
            am1 *ᶠ (c *ᶠ e) := by
          rw [add_re4, Field.add_neg, add_zero_f]
          change α *ᶠ (c *ᶠ e) +ᶠ -ᶠ(c *ᶠ e) = (α +ᶠ -ᶠField.one) *ᶠ (c *ᶠ e)
          rw [right_distrib_f, neg_one_mul_f]
        rw [hP1, hP2, Field.add_comm, ← Field.left_distrib]
      rw [hinner, inv_cancel_prod_right _ am1 ham1]
      have hQ4 : b *ᶠ ((d +ᶠ (α +ᶠ Field.one) *ᶠ e) +ᶠ α *ᶠ f) =
          b *ᶠ d +ᶠ ((α +ᶠ Field.one) *ᶠ (b *ᶠ e) +ᶠ α *ᶠ (b *ᶠ f)) := by
        rw [Field.left_distrib, Field.left_distrib, Field.add_assoc]
        congr 1; congr 1
        · rw [← Field.mul_assoc b, Field.mul_comm b (α +ᶠ Field.one), Field.mul_assoc]
        · rw [← Field.mul_assoc b α f, Field.mul_comm b α, Field.mul_assoc]
      rw [hQ4, Field.add_comm (b *ᶠ d) ((α +ᶠ Field.one) *ᶠ (b *ᶠ e) +ᶠ α *ᶠ (b *ᶠ f)),
          Field.add_assoc (c *ᶠ e),
          ← Field.add_assoc (-ᶠ((α +ᶠ Field.one) *ᶠ (b *ᶠ e) +ᶠ α *ᶠ (b *ᶠ f))),
          neg_add_f, Field.zero_add, Field.add_comm]
    | ⟨3, _⟩ =>
      simp only [hdot3, ssMul, mkM2, mkSym2, Field.one_mul, zero_mul_f, mul_zero_f,
                 neg_one_mul_f, Field.zero_add, add_zero_f]
      change b *ᶠ e +ᶠ c *ᶠ f =
        (((-ᶠα) *ᶠ b +ᶠ c) *ᶠ (e +ᶠ f)) *ᶠ (-ᶠs) +ᶠ
        ((-ᶠb +ᶠ c) *ᶠ (e +ᶠ α *ᶠ f)) *ᶠ s
      rw [mul_neg_f, ← neg_mul_f, ← right_distrib_f]
      have hQ2 : -ᶠ(((-ᶠα) *ᶠ b +ᶠ c) *ᶠ (e +ᶠ f)) =
          (α *ᶠ (b *ᶠ e) +ᶠ α *ᶠ (b *ᶠ f)) +ᶠ ((-ᶠ(c *ᶠ e)) +ᶠ (-ᶠ(c *ᶠ f))) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib,
            neg_mul_f, neg_mul_f, neg_mul_f,
            neg_add_distrib, neg_add_distrib, neg_add_distrib, neg_neg_f, neg_neg_f,
            Field.mul_assoc, Field.mul_assoc]
      have hQ3 : (-ᶠb +ᶠ c) *ᶠ (e +ᶠ α *ᶠ f) =
          ((-ᶠ(b *ᶠ e)) +ᶠ (-ᶠ(α *ᶠ (b *ᶠ f)))) +ᶠ (c *ᶠ e +ᶠ α *ᶠ (c *ᶠ f)) := by
        rw [right_distrib_f, Field.left_distrib, Field.left_distrib,
            neg_mul_f, neg_mul_f,
            ← Field.mul_assoc b α f, Field.mul_comm b α, Field.mul_assoc α b f,
            ← Field.mul_assoc c α f, Field.mul_comm c α, Field.mul_assoc α c f]
      rw [hQ2, hQ3, add_re4]
      have hP1 : (α *ᶠ (b *ᶠ e) +ᶠ α *ᶠ (b *ᶠ f)) +ᶠ ((-ᶠ(b *ᶠ e)) +ᶠ (-ᶠ(α *ᶠ (b *ᶠ f)))) =
          am1 *ᶠ (b *ᶠ e) := by
        rw [add_re4, Field.add_neg, add_zero_f]
        change α *ᶠ (b *ᶠ e) +ᶠ -ᶠ(b *ᶠ e) = (α +ᶠ -ᶠField.one) *ᶠ (b *ᶠ e)
        rw [right_distrib_f, neg_one_mul_f]
      have hP2 : ((-ᶠ(c *ᶠ e)) +ᶠ (-ᶠ(c *ᶠ f))) +ᶠ (c *ᶠ e +ᶠ α *ᶠ (c *ᶠ f)) =
          am1 *ᶠ (c *ᶠ f) := by
        rw [add_re4, neg_add_f, Field.zero_add, Field.add_comm (-ᶠ(c *ᶠ f))]
        change α *ᶠ (c *ᶠ f) +ᶠ -ᶠ(c *ᶠ f) = (α +ᶠ -ᶠField.one) *ᶠ (c *ᶠ f)
        rw [right_distrib_f, neg_one_mul_f]
      rw [hP1, hP2, ← Field.left_distrib, inv_cancel_prod_right _ am1 ham1]

/-- Exact Brent tensor entries `T[i, j, k]` for `ss_2 : Sym_2(F) × Sym_2(F) → M_2(F)`. -/
def ss2Tensor (i j : Fin 3) (k : Fin 4) : F :=
  match k.val, i.val, j.val with
  | 0, 0, 0 => Field.one
  | 0, 1, 1 => Field.one
  | 1, 0, 1 => Field.one
  | 1, 1, 2 => Field.one
  | 2, 1, 0 => Field.one
  | 2, 2, 1 => Field.one
  | 3, 1, 1 => Field.one
  | 3, 2, 2 => Field.one
  | _, _, _ => Field.zero

/-- Generic Brent-equation soundness theorem: if `(U, V, W)` satisfies all 36 Brent equations
    `∑_q U q i * V q j * W q k = ss2Tensor i j k`, then `(U, V, W)` computes `ssMul A B k`
    for EVERY pair `(A, B) : Sym2 F × Sym2 F`! -/
theorem brent_eqs_implies_correct {R : Nat}
    (U : Fin R → Sym2 F) (V : Fin R → Sym2 F) (W : Fin R → M2 F)
    (hbrent : ∀ (i j : Fin 3) (k : Fin 4),
      sumFin R (fun q => (U q i *ᶠ V q j) *ᶠ W q k) = ss2Tensor i j k) :
    ∀ (A B : Sym2 F) (k : Fin 4),
      ssMul A B k = sumFin R (fun q => (dotN (U q) A *ᶠ dotN (V q) B) *ᶠ W q k) := by
  intro A B k
  have hrhs : sumFin R (fun q => (dotN (U q) A *ᶠ dotN (V q) B) *ᶠ W q k) =
      sumFin 3 (fun i => sumFin 3 (fun j => (A i *ᶠ B j) *ᶠ
        sumFin R (fun q => (U q i *ᶠ V q j) *ᶠ W q k))) := by
    have hexp : ∀ q : Fin R, (dotN (U q) A *ᶠ dotN (V q) B) *ᶠ W q k =
        sumFin 3 (fun i => sumFin 3 (fun j => (A i *ᶠ B j) *ᶠ ((U q i *ᶠ V q j) *ᶠ W q k))) := by
      intro q; unfold dotN
      rw [sumFin_mul_right, sumFin_mul_right]
      apply sumFin_ext; intro i
      rw [sumFin_mul_left, sumFin_mul_right]
      apply sumFin_ext; intro j
      have hswap : ((U q i *ᶠ A i) *ᶠ (V q j *ᶠ B j)) *ᶠ W q k =
          (A i *ᶠ B j) *ᶠ ((U q i *ᶠ V q j) *ᶠ W q k) := by
        rw [Field.mul_comm (U q i) (A i), Field.mul_comm (V q j) (B j)]
        rw [Field.mul_assoc (A i) (U q i), ← Field.mul_assoc (U q i) (B j),
            Field.mul_comm (U q i) (B j), Field.mul_assoc (B j) (U q i),
            ← Field.mul_assoc (A i) (B j), Field.mul_assoc (A i *ᶠ B j)]
      exact hswap
    rw [sumFin_ext _ _ hexp, sumFin_comm]
    apply sumFin_ext; intro i
    rw [sumFin_comm]
    apply sumFin_ext; intro j
    rw [sumFin_mul_left]
  rw [hrhs]
  have hsub : sumFin 3 (fun i => sumFin 3 (fun j => (A i *ᶠ B j) *ᶠ
      sumFin R (fun q => (U q i *ᶠ V q j) *ᶠ W q k))) =
      sumFin 3 (fun i => sumFin 3 (fun j => (A i *ᶠ B j) *ᶠ ss2Tensor i j k)) := by
    apply sumFin_ext; intro i; apply sumFin_ext; intro j; rw [hbrent i j k]
  rw [hsub]
  match k with
  | ⟨0, _⟩ =>
    simp only [sumFin3, ss2Tensor, ssMul, mkM2, mul_one_f, mul_zero_f, Field.zero_add, add_zero_f]
  | ⟨1, _⟩ =>
    simp only [sumFin3, ss2Tensor, ssMul, mkM2, mul_one_f, mul_zero_f, Field.zero_add, add_zero_f]
  | ⟨2, _⟩ =>
    simp only [sumFin3, ss2Tensor, ssMul, mkM2, mul_one_f, mul_zero_f, Field.zero_add, add_zero_f]
  | ⟨3, _⟩ =>
    simp only [sumFin3, ss2Tensor, ssMul, mkM2, mul_one_f, mul_zero_f, Field.zero_add, add_zero_f]

/-- **Universal Exact Rank `R_F(ss_2) = 5` for EVERY Field `F` with `|F| ≥ 3`:** -/
theorem ss2_exact_rank_of_ne_zero_one (h3 : ∃ α : F, α ≠ Field.zero ∧ α ≠ Field.one) :
    Nonempty (BilinearSchemeSS2 F 5) ∧ ∀ r : Nat, r < 5 → ¬ Nonempty (BilinearSchemeSS2 F r) := by
  obtain ⟨α, h0, h1⟩ := h3
  exact ⟨⟨ss2_rank5_of_ne_zero_one α h0 h1⟩, fun r hr ⟨S⟩ => by have h := ss2_rank_ge_5 S; omega⟩

end UniversalRank5

/-! ## 10. Concrete Characteristic-2 Fields: `F_4` (`GF(4)`) and `F_8` (`GF(8)`) -/

inductive F4 where
  | z0 | z1 | w | w2
  deriving DecidableEq

def F4.add : F4 → F4 → F4
  | .z0, x => x | x, .z0 => x
  | .z1, .z1 => .z0 | .w, .w => .z0 | .w2, .w2 => .z0
  | .z1, .w => .w2 | .w, .z1 => .w2
  | .z1, .w2 => .w | .w2, .z1 => .w
  | .w, .w2 => .z1 | .w2, .w => .z1

def F4.mul : F4 → F4 → F4
  | .z0, _ => .z0 | _, .z0 => .z0
  | .z1, x => x | x, .z1 => x
  | .w, .w => .w2 | .w, .w2 => .z1 | .w2, .w => .z1 | .w2, .w2 => .w

def F4.inv : F4 → F4
  | .z0 => .z0 | .z1 => .z1 | .w => .w2 | .w2 => .w

instance : Field F4 where
  zero := .z0
  one  := .z1
  add  := F4.add
  neg  := fun x => x
  mul  := F4.mul
  inv  := F4.inv
  add_assoc      := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm       := by intro a b; cases a <;> cases b <;> rfl
  zero_add       := by intro a; cases a <;> rfl
  add_neg        := by intro a; cases a <;> rfl
  mul_assoc      := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm       := by intro a b; cases a <;> cases b <;> rfl
  one_mul        := by intro a; cases a <;> rfl
  left_distrib   := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_inv_cancel := by intro a ha; cases a <;> first | exact absurd rfl ha | rfl
  one_ne_zero    := by intro h; exact F4.noConfusion h

theorem F4_char2 : (Field.one : F4) +ᶠ Field.one = Field.zero := rfl

theorem F4_w_poly : F4.w *ᶠ F4.w +ᶠ F4.w +ᶠ Field.one = Field.zero := rfl

/-- Explicit zero-fraction `F_4` rank-5 scheme (`α = ω`):
    - `Q0 = (a + b)(d + ω e)`
    - `Q1 = (ω a + b)(d + e)`
    - `Q2 = (ω b + c)(e + f)`
    - `Q3 = (b + c)(e + ω f)`
    - `Q4 = b (d + ω² e + ω f)`
    - `c00 = ω Q0 + ω Q1`, `c01 = ω Q0 + Q1 + ω² Q4`,
      `c10 = ω² Q2 + ω Q3 + Q4`, `c11 = ω Q2 + ω Q3`. -/
def f4U5 : Fin 5 → Sym2 F4 := fun q => match q.val with
  | 0 => mkSym2 .z1 .z1 .z0
  | 1 => mkSym2 .w  .z1 .z0
  | 2 => mkSym2 .z0 .w  .z1
  | 3 => mkSym2 .z0 .z1 .z1
  | _ => mkSym2 .z0 .z1 .z0

def f4V5 : Fin 5 → Sym2 F4 := fun q => match q.val with
  | 0 => mkSym2 .z1 .w  .z0
  | 1 => mkSym2 .z1 .z1 .z0
  | 2 => mkSym2 .z0 .z1 .z1
  | 3 => mkSym2 .z0 .z1 .w
  | _ => mkSym2 .z1 .w2 .w

def f4W5 : Fin 5 → M2 F4 := fun q => match q.val with
  | 0 => mkM2 .w  .w  .z0 .z0
  | 1 => mkM2 .w  .z1 .z0 .z0
  | 2 => mkM2 .z0 .z0 .w2 .w
  | 3 => mkM2 .z0 .z0 .w  .w
  | _ => mkM2 .z0 .w2 .z1 .z0

theorem f4_explicit_brent_36 :
    ∀ (i j : Fin 3) (k : Fin 4),
      sumFin 5 (fun q => (f4U5 q i *ᶠ f4V5 q j) *ᶠ f4W5 q k) = ss2Tensor i j k := by
  decide

def ss2_rank5_F4_explicit : BilinearSchemeSS2 F4 5 where
  U := f4U5
  V := f4V5
  W := f4W5
  correct := brent_eqs_implies_correct f4U5 f4V5 f4W5 f4_explicit_brent_36

def ss2_rank5_F4 : BilinearSchemeSS2 F4 5 :=
  ss2_rank5_of_ne_zero_one F4.w (by intro h; exact F4.noConfusion h) (by intro h; exact F4.noConfusion h)

/-- Concrete `GF(8) = F_2[x]/(x^3 + x + 1)` via `Fin 8` (bit-encoded polynomials). -/
abbrev F8 := Fin 8

def f8Add (a b : F8) : F8 := ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by omega)⟩

def f8MulNat (a b : Nat) : Nat :=
  let p0 := if (b &&& 1) != 0 then a else 0
  let p1 := if (b &&& 2) != 0 then (a <<< 1) else 0
  let p2 := if (b &&& 4) != 0 then (a <<< 2) else 0
  let r0 := p0 ^^^ p1 ^^^ p2
  let r1 := if (r0 &&& 16) != 0 then r0 ^^^ 22 else r0
  if (r1 &&& 8) != 0 then r1 ^^^ 11 else r1

def f8Mul (a b : F8) : F8 :=
  ⟨f8MulNat a.val b.val % 8, Nat.mod_lt _ (by omega)⟩

def f8Inv (a : F8) : F8 :=
  match a.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨5, by omega⟩
  | 3 => ⟨6, by omega⟩
  | 4 => ⟨7, by omega⟩
  | 5 => ⟨2, by omega⟩
  | 6 => ⟨3, by omega⟩
  | _ => ⟨4, by omega⟩

instance : Field F8 where
  zero := ⟨0, by omega⟩
  one  := ⟨1, by omega⟩
  add  := f8Add
  neg  := fun x => x
  mul  := f8Mul
  inv  := f8Inv
  add_assoc      := by decide
  add_comm       := by decide
  zero_add       := by decide
  add_neg        := by decide
  mul_assoc      := by decide
  mul_comm       := by decide
  one_mul        := by decide
  left_distrib   := by decide
  mul_inv_cancel := by decide
  one_ne_zero    := by decide

theorem F8_char2 : (Field.one : F8) +ᶠ Field.one = Field.zero := by decide

theorem F8_no_cube_root : ∀ x : F8, x *ᶠ x +ᶠ x +ᶠ Field.one ≠ Field.zero := by decide

def ss2_rank5_F8 : BilinearSchemeSS2 F8 5 :=
  ss2_rank5_of_ne_zero_one (⟨2, by omega⟩ : F8) (by decide) (by decide)

/-! ## 11. Field-Isomorphism Transport for Every 2-Element Field (`|F| = 2 → R_F(ss_2) = 6`) -/

section Card2Transport

variable {F : Type} [Field F]

private noncomputable def toBool2 (x : F) : Bool := @ite _ (x = Field.zero) (Classical.propDecidable _) false true

private theorem toBool2_zero : toBool2 (Field.zero : F) = false := by
  unfold toBool2; simp only [ite_true]

private theorem toBool2_one : toBool2 (Field.one : F) = true := by
  unfold toBool2; simp only [Field.one_ne_zero, ite_false]

private theorem card2_one_add_one (h2 : ∀ x : F, x = Field.zero ∨ x = Field.one) :
    (Field.one : F) +ᶠ Field.one = Field.zero := by
  rcases h2 ((Field.one : F) +ᶠ Field.one) with h | h
  · exact h
  · exfalso
    have h1 : (Field.one : F) +ᶠ Field.one = Field.one +ᶠ Field.zero := by rw [h, add_zero_f]
    exact Field.one_ne_zero (add_left_cancel_f h1)

private theorem toBool2_add (h2 : ∀ x : F, x = Field.zero ∨ x = Field.one) (a b : F) :
    toBool2 (a +ᶠ b) = toBool2 a +ᶠ toBool2 b := by
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
  · rw [Field.zero_add, toBool2_zero]; rfl
  · rw [Field.zero_add, toBool2_zero, toBool2_one]; rfl
  · rw [add_zero_f, toBool2_zero, toBool2_one]; rfl
  · rw [card2_one_add_one h2, toBool2_zero, toBool2_one]; rfl

private theorem toBool2_mul (h2 : ∀ x : F, x = Field.zero ∨ x = Field.one) (a b : F) :
    toBool2 (a *ᶠ b) = toBool2 a *ᶠ toBool2 b := by
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
  · rw [zero_mul_f, toBool2_zero]; rfl
  · rw [zero_mul_f, toBool2_zero, toBool2_one]; rfl
  · rw [mul_zero_f, toBool2_zero, toBool2_one]; rfl
  · rw [Field.one_mul, toBool2_one]; rfl

private theorem toBool2_sumFin (h2 : ∀ x : F, x = Field.zero ∨ x = Field.one) :
    ∀ (n : Nat) (g : Fin n → F), toBool2 (sumFin n g) = sumFin n (fun i => toBool2 (g i))
  | 0, _ => toBool2_zero
  | n + 1, g => by
    simp only [sumFin]
    rw [toBool2_add h2, toBool2_sumFin h2 n (fun i => g i.castSucc)]

private def fromBool2 (b : Bool) : F := if b then Field.one else Field.zero

private theorem toBool2_fromBool2 (b : Bool) : toBool2 (fromBool2 b : F) = b := by
  cases b
  · exact toBool2_zero
  · exact toBool2_one

/-- Transport any rank-`R` bilinear scheme over a 2-element field `F` to `Bool` (`F_2`). -/
noncomputable def transport_scheme_card2 (h2 : ∀ x : F, x = Field.zero ∨ x = Field.one) {R : Nat}
    (S : BilinearSchemeSS2 F R) : BilinearSchemeSS2 Bool R where
  U := fun q i => toBool2 (S.U q i)
  V := fun q i => toBool2 (S.V q i)
  W := fun q t => toBool2 (S.W q t)
  correct := by
    intro A B t
    let AF : Sym2 F := fun i => fromBool2 (A i)
    let BF : Sym2 F := fun i => fromBool2 (B i)
    have hcor := congrArg toBool2 (S.correct AF BF t)
    have hlhs : toBool2 (ssMul AF BF t) = ssMul A B t := by
      match t with
      | ⟨0, _⟩ =>
        change toBool2 (AF ⟨0, by omega⟩ *ᶠ BF ⟨0, by omega⟩ +ᶠ AF ⟨1, by omega⟩ *ᶠ BF ⟨1, by omega⟩) = _
        rw [toBool2_add h2, toBool2_mul h2, toBool2_mul h2]
        dsimp only [AF, BF]; simp only [toBool2_fromBool2]; rfl
      | ⟨1, _⟩ =>
        change toBool2 (AF ⟨0, by omega⟩ *ᶠ BF ⟨1, by omega⟩ +ᶠ AF ⟨1, by omega⟩ *ᶠ BF ⟨2, by omega⟩) = _
        rw [toBool2_add h2, toBool2_mul h2, toBool2_mul h2]
        dsimp only [AF, BF]; simp only [toBool2_fromBool2]; rfl
      | ⟨2, _⟩ =>
        change toBool2 (AF ⟨1, by omega⟩ *ᶠ BF ⟨0, by omega⟩ +ᶠ AF ⟨2, by omega⟩ *ᶠ BF ⟨1, by omega⟩) = _
        rw [toBool2_add h2, toBool2_mul h2, toBool2_mul h2]
        dsimp only [AF, BF]; simp only [toBool2_fromBool2]; rfl
      | ⟨3, _⟩ =>
        change toBool2 (AF ⟨1, by omega⟩ *ᶠ BF ⟨1, by omega⟩ +ᶠ AF ⟨2, by omega⟩ *ᶠ BF ⟨2, by omega⟩) = _
        rw [toBool2_add h2, toBool2_mul h2, toBool2_mul h2]
        dsimp only [AF, BF]; simp only [toBool2_fromBool2]; rfl
    rw [hlhs, toBool2_sumFin h2] at hcor
    rw [hcor]; apply sumFin_ext; intro q
    rw [toBool2_mul h2, toBool2_mul h2]
    congr 1; congr 1
    · unfold dotN; rw [toBool2_sumFin h2]; apply sumFin_ext; intro i
      rw [toBool2_mul h2]; dsimp only [AF]; rw [toBool2_fromBool2]
    · unfold dotN; rw [toBool2_sumFin h2]; apply sumFin_ext; intro i
      rw [toBool2_mul h2]; dsimp only [BF]; rw [toBool2_fromBool2]

theorem ss2_rank_ge_6_of_card2 (h2 : ∀ x : F, x = Field.zero ∨ x = Field.one)
    {R : Nat} (S : BilinearSchemeSS2 F R) : 6 ≤ R :=
  ss2_rank_ge_6_F2 (transport_scheme_card2 h2 S)

end Card2Transport

/-! ## 12. Main Theorems: Exact Rank Over `F_4`, `F_8`, Char-2 Split, and Complete Classification -/

/-- **Main Theorem 1 (Exact Bilinear Rank `R_{F_4}(ss_2) = 5`):**
    Over the 4-element field `F_4` (with `1 + 1 = 0`), 5 scalar multiplications suffice AND are minimal. -/
theorem ss2_exact_rank_F4 :
    Nonempty (BilinearSchemeSS2 F4 5) ∧ ∀ r : Nat, r < 5 → ¬ Nonempty (BilinearSchemeSS2 F4 r) :=
  ss2_exact_rank_of_ne_zero_one ⟨F4.w, by intro h; exact F4.noConfusion h, by intro h; exact F4.noConfusion h⟩

/-- **Main Theorem 2 (Exact Bilinear Rank `R_{F_8}(ss_2) = 5` without Cube Roots of Unity):** -/
theorem ss2_exact_rank_F8 :
    Nonempty (BilinearSchemeSS2 F8 5) ∧ ∀ r : Nat, r < 5 → ¬ Nonempty (BilinearSchemeSS2 F8 r) :=
  ss2_exact_rank_of_ne_zero_one ⟨⟨2, by omega⟩, by decide, by decide⟩

/-- **Main Theorem 3 (Same-Characteristic-2 Cardinality Split `R_{F_2}(ss_2) = 6 > 5 = R_{F_4}(ss_2)`):**
    Both `F_2` and `F_4` satisfy `1 + 1 = 0`, yet `ss_2` drops from rank 6 over `F_2` to rank 5 over `F_4`. -/
theorem ss2_char2_cardinality_split :
    ((Field.one : Bool) +ᶠ Field.one = Field.zero ∧ (Field.one : F4) +ᶠ Field.one = Field.zero) ∧
    (Nonempty (BilinearSchemeSS2 F4 5) ∧ ∀ r : Nat, r < 5 → ¬ Nonempty (BilinearSchemeSS2 F4 r)) ∧
    (Nonempty (BilinearSchemeSS2 Bool 6) ∧ ∀ r : Nat, r < 6 → ¬ Nonempty (BilinearSchemeSS2 Bool r)) :=
  ⟨⟨rfl, rfl⟩, ss2_exact_rank_F4,
   ⟨⟨ss2_rank6_universal⟩, fun r hr ⟨S⟩ => by have h := ss2_rank_ge_6_F2 S; omega⟩⟩

/-- **Main Theorem 4 (Complete Field-Cardinality Classification Over EVERY Field `F`):**
    For EVERY field `F` of arbitrary characteristic:
    - If `|F| ≥ 3` (`∃ α, α ≠ 0 ∧ α ≠ 1`), then `R_F(ss_2) = 5`.
    - If `|F| = 2` (`∀ x, x = 0 ∨ x = 1`), then `R_F(ss_2) = 6`. -/
theorem ss2_complete_field_classification {F : Type} [Field F] :
    ((∃ α : F, α ≠ Field.zero ∧ α ≠ Field.one) →
      Nonempty (BilinearSchemeSS2 F 5) ∧ ∀ r : Nat, r < 5 → ¬ Nonempty (BilinearSchemeSS2 F r)) ∧
    ((∀ x : F, x = Field.zero ∨ x = Field.one) →
      Nonempty (BilinearSchemeSS2 F 6) ∧ ∀ r : Nat, r < 6 → ¬ Nonempty (BilinearSchemeSS2 F r)) :=
  ⟨ss2_exact_rank_of_ne_zero_one,
   fun h2 => ⟨⟨ss2_rank6_universal⟩, fun r hr ⟨S⟩ => by have h := ss2_rank_ge_6_of_card2 h2 S; omega⟩⟩

/-! ## 13. Broken-Model Negative Controls (6/6 Refuted by Lean 4.36.0 Kernel) -/

theorem neg_ctrl_F4_no_rank4 : ¬ Nonempty (BilinearSchemeSS2 F4 4) := ss2_no_rank_4

theorem neg_ctrl_F2_no_rank5 : ¬ Nonempty (BilinearSchemeSS2 Bool 5) := ss2_no_rank_5_F2

theorem neg_ctrl_F4_char2 : (Field.one : F4) +ᶠ Field.one = Field.zero := rfl

theorem neg_ctrl_F8_no_cube_root : ∀ x : F8, x *ᶠ x +ᶠ x +ᶠ Field.one ≠ Field.zero := F8_no_cube_root

theorem neg_ctrl_F4_drop_term_fails :
    let A := mkSym2 F4.z0 F4.z1 F4.z0
    let B := mkSym2 F4.z0 F4.z0 F4.z1
    ssMul A B ⟨1, by omega⟩ ≠
      sumFin 4 (fun q => (dotN (f4U5 ⟨q.val, by omega⟩) A *ᶠ dotN (f4V5 ⟨q.val, by omega⟩) B) *ᶠ
        f4W5 ⟨q.val, by omega⟩ ⟨1, by omega⟩) := by
  decide

theorem neg_ctrl_F4_tamper_W_fails :
    let A := mkSym2 F4.z1 F4.z0 F4.z0
    let B := mkSym2 F4.z1 F4.z0 F4.z0
    let badW : Fin 5 → M2 F4 := fun q => if q.val = 0 then mkM2 .z0 .z0 .z0 .z0 else f4W5 q
    ssMul A B ⟨0, by omega⟩ ≠
      sumFin 5 (fun q => (dotN (f4U5 q) A *ᶠ dotN (f4V5 q) B) *ᶠ badW q ⟨0, by omega⟩) := by
  decide

#print axioms ss2_rank5_of_ne_zero_one
#print axioms brent_eqs_implies_correct
#print axioms ss2_rank5_F4_explicit
#print axioms ss2_rank5_F4
#print axioms ss2_rank5_F8
#print axioms F4_char2
#print axioms F8_char2
#print axioms F8_no_cube_root
#print axioms ss2_no_rank_4
#print axioms ss2_rank_ge_5
#print axioms ss2_rank_ge_6_of_card2
#print axioms ss2_exact_rank_of_ne_zero_one
#print axioms ss2_exact_rank_F4
#print axioms ss2_exact_rank_F8
#print axioms ss2_char2_cardinality_split
#print axioms ss2_complete_field_classification
#print axioms neg_ctrl_F4_no_rank4
#print axioms neg_ctrl_F2_no_rank5
#print axioms neg_ctrl_F4_char2
#print axioms neg_ctrl_F8_no_cube_root
#print axioms neg_ctrl_F4_drop_term_fails
#print axioms neg_ctrl_F4_tamper_W_fails

end SS2F4Rank5CardinalityDichotomy
