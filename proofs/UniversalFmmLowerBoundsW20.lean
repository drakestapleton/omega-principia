/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Author: M. Drake Stapleton (ORCID 0009-0002-6890-7111)
  Standalone Prestige Wave 20:
  Universal Rectangular Matrix Multiplication Bilinear Tensor Rank Theory
  Over an Arbitrary Field in Zero-Dependency Lean 4.36.0 Core
  (Zero Mathlib, Zero `sorry`, Zero `native_decide`):

    1. Exact S_3 Cyclic & Transpose Duality:
         R_F(<m, n, p>) = R_F(<n, p, m>) = R_F(<p, m, n>) = R_F(<p, n, m>)
    2. Exact Kronecker Submultiplicativity:
         R_F(<m1*m2, n1*n2, p1*p2>) ≤ R_F(<m1, n1, p1>) * R_F(<m2, n2, p2>)
    3. Exact Row-Elimination Substitution Theorem:
         ∀ m n p R, p ≥ 1 → BilinearSchemeFMM F (m + 1) n p R →
           n ≤ R ∧ Nonempty (BilinearSchemeFMM F m n p (R - n))
    4. Exact Rank of <1, n, p>:
         ∀ n p ≥ 1, R_F(<1, n, p>) = n * p
    5. Universal Brockett–Dobkin Lower Bound (All m, n, p ≥ 1, Arbitrary Field F):
         R_F(<m, n, p>) ≥ max(m*n + n*p - n, m*n + m*p - m, m*p + n*p - p)
    6. Universal Square Quadratic Lower Bound (All n ≥ 1, Arbitrary Field F):
         R_F(<n, n, n>) ≥ 2 * n^2 - n
-/

namespace UniversalFmmW20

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

section FieldTheory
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

/-! ## 2. Finite Sums, `skipIdx`, and Rectangular Matrix Schemes `<m, n, p>` -/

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

theorem sumFin_neg (n : Nat) (f : Fin n → F) :
    sumFin n (fun i => -ᶠ(f i)) = -ᶠ(sumFin n f) := by
  induction n with
  | zero => simp only [sumFin, neg_zero_f]
  | succ k ih => simp only [sumFin, ih, neg_add_distrib]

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

theorem sumFin_single (n : Nat) (k : Fin n) (v : F) :
    sumFin n (fun i => if i = k then v else Field.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    rw [sumFin]
    by_cases hlast : k = Fin.last m
    · subst hlast
      have h0 : sumFin m (fun i : Fin m => if i.castSucc = Fin.last m then v else Field.zero) = Field.zero := by
        rw [sumFin_ext _ (fun _ => Field.zero) (fun i => by
          have hne : i.castSucc ≠ Fin.last m := fun h => by
            have hv := congrArg Fin.val h; rw [Fin.val_castSucc, Fin.val_last] at hv; have := i.isLt; omega
          simp only [hne, ite_false]), sumFin_zero]
      rw [h0, Field.zero_add]; simp only [ite_true]
    · have hk : k.val < m := by have := k.isLt; have : k.val ≠ m := fun h => hlast (Fin.ext h); omega
      let k' : Fin m := ⟨k.val, hk⟩
      have hne_l : Fin.last m ≠ k := Ne.symm hlast
      simp only [hne_l, ite_false, add_zero_f]
      have hcast : ∀ i : Fin m, (if i.castSucc = k then v else Field.zero) = (if i = k' then v else Field.zero) := by
        intro i; by_cases hi : i = k'
        · subst hi
          have hc : k'.castSucc = k := Fin.ext rfl
          simp only [hc, ite_true]
        · have hc : i.castSucc ≠ k := fun h => hi (Fin.ext (by have := congrArg Fin.val h; exact this))
          simp only [hi, hc, ite_false]
      rw [sumFin_ext _ _ hcast, ih k']

def skipIdx {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < p.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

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

theorem sumFin_prod (a b : Nat) (f : Fin (a * b) → F) :
    sumFin (a * b) f = sumFin a (fun i => sumFin b (fun j =>
      f ⟨i.val * b + j.val, by
        have hi := i.isLt; have hj := j.isLt
        calc i.val * b + j.val < i.val * b + b := Nat.add_lt_add_left hj _
          _ = (i.val + 1) * b := by rw [Nat.succ_mul]
          _ ≤ a * b := Nat.mul_le_mul_right b hi⟩)) := by
  have hcast : ∀ (n1 n2 : Nat) (h : n1 = n2) (g : Fin n1 → F),
      sumFin n1 g = sumFin n2 (fun i => g ⟨i.val, h ▸ i.isLt⟩) := by
    intro n1 n2 h; subst h; intro g; rfl
  induction a with
  | zero => rw [hcast (0 * b) 0 (Nat.zero_mul b) f]; rfl
  | succ k ih =>
    have hmul : (k + 1) * b = k * b + b := Nat.succ_mul k b
    have hsplit : ∀ (N M : Nat) (g : Fin (N + M) → F),
        sumFin (N + M) g = sumFin N (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N M)⟩) +ᶠ
                           sumFin M (fun j => g ⟨N + j.val, Nat.add_lt_add_left j.isLt N⟩) := by
      intro N M; induction M with
      | zero => intro g; simp only [Nat.add_zero, sumFin, add_zero_f]; apply sumFin_ext; intro i; rfl
      | succ r ihr =>
        intro g
        change sumFin ((N + r) + 1) g = _
        rw [sumFin, ihr (fun i => g i.castSucc), sumFin, Field.add_assoc]; rfl
    rw [hcast ((k + 1) * b) (k * b + b) hmul f, hsplit (k * b) b,
        ih (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by rw [hmul]; exact Nat.le_add_right _ _)⟩), sumFin]
    congr 1

def dotMat {m n : Nat} (U A : Fin m → Fin n → F) : F :=
  sumFin m (fun i => sumFin n (fun j => U i j *ᶠ A i j))

def matMul {m n p : Nat} (A : Fin m → Fin n → F) (B : Fin n → Fin p → F) (i : Fin m) (k : Fin p) : F :=
  sumFin n (fun j => A i j *ᶠ B j k)

/-- Exact bilinear scheme of rank `R` for `<m, n, p>` over an arbitrary field `F`. -/
structure BilinearSchemeFMM (F : Type) [Field F] (m n p R : Nat) where
  U : Fin R → Fin m → Fin n → F
  V : Fin R → Fin n → Fin p → F
  W : Fin R → Fin m → Fin p → F
  correct : ∀ (A : Fin m → Fin n → F) (B : Fin n → Fin p → F) (i : Fin m) (k : Fin p),
    matMul A B i k = sumFin R (fun q => (dotMat (U q) A *ᶠ dotMat (V q) B) *ᶠ W q i k)

/-! ## 3. Exact Brent Tensor Characterization & `S_3` Cyclic + Transpose Duality -/

def deltaF {n : Nat} (a b : Fin n) : F := if a = b then Field.one else Field.zero

def unitMat {m n : Nat} (i0 : Fin m) (j0 : Fin n) : Fin m → Fin n → F :=
  fun i j => if i = i0 then if j = j0 then Field.one else Field.zero else Field.zero

theorem dotMat_unitMat {m n : Nat} (U : Fin m → Fin n → F) (i0 : Fin m) (j0 : Fin n) :
    dotMat U (unitMat i0 j0) = U i0 j0 := by
  unfold dotMat unitMat
  have hrow : ∀ i : Fin m, sumFin n (fun j => U i j *ᶠ (if i = i0 then if j = j0 then Field.one else Field.zero else Field.zero)) =
      if i = i0 then U i0 j0 else Field.zero := by
    intro i; by_cases hi : i = i0
    · subst hi; simp only [ite_true]
      have hcol : ∀ j : Fin n, U i j *ᶠ (if j = j0 then Field.one else Field.zero) =
          if j = j0 then U i j0 else Field.zero := by
        intro j; by_cases hj : j = j0
        · subst hj; simp only [ite_true, mul_one_f]
        · simp only [hj, ite_false, mul_zero_f]
      rw [sumFin_ext _ _ hcol, sumFin_single]
    · simp only [hi, ite_false, mul_zero_f, sumFin_zero]
  rw [sumFin_ext _ _ hrow, sumFin_single]

/-- **Theorem 1 (Exact Brent Equations Equivalence):**
    A scheme `S : BilinearSchemeFMM F m n p R` satisfies the exact Brent tensor identity! -/
theorem fmm_brent_equations {m n p R : Nat} (S : BilinearSchemeFMM F m n p R)
    (i1 : Fin m) (j1 : Fin n) (j2 : Fin n) (k1 : Fin p) (i2 : Fin m) (k2 : Fin p) :
    sumFin R (fun q => (S.U q i1 j1 *ᶠ S.V q j2 k1) *ᶠ S.W q i2 k2) =
    (deltaF i1 i2 *ᶠ deltaF j1 j2) *ᶠ deltaF k1 k2 := by
  have h := (S.correct (unitMat i1 j1) (unitMat j2 k1) i2 k2).symm
  rw [sumFin_ext _ (fun q => (S.U q i1 j1 *ᶠ S.V q j2 k1) *ᶠ S.W q i2 k2)
        (fun q => by rw [dotMat_unitMat, dotMat_unitMat])] at h
  rw [h]; unfold matMul unitMat deltaF
  by_cases hi : i2 = i1
  · subst hi; simp only [ite_true]
    have hsum : sumFin n (fun j => (if j = j1 then (Field.one : F) else Field.zero) *ᶠ
        (if j = j2 then if k2 = k1 then Field.one else Field.zero else Field.zero)) =
        (if j1 = j2 then Field.one else Field.zero) *ᶠ (if k1 = k2 then Field.one else Field.zero) := by
      have hterm : ∀ j : Fin n, (if j = j1 then (Field.one : F) else Field.zero) *ᶠ
          (if j = j2 then if k2 = k1 then Field.one else Field.zero else Field.zero) =
          if j = j1 then (if j1 = j2 then Field.one else Field.zero) *ᶠ (if k1 = k2 then Field.one else Field.zero) else Field.zero := by
        intro j; by_cases hj1 : j = j1
        · subst hj1; simp only [ite_true, Field.one_mul]
          by_cases hj2 : j = j2
          · subst hj2; simp only [ite_true, Field.one_mul]
            by_cases hk : k1 = k2
            · subst hk; simp only [ite_true]
            · simp only [hk, Ne.symm hk, ite_false]
          · simp only [hj2, ite_false, zero_mul_f]
        · simp only [hj1, ite_false, zero_mul_f]
      rw [sumFin_ext _ _ hterm, sumFin_single]
    rw [hsum, Field.one_mul]
  · simp only [hi, Ne.symm hi, ite_false, zero_mul_f, sumFin_zero]

/-- Reconstruct a `BilinearSchemeFMM` from exact Brent tensor equations. -/
def fmm_of_brent {m n p R : Nat}
    (U : Fin R → Fin m → Fin n → F)
    (V : Fin R → Fin n → Fin p → F)
    (W : Fin R → Fin m → Fin p → F)
    (hbrent : ∀ (i1 : Fin m) (j1 j2 : Fin n) (k1 : Fin p) (i2 : Fin m) (k2 : Fin p),
      sumFin R (fun q => (U q i1 j1 *ᶠ V q j2 k1) *ᶠ W q i2 k2) =
      (deltaF i1 i2 *ᶠ deltaF j1 j2) *ᶠ deltaF k1 k2) :
    BilinearSchemeFMM F m n p R where
  U := U
  V := V
  W := W
  correct := by
    intro A B i2 k2
    have h1 : sumFin R (fun q => (dotMat (U q) A *ᶠ dotMat (V q) B) *ᶠ W q i2 k2) =
        sumFin m (fun i1 => sumFin n (fun j1 => sumFin n (fun j2 => sumFin p (fun k1 =>
          (A i1 j1 *ᶠ B j2 k1) *ᶠ sumFin R (fun q => (U q i1 j1 *ᶠ V q j2 k1) *ᶠ W q i2 k2))))) := by
      have hexp : ∀ q : Fin R, (dotMat (U q) A *ᶠ dotMat (V q) B) *ᶠ W q i2 k2 =
          sumFin m (fun i1 => sumFin n (fun j1 => sumFin n (fun j2 => sumFin p (fun k1 =>
            (A i1 j1 *ᶠ B j2 k1) *ᶠ ((U q i1 j1 *ᶠ V q j2 k1) *ᶠ W q i2 k2))))) := by
        intro q; unfold dotMat
        rw [sumFin_mul_right, sumFin_mul_right]; apply sumFin_ext; intro i1
        rw [sumFin_mul_right, sumFin_mul_right]; apply sumFin_ext; intro j1
        rw [Field.mul_assoc, sumFin_mul_right, sumFin_mul_left]; apply sumFin_ext; intro j2
        rw [sumFin_mul_right, sumFin_mul_left]; apply sumFin_ext; intro k1
        -- Rearrange `((U*A)*(V*B))*W = (A*B)*((U*V)*W)`
        rw [Field.mul_comm (U q i1 j1) (A i1 j1), Field.mul_comm (V q j2 k1) (B j2 k1)]
        rw [Field.mul_assoc (A i1 j1), Field.mul_assoc (A i1 j1)]
        rw [Field.mul_assoc (B j2 k1), ← Field.mul_assoc (U q i1 j1) (B j2 k1),
            Field.mul_comm (U q i1 j1) (B j2 k1), Field.mul_assoc (B j2 k1), ← Field.mul_assoc (U q i1 j1)]
      rw [sumFin_ext _ _ hexp, sumFin_comm]
      apply sumFin_ext; intro i1; rw [sumFin_comm]
      apply sumFin_ext; intro j1; rw [sumFin_comm]
      apply sumFin_ext; intro j2; rw [sumFin_comm]
      apply sumFin_ext; intro k1; rw [← sumFin_mul_left]
    rw [h1]
    have h2 : sumFin m (fun i1 => sumFin n (fun j1 => sumFin n (fun j2 => sumFin p (fun k1 =>
        (A i1 j1 *ᶠ B j2 k1) *ᶠ ((deltaF i1 i2 *ᶠ deltaF j1 j2) *ᶠ deltaF k1 k2))))) = matMul A B i2 k2 := by
      have hi_step : ∀ i1 : Fin m, sumFin n (fun j1 => sumFin n (fun j2 => sumFin p (fun k1 =>
          (A i1 j1 *ᶠ B j2 k1) *ᶠ ((deltaF i1 i2 *ᶠ deltaF j1 j2) *ᶠ deltaF k1 k2)))) =
          if i1 = i2 then matMul A B i2 k2 else Field.zero := by
        intro i1; by_cases hi : i1 = i2
        · subst hi; simp only [ite_true, deltaF, Field.one_mul]
          unfold matMul; apply sumFin_ext; intro j1
          have hj_step : ∀ j2 : Fin n, sumFin p (fun k1 =>
              (A i1 j1 *ᶠ B j2 k1) *ᶠ ((if j1 = j2 then Field.one else Field.zero) *ᶠ
                (if k1 = k2 then Field.one else Field.zero))) =
              if j2 = j1 then A i1 j1 *ᶠ B j1 k2 else Field.zero := by
            intro j2; by_cases hj : j2 = j1
            · subst hj; simp only [ite_true, Field.one_mul]
              rw [sumFin_ext _ (fun k1 => if k1 = k2 then A i1 j2 *ᶠ B j2 k2 else Field.zero) (fun k1 => by
                by_cases hk : k1 = k2
                · subst hk; simp only [ite_true, mul_one_f]
                · simp only [hk, ite_false, mul_zero_f]), sumFin_single]
            · simp only [hj, Ne.symm hj, ite_false, zero_mul_f, mul_zero_f, sumFin_zero]
          rw [sumFin_ext _ _ hj_step, sumFin_single]
        · simp only [hi, ite_false, deltaF, zero_mul_f, mul_zero_f, sumFin_zero]
      rw [sumFin_ext _ _ hi_step, sumFin_single]
    rw [← h2]; apply sumFin_ext; intro i1; apply sumFin_ext; intro j1; apply sumFin_ext; intro j2; apply sumFin_ext; intro k1
    rw [hbrent i1 j1 j2 k1 i2 k2]

/-- **Theorem 2 (Exact Cyclic Duality `<m, n, p> → <n, p, m>` Over Every Field `F`):** -/
def fmm_cyclic_duality {m n p R : Nat} (S : BilinearSchemeFMM F m n p R) :
    BilinearSchemeFMM F n p m R :=
  fmm_of_brent
    (fun q j k => S.V q j k)
    (fun q k i => S.W q i k)
    (fun q j i => S.U q i j)
    (fun j1 k1 k2 i1 j2 i2 => by
      have hb := fmm_brent_equations S i2 j2 j1 k1 i1 k2
      have hcomm : sumFin R (fun q => (S.V q j1 k1 *ᶠ S.W q i1 k2) *ᶠ S.U q i2 j2) =
                   sumFin R (fun q => (S.U q i2 j2 *ᶠ S.V q j1 k1) *ᶠ S.W q i1 k2) := by
        apply sumFin_ext; intro q
        rw [Field.mul_comm _ (S.U q i2 j2), ← Field.mul_assoc]
      rw [hcomm, hb]; unfold deltaF
      by_cases hj : j1 = j2
      · subst hj; by_cases hk : k1 = k2
        · subst hk; by_cases hi : i1 = i2
          · subst hi; simp only [ite_true, Field.one_mul]
          · simp only [hi, Ne.symm hi, ite_true, ite_false, Field.one_mul, mul_zero_f, zero_mul_f]
        · simp only [hk, ite_true, ite_false, mul_zero_f, zero_mul_f]
      · simp only [hj, Ne.symm hj, ite_false, zero_mul_f, mul_zero_f])

/-- **Theorem 3 (Exact Transpose Duality `<m, n, p> → <p, n, m>` Over Every Field `F`):** -/
def fmm_transpose_duality {m n p R : Nat} (S : BilinearSchemeFMM F m n p R) :
    BilinearSchemeFMM F p n m R :=
  fmm_of_brent
    (fun q k j => S.V q j k)
    (fun q j i => S.U q i j)
    (fun q k i => S.W q i k)
    (fun k1 j1 j2 i1 k2 i2 => by
      have hb := fmm_brent_equations S i1 j2 j1 k1 i2 k2
      have hcomm : sumFin R (fun q => (S.V q j1 k1 *ᶠ S.U q i1 j2) *ᶠ S.W q i2 k2) =
                   sumFin R (fun q => (S.U q i1 j2 *ᶠ S.V q j1 k1) *ᶠ S.W q i2 k2) := by
        apply sumFin_ext; intro q; rw [Field.mul_comm (S.V q j1 k1)]
      rw [hcomm, hb]; unfold deltaF
      by_cases hj : j1 = j2
      · subst hj; by_cases hk : k1 = k2
        · subst hk; by_cases hi : i1 = i2
          · subst hi; simp only [ite_true, Field.one_mul]
          · simp only [hi, ite_true, ite_false, Field.one_mul, mul_zero_f, zero_mul_f]
        · simp only [hk, ite_true, ite_false, mul_zero_f, zero_mul_f]
      · simp only [hj, Ne.symm hj, ite_false, zero_mul_f, mul_zero_f])

/-! ## 4. Exact Naive Upper Bound & Kronecker Submultiplicativity -/

/-- **Theorem 4 (Naive Upper Bound `R_F(<m, n, p>) ≤ m * n * p`):** -/
def fmm_naive_upper (m n p : Nat) : BilinearSchemeFMM F m n p (m * n * p) :=
  fmm_of_brent
    (fun q i j =>
      if hm : 0 < m ∧ 0 < n ∧ 0 < p then
        let i0 := q.val / (n * p)
        let j0 := (q.val % (n * p)) / p
        if i.val = i0 ∧ j.val = j0 then Field.one else Field.zero
      else Field.zero)
    (fun q j k =>
      if hm : 0 < m ∧ 0 < n ∧ 0 < p then
        let j0 := (q.val % (n * p)) / p
        let k0 := q.val % p
        if j.val = j0 ∧ k.val = k0 then Field.one else Field.zero
      else Field.zero)
    (fun q i k =>
      if hm : 0 < m ∧ 0 < n ∧ 0 < p then
        let i0 := q.val / (n * p)
        let k0 := q.val % p
        if i.val = i0 ∧ k.val = k0 then Field.one else Field.zero
      else Field.zero)
    (fun i1 j1 j2 k1 i2 k2 => by
      have hm : 0 < m ∧ 0 < n ∧ 0 < p := ⟨Nat.zero_lt_of_lt i1.isLt, Nat.zero_lt_of_lt j1.isLt, Nat.zero_lt_of_lt k1.isLt⟩
      have hq_lt : (i1.val * n + j1.val) * p + k1.val < m * n * p := by
        have h1 : i1.val * n + j1.val < m * n := by
          calc i1.val * n + j1.val < i1.val * n + n := Nat.add_lt_add_left j1.isLt _
            _ = (i1.val + 1) * n := by rw [Nat.succ_mul]
            _ ≤ m * n := Nat.mul_le_mul_right n i1.isLt
        calc (i1.val * n + j1.val) * p + k1.val < (i1.val * n + j1.val) * p + p := Nat.add_lt_add_left k1.isLt _
          _ = (i1.val * n + j1.val + 1) * p := by rw [Nat.succ_mul]
          _ ≤ m * n * p := Nat.mul_le_mul_right p h1
      let q0 : Fin (m * n * p) := ⟨(i1.val * n + j1.val) * p + k1.val, hq_lt⟩
      have hterm : ∀ q : Fin (m * n * p),
          ((if hm' : 0 < m ∧ 0 < n ∧ 0 < p then if i1.val = q.val / (n * p) ∧ j1.val = (q.val % (n * p)) / p then (Field.one : F) else Field.zero else Field.zero) *ᶠ
           (if hm' : 0 < m ∧ 0 < n ∧ 0 < p then if j2.val = (q.val % (n * p)) / p ∧ k1.val = q.val % p then Field.one else Field.zero else Field.zero)) *ᶠ
          (if hm' : 0 < m ∧ 0 < n ∧ 0 < p then if i2.val = q.val / (n * p) ∧ k2.val = q.val % p then Field.one else Field.zero else Field.zero) =
          if q = q0 then (deltaF i1 i2 *ᶠ deltaF j1 j2) *ᶠ deltaF k1 k2 else Field.zero := by
        intro q; simp only [hm, and_self, dite_true]
        have hnp_pos : 0 < n * p := Nat.mul_pos hm.2.1 hm.2.2
        have hdiv : q.val = (q.val / (n * p)) * (n * p) + ((q.val % (n * p)) / p) * p + q.val % p := by
          have h1 := Nat.div_add_mod q.val (n * p)
          have h2 := Nat.div_add_mod (q.val % (n * p)) p
          have h3 : (q.val % (n * p)) % p = q.val % p := by
            rw [Nat.mod_mod_of_dvd q.val (Nat.dvd_mul_left p n)]
          rw [h3] at h2
          rw [Nat.mul_comm (n * p)] at h1
          rw [Nat.mul_comm p] at h2
          omega
        by_cases hqq0 : q = q0
        · subst hqq0; simp only [ite_true]
          have hq0_eq : q0.val = i1.val * (n * p) + j1.val * p + k1.val := by
            dsimp only [q0]; rw [Nat.add_mul, Nat.mul_assoc]
          have hjp_lt : j1.val * p + k1.val < n * p := by
            calc j1.val * p + k1.val < j1.val * p + p := Nat.add_lt_add_left k1.isLt _
              _ = (j1.val + 1) * p := by rw [Nat.succ_mul]
              _ ≤ n * p := Nat.mul_le_mul_right p j1.isLt
          have hq_i : q0.val / (n * p) = i1.val := by
            rw [hq0_eq, Nat.add_assoc, Nat.mul_comm i1.val (n * p), Nat.mul_add_div hnp_pos, Nat.div_eq_of_lt hjp_lt, Nat.add_zero]
          have hq_mod : q0.val % (n * p) = j1.val * p + k1.val := by
            rw [hq0_eq, Nat.add_assoc, Nat.mul_comm i1.val (n * p), Nat.mul_add_mod, Nat.mod_eq_of_lt hjp_lt]
          have hq_j : (q0.val % (n * p)) / p = j1.val := by
            rw [hq_mod, Nat.mul_comm j1.val p, Nat.mul_add_div hm.2.2, Nat.div_eq_of_lt k1.isLt, Nat.add_zero]
          have hq_k : q0.val % p = k1.val := by
            have : q0.val % p = (q0.val % (n * p)) % p := (Nat.mod_mod_of_dvd q0.val (Nat.dvd_mul_left p n)).symm
            rw [this, hq_mod, Nat.mul_comm j1.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt k1.isLt]
          rw [hq_i, hq_j, hq_k]; unfold deltaF
          by_cases hi : i1 = i2 <;> by_cases hj : j1 = j2 <;> by_cases hk : k1 = k2
          · subst hi; subst hj; subst hk; simp only [and_self, ite_true, Field.one_mul]
          · subst hi; subst hj
            have hkv : k2.val ≠ k1.val := fun h => hk (Fin.ext h.symm)
            simp only [hk, hkv, and_false, ite_true, ite_false, Field.one_mul, mul_zero_f]
          · subst hi; subst hk
            have hjv : j2.val ≠ j1.val := fun h => hj (Fin.ext h.symm)
            simp only [hj, hjv, false_and, ite_true, ite_false, mul_zero_f, zero_mul_f]
          · subst hi
            have hjv : j2.val ≠ j1.val := fun h => hj (Fin.ext h.symm)
            simp only [hj, hjv, false_and, ite_true, ite_false, mul_zero_f, zero_mul_f]
          · subst hj; subst hk
            have hiv : i2.val ≠ i1.val := fun h => hi (Fin.ext h.symm)
            simp only [hi, hiv, false_and, ite_true, ite_false, mul_zero_f, zero_mul_f]
          · subst hj
            have hiv : i2.val ≠ i1.val := fun h => hi (Fin.ext h.symm)
            simp only [hi, hiv, false_and, ite_true, ite_false, mul_zero_f, zero_mul_f]
          · subst hk
            have hiv : i2.val ≠ i1.val := fun h => hi (Fin.ext h.symm)
            simp only [hi, hiv, false_and, ite_true, ite_false, mul_zero_f, zero_mul_f]
          · have hiv : i2.val ≠ i1.val := fun h => hi (Fin.ext h.symm)
            simp only [hi, hiv, false_and, ite_false, mul_zero_f, zero_mul_f]
        · simp only [hqq0, ite_false]
          by_cases hmatch : (i1.val = q.val / (n * p) ∧ j1.val = (q.val % (n * p)) / p) ∧
                            (j2.val = (q.val % (n * p)) / p ∧ k1.val = q.val % p)
          · exfalso; apply hqq0; apply Fin.ext
            dsimp only [q0]; rw [Nat.add_mul, Nat.mul_assoc i1.val n p, hmatch.1.1, hmatch.1.2, hmatch.2.2]; exact hdiv
          · by_cases h1 : i1.val = q.val / (n * p) ∧ j1.val = (q.val % (n * p)) / p
            · have h2 : ¬ (j2.val = (q.val % (n * p)) / p ∧ k1.val = q.val % p) := fun h2 => hmatch ⟨h1, h2⟩
              simp only [h1, h2, ite_false, mul_zero_f, zero_mul_f]
            · simp only [h1, ite_false, zero_mul_f]
      rw [sumFin_ext _ _ hterm, sumFin_single])

def divFin {A B : Nat} (x : Fin (A * B)) : Fin A :=
  ⟨x.val / B, Nat.div_lt_of_lt_mul (Nat.mul_comm A B ▸ x.isLt)⟩

def modFin {A B : Nat} (hB : 0 < B) (x : Fin (A * B)) : Fin B :=
  ⟨x.val % B, Nat.mod_lt _ hB⟩

/-- **Theorem 5 (Exact Kronecker Submultiplicativity `R_F(<m1*m2, n1*n2, p1*p2>) ≤ R1 * R2`):** -/
def fmm_kronecker_product {m1 n1 p1 R1 m2 n2 p2 R2 : Nat}
    (S1 : BilinearSchemeFMM F m1 n1 p1 R1) (S2 : BilinearSchemeFMM F m2 n2 p2 R2) :
    BilinearSchemeFMM F (m1 * m2) (n1 * n2) (p1 * p2) (R1 * R2) :=
  fmm_of_brent
    (fun q i j =>
      if h : 0 < m2 ∧ 0 < n2 ∧ 0 < p2 ∧ 0 < R2 then
        S1.U (divFin q) (divFin i) (divFin j) *ᶠ S2.U (modFin h.2.2.2 q) (modFin h.1 i) (modFin h.2.1 j)
      else Field.zero)
    (fun q j k =>
      if h : 0 < m2 ∧ 0 < n2 ∧ 0 < p2 ∧ 0 < R2 then
        S1.V (divFin q) (divFin j) (divFin k) *ᶠ S2.V (modFin h.2.2.2 q) (modFin h.2.1 j) (modFin h.2.2.1 k)
      else Field.zero)
    (fun q i k =>
      if h : 0 < m2 ∧ 0 < n2 ∧ 0 < p2 ∧ 0 < R2 then
        S1.W (divFin q) (divFin i) (divFin k) *ᶠ S2.W (modFin h.2.2.2 q) (modFin h.1 i) (modFin h.2.2.1 k)
      else Field.zero)
    (fun i1 j1 j2 k1 i2 k2 => by
      have hm2 : 0 < m2 := Nat.pos_of_ne_zero (fun h0 => by subst h0; have := i1.isLt; simp only [Nat.mul_zero] at this; omega)
      have hn2 : 0 < n2 := Nat.pos_of_ne_zero (fun h0 => by subst h0; have := j1.isLt; simp only [Nat.mul_zero] at this; omega)
      have hp2 : 0 < p2 := Nat.pos_of_ne_zero (fun h0 => by subst h0; have := k1.isLt; simp only [Nat.mul_zero] at this; omega)
      have hR2 : 0 < R2 := by
        apply Classical.byContradiction; intro h0
        have hR20 : R2 = 0 := by omega
        subst hR20
        have hb := fmm_brent_equations S2 ⟨0, hm2⟩ ⟨0, hn2⟩ ⟨0, hn2⟩ ⟨0, hp2⟩ ⟨0, hm2⟩ ⟨0, hp2⟩
        change Field.zero = (Field.one *ᶠ Field.one) *ᶠ Field.one at hb
        rw [Field.one_mul, Field.one_mul] at hb; exact Field.one_ne_zero hb.symm
      have hpos : 0 < m2 ∧ 0 < n2 ∧ 0 < p2 ∧ 0 < R2 := ⟨hm2, hn2, hp2, hR2⟩
      rw [sumFin_prod R1 R2]
      have hinner : ∀ (q1 : Fin R1) (q2 : Fin R2) (hq : q1.val * R2 + q2.val < R1 * R2),
          divFin (⟨q1.val * R2 + q2.val, hq⟩ : Fin (R1 * R2)) = q1 ∧
          modFin hR2 (⟨q1.val * R2 + q2.val, hq⟩ : Fin (R1 * R2)) = q2 := fun q1 q2 hq =>
        ⟨Fin.ext (by dsimp only [divFin]; rw [Nat.mul_comm q1.val R2, Nat.mul_add_div hR2, Nat.div_eq_of_lt q2.isLt, Nat.add_zero]),
         Fin.ext (by dsimp only [modFin]; rw [Nat.mul_comm q1.val R2, Nat.mul_add_mod, Nat.mod_eq_of_lt q2.isLt])⟩
      have hfactor : ∀ q1 : Fin R1,
          sumFin R2 (fun q2 =>
            (let q : Fin (R1 * R2) := ⟨q1.val * R2 + q2.val, by
              calc q1.val * R2 + q2.val < q1.val * R2 + R2 := Nat.add_lt_add_left q2.isLt _
                _ = (q1.val + 1) * R2 := by rw [Nat.succ_mul]
                _ ≤ R1 * R2 := Nat.mul_le_mul_right R2 q1.isLt⟩
             (if h : 0 < m2 ∧ 0 < n2 ∧ 0 < p2 ∧ 0 < R2 then
                S1.U (divFin q) (divFin i1) (divFin j1) *ᶠ S2.U (modFin h.2.2.2 q) (modFin h.1 i1) (modFin h.2.1 j1) else Field.zero) *ᶠ
             (if h : 0 < m2 ∧ 0 < n2 ∧ 0 < p2 ∧ 0 < R2 then
                S1.V (divFin q) (divFin j2) (divFin k1) *ᶠ S2.V (modFin h.2.2.2 q) (modFin h.2.1 j2) (modFin h.2.2.1 k1) else Field.zero) *ᶠ
             (if h : 0 < m2 ∧ 0 < n2 ∧ 0 < p2 ∧ 0 < R2 then
                S1.W (divFin q) (divFin i2) (divFin k2) *ᶠ S2.W (modFin h.2.2.2 q) (modFin h.1 i2) (modFin h.2.2.1 k2) else Field.zero))) =
          ((S1.U q1 (divFin i1) (divFin j1) *ᶠ S1.V q1 (divFin j2) (divFin k1)) *ᶠ S1.W q1 (divFin i2) (divFin k2)) *ᶠ
          sumFin R2 (fun q2 => (S2.U q2 (modFin hm2 i1) (modFin hn2 j1) *ᶠ S2.V q2 (modFin hn2 j2) (modFin hp2 k1)) *ᶠ S2.W q2 (modFin hm2 i2) (modFin hp2 k2)) := by
        intro q1; rw [sumFin_mul_left]; apply sumFin_ext; intro q2
        simp only [hpos, and_self, dite_true]
        obtain ⟨hq1, hq2⟩ := hinner q1 q2 _
        rw [hq1, hq2]
        have h6 : ∀ a1 a2 b1 b2 c1 c2 : F, ((a1 *ᶠ a2) *ᶠ (b1 *ᶠ b2)) *ᶠ (c1 *ᶠ c2) = ((a1 *ᶠ b1) *ᶠ c1) *ᶠ ((a2 *ᶠ b2) *ᶠ c2) := by
          intro a1 a2 b1 b2 c1 c2
          have h4 : ∀ x1 x2 y1 y2 : F, (x1 *ᶠ x2) *ᶠ (y1 *ᶠ y2) = (x1 *ᶠ y1) *ᶠ (x2 *ᶠ y2) := by
            intro x1 x2 y1 y2
            rw [Field.mul_assoc x1 x2, ← Field.mul_assoc x2 y1 y2, Field.mul_comm x2 y1,
                Field.mul_assoc y1 x2 y2, ← Field.mul_assoc x1 y1]
          rw [h4 a1 a2 b1 b2, h4 (a1 *ᶠ b1) (a2 *ᶠ b2) c1 c2]
        exact h6 _ _ _ _ _ _
      rw [sumFin_ext _ _ hfactor, ← sumFin_mul_right,
          fmm_brent_equations S1, fmm_brent_equations S2]
      have hdelta_prod : ∀ {A B : Nat} (hB : 0 < B) (x y : Fin (A * B)),
          deltaF (F := F) (divFin x) (divFin y) *ᶠ deltaF (F := F) (modFin hB x) (modFin hB y) = deltaF x y := by
        intro A B hB x y; unfold deltaF
        by_cases hxy : x = y
        · subst hxy; simp only [ite_true, Field.one_mul]
        · simp only [hxy, ite_false]
          by_cases hd : divFin x = divFin y
          · have hm : modFin hB x ≠ modFin hB y := by
              intro hm; apply hxy; apply Fin.ext
              have hdv := congrArg Fin.val hd; have hmv := congrArg Fin.val hm; dsimp only [divFin, modFin] at hdv hmv
              have hx := Nat.div_add_mod x.val B; have hy := Nat.div_add_mod y.val B
              rw [hdv, hmv] at hx; omega
            simp only [hd, hm, ite_true, ite_false, Field.one_mul]
          · simp only [hd, ite_false, zero_mul_f]
      have h6 : ∀ a1 a2 b1 b2 c1 c2 : F, ((a1 *ᶠ b1) *ᶠ c1) *ᶠ ((a2 *ᶠ b2) *ᶠ c2) = ((a1 *ᶠ a2) *ᶠ (b1 *ᶠ b2)) *ᶠ (c1 *ᶠ c2) := by
        intro a1 a2 b1 b2 c1 c2
        have h4 : ∀ x1 x2 y1 y2 : F, (x1 *ᶠ x2) *ᶠ (y1 *ᶠ y2) = (x1 *ᶠ y1) *ᶠ (x2 *ᶠ y2) := by
          intro x1 x2 y1 y2
          rw [Field.mul_assoc x1 x2, ← Field.mul_assoc x2 y1 y2, Field.mul_comm x2 y1,
              Field.mul_assoc y1 x2 y2, ← Field.mul_assoc x1 y1]
        rw [h4 (a1 *ᶠ b1) c1 (a2 *ᶠ b2) c2, h4 a1 b1 a2 b2]
      rw [h6, hdelta_prod hm2 i1 i2, hdelta_prod hn2 j1 j2, hdelta_prod hp2 k1 k2])

/-! ## 5. Exact Row-Elimination Substitution Theorem (Arbitrary `m, n, p`, Arbitrary `Field F`) -/

def dotVec {k : Nat} (u a : Fin k → F) : F := sumFin k (fun j => u j *ᶠ a j)

structure PartialFmmScheme (F : Type) [Field F] (m n p k R : Nat) (hk : k ≤ n) where
  U_top : Fin R → Fin m → Fin n → F
  U_bot : Fin R → Fin k → F
  V     : Fin R → Fin n → Fin p → F
  W_top : Fin R → Fin m → Fin p → F
  W_bot : Fin R → Fin p → F
  correct_top : ∀ (A_top : Fin m → Fin n → F) (a_row : Fin k → F) (B : Fin n → Fin p → F)
      (i : Fin m) (t : Fin p),
    matMul A_top B i t =
    sumFin R (fun q => ((dotMat (U_top q) A_top +ᶠ dotVec (U_bot q) a_row) *ᶠ dotMat (V q) B) *ᶠ W_top q i t)
  correct_bot : ∀ (A_top : Fin m → Fin n → F) (a_row : Fin k → F) (B : Fin n → Fin p → F) (t : Fin p),
    (∀ j : Fin n, k ≤ j.val → B j t = Field.zero) →
    sumFin k (fun j => a_row j *ᶠ B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ t) =
    sumFin R (fun q => ((dotMat (U_top q) A_top +ᶠ dotVec (U_bot q) a_row) *ᶠ dotMat (V q) B) *ᶠ W_bot q t)

/-- 1-Variable Substitution Step: eliminates 1 entry of the bottom row AND kills 1 rank-1 term! -/
theorem partial_fmm_step {m n p k R : Nat} {hk : k + 1 ≤ n} (hp : 0 < p)
    (P : PartialFmmScheme F m n p (k + 1) R hk) :
    1 ≤ R ∧ Nonempty (PartialFmmScheme F m n p k (R - 1) (Nat.le_of_succ_le hk)) := by
  let t0 : Fin p := ⟨0, hp⟩
  let jlast_n : Fin n := ⟨k, hk⟩
  -- 1. Find `q0 : Fin R` with `P.U_bot q0 (Fin.last k) ≠ 0` using `correct_bot` on `a_row = e_k, B = E_{k, 0}`!
  have hex : ∃ q0 : Fin R, P.U_bot q0 (Fin.last k) ≠ Field.zero := by
    apply Classical.byContradiction; intro hnone
    have hall0 : ∀ q : Fin R, P.U_bot q (Fin.last k) = Field.zero := fun q =>
      Classical.byContradiction fun hne => hnone ⟨q, hne⟩
    let a_e : Fin (k + 1) → F := fun j => if j = Fin.last k then Field.one else Field.zero
    let B_e : Fin n → Fin p → F := unitMat jlast_n t0
    have hB0 : ∀ j : Fin n, k + 1 ≤ j.val → B_e j t0 = Field.zero := by
      intro j hj; unfold B_e unitMat
      have hne : j ≠ jlast_n := fun h => by have hv := congrArg Fin.val h; dsimp only [jlast_n] at hv; omega
      simp only [hne, ite_false]
    have hcb := P.correct_bot (fun _ _ => Field.zero) a_e B_e t0 hB0
    have hlhs : sumFin (k + 1) (fun j => a_e j *ᶠ B_e ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ t0) = Field.one := by
      have ht : ∀ j : Fin (k + 1), a_e j *ᶠ B_e ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ t0 =
          if j = Fin.last k then Field.one else Field.zero := by
        intro j; dsimp only [a_e, B_e, unitMat]
        by_cases hj : j = Fin.last k
        · subst hj; have heq : (⟨(Fin.last k).val, Nat.lt_of_lt_of_le (Fin.last k).isLt hk⟩ : Fin n) = jlast_n := Fin.ext rfl
          simp only [heq, ite_true, Field.one_mul]
        · simp only [hj, ite_false, zero_mul_f]
      rw [sumFin_ext _ _ ht, sumFin_single]
    have hrhs : sumFin R (fun q => ((dotMat (P.U_top q) (fun _ _ => Field.zero) +ᶠ dotVec (P.U_bot q) a_e) *ᶠ dotMat (P.V q) B_e) *ᶠ P.W_bot q t0) = Field.zero := by
      rw [sumFin_ext _ (fun _ => Field.zero) (fun q => by
        have hd1 : dotMat (P.U_top q) (fun _ _ => Field.zero) = Field.zero := by
          unfold dotMat; rw [sumFin_ext _ (fun _ => Field.zero) (fun i => by
            rw [sumFin_ext _ (fun _ => Field.zero) (fun j => mul_zero_f _), sumFin_zero]), sumFin_zero]
        have hd2 : dotVec (P.U_bot q) a_e = Field.zero := by
          unfold dotVec; dsimp only [a_e]
          rw [sumFin_ext _ (fun j => if j = Fin.last k then P.U_bot q (Fin.last k) else Field.zero) (fun j => by
            by_cases hj : j = Fin.last k
            · subst hj; simp only [ite_true, mul_one_f]
            · simp only [hj, ite_false, mul_zero_f]), sumFin_single, hall0 q]
        rw [hd1, hd2, Field.zero_add, zero_mul_f, zero_mul_f]), sumFin_zero]
    rw [hlhs, hrhs] at hcb; exact Field.one_ne_zero hcb
  obtain ⟨q0, hq0⟩ := hex
  cases R with
  | zero => exact Fin.elim0 q0
  | succ R' =>
    refine ⟨by omega, ⟨?_⟩⟩
    let inv_u0 := Field.inv (P.U_bot q0 (Fin.last k))
    let c : Fin (R' + 1) → F := fun q => P.U_bot q (Fin.last k) *ᶠ inv_u0
    refine {
      U_top := fun q i j => P.U_top (skipIdx q0 q) i j -ᶠ c (skipIdx q0 q) *ᶠ P.U_top q0 i j
      U_bot := fun q j => P.U_bot (skipIdx q0 q) j.castSucc -ᶠ c (skipIdx q0 q) *ᶠ P.U_bot q0 j.castSucc
      V     := fun q => P.V (skipIdx q0 q)
      W_top := fun q => P.W_top (skipIdx q0 q)
      W_bot := fun q => P.W_bot (skipIdx q0 q)
      correct_top := fun A_top a_row B i t => ?_
      correct_bot := fun A_top a_row B t hB0 => ?_
    }
    -- Helper: given `(A_top, a_row)`, define `a_ext : Fin (k+1) → F` killing term `q0`!
    · let a_last : F := -ᶠ(inv_u0 *ᶠ (dotMat (P.U_top q0) A_top +ᶠ sumFin k (fun j => P.U_bot q0 j.castSucc *ᶠ a_row j)))
      let a_ext : Fin (k + 1) → F := fun j => if h : j.val < k then a_row ⟨j.val, h⟩ else a_last
      have hdot_ext : ∀ q : Fin (R' + 1),
          dotVec (P.U_bot q) a_ext = sumFin k (fun j => P.U_bot q j.castSucc *ᶠ a_row j) +ᶠ P.U_bot q (Fin.last k) *ᶠ a_last := by
        intro q; unfold dotVec; rw [sumFin]; congr 1
        · apply sumFin_ext; intro j; dsimp only [a_ext]; have hj : j.castSucc.val < k := j.isLt; simp only [hj, dite_true]; rfl
        · dsimp only [a_ext]; have hnl : ¬ (Fin.last k).val < k := by change ¬ k < k; omega
          simp only [hnl, dite_false]
      have hkill_q0 : dotMat (P.U_top q0) A_top +ᶠ dotVec (P.U_bot q0) a_ext = Field.zero := by
        rw [hdot_ext q0, ← Field.add_assoc]; dsimp only [a_last]
        rw [mul_neg_f, ← Field.mul_assoc, Field.mul_inv_cancel _ hq0, Field.one_mul, Field.add_neg]
      have hshift : ∀ q : Fin R',
          dotMat (P.U_top (skipIdx q0 q)) A_top +ᶠ dotVec (P.U_bot (skipIdx q0 q)) a_ext =
          dotMat (fun i j => P.U_top (skipIdx q0 q) i j -ᶠ c (skipIdx q0 q) *ᶠ P.U_top q0 i j) A_top +ᶠ
          dotVec (fun j => P.U_bot (skipIdx q0 q) j.castSucc -ᶠ c (skipIdx q0 q) *ᶠ P.U_bot q0 j.castSucc) a_row := by
        intro q; rw [hdot_ext (skipIdx q0 q)]
        have hdot_top_sub : dotMat (fun i j => P.U_top (skipIdx q0 q) i j -ᶠ c (skipIdx q0 q) *ᶠ P.U_top q0 i j) A_top =
            dotMat (P.U_top (skipIdx q0 q)) A_top +ᶠ (-ᶠ(c (skipIdx q0 q) *ᶠ dotMat (P.U_top q0) A_top)) := by
          unfold dotMat fsub
          rw [sumFin_ext _ (fun i => sumFin n (fun j => P.U_top (skipIdx q0 q) i j *ᶠ A_top i j) +ᶠ
                (-ᶠ(c (skipIdx q0 q) *ᶠ sumFin n (fun j => P.U_top q0 i j *ᶠ A_top i j)))) (fun i => by
            rw [sumFin_ext _ (fun j => P.U_top (skipIdx q0 q) i j *ᶠ A_top i j +ᶠ -ᶠ(c (skipIdx q0 q) *ᶠ (P.U_top q0 i j *ᶠ A_top i j))) (fun j => by
              rw [right_distrib_f, neg_mul_f, Field.mul_assoc]), sumFin_add, sumFin_neg, ← sumFin_mul_left])]
          rw [sumFin_add, sumFin_neg, ← sumFin_mul_left]
        have hdot_bot_sub : dotVec (fun j => P.U_bot (skipIdx q0 q) j.castSucc -ᶠ c (skipIdx q0 q) *ᶠ P.U_bot q0 j.castSucc) a_row =
            sumFin k (fun j => P.U_bot (skipIdx q0 q) j.castSucc *ᶠ a_row j) +ᶠ
            (-ᶠ(c (skipIdx q0 q) *ᶠ sumFin k (fun j => P.U_bot q0 j.castSucc *ᶠ a_row j))) := by
          unfold dotVec fsub
          rw [sumFin_ext _ (fun j => P.U_bot (skipIdx q0 q) j.castSucc *ᶠ a_row j +ᶠ -ᶠ(c (skipIdx q0 q) *ᶠ (P.U_bot q0 j.castSucc *ᶠ a_row j))) (fun j => by
            rw [right_distrib_f, neg_mul_f, Field.mul_assoc]), sumFin_add, sumFin_neg, ← sumFin_mul_left]
        rw [hdot_top_sub, hdot_bot_sub]
        have hlast_eq : P.U_bot (skipIdx q0 q) (Fin.last k) *ᶠ a_last =
            (-ᶠ(c (skipIdx q0 q) *ᶠ dotMat (P.U_top q0) A_top)) +ᶠ
            (-ᶠ(c (skipIdx q0 q) *ᶠ sumFin k (fun j => P.U_bot q0 j.castSucc *ᶠ a_row j))) := by
          dsimp only [a_last, c]
          rw [mul_neg_f, ← Field.mul_assoc, Field.left_distrib, neg_add_distrib]
        rw [hlast_eq]
        have hre : ∀ X Y Z W : F, X +ᶠ (Y +ᶠ (Z +ᶠ W)) = (X +ᶠ Z) +ᶠ (Y +ᶠ W) := by
          intro X Y Z W
          rw [← Field.add_assoc Y Z W, Field.add_comm Y Z, Field.add_assoc Z Y W, ← Field.add_assoc X Z]
        exact hre _ _ _ _
      rw [P.correct_top A_top a_ext B i t, sumFin_skipIdx R' q0, hkill_q0, zero_mul_f, zero_mul_f, Field.zero_add]
      apply sumFin_ext; intro q; rw [hshift q]
    · let a_last : F := -ᶠ(inv_u0 *ᶠ (dotMat (P.U_top q0) A_top +ᶠ sumFin k (fun j => P.U_bot q0 j.castSucc *ᶠ a_row j)))
      let a_ext : Fin (k + 1) → F := fun j => if h : j.val < k then a_row ⟨j.val, h⟩ else a_last
      have hdot_ext : ∀ q : Fin (R' + 1),
          dotVec (P.U_bot q) a_ext = sumFin k (fun j => P.U_bot q j.castSucc *ᶠ a_row j) +ᶠ P.U_bot q (Fin.last k) *ᶠ a_last := by
        intro q; unfold dotVec; rw [sumFin]; congr 1
        · apply sumFin_ext; intro j; dsimp only [a_ext]; have hj : j.castSucc.val < k := j.isLt; simp only [hj, dite_true]; rfl
        · dsimp only [a_ext]; have hnl : ¬ (Fin.last k).val < k := by change ¬ k < k; omega
          simp only [hnl, dite_false]
      have hkill_q0 : dotMat (P.U_top q0) A_top +ᶠ dotVec (P.U_bot q0) a_ext = Field.zero := by
        rw [hdot_ext q0, ← Field.add_assoc]; dsimp only [a_last]
        rw [mul_neg_f, ← Field.mul_assoc, Field.mul_inv_cancel _ hq0, Field.one_mul, Field.add_neg]
      have hshift : ∀ q : Fin R',
          dotMat (P.U_top (skipIdx q0 q)) A_top +ᶠ dotVec (P.U_bot (skipIdx q0 q)) a_ext =
          dotMat (fun i j => P.U_top (skipIdx q0 q) i j -ᶠ c (skipIdx q0 q) *ᶠ P.U_top q0 i j) A_top +ᶠ
          dotVec (fun j => P.U_bot (skipIdx q0 q) j.castSucc -ᶠ c (skipIdx q0 q) *ᶠ P.U_bot q0 j.castSucc) a_row := by
        intro q; rw [hdot_ext (skipIdx q0 q)]
        have hdot_top_sub : dotMat (fun i j => P.U_top (skipIdx q0 q) i j -ᶠ c (skipIdx q0 q) *ᶠ P.U_top q0 i j) A_top =
            dotMat (P.U_top (skipIdx q0 q)) A_top +ᶠ (-ᶠ(c (skipIdx q0 q) *ᶠ dotMat (P.U_top q0) A_top)) := by
          unfold dotMat fsub
          rw [sumFin_ext _ (fun i => sumFin n (fun j => P.U_top (skipIdx q0 q) i j *ᶠ A_top i j) +ᶠ
                (-ᶠ(c (skipIdx q0 q) *ᶠ sumFin n (fun j => P.U_top q0 i j *ᶠ A_top i j)))) (fun i => by
            rw [sumFin_ext _ (fun j => P.U_top (skipIdx q0 q) i j *ᶠ A_top i j +ᶠ -ᶠ(c (skipIdx q0 q) *ᶠ (P.U_top q0 i j *ᶠ A_top i j))) (fun j => by
              rw [right_distrib_f, neg_mul_f, Field.mul_assoc]), sumFin_add, sumFin_neg, ← sumFin_mul_left])]
          rw [sumFin_add, sumFin_neg, ← sumFin_mul_left]
        have hdot_bot_sub : dotVec (fun j => P.U_bot (skipIdx q0 q) j.castSucc -ᶠ c (skipIdx q0 q) *ᶠ P.U_bot q0 j.castSucc) a_row =
            sumFin k (fun j => P.U_bot (skipIdx q0 q) j.castSucc *ᶠ a_row j) +ᶠ
            (-ᶠ(c (skipIdx q0 q) *ᶠ sumFin k (fun j => P.U_bot q0 j.castSucc *ᶠ a_row j))) := by
          unfold dotVec fsub
          rw [sumFin_ext _ (fun j => P.U_bot (skipIdx q0 q) j.castSucc *ᶠ a_row j +ᶠ -ᶠ(c (skipIdx q0 q) *ᶠ (P.U_bot q0 j.castSucc *ᶠ a_row j))) (fun j => by
            rw [right_distrib_f, neg_mul_f, Field.mul_assoc]), sumFin_add, sumFin_neg, ← sumFin_mul_left]
        rw [hdot_top_sub, hdot_bot_sub]
        have hlast_eq : P.U_bot (skipIdx q0 q) (Fin.last k) *ᶠ a_last =
            (-ᶠ(c (skipIdx q0 q) *ᶠ dotMat (P.U_top q0) A_top)) +ᶠ
            (-ᶠ(c (skipIdx q0 q) *ᶠ sumFin k (fun j => P.U_bot q0 j.castSucc *ᶠ a_row j))) := by
          dsimp only [a_last, c]
          rw [mul_neg_f, ← Field.mul_assoc, Field.left_distrib, neg_add_distrib]
        rw [hlast_eq]
        have hre : ∀ X Y Z W : F, X +ᶠ (Y +ᶠ (Z +ᶠ W)) = (X +ᶠ Z) +ᶠ (Y +ᶠ W) := by
          intro X Y Z W
          rw [← Field.add_assoc Y Z W, Field.add_comm Y Z, Field.add_assoc Z Y W, ← Field.add_assoc X Z]
        exact hre _ _ _ _
      have hcb := P.correct_bot A_top a_ext B t (fun j hj => hB0 j (Nat.le_of_succ_le hj))
      have hlhs : sumFin (k + 1) (fun j => a_ext j *ᶠ B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ t) =
          sumFin k (fun j => a_row j *ᶠ B ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩ t) := by
        rw [sumFin]
        have hB_last : B ⟨(Fin.last k).val, Nat.lt_of_lt_of_le (Fin.last k).isLt hk⟩ t = Field.zero :=
          hB0 ⟨k, hk⟩ (Nat.le_refl k)
        rw [hB_last, mul_zero_f, add_zero_f]
        apply sumFin_ext; intro j; dsimp only [a_ext]; have hj : j.castSucc.val < k := j.isLt; simp only [hj, dite_true]; rfl
      rw [hlhs, sumFin_skipIdx R' q0, hkill_q0, zero_mul_f, zero_mul_f, Field.zero_add] at hcb
      rw [hcb]; apply sumFin_ext; intro q; rw [hshift q]

/-- **Theorem 6 (Exact Row-Elimination Substitution Theorem: `R_F(<m+1, n, p>) ≥ R_F(<m, n, p>) + n`):** -/
theorem fmm_row_substitution {m n p R : Nat} (hp : 0 < p)
    (S : BilinearSchemeFMM F (m + 1) n p R) :
    n ≤ R ∧ Nonempty (BilinearSchemeFMM F m n p (R - n)) := by
  let P0 : PartialFmmScheme F m n p n R (Nat.le_refl n) := {
    U_top := fun q i j => S.U q i.castSucc j
    U_bot := fun q j => S.U q (Fin.last m) j
    V     := S.V
    W_top := fun q i t => S.W q i.castSucc t
    W_bot := fun q t => S.W q (Fin.last m) t
    correct_top := fun A_top a_row B i t => by
      let A : Fin (m + 1) → Fin n → F := fun r j => if h : r.val < m then A_top ⟨r.val, h⟩ j else a_row j
      have hdot : ∀ q : Fin R, dotMat (S.U q) A =
          dotMat (fun i j => S.U q i.castSucc j) A_top +ᶠ dotVec (fun j => S.U q (Fin.last m) j) a_row := by
        intro q; unfold dotMat dotVec; rw [sumFin]; congr 1
        · apply sumFin_ext; intro r; apply sumFin_ext; intro j; dsimp only [A]; have hr : r.castSucc.val < m := r.isLt; simp only [hr, dite_true]; rfl
        · apply sumFin_ext; intro j; dsimp only [A]
          have hnl : ¬ (Fin.last m).val < m := by change ¬ m < m; omega
          simp only [hnl, dite_false]
      have hc := S.correct A B i.castSucc t
      have hm_eq : matMul A B i.castSucc t = matMul A_top B i t := by
        unfold matMul; apply sumFin_ext; intro j; dsimp only [A]; have hi : i.castSucc.val < m := i.isLt; simp only [hi, dite_true]; rfl
      rw [hm_eq] at hc; rw [hc]; apply sumFin_ext; intro q; rw [hdot q]
    correct_bot := fun A_top a_row B t _ => by
      let A : Fin (m + 1) → Fin n → F := fun r j => if h : r.val < m then A_top ⟨r.val, h⟩ j else a_row j
      have hdot : ∀ q : Fin R, dotMat (S.U q) A =
          dotMat (fun i j => S.U q i.castSucc j) A_top +ᶠ dotVec (fun j => S.U q (Fin.last m) j) a_row := by
        intro q; unfold dotMat dotVec; rw [sumFin]; congr 1
        · apply sumFin_ext; intro r; apply sumFin_ext; intro j; dsimp only [A]; have hr : r.castSucc.val < m := r.isLt; simp only [hr, dite_true]; rfl
        · apply sumFin_ext; intro j; dsimp only [A]
          have hnl : ¬ (Fin.last m).val < m := by change ¬ m < m; omega
          simp only [hnl, dite_false]
      have hc := S.correct A B (Fin.last m) t
      have hm_eq : matMul A B (Fin.last m) t = sumFin n (fun j => a_row j *ᶠ B j t) := by
        unfold matMul; apply sumFin_ext; intro j; dsimp only [A]
        have hnl : ¬ (Fin.last m).val < m := by change ¬ m < m; omega
        simp only [hnl, dite_false]
      rw [hm_eq] at hc; rw [hc]; apply sumFin_ext; intro q; rw [hdot q]
  }
  have hiter : ∀ (k : Nat) (hk : k ≤ n) (R' : Nat),
      PartialFmmScheme F m n p k R' hk →
      k ≤ R' ∧ Nonempty (PartialFmmScheme F m n p 0 (R' - k) (Nat.zero_le n)) := by
    intro k; induction k with
    | zero => intro hk R' P; exact ⟨Nat.zero_le _, ⟨P⟩⟩
    | succ k' ih =>
      intro hk R' P
      obtain ⟨h1, ⟨P1⟩⟩ := partial_fmm_step hp P
      obtain ⟨hle, ⟨P0'⟩⟩ := ih (Nat.le_of_succ_le hk) (R' - 1) P1
      have hsub : R' - 1 - k' = R' - (k' + 1) := by omega
      exact ⟨by omega, ⟨hsub ▸ P0'⟩⟩
  obtain ⟨hnR, ⟨Pfin⟩⟩ := hiter n (Nat.le_refl n) R P0
  refine ⟨hnR, ⟨{
    U := Pfin.U_top
    V := Pfin.V
    W := Pfin.W_top
    correct := fun A B i t => by
      have hc := Pfin.correct_top A (fun j => Fin.elim0 j) B i t
      rw [hc]; apply sumFin_ext; intro q
      have hz : dotVec (Pfin.U_bot q) (fun j => Fin.elim0 j) = Field.zero := rfl
      rw [hz, add_zero_f]
  }⟩⟩

/-! ## 6. Exact Rank `R_F(<1, n, p>) = n * p` & Universal Brockett–Dobkin Bounds -/

/-- **Theorem 7 (Exact Rank `R_F(<1, n, p>) = n * p` Over Every Field `F`):** -/
theorem fmm_rank_1np_ge {n p R : Nat} (S : BilinearSchemeFMM F 1 n p R) : n * p ≤ R := by
  -- Use row substitution on the cyclic dual `<p, 1, n>`? Even better: induct on `n` using row substitution on `<n, p, 1>`!
  have h1 : ∀ (a b R' : Nat), BilinearSchemeFMM F a b 1 R' → a * b ≤ R' := by
    intro a; induction a with
    | zero => intro b _ _; rw [Nat.zero_mul]; exact Nat.zero_le _
    | succ a' ih =>
      intro b R' S'
      obtain ⟨hbR, ⟨S''⟩⟩ := fmm_row_substitution (by omega : 0 < 1) S'
      have hih := ih b (R' - b) S''
      rw [Nat.succ_mul]; omega
  exact h1 n p R (fmm_cyclic_duality S)

theorem fmm_exact_rank_1np (n p : Nat) :
    Nonempty (BilinearSchemeFMM F 1 n p (n * p)) ∧
    ∀ R : Nat, BilinearSchemeFMM F 1 n p R → n * p ≤ R := by
  refine ⟨⟨?_⟩, fun R S => fmm_rank_1np_ge S⟩
  have h1 : 1 * n * p = n * p := by rw [Nat.one_mul]
  exact h1 ▸ fmm_naive_upper 1 n p

/-- **Theorem 8 (Universal Brockett–Dobkin Lower Bound `m*n + n*p - n ≤ R` for ALL `m, n, p ≥ 1`):** -/
theorem fmm_brockett_dobkin_mn_np {m n p R : Nat} (hm : 0 < m) (hp : 0 < p)
    (S : BilinearSchemeFMM F m n p R) :
    m * n + n * p - n ≤ R := by
  have hrec : ∀ (k R' : Nat), BilinearSchemeFMM F (k + 1) n p R' → (k + 1) * n + n * p - n ≤ R' := by
    intro k; induction k with
    | zero =>
      intro R' S'; have h := fmm_rank_1np_ge S'
      rw [Nat.one_mul]; omega
    | succ k' ih =>
      intro R' S'
      obtain ⟨hnR, ⟨S''⟩⟩ := fmm_row_substitution hp S'
      have hih := ih (R' - n) S''
      rw [Nat.succ_mul (k' + 1) n] at *; omega
  cases m with
  | zero => omega
  | succ k => exact hrec k R S

/-- **Theorem 9 (Full Symmetrized Universal Brockett–Dobkin Lower Bound Over Every Field `F`):**
    `∀ m n p ≥ 1, max (m*n + n*p - n) (max (m*n + m*p - m) (m*p + n*p - p)) ≤ R_F(<m, n, p>)`! -/
theorem fmm_brockett_dobkin_max {m n p R : Nat} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (S : BilinearSchemeFMM F m n p R) :
    max (m * n + n * p - n) (max (m * n + m * p - m) (m * p + n * p - p)) ≤ R := by
  have h1 : m * n + n * p - n ≤ R := fmm_brockett_dobkin_mn_np hm hp S
  have h2 : n * p + p * m - p ≤ R := fmm_brockett_dobkin_mn_np hn hm (fmm_cyclic_duality S)
  have h3 : p * m + m * n - m ≤ R := fmm_brockett_dobkin_mn_np hp hn (fmm_cyclic_duality (fmm_cyclic_duality S))
  rw [Nat.mul_comm p m] at h2 h3
  rw [Nat.add_comm (m * p) (m * n)] at h3
  rw [Nat.add_comm (n * p) (m * p)] at h2
  exact Nat.max_le.mpr ⟨h1, Nat.max_le.mpr ⟨h3, h2⟩⟩

/-- **Theorem 10 (Universal Quadratic Lower Bound `2 * n^2 - n ≤ R_F(<n, n, n>)` for ALL `n ≥ 1`):** -/
theorem fmm_square_2n2_minus_n {n R : Nat} (hn : 0 < n) (S : BilinearSchemeFMM F n n n R) :
    2 * n * n - n ≤ R := by
  have h := fmm_brockett_dobkin_mn_np hn hn S
  have heq : 2 * n * n = n * n + n * n := by rw [Nat.succ_mul, Nat.one_mul, Nat.add_mul]
  rw [heq]; exact h

end FieldTheory

/-! ## 7. Concrete Field Instances (`F_2`, `F_3`), Corollaries & Negative Controls -/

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

theorem fmm_3x3x3_rank_ge_15 {F : Type} [Field F] {R : Nat} (S : BilinearSchemeFMM F 3 3 3 R) : 15 ≤ R :=
  fmm_square_2n2_minus_n (by omega) S

theorem fmm_4x4x4_rank_ge_28 {F : Type} [Field F] {R : Nat} (S : BilinearSchemeFMM F 4 4 4 R) : 28 ≤ R :=
  fmm_square_2n2_minus_n (by omega) S

theorem fmm_2x3x4_rank_ge_16 {F : Type} [Field F] {R : Nat} (S : BilinearSchemeFMM F 2 3 4 R) : 16 ≤ R := by
  have h := fmm_brockett_dobkin_max (by omega) (by omega) (by omega) S
  have h16 : 16 ≤ max (2 * 3 + 3 * 4 - 3) (max (2 * 3 + 2 * 4 - 2) (2 * 4 + 3 * 4 - 4)) := by decide
  exact Nat.le_trans h16 h

/-! ### Broken-Model Negative Controls (5/5 Refuted by Lean 4.36.0 Kernel) -/

theorem neg_ctrl_no_rank14_3x3x3 {F : Type} [Field F] :
    ¬ Nonempty (BilinearSchemeFMM F 3 3 3 14) := fun ⟨S⟩ => by
  have h := fmm_3x3x3_rank_ge_15 S; omega

theorem neg_ctrl_no_rank27_4x4x4 {F : Type} [Field F] :
    ¬ Nonempty (BilinearSchemeFMM F 4 4 4 27) := fun ⟨S⟩ => by
  have h := fmm_4x4x4_rank_ge_28 S; omega

theorem neg_ctrl_no_rank15_2x3x4_F2 :
    ¬ Nonempty (BilinearSchemeFMM Bool 2 3 4 15) := fun ⟨S⟩ => by
  have h := fmm_2x3x4_rank_ge_16 S; omega

theorem neg_ctrl_no_rank5_1x2x3_F3 :
    ¬ Nonempty (BilinearSchemeFMM F3 1 2 3 5) := fun ⟨S⟩ => by
  have h := fmm_rank_1np_ge S; omega

theorem neg_ctrl_naive_2x2x2_tamper_fails :
    let S := fmm_naive_upper (F := F3) 2 2 2
    let I : Fin 2 → Fin 2 → F3 := fun i j => if i = j then F3.z1 else F3.z0
    let badW : Fin (2 * 2 * 2) → Fin 2 → Fin 2 → F3 := fun q i k =>
      if q.val = 0 then F3.z0 else S.W q i k
    matMul I I ⟨0, by omega⟩ ⟨0, by omega⟩ ≠
      sumFin (2 * 2 * 2) (fun q => (dotMat (S.U q) I *ᶠ dotMat (S.V q) I) *ᶠ badW q ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  intro S I badW h
  have hlhs : matMul I I ⟨0, by omega⟩ ⟨0, by omega⟩ = F3.z1 := rfl
  have hrhs : sumFin (2 * 2 * 2) (fun q => (dotMat (S.U q) I *ᶠ dotMat (S.V q) I) *ᶠ badW q ⟨0, by omega⟩ ⟨0, by omega⟩) = F3.z0 := rfl
  rw [hlhs, hrhs] at h; exact F3.noConfusion h

#print axioms fmm_brent_equations
#print axioms fmm_cyclic_duality
#print axioms fmm_transpose_duality
#print axioms fmm_naive_upper
#print axioms fmm_kronecker_product
#print axioms fmm_row_substitution
#print axioms fmm_exact_rank_1np
#print axioms fmm_brockett_dobkin_mn_np
#print axioms fmm_brockett_dobkin_max
#print axioms fmm_square_2n2_minus_n
#print axioms fmm_3x3x3_rank_ge_15
#print axioms fmm_4x4x4_rank_ge_28
#print axioms fmm_2x3x4_rank_ge_16
#print axioms neg_ctrl_no_rank14_3x3x3
#print axioms neg_ctrl_no_rank27_4x4x4
#print axioms neg_ctrl_no_rank15_2x3x4_F2
#print axioms neg_ctrl_no_rank5_1x2x3_F3
#print axioms neg_ctrl_naive_2x2x2_tamper_fails

end UniversalFmmW20
