/-
  WinogradPolyRankW21.lean
  Standalone Prestige Wave 21 — Zero-Dependency Lean 4.36.0 Core Formalization
  Author: M. Drake Stapleton (ORCID 0009-0002-6890-7111)

  Complete Algebraic Characterization of Bilinear Tensor Rank for Polynomial Multiplication
  and Truncated Polynomial Algebras F[X]/(X^d) over an Arbitrary Field F:
    1. Universal lower bound R_F(P_{m,n}) >= m + n - 1 for all m, n >= 1 and arbitrary F.
    2. Universal lower bound R_F(F[X]/(X^d)) >= 2*d - 1 for all d >= 1 and arbitrary F
       (Winograd 1977 / Fiduccia-Zalcstein 1977).
    3. Exact rank-1 Hankel functional classification (all m, n >= 2, arbitrary F):
       every nonzero rank-1 bilinear functional f(a*b) = u(a)*v(b) is a scalar multiple of
       either the leading-coefficient functional e_{m+n-2}^* (infinity) or evaluation ev_alpha.
    4. Winograd's exact field-cardinality obstruction:
       if R_F(P_{m,n}) = m + n - 1 (m, n >= 2), there exists an injection Fin (m + n - 2) -> F.
    5. Universal Toom-Cook / Lagrange interpolation upper bound:
       given any injection alpha : Fin (m + n - 2) -> F, R_F(P_{m,n}) <= m + n - 1
       and R_F(F[X]/(X^d)) <= 2*d - 1.
    6. Complete iff dichotomy (all m, n >= 2, arbitrary F):
         (exists bilinear scheme of rank m + n - 1 for P_{m,n}) <->
         (exists alpha : Fin (m + n - 2) -> F, Function.Injective alpha).
    7. Concrete strict field-cardinality splitting over F_2 and F_3:
       R_{F_2}(P_{3,3}) = 6 > 5 = R_{F_5}(P_{3,3}) and R_{F_3}(P_{3,3}) >= 6 > 5.
    8. Five literal broken-model negative controls (`neg_ctrl_*`).

  Zero Mathlib, zero sorry, zero native_decide, zero custom axioms.
-/

namespace WinogradPolyRankW21

/-! ## Section 1: Minimal Zero-Dependency Field Typeclass -/

class KField (F : Type) where
  zero : F
  one  : F
  add  : F -> F -> F
  neg  : F -> F
  mul  : F -> F -> F
  inv  : F -> F
  add_assoc : forall a b c : F, add (add a b) c = add a (add b c)
  add_comm  : forall a b : F, add a b = add b a
  zero_add  : forall a : F, add zero a = a
  add_neg   : forall a : F, add a (neg a) = zero
  mul_assoc : forall a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm  : forall a b : F, mul a b = mul b a
  one_mul   : forall a : F, mul one a = a
  left_distrib : forall a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : forall a : F, a ≠ zero -> mul a (inv a) = one
  zero_ne_one : zero ≠ one
  decEq : DecidableEq F

set_option warn.classDefReducibility false

attribute [instance] KField.decEq

section FieldBasics

variable {F : Type} [KField F]

def fsub (a b : F) : F := KField.add a (KField.neg b)

def fpow (a : F) : Nat -> F
  | 0 => KField.one
  | k + 1 => KField.mul a (fpow a k)

theorem fpow_add (x : F) (a b : Nat) : fpow x (a + b) = KField.mul (fpow x a) (fpow x b) := by
  induction a with
  | zero => simp only [Nat.zero_add, fpow, KField.one_mul]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [fpow]
    rw [ih, KField.mul_assoc]

theorem fadd_zero (a : F) : KField.add a KField.zero = a := by
  rw [KField.add_comm, KField.zero_add]

theorem fneg_add (a : F) : KField.add (KField.neg a) a = KField.zero := by
  rw [KField.add_comm, KField.add_neg]

theorem fmul_one (a : F) : KField.mul a KField.one = a := by
  rw [KField.mul_comm, KField.one_mul]

theorem fright_distrib (a b c : F) :
    KField.mul (KField.add a b) c = KField.add (KField.mul a c) (KField.mul b c) := by
  rw [KField.mul_comm, KField.left_distrib, KField.mul_comm c a, KField.mul_comm c b]

theorem fadd_left_cancel {a b c : F} (h : KField.add a b = KField.add a c) : b = c := by
  have h1 := congrArg (KField.add (KField.neg a)) h
  rw [← KField.add_assoc, ← KField.add_assoc, fneg_add, KField.zero_add, KField.zero_add] at h1
  exact h1

theorem fzero_mul (a : F) : KField.mul KField.zero a = KField.zero := by
  have h : KField.add (KField.mul KField.zero a) (KField.mul KField.zero a) =
           KField.add (KField.mul KField.zero a) KField.zero := by
    rw [← fright_distrib, KField.zero_add, fadd_zero]
  exact fadd_left_cancel h

theorem fmul_zero (a : F) : KField.mul a KField.zero = KField.zero := by
  rw [KField.mul_comm, fzero_mul]

theorem fneg_mul (a b : F) : KField.mul (KField.neg a) b = KField.neg (KField.mul a b) := by
  have h : KField.add (KField.mul a b) (KField.mul (KField.neg a) b) =
           KField.add (KField.mul a b) (KField.neg (KField.mul a b)) := by
    rw [← fright_distrib, KField.add_neg, fzero_mul, KField.add_neg]
  exact fadd_left_cancel h

theorem fmul_neg (a b : F) : KField.mul a (KField.neg b) = KField.neg (KField.mul a b) := by
  rw [KField.mul_comm, fneg_mul, KField.mul_comm]

theorem fneg_zero : KField.neg (KField.zero : F) = KField.zero := by
  have h : KField.add (KField.zero : F) (KField.neg KField.zero) =
           KField.add KField.zero KField.zero := by
    rw [KField.add_neg, KField.zero_add]
  exact fadd_left_cancel h

theorem fneg_neg (a : F) : KField.neg (KField.neg a) = a := by
  have h : KField.add (KField.neg a) (KField.neg (KField.neg a)) =
           KField.add (KField.neg a) a := by
    rw [KField.add_neg, fneg_add]
  exact fadd_left_cancel h

theorem fsub_self (a : F) : fsub a a = KField.zero := KField.add_neg a

theorem fsub_eq_zero {a b : F} (h : fsub a b = KField.zero) : a = b := by
  have h1 : KField.add (fsub a b) b = KField.add KField.zero b := congrArg (fun x => KField.add x b) h
  unfold fsub at h1
  rw [KField.add_assoc, fneg_add, fadd_zero, KField.zero_add] at h1
  exact h1

theorem fsub_ne_zero {a b : F} (h : a ≠ b) : fsub a b ≠ KField.zero := by
  intro hz
  exact h (fsub_eq_zero hz)

theorem finv_mul_cancel {a : F} (ha : a ≠ KField.zero) : KField.mul (KField.inv a) a = KField.one := by
  rw [KField.mul_comm, KField.mul_inv_cancel a ha]

theorem fmul_eq_zero {a b : F} (h : KField.mul a b = KField.zero) :
    a = KField.zero ∨ b = KField.zero := by
  by_cases ha : a = KField.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (KField.mul (KField.inv a)) h
    rw [← KField.mul_assoc, finv_mul_cancel ha, KField.one_mul, fmul_zero] at h1
    exact h1

theorem fmul_ne_zero {a b : F} (ha : a ≠ KField.zero) (hb : b ≠ KField.zero) :
    KField.mul a b ≠ KField.zero := by
  intro h
  rcases fmul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem finv_ne_zero {a : F} (ha : a ≠ KField.zero) : KField.inv a ≠ KField.zero := by
  intro h
  have h1 := KField.mul_inv_cancel a ha
  rw [h, fmul_zero] at h1
  exact KField.zero_ne_one h1

theorem fone_ne_zero : (KField.one : F) ≠ KField.zero := fun h => KField.zero_ne_one h.symm

/-! ## Section 2: Finite Sums over `Fin n` -/

def fsum : {n : Nat} -> (Fin n -> F) -> F
  | 0, _ => KField.zero
  | n + 1, f => KField.add (f ⟨0, Nat.zero_lt_succ n⟩) (fsum (fun i : Fin n => f i.succ))

theorem fsum_zero (n : Nat) : fsum (fun _ : Fin n => (KField.zero : F)) = KField.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum, KField.zero_add]; exact ih

theorem fsum_congr {n : Nat} {f g : Fin n -> F} (h : forall i, f i = g i) :
    fsum f = fsum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h i.succ)]

theorem fsum_add {n : Nat} (f g : Fin n -> F) :
    fsum (fun i => KField.add (f i) (g i)) = KField.add (fsum f) (fsum g) := by
  induction n with
  | zero => simp only [fsum, KField.zero_add]
  | succ n ih =>
    simp only [fsum]
    rw [ih]
    rw [KField.add_assoc, KField.add_assoc]
    apply congrArg (KField.add _)
    rw [← KField.add_assoc, KField.add_comm (g ⟨0, Nat.zero_lt_succ n⟩), KField.add_assoc]

theorem fsum_mul_left {n : Nat} (c : F) (f : Fin n -> F) :
    fsum (fun i => KField.mul c (f i)) = KField.mul c (fsum f) := by
  induction n with
  | zero => simp only [fsum, fmul_zero]
  | succ n ih =>
    simp only [fsum]
    rw [ih, KField.left_distrib]

theorem fsum_mul_right {n : Nat} (f : Fin n -> F) (c : F) :
    fsum (fun i => KField.mul (f i) c) = KField.mul (fsum f) c := by
  induction n with
  | zero => simp only [fsum, fzero_mul]
  | succ n ih =>
    simp only [fsum]
    rw [ih, fright_distrib]

theorem fsum_neg {n : Nat} (f : Fin n -> F) :
    fsum (fun i => KField.neg (f i)) = KField.neg (fsum f) := by
  have h1 : fsum (fun i => KField.mul (KField.neg KField.one) (f i)) =
            KField.mul (KField.neg KField.one) (fsum f) := fsum_mul_left _ f
  have h2 : fsum (fun i => KField.neg (f i)) = fsum (fun i => KField.mul (KField.neg KField.one) (f i)) := by
    apply fsum_congr; intro i; rw [fneg_mul, KField.one_mul]
  rw [h2, h1, fneg_mul, KField.one_mul]

theorem fsum_comm {m n : Nat} (f : Fin m -> Fin n -> F) :
    fsum (fun i => fsum (fun j => f i j)) = fsum (fun j => fsum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [fsum]
    exact (fsum_zero n).symm
  | succ m ih =>
    simp only [fsum]
    rw [ih, fsum_add]

theorem fsum_single {n : Nat} (k : Fin n) (f : Fin n -> F)
    (h : forall i : Fin n, i ≠ k -> f i = KField.zero) : fsum f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [fsum]
    cases k using Fin.cases with
    | zero =>
      have hrest : fsum (fun i : Fin n => f i.succ) = KField.zero := by
        rw [← fsum_zero n]
        apply fsum_congr
        intro i
        exact h i.succ (Fin.succ_ne_zero i)
      rw [hrest, fadd_zero]
      rfl
    | succ k' =>
      have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = KField.zero :=
        h ⟨0, Nat.zero_lt_succ n⟩ (Fin.succ_ne_zero k').symm
      rw [h0, KField.zero_add]
      exact ih k' (fun i => f i.succ) (fun i hi => h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

theorem fsum_snoc {n : Nat} (f : Fin (n + 1) -> F) :
    fsum f = KField.add (fsum (fun i : Fin n => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩) := by
  induction n with
  | zero =>
    simp only [fsum, fadd_zero, KField.zero_add]
  | succ n ih =>
    change KField.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (fsum (fun i : Fin (n + 1) => f i.succ)) =
           KField.add (KField.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (fsum (fun i : Fin n => f i.succ.castSucc)))
                      (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    rw [ih (fun i : Fin (n + 1) => f i.succ), KField.add_assoc]
    rfl

/-- Zero-dependency `succAbove` on `Fin`: skips index `p : Fin (n + 1)`. -/
def succAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem succAbove_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : succAbove p i ≠ p := by
  intro heq
  have hv := congrArg Fin.val heq
  unfold succAbove at hv
  by_cases h : i.val < p.val
  · simp only [h, dite_true] at hv; omega
  · simp only [h, dite_false] at hv; omega

theorem succAbove_inj {n : Nat} (p : Fin (n + 1)) {i j : Fin n}
    (h : succAbove p i = succAbove p j) : i = j := by
  have hv := congrArg Fin.val h
  unfold succAbove at hv
  by_cases hi : i.val < p.val <;> by_cases hj : j.val < p.val
  · simp only [hi, hj, dite_true] at hv; exact Fin.ext hv
  · simp only [hi, hj, dite_true, dite_false] at hv; omega
  · simp only [hi, hj, dite_true, dite_false] at hv; omega
  · simp only [hi, hj, dite_false] at hv; exact Fin.ext (by omega)

theorem exists_succAbove_eq {n : Nat} {p q : Fin (n + 1)} (hne : q ≠ p) :
    exists i : Fin n, succAbove p i = q := by
  have hv : q.val ≠ p.val := fun h => hne (Fin.ext h)
  by_cases h : q.val < p.val
  · refine ⟨⟨q.val, by omega⟩, ?_⟩
    ext; unfold succAbove; simp only [h, dite_true]
  · refine ⟨⟨q.val - 1, by omega⟩, ?_⟩
    ext; unfold succAbove
    have hnot : ¬ (q.val - 1 < p.val) := by omega
    simp only [hnot, dite_false]; omega

theorem fsum_cast {a b : Nat} (h : a = b) (f : Fin a -> F) :
    fsum f = fsum (fun i : Fin b => f (Fin.cast h.symm i)) := by
  subst h; rfl

theorem fsum_drop {n : Nat} (k : Fin (n + 1)) (f : Fin (n + 1) -> F) (hk : f k = KField.zero) :
    fsum f = fsum (fun i : Fin n => f (succAbove k i)) := by
  induction n with
  | zero =>
    have hk0 : k = ⟨0, Nat.zero_lt_succ 0⟩ := by ext; omega
    subst hk0
    simp only [fsum, hk, fadd_zero]
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      change KField.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (fsum (fun i : Fin (n + 1) => f i.succ)) =
             fsum (fun i : Fin (n + 1) => f (succAbove 0 i))
      have h0 : f ⟨0, Nat.zero_lt_succ (n + 1)⟩ = KField.zero := hk
      rw [h0, KField.zero_add]
      apply fsum_congr
      intro i
      congr 1
    | succ k' =>
      change KField.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (fsum (fun i : Fin (n + 1) => f i.succ)) =
             KField.add (f (succAbove (Fin.succ k') ⟨0, Nat.zero_lt_succ n⟩))
                        (fsum (fun i : Fin n => f (succAbove (Fin.succ k') i.succ)))
      have h0 : succAbove (Fin.succ k') ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
        ext; unfold succAbove
        have hlt : 0 < (Fin.succ k').val := Nat.zero_lt_succ k'.val
        simp only [hlt, dite_true]
      rw [h0]
      apply congrArg (KField.add _)
      rw [ih k' (fun i => f i.succ) hk]
      apply fsum_congr
      intro i
      congr 1
      ext
      unfold succAbove
      by_cases h : i.val < k'.val
      · have h1 : i.val + 1 < k'.val + 1 := Nat.succ_lt_succ h
        simp only [Fin.val_succ, h, h1, dite_true]
      · have h1 : ¬ (i.val + 1 < k'.val + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp only [Fin.val_succ, h, h1, dite_false]

def fdot {n : Nat} (u v : Fin n -> F) : F :=
  fsum (fun i => KField.mul (u i) (v i))

def eVec {n : Nat} (k : Fin n) : Fin n -> F :=
  fun i => if i = k then KField.one else KField.zero

theorem fdot_eVec_left {n : Nat} (k : Fin n) (v : Fin n -> F) :
    fdot (eVec k) v = v k := by
  unfold fdot eVec
  rw [fsum_single k]
  · simp only [ite_true, KField.one_mul]
  · intro i hi; simp only [hi, ite_false, fzero_mul]

theorem fdot_eVec_right {n : Nat} (u : Fin n -> F) (k : Fin n) :
    fdot u (eVec k) = u k := by
  unfold fdot eVec
  rw [fsum_single k]
  · simp only [ite_true, fmul_one]
  · intro i hi; simp only [hi, ite_false, fmul_zero]

/-! ## Section 3: Gaussian Elimination Kernel Finder (Zero-Dependency Linear Algebra) -/

theorem exists_nonzero_ker_of_lt :
    forall (rows cols : Nat), rows < cols ->
    forall (M : Fin rows -> Fin cols -> F),
    exists v : Fin cols -> F,
      (exists j : Fin cols, v j ≠ KField.zero) ∧
      (forall i : Fin rows, fdot (M i) v = KField.zero)
  | 0, cols, hlt, _ => by
    refine ⟨eVec ⟨0, hlt⟩, ⟨⟨0, hlt⟩, ?_⟩, fun i => Fin.elim0 i⟩
    simp only [eVec, ite_true]
    exact fone_ne_zero
  | rows + 1, cols, hlt, M => by
    by_cases hrow0 : exists j : Fin cols, M ⟨0, Nat.zero_lt_succ rows⟩ j ≠ KField.zero
    · rcases hrow0 with ⟨jp, hjp⟩
      have hcols_pos : 0 < cols := Nat.lt_trans (Nat.zero_lt_succ rows) hlt
      cases cols with
      | zero => omega
      | succ c' =>
        have hlt' : rows < c' := Nat.lt_of_succ_lt_succ hlt
        let M' : Fin rows -> Fin c' -> F := fun i j =>
          fsub (M i.succ (succAbove jp j))
               (KField.mul (KField.mul (M i.succ jp) (KField.inv (M ⟨0, Nat.zero_lt_succ rows⟩ jp)))
                           (M ⟨0, Nat.zero_lt_succ rows⟩ (succAbove jp j)))
        rcases exists_nonzero_ker_of_lt rows c' hlt' M' with ⟨v', ⟨j0, hj0⟩, hv'⟩
        let alpha : F := KField.neg (KField.mul (KField.inv (M ⟨0, Nat.zero_lt_succ rows⟩ jp))
          (fsum (fun j : Fin c' => KField.mul (M ⟨0, Nat.zero_lt_succ rows⟩ (succAbove jp j)) (v' j))))
        let v : Fin (c' + 1) -> F := fun k =>
          if h : k = jp then alpha
          else
            let j : Fin c' := if hlt2 : k.val < jp.val then ⟨k.val, by omega⟩ else ⟨k.val - 1, by omega⟩
            v' j
        have hv_jp : v jp = alpha := by simp [v]
        have hv_succAbove : forall j : Fin c', v (succAbove jp j) = v' j := by
          intro j
          have hne : succAbove jp j ≠ jp := succAbove_ne jp j
          simp only [v, hne, dite_false]
          by_cases hcmp : j.val < jp.val
          · have hval : (succAbove jp j).val = j.val := by
              unfold succAbove; simp only [hcmp, dite_true]
            simp only [hval, hcmp, dite_true]
          · have hval : (succAbove jp j).val = j.val + 1 := by
              unfold succAbove; simp only [hcmp, dite_false]
            have hnot : ¬ (j.val + 1 < jp.val) := by omega
            simp only [hval, hnot, dite_false]
            have hidx : (⟨j.val + 1 - 1, by have := j.isLt; omega⟩ : Fin c') = j := by ext; simp
            rw [hidx]
        have hdot_split : forall (row : Fin (c' + 1) -> F),
            fdot row v = KField.add (KField.mul (row jp) alpha)
              (fsum (fun j : Fin c' => KField.mul (row (succAbove jp j)) (v' j))) := by
          intro row
          let g : Fin (c' + 1) -> F := fun k => if k = jp then KField.zero else KField.mul (row k) (v k)
          have hsum_eq : fdot row v = KField.add (KField.mul (row jp) (v jp)) (fsum g) := by
            unfold fdot
            have hsplit : (fun k : Fin (c' + 1) => KField.mul (row k) (v k)) =
                (fun k => KField.add (if k = jp then KField.mul (row k) (v k) else KField.zero) (g k)) := by
              funext k
              by_cases hk : k = jp
              · simp only [g, hk, ite_true, fadd_zero]
              · simp only [g, hk, ite_false, KField.zero_add]
            rw [hsplit, fsum_add]
            congr 1
            rw [fsum_single jp]
            · simp only [ite_true]
            · intro i hi; simp only [hi, ite_false]
          rw [hsum_eq, hv_jp]
          congr 1
          rw [fsum_drop jp g (by simp only [g, ite_true])]
          apply fsum_congr
          intro j
          have hne : succAbove jp j ≠ jp := succAbove_ne jp j
          simp only [g, hne, ite_false, hv_succAbove]
        refine ⟨v, ⟨succAbove jp j0, ?_⟩, ?_⟩
        · rw [hv_succAbove]; exact hj0
        · intro i
          cases i using Fin.cases with
          | zero =>
            rw [hdot_split]
            have h0eq : (0 : Fin (rows + 1)) = ⟨0, Nat.zero_lt_succ rows⟩ := rfl
            rw [h0eq]
            simp only [alpha, fmul_neg]
            rw [← KField.mul_assoc, KField.mul_inv_cancel _ hjp, KField.one_mul, fneg_add]
          | succ i' =>
            rw [hdot_split]
            have hzero := hv' i'
            unfold fdot M' fsub at hzero
            rw [fsum_congr (fun j => fright_distrib _ _ _), fsum_add] at hzero
            have hterm2 :
                fsum (fun j : Fin c' => KField.mul
                  (KField.neg (KField.mul (KField.mul (M i'.succ jp) (KField.inv (M ⟨0, Nat.zero_lt_succ rows⟩ jp)))
                    (M ⟨0, Nat.zero_lt_succ rows⟩ (succAbove jp j)))) (v' j)) =
                KField.mul (M i'.succ jp) alpha := by
              simp only [alpha, fmul_neg]
              rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_neg]
              apply fsum_congr
              intro j
              rw [fneg_mul, KField.mul_assoc, KField.mul_assoc]
            rw [hterm2, KField.add_comm] at hzero
            exact hzero
    · -- Row 0 is identically zero; recurse on remaining rows
      have h0 : forall j : Fin cols, M ⟨0, Nat.zero_lt_succ rows⟩ j = KField.zero := by
        intro j
        exact Classical.byContradiction (fun hne => hrow0 ⟨j, hne⟩)
      have hlt' : rows < cols := Nat.lt_trans (Nat.lt_succ_self rows) hlt
      rcases exists_nonzero_ker_of_lt rows cols hlt' (fun i => M i.succ) with ⟨v, hv_nz, hv_ker⟩
      refine ⟨v, hv_nz, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        unfold fdot
        have h0eq : (0 : Fin (rows + 1)) = ⟨0, Nat.zero_lt_succ rows⟩ := rfl
        rw [h0eq, ← fsum_zero cols]
        apply fsum_congr
        intro j
        rw [h0 j, fzero_mul]
      | succ i' => exact hv_ker i'

/-! ## Section 4: Polynomial Multiplication & Truncated Polynomial Algebra Bilinear Schemes -/

/-- Full polynomial multiplication `P_{m,n} : F^m x F^n -> F^{m+n-1}` (with `m, n >= 1`). -/
def polyMulCoeff (m n : Nat) (a : Fin m -> F) (b : Fin n -> F) (k : Fin (m + n - 1)) : F :=
  fsum (fun i : Fin m =>
    fsum (fun j : Fin n =>
      if i.val + j.val = k.val then KField.mul (a i) (b j) else KField.zero))

/-- Truncated polynomial multiplication `F[X]/(X^d) : F^d x F^d -> F^d`. -/
def truncMulCoeff (d : Nat) (a b : Fin d -> F) (k : Fin d) : F :=
  fsum (fun i : Fin d =>
    fsum (fun j : Fin d =>
      if i.val + j.val = k.val then KField.mul (a i) (b j) else KField.zero))

/-- A rank-`R` bilinear scheme for full polynomial multiplication `P_{m,n}`. -/
structure PolyScheme (F : Type) [KField F] (m n R : Nat) where
  u : Fin R -> Fin m -> F
  v : Fin R -> Fin n -> F
  w : Fin R -> Fin (m + n - 1) -> F
  valid : forall (a : Fin m -> F) (b : Fin n -> F) (k : Fin (m + n - 1)),
    fsum (fun r : Fin R => KField.mul (KField.mul (fdot (u r) a) (fdot (v r) b)) (w r k)) =
    polyMulCoeff m n a b k

/-- A rank-`R` bilinear scheme for truncated polynomial multiplication `F[X]/(X^d)`. -/
structure TruncScheme (F : Type) [KField F] (d R : Nat) where
  u : Fin R -> Fin d -> F
  v : Fin R -> Fin d -> F
  w : Fin R -> Fin d -> F
  valid : forall (a b : Fin d -> F) (k : Fin d),
    fsum (fun r : Fin R => KField.mul (KField.mul (fdot (u r) a) (fdot (v r) b)) (w r k)) =
    truncMulCoeff d a b k

theorem polyMulCoeff_eVec {m n : Nat} (i0 : Fin m) (j0 : Fin n) (k : Fin (m + n - 1)) :
    polyMulCoeff (F := F) m n (eVec i0) (eVec j0) k =
    if i0.val + j0.val = k.val then KField.one else KField.zero := by
  unfold polyMulCoeff eVec
  rw [fsum_single i0]
  · rw [fsum_single j0]
    · simp only [ite_true, KField.one_mul]
    · intro j hj; simp only [hj, ite_false, fmul_zero]; by_cases h : i0.val + j.val = k.val <;> simp only [h, ite_true, ite_false]
  · intro i hi
    conv => rhs; rw [← fsum_zero n]
    apply fsum_congr
    intro j
    simp only [hi, ite_false, fzero_mul]; by_cases h : i.val + j.val = k.val <;> simp only [h, ite_true, ite_false]

theorem truncMulCoeff_eVec {d : Nat} (i0 j0 k : Fin d) :
    truncMulCoeff (F := F) d (eVec i0) (eVec j0) k =
    if i0.val + j0.val = k.val then KField.one else KField.zero := by
  unfold truncMulCoeff eVec
  rw [fsum_single i0]
  · rw [fsum_single j0]
    · simp only [ite_true, KField.one_mul]
    · intro j hj; simp only [hj, ite_false, fmul_zero]; by_cases h : i0.val + j.val = k.val <;> simp only [h, ite_true, ite_false]
  · intro i hi
    conv => rhs; rw [← fsum_zero d]
    apply fsum_congr
    intro j
    simp only [hi, ite_false, fzero_mul]; by_cases h : i.val + j.val = k.val <;> simp only [h, ite_true, ite_false]

/-- Any rank-`R` scheme for `P_{d,d}` restricts to a rank-`R` scheme for `F[X]/(X^d)`. -/
def polyScheme_to_trunc {d R : Nat} (hd : 0 < d) (S : PolyScheme F d d R) : TruncScheme F d R where
  u := S.u
  v := S.v
  w := fun r k => S.w r ⟨k.val, by have := k.isLt; omega⟩
  valid := fun a b k => by
    have h := S.valid a b ⟨k.val, by have := k.isLt; omega⟩
    exact h

/-! ## Section 5: Universal Lower Bounds `R_F(P_{m,n}) >= m + n - 1` and `R_F(F[X]/(X^d)) >= 2d - 1` -/

/-- Every basis vector `e_k` (`k < m + n - 1`) is realized as `e_{i0} * e_{j0}` in `P_{m,n}`. -/
theorem poly_basis_surjective {m n : Nat} (hm : 0 < m) (hn : 0 < n) (k : Fin (m + n - 1)) :
    exists (i0 : Fin m) (j0 : Fin n), i0.val + j0.val = k.val := by
  have hk := k.isLt
  by_cases h : k.val < m
  · exact ⟨⟨k.val, h⟩, ⟨0, hn⟩, Nat.add_zero k.val⟩
  · exact ⟨⟨m - 1, by omega⟩, ⟨k.val - (m - 1), by omega⟩, by simp; omega⟩

/-- Universal Lower Bound 1: `R_F(P_{m,n}) >= m + n - 1` for all `m, n >= 1` and arbitrary `F`. -/
theorem poly_rank_ge {m n R : Nat} (hm : 0 < m) (hn : 0 < n) (S : PolyScheme F m n R) :
    m + n - 1 ≤ R := by
  exact Classical.byContradiction fun hlt => by
    have hlt' : R < m + n - 1 := Nat.lt_of_not_ge hlt
    rcases exists_nonzero_ker_of_lt R (m + n - 1) hlt' S.w with ⟨f, ⟨k0, hk0⟩, hf⟩
    rcases poly_basis_surjective hm hn k0 with ⟨i0, j0, hij⟩
    have hdot_zero : fdot f (polyMulCoeff m n (eVec i0) (eVec j0)) = KField.zero := by
      unfold fdot
      have hsub : (fun k : Fin (m + n - 1) => KField.mul (f k) (polyMulCoeff m n (eVec i0) (eVec j0) k)) =
          (fun k => fsum (fun r : Fin R =>
            KField.mul (KField.mul (fdot (S.u r) (eVec i0)) (fdot (S.v r) (eVec j0)))
                       (KField.mul (S.w r k) (f k)))) := by
        funext k
        rw [← S.valid (eVec i0) (eVec j0) k, ← fsum_mul_left]
        apply fsum_congr
        intro r
        rw [KField.mul_comm (f k), KField.mul_assoc]
      rw [hsub, fsum_comm, ← fsum_zero R]
      apply fsum_congr
      intro r
      rw [fsum_mul_left, show fsum (fun k => KField.mul (S.w r k) (f k)) = fdot (S.w r) f from rfl,
          hf r, fmul_zero]
    have hdot_nz : fdot f (polyMulCoeff m n (eVec i0) (eVec j0)) = f k0 := by
      unfold fdot
      rw [fsum_single k0]
      · rw [polyMulCoeff_eVec, hij]; simp only [ite_true, fmul_one]
      · intro k hk
        rw [polyMulCoeff_eVec, hij]
        have hne : k0.val ≠ k.val := fun heq => hk (Fin.ext heq.symm)
        simp only [hne, ite_false, fmul_zero]
    rw [hdot_nz] at hdot_zero
    exact hk0 hdot_zero

/-- Double-substitution step for `F[X]/(X^{d+1})`: eliminates both `a_d` and `b_d`,
    removing two distinct rank-1 terms and yielding a valid scheme for `F[X]/(X^d)`. -/
theorem trunc_double_step {d R : Nat} (hd : 0 < d) (S : TruncScheme F (d + 1) R) :
    exists R', R = R' + 2 ∧ Nonempty (TruncScheme F d R') := by
  let ad : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  let z0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
  -- Step 1: evaluate at a = e_d, b = e_0 -> (e_d * e_0)_d = 1 != 0, so some r1 has u r1 d != 0
  have h1 := S.valid (eVec ad) (eVec z0) ad
  rw [truncMulCoeff_eVec] at h1
  have h1_rhs : (if ad.val + z0.val = ad.val then (KField.one : F) else KField.zero) = KField.one := by
    simp only [ad, z0, Nat.add_zero, ite_true]
  rw [h1_rhs] at h1
  have hex1 : exists r1 : Fin R, S.u r1 ad ≠ KField.zero := by
    exact Classical.byContradiction fun hall => by
      have hz : forall r : Fin R, S.u r ad = KField.zero := fun r =>
        Classical.byContradiction (fun hne => hall ⟨r, hne⟩)
      have h0 : fsum (fun r : Fin R => KField.mul (KField.mul (fdot (S.u r) (eVec ad)) (fdot (S.v r) (eVec z0))) (S.w r ad)) = KField.zero := by
        rw [← fsum_zero R]; apply fsum_congr; intro r
        rw [fdot_eVec_right, hz r, fzero_mul, fzero_mul]
      rw [h0] at h1
      exact KField.zero_ne_one h1
  rcases hex1 with ⟨r1, hr1⟩
  cases R with
  | zero => exact Fin.elim0 r1
  | succ R1 =>
    -- Substitution phi(a') kills u r1
    let invU : F := KField.inv (S.u r1 ad)
    let phi : (Fin d -> F) -> (Fin (d + 1) -> F) := fun a' i =>
      if hi : i.val < d then a' ⟨i.val, hi⟩
      else KField.neg (KField.mul invU (fsum (fun j : Fin d => KField.mul (S.u r1 j.castSucc) (a' j))))
    have hphi_cast : forall (a' : Fin d -> F) (i : Fin d), phi a' i.castSucc = a' i := by
      intro a' i; simp [phi, i.isLt]
    have hphi_d : forall (a' : Fin d -> F),
        phi a' ad = KField.neg (KField.mul invU (fsum (fun j : Fin d => KField.mul (S.u r1 j.castSucc) (a' j)))) := by
      intro a'; simp [phi, ad]
    have hdot_phi : forall (r : Fin (R1 + 1)) (a' : Fin d -> F),
        fdot (S.u r) (phi a') =
        fsum (fun i : Fin d => KField.mul (fsub (S.u r i.castSucc) (KField.mul (KField.mul (S.u r ad) invU) (S.u r1 i.castSucc))) (a' i)) := by
      intro r a'
      unfold fdot
      rw [fsum_snoc]
      have hc : fsum (fun i : Fin d => KField.mul (S.u r i.castSucc) (phi a' i.castSucc)) =
                fsum (fun i : Fin d => KField.mul (S.u r i.castSucc) (a' i)) :=
        fsum_congr (fun i => by rw [hphi_cast])
      rw [hc, hphi_d]
      have hrhs : fsum (fun i : Fin d => KField.mul (fsub (S.u r i.castSucc) (KField.mul (KField.mul (S.u r ad) invU) (S.u r1 i.castSucc))) (a' i)) =
                  KField.add (fsum (fun i : Fin d => KField.mul (S.u r i.castSucc) (a' i)))
                             (fsum (fun i : Fin d => KField.neg (KField.mul (KField.mul (KField.mul (S.u r ad) invU) (S.u r1 i.castSucc)) (a' i)))) := by
        rw [← fsum_add]
        apply fsum_congr; intro i
        unfold fsub; rw [fright_distrib, fneg_mul]
      rw [hrhs]
      congr 1
      rw [fmul_neg, ← KField.mul_assoc, ← fsum_mul_left, ← fsum_neg]
      apply fsum_congr; intro i
      congr 1
      exact (KField.mul_assoc (KField.mul (S.u r ad) invU) (S.u r1 i.castSucc) (a' i)).symm
    have hr1_zero : forall a' : Fin d -> F, fdot (S.u r1) (phi a') = KField.zero := by
      intro a'
      rw [hdot_phi r1 a', ← fsum_zero d]
      apply fsum_congr; intro i
      rw [KField.mul_inv_cancel _ hr1, KField.one_mul, fsub_self, fzero_mul]
    -- Step 2: evaluate at a = phi(e_0'), b = e_d -> (phi(e_0') * e_d)_d = phi(e_0')_0 * 1 = 1 != 0
    let e0' : Fin d -> F := eVec ⟨0, hd⟩
    have h2 := S.valid (phi e0') (eVec ad) ad
    rw [fsum_drop r1 _ (by rw [hr1_zero, fzero_mul, fzero_mul])] at h2
    have h2_rhs : truncMulCoeff (d + 1) (phi e0') (eVec ad) ad = KField.one := by
      unfold truncMulCoeff
      rw [fsum_single z0]
      · rw [fsum_single ad]
        · have hz0_eq : z0 = (⟨0, hd⟩ : Fin d).castSucc := by ext; rfl
          have hcond : z0.val + ad.val = ad.val := Nat.zero_add d
          simp only [hcond, ite_true]
          rw [hz0_eq, hphi_cast]
          simp only [e0', eVec, ite_true, KField.one_mul]
        · intro j hj
          have hne : z0.val + j.val ≠ ad.val := by
            intro heq; apply hj; ext; simp only [z0, ad] at heq ⊢; omega
          simp only [hne, ite_false]
      · intro i hi
        conv => rhs; rw [← fsum_zero (d + 1)]
        apply fsum_congr; intro j
        by_cases hj : j = ad
        · subst hj
          have hne : i.val + ad.val ≠ ad.val := by
            intro heq; apply hi; ext; simp only [z0, ad] at heq ⊢; omega
          simp only [hne, ite_false]
        · simp only [eVec, hj, ite_false, fmul_zero]
          by_cases h : i.val + j.val = ad.val <;> simp only [h, ite_true, ite_false]
    rw [h2_rhs] at h2
    -- Find r2' : Fin R1 such that S.v (succAbove r1 r2') ad != 0
    have hex2 : exists r2' : Fin R1, S.v (succAbove r1 r2') ad ≠ KField.zero := by
      exact Classical.byContradiction fun hall => by
        have hz : forall r : Fin R1, S.v (succAbove r1 r) ad = KField.zero := fun r =>
          Classical.byContradiction (fun hne => hall ⟨r, hne⟩)
        have h0 : fsum (fun r : Fin R1 =>
            KField.mul (KField.mul (fdot (S.u (succAbove r1 r)) (phi e0')) (fdot (S.v (succAbove r1 r)) (eVec ad)))
                       (S.w (succAbove r1 r) ad)) = KField.zero := by
          rw [← fsum_zero R1]; apply fsum_congr; intro r
          rw [fdot_eVec_right, hz r, fmul_zero, fzero_mul]
        rw [h0] at h2
        exact KField.zero_ne_one h2
    rcases hex2 with ⟨r2', hr2'⟩
    cases R1 with
    | zero => exact Fin.elim0 r2'
    | succ R' =>
      refine ⟨R', rfl, ⟨?_⟩⟩
      let r2 : Fin (R' + 2) := succAbove r1 r2'
      let invV : F := KField.inv (S.v r2 ad)
      let psi : (Fin d -> F) -> (Fin (d + 1) -> F) := fun b' j =>
        if hj : j.val < d then b' ⟨j.val, hj⟩
        else KField.neg (KField.mul invV (fsum (fun l : Fin d => KField.mul (S.v r2 l.castSucc) (b' l))))
      have hpsi_cast : forall (b' : Fin d -> F) (j : Fin d), psi b' j.castSucc = b' j := by
        intro b' j; simp [psi, j.isLt]
      have hpsi_d : forall (b' : Fin d -> F),
          psi b' ad = KField.neg (KField.mul invV (fsum (fun l : Fin d => KField.mul (S.v r2 l.castSucc) (b' l)))) := by
        intro b'; simp [psi, ad]
      have hdot_psi : forall (r : Fin (R' + 2)) (b' : Fin d -> F),
          fdot (S.v r) (psi b') =
          fsum (fun j : Fin d => KField.mul (fsub (S.v r j.castSucc) (KField.mul (KField.mul (S.v r ad) invV) (S.v r2 j.castSucc))) (b' j)) := by
        intro r b'
        unfold fdot
        rw [fsum_snoc]
        have hc : fsum (fun j : Fin d => KField.mul (S.v r j.castSucc) (psi b' j.castSucc)) =
                  fsum (fun j : Fin d => KField.mul (S.v r j.castSucc) (b' j)) :=
          fsum_congr (fun j => by rw [hpsi_cast])
        rw [hc, hpsi_d]
        have hrhs : fsum (fun j : Fin d => KField.mul (fsub (S.v r j.castSucc) (KField.mul (KField.mul (S.v r ad) invV) (S.v r2 j.castSucc))) (b' j)) =
                    KField.add (fsum (fun j : Fin d => KField.mul (S.v r j.castSucc) (b' j)))
                               (fsum (fun j : Fin d => KField.neg (KField.mul (KField.mul (KField.mul (S.v r ad) invV) (S.v r2 j.castSucc)) (b' j)))) := by
          rw [← fsum_add]
          apply fsum_congr; intro j
          unfold fsub; rw [fright_distrib, fneg_mul]
        rw [hrhs]
        congr 1
        rw [fmul_neg, ← KField.mul_assoc, ← fsum_mul_left, ← fsum_neg]
        apply fsum_congr; intro j
        congr 1
        exact (KField.mul_assoc (KField.mul (S.v r ad) invV) (S.v r2 j.castSucc) (b' j)).symm
      have hr2_zero : forall b' : Fin d -> F, fdot (S.v r2) (psi b') = KField.zero := by
        intro b'
        rw [hdot_psi r2 b', ← fsum_zero d]
        apply fsum_congr; intro j
        rw [KField.mul_inv_cancel _ hr2', KField.one_mul, fsub_self, fzero_mul]
      let u' : Fin R' -> Fin d -> F := fun r i =>
        let rorig := succAbove r1 (succAbove r2' r)
        fsub (S.u rorig i.castSucc) (KField.mul (KField.mul (S.u rorig ad) invU) (S.u r1 i.castSucc))
      let v' : Fin R' -> Fin d -> F := fun r j =>
        let rorig := succAbove r1 (succAbove r2' r)
        fsub (S.v rorig j.castSucc) (KField.mul (KField.mul (S.v rorig ad) invV) (S.v r2 j.castSucc))
      let w' : Fin R' -> Fin d -> F := fun r k => S.w (succAbove r1 (succAbove r2' r)) k.castSucc
      refine ⟨u', v', w', ?_⟩
      intro a' b' k
      have hval := S.valid (phi a') (psi b') k.castSucc
      rw [fsum_drop r1 _ (by rw [hr1_zero, fzero_mul, fzero_mul])] at hval
      rw [fsum_drop r2' _ (by rw [hr2_zero, fmul_zero, fzero_mul])] at hval
      have hlhs : fsum (fun r : Fin R' => KField.mul (KField.mul (fdot (u' r) a') (fdot (v' r) b')) (w' r k)) =
                  fsum (fun r : Fin R' =>
                    KField.mul (KField.mul (fdot (S.u (succAbove r1 (succAbove r2' r))) (phi a'))
                                           (fdot (S.v (succAbove r1 (succAbove r2' r))) (psi b')))
                               (S.w (succAbove r1 (succAbove r2' r)) k.castSucc)) := by
        apply fsum_congr; intro r
        rw [hdot_phi, hdot_psi]; rfl
      rw [hlhs, hval]
      -- Show truncMulCoeff (d+1) (phi a') (psi b') k.castSucc = truncMulCoeff d a' b' k
      unfold truncMulCoeff
      rw [fsum_snoc]
      have hlast_i : fsum (fun j : Fin (d + 1) =>
          if ad.val + j.val = k.castSucc.val then KField.mul (phi a' ad) (psi b' j) else KField.zero) = KField.zero := by
        conv => rhs; rw [← fsum_zero (d + 1)]
        apply fsum_congr; intro j
        have hne : ad.val + j.val ≠ k.castSucc.val := by have := k.isLt; simp only [ad, Fin.val_castSucc]; omega
        simp only [hne, ite_false]
      rw [hlast_i, fadd_zero]
      apply fsum_congr; intro i
      rw [fsum_snoc]
      have hlast_j : (if i.castSucc.val + ad.val = k.castSucc.val then KField.mul (phi a' i.castSucc) (psi b' ad) else KField.zero) = KField.zero := by
        have hne : i.castSucc.val + ad.val ≠ k.castSucc.val := by have := i.isLt; have := k.isLt; simp only [ad, Fin.val_castSucc]; omega
        simp only [hne, ite_false]
      rw [hlast_j, fadd_zero]
      apply fsum_congr; intro j
      rw [hphi_cast, hpsi_cast]
      rfl

/-- Universal Lower Bound 2 (Winograd 1977 / Fiduccia-Zalcstein 1977):
    `R_F(F[X]/(X^d)) >= 2 * d - 1` for ALL `d >= 1` and EVERY field `F`. -/
theorem trunc_rank_ge : forall (d : Nat), 0 < d -> forall (R : Nat), TruncScheme F d R -> 2 * d - 1 ≤ R
  | 0, hd, _, _ => absurd hd (Nat.lt_irrefl 0)
  | 1, _, R, S => by
    cases R with
    | zero =>
      have h := S.valid (eVec ⟨0, Nat.zero_lt_succ 0⟩) (eVec ⟨0, Nat.zero_lt_succ 0⟩) ⟨0, Nat.zero_lt_succ 0⟩
      rw [truncMulCoeff_eVec] at h
      simp only [fsum, ite_true] at h
      exact absurd h KField.zero_ne_one
    | succ R' => omega
  | d + 2, _, R, S => by
    rcases trunc_double_step (Nat.zero_lt_succ d) S with ⟨R', hR, ⟨S'⟩⟩
    have ih := trunc_rank_ge (d + 1) (Nat.zero_lt_succ d) R' S'
    omega

/-! ## Section 6: Exact Rank-1 Hankel Functional Classification & Winograd Field-Cardinality Obstruction -/

/-- A functional `f : Fin (m + n - 1) -> F` is rank-1 on `P_{m,n}` if `f(a * b) = u(a) * v(b)`. -/
def IsRank1Hankel {m n : Nat} (f : Fin (m + n - 1) -> F) : Prop :=
  exists (u : Fin m -> F) (v : Fin n -> F),
    forall (i : Fin m) (j : Fin n),
      f ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ = KField.mul (u i) (v j)

/-- Helper: every `2 x 2` Hankel minor vanishes for a rank-1 Hankel functional. -/
theorem rank1_hankel_minor {m n : Nat} {f : Fin (m + n - 1) -> F}
    (h : IsRank1Hankel f) (i1 i2 : Fin m) (j1 j2 : Fin n) :
    KField.mul (f ⟨i1.val + j1.val, by have := i1.isLt; have := j1.isLt; omega⟩)
               (f ⟨i2.val + j2.val, by have := i2.isLt; have := j2.isLt; omega⟩) =
    KField.mul (f ⟨i1.val + j2.val, by have := i1.isLt; have := j2.isLt; omega⟩)
               (f ⟨i2.val + j1.val, by have := i2.isLt; have := j1.isLt; omega⟩) := by
  rcases h with ⟨u, v, huv⟩
  rw [huv i1 j1, huv i2 j2, huv i1 j2, huv i2 j1]
  rw [KField.mul_assoc, KField.mul_assoc]
  apply congrArg (KField.mul (u i1))
  rw [← KField.mul_assoc, ← KField.mul_assoc, KField.mul_comm (v j1) (u i2), KField.mul_comm (v j2) (u i2)]
  rw [KField.mul_assoc, KField.mul_assoc, KField.mul_comm (v j1) (v j2)]

/-- Consecutive Hankel minor: `f(k-1) * f(k+1) = f(k) * f(k)` for `1 <= k <= m + n - 3` (when `m, n >= 2`). -/
theorem rank1_hankel_step {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {f : Fin (m + n - 1) -> F} (h : IsRank1Hankel f)
    (k : Nat) (hk1 : 1 ≤ k) (hk2 : k + 1 < m + n - 1) :
    KField.mul (f ⟨k - 1, by omega⟩) (f ⟨k + 1, hk2⟩) =
    KField.mul (f ⟨k, by omega⟩) (f ⟨k, by omega⟩) := by
  by_cases hkm : k < m
  · let i1 : Fin m := ⟨k - 1, by omega⟩
    let i2 : Fin m := ⟨k, hkm⟩
    let j1 : Fin n := ⟨0, by omega⟩
    let j2 : Fin n := ⟨1, by omega⟩
    have hm' := rank1_hankel_minor h i1 i2 j1 j2
    have h1 : (⟨i1.val + j1.val, by have := i1.isLt; have := j1.isLt; omega⟩ : Fin (m + n - 1)) = ⟨k - 1, by omega⟩ := by ext; simp [i1, j1]
    have h2 : (⟨i2.val + j2.val, by have := i2.isLt; have := j2.isLt; omega⟩ : Fin (m + n - 1)) = ⟨k + 1, hk2⟩ := by ext; simp [i2, j2]
    have h3 : (⟨i1.val + j2.val, by have := i1.isLt; have := j2.isLt; omega⟩ : Fin (m + n - 1)) = ⟨k, by omega⟩ := by ext; simp [i1, j2]; omega
    have h4 : (⟨i2.val + j1.val, by have := i2.isLt; have := j1.isLt; omega⟩ : Fin (m + n - 1)) = ⟨k, by omega⟩ := by ext; simp [i2, j1]
    rw [h1, h2, h3, h4] at hm'
    exact hm'
  · let i1 : Fin m := ⟨m - 2, by omega⟩
    let i2 : Fin m := ⟨m - 1, by omega⟩
    let j1 : Fin n := ⟨k + 1 - m, by omega⟩
    let j2 : Fin n := ⟨k + 2 - m, by omega⟩
    have hm' := rank1_hankel_minor h i1 i2 j1 j2
    have h1 : (⟨i1.val + j1.val, by have := i1.isLt; have := j1.isLt; omega⟩ : Fin (m + n - 1)) = ⟨k - 1, by omega⟩ := by ext; simp [i1, j1]; omega
    have h2 : (⟨i2.val + j2.val, by have := i2.isLt; have := j2.isLt; omega⟩ : Fin (m + n - 1)) = ⟨k + 1, hk2⟩ := by ext; simp [i2, j2]; omega
    have h3 : (⟨i1.val + j2.val, by have := i1.isLt; have := j2.isLt; omega⟩ : Fin (m + n - 1)) = ⟨k, by omega⟩ := by ext; simp [i1, j2]; omega
    have h4 : (⟨i2.val + j1.val, by have := i2.isLt; have := j1.isLt; omega⟩ : Fin (m + n - 1)) = ⟨k, by omega⟩ := by ext; simp [i2, j1]; omega
    rw [h1, h2, h3, h4] at hm'
    exact hm'

/-- Exact Classification of Nonzero Rank-1 Hankel Functionals (`m, n >= 2`, arbitrary `F`):
    either `f` is a scalar multiple of `e_{m+n-2}^*` (infinity), or `f k = c * alpha^k` for `c != 0`. -/
theorem rank1_hankel_classify {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {f : Fin (m + n - 1) -> F} (h : IsRank1Hankel f)
    (hnz : exists k : Fin (m + n - 1), f k ≠ KField.zero) :
    (exists c : F, c ≠ KField.zero ∧ forall k : Fin (m + n - 1),
      f k = if k.val = m + n - 2 then c else KField.zero) ∨
    (exists (c alpha : F), c ≠ KField.zero ∧ forall k : Fin (m + n - 1),
      f k = KField.mul c (fpow alpha k.val)) := by
  by_cases h0 : f ⟨0, by omega⟩ = KField.zero
  · -- Case 1: f 0 = 0 implies f k = 0 for all k < m + n - 2
    left
    have hvanish : forall (t : Nat) (ht : t < m + n - 2), f ⟨t, by omega⟩ = KField.zero := by
      intro t
      induction t with
      | zero => intro _; exact h0
      | succ t ih =>
        intro ht
        have hprev : f ⟨t, by omega⟩ = KField.zero := ih (by omega)
        have hst := rank1_hankel_step hm hn h (t + 1) (by omega) (by omega)
        have hsub : (⟨t + 1 - 1, by omega⟩ : Fin (m + n - 1)) = ⟨t, by omega⟩ := by ext; simp
        rw [hsub, hprev, fzero_mul] at hst
        rcases fmul_eq_zero hst.symm with hz | hz <;> exact hz
    let topK : Fin (m + n - 1) := ⟨m + n - 2, by omega⟩
    have htop_nz : f topK ≠ KField.zero := by
      intro htz
      rcases hnz with ⟨k, hk⟩
      have hkl := k.isLt
      by_cases hkt : k.val = m + n - 2
      · have heq : k = topK := by ext; exact hkt
        rw [heq] at hk; exact hk htz
      · exact hk (hvanish k.val (by omega))
    refine ⟨f topK, htop_nz, ?_⟩
    intro k
    have hkl := k.isLt
    by_cases hkt : k.val = m + n - 2
    · simp only [hkt, ite_true]
      congr 1; ext; exact hkt
    · simp only [hkt, ite_false]
      exact hvanish k.val (by omega)
  · -- Case 2: f 0 != 0 -> geometric progression f k = f 0 * alpha^k with alpha = f 1 / f 0
    right
    let c : F := f ⟨0, by omega⟩
    let alpha : F := KField.mul (f ⟨1, by omega⟩) (KField.inv c)
    refine ⟨c, alpha, h0, ?_⟩
    have hgeom : forall (t : Nat) (ht : t < m + n - 1), f ⟨t, ht⟩ = KField.mul c (fpow alpha t) := by
      -- Prove directly using u and v: u i = u 0 * alpha^i and v j = v 0 * alpha^j!
      rcases h with ⟨u, v, huv⟩
      have h0uv : KField.mul (u ⟨0, by omega⟩) (v ⟨0, by omega⟩) = c := (huv ⟨0, by omega⟩ ⟨0, by omega⟩).symm
      have hu0 : u ⟨0, by omega⟩ ≠ KField.zero := fun hz => h0 (by change c = KField.zero; rw [← h0uv, hz, fzero_mul])
      have hv0 : v ⟨0, by omega⟩ ≠ KField.zero := fun hz => h0 (by change c = KField.zero; rw [← h0uv, hz, fmul_zero])
      have hv1 : v ⟨1, by omega⟩ = KField.mul (v ⟨0, by omega⟩) alpha := by
        have h01 := huv ⟨0, by omega⟩ ⟨1, by omega⟩
        simp only [Nat.zero_add] at h01
        -- u 0 * v 1 = f 1 = c * alpha = u 0 * (v 0 * alpha)
        have h1 : KField.mul (u ⟨0, by omega⟩) (v ⟨1, by omega⟩) =
                  KField.mul (u ⟨0, by omega⟩) (KField.mul (v ⟨0, by omega⟩) alpha) := by
          rw [← h01, ← KField.mul_assoc, h0uv]
          simp only [alpha]
          rw [KField.mul_comm c, KField.mul_assoc, finv_mul_cancel h0, fmul_one]
        have h2 := congrArg (KField.mul (KField.inv (u ⟨0, by omega⟩))) h1
        rw [← KField.mul_assoc, ← KField.mul_assoc, finv_mul_cancel hu0, KField.one_mul, KField.one_mul] at h2
        exact h2
      have hu1 : u ⟨1, by omega⟩ = KField.mul (u ⟨0, by omega⟩) alpha := by
        have h10 := huv ⟨1, by omega⟩ ⟨0, by omega⟩
        simp only [Nat.add_zero] at h10
        have h1 : KField.mul (v ⟨0, by omega⟩) (u ⟨1, by omega⟩) =
                  KField.mul (v ⟨0, by omega⟩) (KField.mul (u ⟨0, by omega⟩) alpha) := by
          rw [KField.mul_comm (v ⟨0, by omega⟩) (u ⟨1, by omega⟩), ← h10]
          rw [← KField.mul_assoc, KField.mul_comm (v ⟨0, by omega⟩) (u ⟨0, by omega⟩), h0uv]
          simp only [alpha]
          rw [KField.mul_comm c, KField.mul_assoc, finv_mul_cancel h0, fmul_one]
        have h2 := congrArg (KField.mul (KField.inv (v ⟨0, by omega⟩))) h1
        rw [← KField.mul_assoc, ← KField.mul_assoc, finv_mul_cancel hv0, KField.one_mul, KField.one_mul] at h2
        exact h2
      have hu_geom : forall (s : Nat) (hs : s < m), u ⟨s, hs⟩ = KField.mul (u ⟨0, by omega⟩) (fpow alpha s) := by
        intro s
        induction s with
        | zero => intro _; simp only [fpow, fmul_one]
        | succ s ihs =>
          intro hs
          have hprev := ihs (by omega)
          -- f (s + 1) = u s * v 1 = u (s + 1) * v 0
          have ha := huv ⟨s, by omega⟩ ⟨1, by omega⟩
          have hb := huv ⟨s + 1, hs⟩ ⟨0, by omega⟩
          have heq : (⟨s + 1, by omega⟩ : Fin (m + n - 1)) = ⟨s + 1 + 0, by omega⟩ := by ext; simp
          have hmul_eq : KField.mul (u ⟨s + 1, hs⟩) (v ⟨0, by omega⟩) =
                         KField.mul (KField.mul (u ⟨0, by omega⟩) (fpow alpha s)) (KField.mul (v ⟨0, by omega⟩) alpha) := by
            symm
            rw [← hprev, ← hv1, ← ha, heq, hb]
          have h1 : KField.mul (v ⟨0, by omega⟩) (u ⟨s + 1, hs⟩) =
                    KField.mul (v ⟨0, by omega⟩) (KField.mul (u ⟨0, by omega⟩) (fpow alpha (s + 1))) := by
            rw [KField.mul_comm (v ⟨0, by omega⟩) (u ⟨s + 1, hs⟩), hmul_eq]
            simp only [fpow]
            rw [KField.mul_assoc (u ⟨0, by omega⟩)]
            rw [KField.mul_comm (v ⟨0, by omega⟩) (KField.mul (u ⟨0, by omega⟩) _)]
            rw [KField.mul_assoc (u ⟨0, by omega⟩)]
            apply congrArg (KField.mul (u ⟨0, by omega⟩))
            rw [KField.mul_comm (KField.mul alpha (fpow alpha s)) (v ⟨0, by omega⟩)]
            rw [← KField.mul_assoc (fpow alpha s) (v ⟨0, by omega⟩) alpha]
            rw [KField.mul_comm (fpow alpha s) (v ⟨0, by omega⟩), KField.mul_assoc]
            rw [KField.mul_comm (fpow alpha s) alpha]
          have h2 := congrArg (KField.mul (KField.inv (v ⟨0, by omega⟩))) h1
          rw [← KField.mul_assoc, ← KField.mul_assoc, finv_mul_cancel hv0, KField.one_mul, KField.one_mul] at h2
          exact h2
      have hv_geom : forall (s : Nat) (hs : s < n), v ⟨s, hs⟩ = KField.mul (v ⟨0, by omega⟩) (fpow alpha s) := by
        intro s
        induction s with
        | zero => intro _; simp only [fpow, fmul_one]
        | succ s ihs =>
          intro hs
          have hprev := ihs (by omega)
          have ha := huv ⟨1, by omega⟩ ⟨s, by omega⟩
          have hb := huv ⟨0, by omega⟩ ⟨s + 1, hs⟩
          have heq : (⟨1 + s, by omega⟩ : Fin (m + n - 1)) = ⟨0 + (s + 1), by omega⟩ := by ext; simp; omega
          have hmul_eq : KField.mul (u ⟨0, by omega⟩) (v ⟨s + 1, hs⟩) =
                         KField.mul (KField.mul (u ⟨0, by omega⟩) alpha) (KField.mul (v ⟨0, by omega⟩) (fpow alpha s)) := by
            symm
            rw [← hprev, ← hu1, ← ha, heq, hb]
          have h1 : KField.mul (u ⟨0, by omega⟩) (v ⟨s + 1, hs⟩) =
                    KField.mul (u ⟨0, by omega⟩) (KField.mul (v ⟨0, by omega⟩) (fpow alpha (s + 1))) := by
            rw [hmul_eq]
            simp only [fpow]
            rw [KField.mul_assoc (u ⟨0, by omega⟩)]
            apply congrArg (KField.mul (u ⟨0, by omega⟩))
            rw [← KField.mul_assoc alpha, KField.mul_comm alpha (v ⟨0, by omega⟩), KField.mul_assoc]
          have h2 := congrArg (KField.mul (KField.inv (u ⟨0, by omega⟩))) h1
          rw [← KField.mul_assoc, ← KField.mul_assoc, finv_mul_cancel hu0, KField.one_mul, KField.one_mul] at h2
          exact h2
      intro t ht
      rcases poly_basis_surjective (by omega : 0 < m) (by omega : 0 < n) ⟨t, ht⟩ with ⟨i0, j0, hij⟩
      have hfin : (⟨t, ht⟩ : Fin (m + n - 1)) = ⟨i0.val + j0.val, by have := i0.isLt; have := j0.isLt; omega⟩ := by
        ext; exact hij.symm
      rw [hfin, huv i0 j0]
      have hui : u i0 = KField.mul (u ⟨0, by omega⟩) (fpow alpha i0.val) := hu_geom i0.val i0.isLt
      have hvj : v j0 = KField.mul (v ⟨0, by omega⟩) (fpow alpha j0.val) := hv_geom j0.val j0.isLt
      rw [hui, hvj]
      change KField.mul _ _ = KField.mul c (fpow alpha t)
      rw [← h0uv]
      have ht_eq : fpow alpha t = KField.mul (fpow alpha i0.val) (fpow alpha j0.val) := by
        have h' : t = i0.val + j0.val := hij.symm
        rw [h', fpow_add]
      rw [ht_eq, KField.mul_assoc, KField.mul_assoc]
      apply congrArg (KField.mul (u ⟨0, by omega⟩))
      rw [← KField.mul_assoc (fpow alpha i0.val), KField.mul_comm (fpow alpha i0.val) (v ⟨0, by omega⟩), KField.mul_assoc]
    intro k
    exact hgeom k.val k.isLt

/-- Dual basis construction: if `w : Fin D -> Fin D -> F` has `poly_rank_ge`-style spanning property
    (no nonzero `f` orthogonal to all `w r`), then for each `r` there exists `f_r` with `fdot (w s) f_r = delta_{r,s}`. -/
theorem dual_basis_exists {D : Nat} (w : Fin D -> Fin D -> F)
    (hspan : forall f : Fin D -> F, (forall r : Fin D, fdot (w r) f = KField.zero) -> forall k, f k = KField.zero) :
    exists dual : Fin D -> Fin D -> F,
      forall r s : Fin D, fdot (w s) (dual r) = if s = r then KField.one else KField.zero := by
  have hex_one : forall r : Fin D, exists f : Fin D -> F,
      forall s : Fin D, fdot (w s) f = if s = r then KField.one else KField.zero := by
    intro r
    cases D with
    | zero => exact Fin.elim0 r
    | succ D' =>
      let M : Fin D' -> Fin (D' + 1) -> F := fun i => w (succAbove r i)
      rcases exists_nonzero_ker_of_lt D' (D' + 1) (Nat.lt_succ_self D') M with ⟨f0, ⟨k0, hk0⟩, hf0⟩
      have hfr_nz : fdot (w r) f0 ≠ KField.zero := by
        intro hrz
        have hall : forall s : Fin (D' + 1), fdot (w s) f0 = KField.zero := by
          intro s
          by_cases hsr : s = r
          · rw [hsr]; exact hrz
          · rcases exists_succAbove_eq hsr with ⟨i, hi⟩
            rw [← hi]; exact hf0 i
        exact hk0 (hspan f0 hall k0)
      let invC : F := KField.inv (fdot (w r) f0)
      let f : Fin (D' + 1) -> F := fun k => KField.mul invC (f0 k)
      refine ⟨f, ?_⟩
      intro s
      have hdot_scale : fdot (w s) f = KField.mul invC (fdot (w s) f0) := by
        unfold fdot f
        rw [← fsum_mul_left]
        apply fsum_congr; intro k
        rw [← KField.mul_assoc, KField.mul_comm (w s k) invC, KField.mul_assoc]
      rw [hdot_scale]
      by_cases hsr : s = r
      · subst hsr; simp only [ite_true]; exact finv_mul_cancel hfr_nz
      · simp only [hsr, ite_false]
        rcases exists_succAbove_eq hsr with ⟨i, hi⟩
        rw [← hi, hf0 i, fmul_zero]
  exact ⟨fun r => Classical.choose (hex_one r), fun r s => Classical.choose_spec (hex_one r) s⟩

/-- Winograd's Universal Field-Cardinality Obstruction (`m, n >= 2`, arbitrary `F`):
    if `P_{m,n}` has a minimal-rank bilinear scheme of rank `m + n - 1`,
    then `F` MUST contain at least `m + n - 2` distinct elements (an injection `Fin (m + n - 2) -> F`). -/
theorem winograd_field_cardinality_obstruction {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (S : PolyScheme F m n (m + n - 1)) :
    exists alpha : Fin (m + n - 2) -> F, Function.Injective alpha := by
  let D := m + n - 1
  have hD : D = (m + n - 2) + 1 := by omega
  -- Step 1: S.w spans F^D
  have hspan : forall f : Fin D -> F, (forall r : Fin D, fdot (S.w r) f = KField.zero) -> forall k, f k = KField.zero := by
    intro f hf k0
    rcases poly_basis_surjective (by omega : 0 < m) (by omega : 0 < n) k0 with ⟨i0, j0, hij⟩
    have hdot_zero : fdot f (polyMulCoeff m n (eVec i0) (eVec j0)) = KField.zero := by
      unfold fdot
      have hsub : (fun k : Fin D => KField.mul (f k) (polyMulCoeff m n (eVec i0) (eVec j0) k)) =
          (fun k => fsum (fun r : Fin D =>
            KField.mul (KField.mul (fdot (S.u r) (eVec i0)) (fdot (S.v r) (eVec j0)))
                       (KField.mul (S.w r k) (f k)))) := by
        funext k
        rw [← S.valid (eVec i0) (eVec j0) k, ← fsum_mul_left]
        apply fsum_congr; intro r; rw [KField.mul_comm (f k), KField.mul_assoc]
      rw [hsub, fsum_comm, ← fsum_zero D]
      apply fsum_congr; intro r
      rw [fsum_mul_left, show fsum (fun k => KField.mul (S.w r k) (f k)) = fdot (S.w r) f from rfl,
          hf r, fmul_zero]
    have hdot_nz : fdot f (polyMulCoeff m n (eVec i0) (eVec j0)) = f k0 := by
      unfold fdot
      rw [fsum_single k0]
      · rw [polyMulCoeff_eVec, hij]; simp only [ite_true, fmul_one]
      · intro k hk
        rw [polyMulCoeff_eVec, hij]
        have hne : k0.val ≠ k.val := fun heq => hk (Fin.ext heq.symm)
        simp only [hne, ite_false, fmul_zero]
    rw [hdot_nz] at hdot_zero
    exact hdot_zero
  -- Step 2: Construct dual basis `dual : Fin D -> Fin D -> F`
  rcases dual_basis_exists S.w hspan with ⟨dual, hdual⟩
  -- Step 3: Each `dual r` is a nonzero rank-1 Hankel functional!
  have hrank1 : forall r : Fin D, IsRank1Hankel (m := m) (n := n) (dual r) := by
    intro r
    refine ⟨S.u r, S.v r, ?_⟩
    intro i j
    have hdot_eval : fdot (dual r) (polyMulCoeff m n (eVec i) (eVec j)) =
                     KField.mul (S.u r i) (S.v r j) := by
      unfold fdot
      have hsub : (fun k : Fin D => KField.mul (dual r k) (polyMulCoeff m n (eVec i) (eVec j) k)) =
          (fun k => fsum (fun s : Fin D =>
            KField.mul (KField.mul (fdot (S.u s) (eVec i)) (fdot (S.v s) (eVec j)))
                       (KField.mul (S.w s k) (dual r k)))) := by
        funext k
        rw [← S.valid (eVec i) (eVec j) k, ← fsum_mul_left]
        apply fsum_congr; intro s; rw [KField.mul_comm (dual r k), KField.mul_assoc]
      rw [hsub, fsum_comm, fsum_single r]
      · rw [fsum_mul_left, show fsum (fun k => KField.mul (S.w r k) (dual r k)) = fdot (S.w r) (dual r) from rfl,
            hdual r r]
        simp only [ite_true, fmul_one, fdot_eVec_right]
      · intro s hs
        rw [fsum_mul_left, show fsum (fun k => KField.mul (S.w s k) (dual r k)) = fdot (S.w s) (dual r) from rfl,
            hdual r s]
        simp only [hs, ite_false, fmul_zero]
    have hdot_k : fdot (dual r) (polyMulCoeff m n (eVec i) (eVec j)) =
                  dual r ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ := by
      unfold fdot
      rw [fsum_single ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩]
      · rw [polyMulCoeff_eVec]; simp only [ite_true, fmul_one]
      · intro k hk
        rw [polyMulCoeff_eVec]
        have hne : i.val + j.val ≠ k.val := fun heq => hk (Fin.ext heq.symm)
        simp only [hne, ite_false, fmul_zero]
    rw [← hdot_k]; exact hdot_eval
  have hnz : forall r : Fin D, exists k : Fin D, dual r k ≠ KField.zero := by
    intro r
    exact Classical.byContradiction fun hall => by
      have hz : forall k : Fin D, dual r k = KField.zero := fun k =>
        Classical.byContradiction (fun hne => hall ⟨k, hne⟩)
      have h1 := hdual r r
      simp only [ite_true] at h1
      have h0 : fdot (S.w r) (dual r) = KField.zero := by
        unfold fdot; rw [← fsum_zero D]; apply fsum_congr; intro k; rw [hz k, fmul_zero]
      rw [h0] at h1
      exact KField.zero_ne_one h1
  -- Step 4: Dual basis vectors cannot be nonzero scalar multiples of each other
  have hnot_prop : forall (r1 r2 : Fin D), r1 ≠ r2 ->
      forall (c : F), (forall k : Fin D, dual r1 k = KField.mul c (dual r2 k)) -> False := by
    intro r1 r2 hne c hprop
    have h1 := hdual r1 r1
    simp only [ite_true] at h1
    have h2 : fdot (S.w r1) (dual r1) = KField.mul c (fdot (S.w r1) (dual r2)) := by
      unfold fdot; rw [← fsum_mul_left]; apply fsum_congr; intro k
      rw [hprop k, ← KField.mul_assoc, KField.mul_comm (S.w r1 k) c, KField.mul_assoc]
    rw [h2, hdual r2 r1] at h1
    simp only [hne, ite_false, fmul_zero] at h1
    exact KField.zero_ne_one h1
  -- Step 5: At most ONE index rInf can be of infinity-type; all others have distinct finite alpha_r!
  let isInf : Fin D -> Prop := fun r =>
    exists c : F, c ≠ KField.zero ∧ forall k : Fin D,
      dual r k = if k.val = m + n - 2 then c else KField.zero
  have hinf_unique : forall r1 r2 : Fin D, isInf r1 -> isInf r2 -> r1 = r2 := by
    intro r1 r2 ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩
    exact Classical.byContradiction fun hne => by
      apply hnot_prop r1 r2 hne (KField.mul c1 (KField.inv c2))
      intro k
      rw [h1 k, h2 k]
      by_cases hk : k.val = m + n - 2
      · simp only [hk, ite_true, KField.mul_assoc, finv_mul_cancel hc2, fmul_one]
      · simp only [hk, ite_false, fmul_zero]
  -- Pick a distinguished index `rSkip : Fin ((m + n - 2) + 1)`
  let rSkipD : Fin D :=
    @dite _ (exists r : Fin D, isInf r) (Classical.propDecidable _)
      (fun h => Classical.choose h) (fun _ => ⟨0, by omega⟩)
  let rSkip : Fin ((m + n - 2) + 1) := Fin.cast hD rSkipD
  let idxOf : Fin (m + n - 2) -> Fin D := fun i => Fin.cast hD.symm (succAbove rSkip i)
  have hnot_inf_other : forall i : Fin (m + n - 2), ¬ isInf (idxOf i) := by
    intro i hi
    have hex : exists r : Fin D, isInf r := ⟨_, hi⟩
    have hrSkip : isInf rSkipD := by
      simp only [rSkipD, dite_true, hex]
      exact Classical.choose_spec hex
    have heq := hinf_unique (idxOf i) rSkipD hi hrSkip
    have hval : (succAbove rSkip i).val = rSkip.val := congrArg (fun x : Fin D => x.val) heq
    exact succAbove_ne rSkip i (Fin.ext hval)
  -- For every i : Fin (m + n - 2), the index idxOf i is finite-evaluation type!
  have hfin_eval : forall i : Fin (m + n - 2),
      exists (c alpha : F), c ≠ KField.zero ∧
        forall k : Fin D, dual (idxOf i) k = KField.mul c (fpow alpha k.val) := by
    intro i
    rcases rank1_hankel_classify hm hn (hrank1 (idxOf i)) (hnz (idxOf i)) with hinf | hfin
    · exact absurd hinf (hnot_inf_other i)
    · exact hfin
  let alpha : Fin (m + n - 2) -> F := fun i => Classical.choose (Classical.choose_spec (hfin_eval i))
  refine ⟨alpha, ?_⟩
  intro i1 i2 heq
  exact Classical.byContradiction fun hne => by
    have hr_ne : idxOf i1 ≠ idxOf i2 := by
      intro hrr
      apply hne
      apply succAbove_inj rSkip
      exact Fin.ext (congrArg (fun x : Fin D => x.val) hrr)
    let c1 := Classical.choose (hfin_eval i1)
    have hc1_spec := Classical.choose_spec (Classical.choose_spec (hfin_eval i1))
    let c2 := Classical.choose (hfin_eval i2)
    have hc2_spec := Classical.choose_spec (Classical.choose_spec (hfin_eval i2))
    apply hnot_prop (idxOf i1) (idxOf i2) hr_ne (KField.mul c1 (KField.inv c2))
    intro k
    rw [hc1_spec.2 k, hc2_spec.2 k]
    change KField.mul c1 (fpow (alpha i1) k.val) = KField.mul (KField.mul c1 (KField.inv c2)) (KField.mul c2 (fpow (alpha i2) k.val))
    rw [heq, KField.mul_assoc, ← KField.mul_assoc (KField.inv c2) c2, finv_mul_cancel hc2_spec.1, KField.one_mul]

/-! ## Section 7: Universal Toom-Cook / Lagrange Interpolation Upper Bound & Complete `iff` Dichotomy -/

/-- Evaluate a polynomial `p : Fin d -> F` at `x : F`. -/
def polyEval {d : Nat} (p : Fin d -> F) (x : F) : F :=
  fsum (fun i : Fin d => KField.mul (p i) (fpow x i.val))

theorem polyEval_add {d : Nat} (p q : Fin d -> F) (x : F) :
    polyEval (fun i => KField.add (p i) (q i)) x = KField.add (polyEval p x) (polyEval q x) := by
  unfold polyEval
  rw [← fsum_add]
  apply fsum_congr; intro i; rw [fright_distrib]

theorem polyEval_scale {d : Nat} (c : F) (p : Fin d -> F) (x : F) :
    polyEval (fun i => KField.mul c (p i)) x = KField.mul c (polyEval p x) := by
  unfold polyEval
  rw [← fsum_mul_left]
  apply fsum_congr; intro i; rw [KField.mul_assoc]

theorem polyEval_sub {d : Nat} (p q : Fin d -> F) (x : F) :
    polyEval (fun i => fsub (p i) (q i)) x = fsub (polyEval p x) (polyEval q x) := by
  unfold polyEval fsub
  rw [← fsum_neg, ← fsum_add]
  apply fsum_congr; intro i; rw [fright_distrib, fneg_mul]

/-- Evaluation is a ring homomorphism on `polyMulCoeff`. -/
theorem polyEval_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m -> F) (b : Fin n -> F) (x : F) :
    polyEval (polyMulCoeff m n a b) x = KField.mul (polyEval a x) (polyEval b x) := by
  unfold polyEval polyMulCoeff
  have h1 : fsum (fun k : Fin (m + n - 1) =>
      KField.mul (fsum (fun i : Fin m => fsum (fun j : Fin n =>
        if i.val + j.val = k.val then KField.mul (a i) (b j) else KField.zero))) (fpow x k.val)) =
      fsum (fun i : Fin m => fsum (fun j : Fin n =>
        fsum (fun k : Fin (m + n - 1) =>
          if i.val + j.val = k.val then KField.mul (KField.mul (a i) (b j)) (fpow x k.val) else KField.zero))) := by
    have ha : (fun k : Fin (m + n - 1) =>
        KField.mul (fsum (fun i : Fin m => fsum (fun j : Fin n =>
          if i.val + j.val = k.val then KField.mul (a i) (b j) else KField.zero))) (fpow x k.val)) =
        (fun k => fsum (fun i : Fin m => fsum (fun j : Fin n =>
          if i.val + j.val = k.val then KField.mul (KField.mul (a i) (b j)) (fpow x k.val) else KField.zero))) := by
      funext k
      rw [← fsum_mul_right]
      apply fsum_congr; intro i
      rw [← fsum_mul_right]
      apply fsum_congr; intro j
      split
      · rfl
      · exact fzero_mul _
    rw [ha, fsum_comm]
    apply fsum_congr; intro i
    rw [fsum_comm]
  rw [h1]
  have h2 : fsum (fun i : Fin m => fsum (fun j : Fin n =>
      fsum (fun k : Fin (m + n - 1) =>
        if i.val + j.val = k.val then KField.mul (KField.mul (a i) (b j)) (fpow x k.val) else KField.zero))) =
      fsum (fun i : Fin m => fsum (fun j : Fin n =>
        KField.mul (KField.mul (a i) (fpow x i.val)) (KField.mul (b j) (fpow x j.val)))) := by
    apply fsum_congr; intro i
    apply fsum_congr; intro j
    let kij : Fin (m + n - 1) := ⟨i.val + j.val, by omega⟩
    rw [fsum_single kij]
    · simp only [kij, ite_true]
      rw [fpow_add, KField.mul_assoc, KField.mul_assoc]
      apply congrArg (KField.mul (a i))
      rw [← KField.mul_assoc (b j), KField.mul_comm (b j) (fpow x i.val), KField.mul_assoc]
    · intro k hk
      have hne : i.val + j.val ≠ k.val := fun heq => hk (Fin.ext heq.symm)
      simp only [hne, ite_false]
  rw [h2]
  rw [← fsum_mul_right]
  apply fsum_congr; intro i
  rw [← fsum_mul_left]

/-- Multiply a polynomial `p : Fin d -> F` by `(X - a)` producing a polynomial of length `d + 1`. -/
def polyMulLinear {d : Nat} (p : Fin d -> F) (a : F) : Fin (d + 1) -> F :=
  fun k =>
    let high := if h : 0 < k.val then p ⟨k.val - 1, by omega⟩ else KField.zero
    let low  := if h : k.val < d then KField.mul (KField.neg a) (p ⟨k.val, h⟩) else KField.zero
    KField.add high low

theorem polyEval_mulLinear {d : Nat} (p : Fin d -> F) (a x : F) :
    polyEval (polyMulLinear p a) x = KField.mul (fsub x a) (polyEval p x) := by
  unfold polyEval polyMulLinear
  rw [fsum_congr (fun k => fright_distrib _ _ _), fsum_add]
  have h1 : fsum (fun k : Fin (d + 1) =>
      KField.mul (if h : 0 < k.val then p ⟨k.val - 1, by omega⟩ else KField.zero) (fpow x k.val)) =
      KField.mul x (fsum (fun i : Fin d => KField.mul (p i) (fpow x i.val))) := by
    change KField.add
        (KField.mul (if h : 0 < 0 then p ⟨0 - 1, by omega⟩ else KField.zero) (fpow x 0))
        (fsum (fun i : Fin d => KField.mul (if h : 0 < i.succ.val then p ⟨i.succ.val - 1, by omega⟩ else KField.zero) (fpow x i.succ.val))) =
      KField.mul x (fsum (fun i : Fin d => KField.mul (p i) (fpow x i.val)))
    simp only [Nat.lt_irrefl, dite_false, fzero_mul, KField.zero_add]
    rw [← fsum_mul_left]
    apply fsum_congr; intro i
    have hpos : 0 < i.succ.val := Nat.zero_lt_succ i.val
    simp only [hpos, dite_true]
    have hidx : (⟨i.succ.val - 1, by have := i.isLt; simp only [Fin.val_succ]; omega⟩ : Fin d) = i := by
      ext; simp
    rw [hidx]
    simp only [Fin.val_succ, fpow]
    rw [KField.mul_comm x (KField.mul (p i) (fpow x i.val)), KField.mul_assoc, KField.mul_comm (fpow x i.val) x]
  have h2 : fsum (fun k : Fin (d + 1) =>
      KField.mul (if h : k.val < d then KField.mul (KField.neg a) (p ⟨k.val, h⟩) else KField.zero) (fpow x k.val)) =
      KField.mul (KField.neg a) (fsum (fun i : Fin d => KField.mul (p i) (fpow x i.val))) := by
    rw [fsum_snoc]
    simp only [Nat.lt_irrefl, dite_false, fzero_mul, fadd_zero]
    rw [← fsum_mul_left]
    apply fsum_congr; intro i
    simp only [Fin.val_castSucc, i.isLt, dite_true, KField.mul_assoc]
  rw [h1, h2, ← fright_distrib]
  rfl

/-- Leading coefficient of `polyMulLinear p a` is the leading coefficient of `p`. -/
theorem polyMulLinear_top {d : Nat} (hd : 0 < d) (p : Fin d -> F) (a : F) :
    polyMulLinear p a ⟨d, Nat.lt_succ_self d⟩ = p ⟨d - 1, by omega⟩ := by
  unfold polyMulLinear
  simp only [hd, dite_true, Nat.lt_irrefl, dite_false, fadd_zero]

/-- Monic product polynomial `prod_{i=0}^{k-1} (X - pts i)` of length `k + 1`. -/
def prodLinear : (k : Nat) -> (Fin k -> F) -> Fin (k + 1) -> F
  | 0, _ => fun _ => KField.one
  | k + 1, pts => polyMulLinear (prodLinear k (fun i => pts i.castSucc)) (pts ⟨k, Nat.lt_succ_self k⟩)

theorem prodLinear_top : forall (k : Nat) (pts : Fin k -> F),
    prodLinear k pts ⟨k, Nat.lt_succ_self k⟩ = KField.one
  | 0, _ => rfl
  | k + 1, pts => by
    unfold prodLinear
    rw [polyMulLinear_top (Nat.zero_lt_succ k)]
    exact prodLinear_top k (fun i => pts i.castSucc)

theorem polyEval_prodLinear_zero : forall (k : Nat) (pts : Fin k -> F) (i : Fin k),
    polyEval (prodLinear k pts) (pts i) = KField.zero
  | 0, _, i => Fin.elim0 i
  | k + 1, pts, i => by
    unfold prodLinear
    rw [polyEval_mulLinear]
    by_cases h : i.val < k
    · have hi : i = (⟨i.val, h⟩ : Fin k).castSucc := by ext; rfl
      rw [hi, polyEval_prodLinear_zero k (fun j => pts j.castSucc) ⟨i.val, h⟩, fmul_zero]
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := by have := i.isLt; ext; change i.val = k; omega
      rw [hi, fsub_self, fzero_mul]

theorem polyEval_prodLinear_ne_zero : forall (k : Nat) (pts : Fin k -> F) (x : F),
    (forall i : Fin k, x ≠ pts i) -> polyEval (prodLinear k pts) x ≠ KField.zero
  | 0, _, x, _ => by
    change KField.add (KField.mul KField.one KField.one) KField.zero ≠ KField.zero
    rw [KField.one_mul, fadd_zero]
    exact fone_ne_zero
  | k + 1, pts, x, hne => by
    unfold prodLinear
    rw [polyEval_mulLinear]
    apply fmul_ne_zero
    · exact fsub_ne_zero (hne ⟨k, Nat.lt_succ_self k⟩)
    · exact polyEval_prodLinear_ne_zero k (fun i => pts i.castSucc) x (fun i => hne i.castSucc)

/-- Direct polynomial root-factorization via top-down Horner: `p(X) = (X - r)*q(X)` when `p(r) = 0`. -/
def hornerQ (d : Nat) (p : Fin (d + 1) -> F) (r : F) (k : Nat) (hk : k < d) : F :=
  if h : k + 1 < d then
    KField.add (p ⟨k + 1, by omega⟩) (KField.mul r (hornerQ d p r (k + 1) h))
  else
    p ⟨k + 1, by omega⟩
termination_by d - k

theorem hornerQ_step (d : Nat) (p : Fin (d + 1) -> F) (r : F) (k : Nat) (hk : k < d) :
    hornerQ d p r k hk =
    KField.add (p ⟨k + 1, by omega⟩)
      (if h : k + 1 < d then KField.mul r (hornerQ d p r (k + 1) h) else KField.zero) := by
  conv => lhs; unfold hornerQ
  split
  · rfl
  · rw [fadd_zero]

theorem poly_eq_mulLinear_of_root {d : Nat} (p : Fin (d + 1) -> F) (r : F) (hroot : polyEval p r = KField.zero) :
    exists q : Fin d -> F, forall k : Fin (d + 1), p k = polyMulLinear q r k := by
  let q : Fin d -> F := fun j => hornerQ d p r j.val j.isLt
  refine ⟨q, ?_⟩
  -- First check k >= 1: polyMulLinear q r k = q (k-1) - r * q k = p k!
  have hge1 : forall k : Fin (d + 1), 0 < k.val -> p k = polyMulLinear q r k := by
    intro k hk
    have hkl := k.isLt
    unfold polyMulLinear
    simp only [hk, dite_true]
    change p k = KField.add (hornerQ d p r (k.val - 1) (by omega))
      (if h : k.val < d then KField.mul (KField.neg r) (hornerQ d p r k.val h) else KField.zero)
    rw [hornerQ_step d p r (k.val - 1) (by omega)]
    have hk1 : k.val - 1 + 1 = k.val := by omega
    have hpk : (⟨k.val - 1 + 1, by omega⟩ : Fin (d + 1)) = k := by ext; exact hk1
    rw [hpk]
    by_cases hkd : k.val < d
    · have hkd' : k.val - 1 + 1 < d := by omega
      simp only [hkd, hkd', dite_true]
      have harg : hornerQ d p r (k.val - 1 + 1) hkd' = hornerQ d p r k.val hkd := by
        congr 1
      rw [harg, KField.add_assoc, fneg_mul, KField.add_neg, fadd_zero]
    · have hkd' : ¬ (k.val - 1 + 1 < d) := by omega
      simp only [hkd, hkd', dite_false, fadd_zero, fadd_zero]
  -- Now check k = 0 using polyEval p r = 0 = polyEval (polyMulLinear q r) r!
  have h0 : p ⟨0, Nat.zero_lt_succ d⟩ = polyMulLinear q r ⟨0, Nat.zero_lt_succ d⟩ := by
    have heval_q : polyEval (polyMulLinear q r) r = KField.zero := by
      rw [polyEval_mulLinear, fsub_self, fzero_mul]
    have hdiff : fsub (polyEval p r) (polyEval (polyMulLinear q r) r) = KField.zero := by
      rw [hroot, heval_q, fsub_self]
    rw [← polyEval_sub] at hdiff
    unfold polyEval at hdiff
    rw [fsum_single ⟨0, Nat.zero_lt_succ d⟩] at hdiff
    · simp only [fpow, fmul_one] at hdiff
      exact fsub_eq_zero hdiff
    · intro k hk
      have hpos : 0 < k.val := by
        cases k with | mk kv hkv =>
          cases kv with
          | zero => exact absurd rfl hk
          | succ _ => exact Nat.zero_lt_succ _
      dsimp only
      rw [hge1 k hpos, fsub_self, fzero_mul]
  intro k
  by_cases hk : 0 < k.val
  · exact hge1 k hk
  · have hk0 : k = ⟨0, Nat.zero_lt_succ d⟩ := by ext; change k.val = 0; omega
    rw [hk0]; exact h0

/-- Fundamental Degree-Root Theorem: a polynomial `p : Fin d -> F` (degree `< d`)
    vanishing at `d` distinct points `pts : Fin d -> F` is identically zero. -/
theorem poly_zero_of_roots : forall (d : Nat) (p : Fin d -> F) (pts : Fin d -> F),
    Function.Injective pts ->
    (forall i : Fin d, polyEval p (pts i) = KField.zero) ->
    forall k : Fin d, p k = KField.zero
  | 0, _, _, _, _, k => Fin.elim0 k
  | d + 1, p, pts, hinj, hroots, k => by
    let r := pts ⟨0, Nat.zero_lt_succ d⟩
    rcases poly_eq_mulLinear_of_root p r (hroots ⟨0, Nat.zero_lt_succ d⟩) with ⟨q, hq⟩
    have hq_roots : forall i : Fin d, polyEval q (pts i.succ) = KField.zero := by
      intro i
      have hp : polyEval p (pts i.succ) = KField.zero := hroots i.succ
      have heq : polyEval p (pts i.succ) = polyEval (polyMulLinear q r) (pts i.succ) := by
        unfold polyEval; apply fsum_congr; intro j; rw [hq j]
      rw [heq, polyEval_mulLinear] at hp
      rcases fmul_eq_zero hp with hsub0 | hq0
      · have heqr : pts i.succ = r := fsub_eq_zero hsub0
        exact absurd (hinj heqr) (Fin.succ_ne_zero i)
      · exact hq0
    have hinj' : Function.Injective (fun i : Fin d => pts i.succ) := by
      intro i1 i2 h; exact Fin.succ_inj.mp (hinj h)
    have hq0 : forall j : Fin d, q j = KField.zero :=
      poly_zero_of_roots d q (fun i => pts i.succ) hinj' hq_roots
    rw [hq k]
    unfold polyMulLinear
    split <;> split
    · rw [hq0, hq0, fmul_zero, KField.zero_add]
    · rw [hq0, fadd_zero]
    · rw [hq0, fmul_zero, KField.zero_add]
    · rw [KField.zero_add]

/-- Lagrange basis polynomial `L_r(X)` of length `N` for injective `alpha : Fin N -> F`. -/
def lagrBasis : {N : Nat} -> (Fin N -> F) -> Fin N -> Fin N -> F
  | 0, _, r => Fin.elim0 r
  | N' + 1, alpha, r =>
    let others : Fin N' -> F := fun j => alpha (succAbove r j)
    let num : Fin (N' + 1) -> F := prodLinear N' others
    let denom : F := polyEval num (alpha r)
    fun k => KField.mul (KField.inv denom) (num k)

theorem polyEval_lagrBasis {N : Nat} (alpha : Fin N -> F) (hinj : Function.Injective alpha)
    (r s : Fin N) :
    polyEval (lagrBasis alpha r) (alpha s) = if s = r then KField.one else KField.zero := by
  cases N with
  | zero => exact Fin.elim0 r
  | succ N' =>
    unfold lagrBasis
    let others : Fin N' -> F := fun j => alpha (succAbove r j)
    let num : Fin (N' + 1) -> F := prodLinear N' others
    let denom : F := polyEval num (alpha r)
    have hdenom_nz : denom ≠ KField.zero := by
      apply polyEval_prodLinear_ne_zero
      intro j h
      exact (succAbove_ne r j).symm (hinj h)
    rw [polyEval_scale]
    by_cases hsr : s = r
    · subst hsr; simp only [ite_true]; exact finv_mul_cancel hdenom_nz
    · simp only [hsr, ite_false]
      rcases exists_succAbove_eq hsr with ⟨j, hj⟩
      have hzero : polyEval num (alpha s) = KField.zero := by
        rw [← hj]
        exact polyEval_prodLinear_zero N' others j
      rw [hzero, fmul_zero]

/-- Universal Toom-Cook / Lagrange Interpolation Upper Bound:
    given ANY injective `alpha : Fin (m + n - 2) -> F` (`m, n >= 1`),
    constructs an exact rank-(m + n - 1) bilinear scheme `PolyScheme F m n (m + n - 1)`. -/
def toom_cook_upper {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (alpha : Fin (m + n - 2) -> F) (hinj : Function.Injective alpha) :
    PolyScheme F m n (m + n - 1) := by
  let N := m + n - 2
  have hD : m + n - 1 = N + 1 := by omega
  let lagrRaw : Fin N -> Fin N -> F := lagrBasis alpha
  have hlagr_eval : forall (r s : Fin N),
      polyEval (lagrRaw r) (alpha s) = if s = r then KField.one else KField.zero :=
    polyEval_lagrBasis alpha hinj
  -- Monic polynomial M(X) = prod_{s=0}^{N-1} (X - alpha s) of length N + 1
  let M : Fin (N + 1) -> F := prodLinear N alpha
  -- Assemble the R = N + 1 rank-1 terms
  let u : Fin (m + n - 1) -> Fin m -> F := fun r i =>
    if hr : r.val < N then fpow (alpha ⟨r.val, hr⟩) i.val
    else if i.val = m - 1 then KField.one else KField.zero
  let v : Fin (m + n - 1) -> Fin n -> F := fun r j =>
    if hr : r.val < N then fpow (alpha ⟨r.val, hr⟩) j.val
    else if j.val = n - 1 then KField.one else KField.zero
  let w : Fin (m + n - 1) -> Fin (m + n - 1) -> F := fun r k =>
    if hr : r.val < N then
      if hk : k.val < N then lagrRaw ⟨r.val, hr⟩ ⟨k.val, hk⟩ else KField.zero
    else M ⟨k.val, by omega⟩
  refine ⟨u, v, w, ?_⟩
  intro a b k
  -- Define Q(k) = LHS of validity equation
  let Q : Fin (N + 1) -> F := fun k' =>
    fsum (fun r : Fin (m + n - 1) =>
      KField.mul (KField.mul (fdot (u r) a) (fdot (v r) b)) (w r ⟨k'.val, by omega⟩))
  let P : Fin (N + 1) -> F := fun k' => polyMulCoeff m n a b ⟨k'.val, by omega⟩
  -- Helper: evaluate u r on a and v r on b
  have hu_lt : forall (r : Fin N), fdot (u ⟨r.val, by have := r.isLt; omega⟩) a = polyEval a (alpha r) := by
    intro r
    unfold fdot polyEval
    apply fsum_congr; intro i
    simp only [u, r.isLt, dite_true, KField.mul_comm]
    rfl
  have hv_lt : forall (r : Fin N), fdot (v ⟨r.val, by have := r.isLt; omega⟩) b = polyEval b (alpha r) := by
    intro r
    unfold fdot polyEval
    apply fsum_congr; intro j
    simp only [v, r.isLt, dite_true, KField.mul_comm]
    rfl
  have hu_top : fdot (u ⟨N, by omega⟩) a = a ⟨m - 1, by omega⟩ := by
    unfold fdot
    rw [fsum_single ⟨m - 1, by omega⟩]
    · simp only [u, Nat.lt_irrefl, dite_false, ite_true, KField.one_mul]
    · intro i hi
      have hne : i.val ≠ m - 1 := fun heq => hi (Fin.ext heq)
      simp only [u, Nat.lt_irrefl, dite_false, hne, ite_false, fzero_mul]
  have hv_top : fdot (v ⟨N, by omega⟩) b = b ⟨n - 1, by omega⟩ := by
    unfold fdot
    rw [fsum_single ⟨n - 1, by omega⟩]
    · simp only [v, Nat.lt_irrefl, dite_false, ite_true, KField.one_mul]
    · intro j hj
      have hne : j.val ≠ n - 1 := fun heq => hj (Fin.ext heq)
      simp only [v, Nat.lt_irrefl, dite_false, hne, ite_false, fzero_mul]
  -- Split Q(k') into the N finite terms + the infinity term
  have hQ_split : forall k' : Fin (N + 1),
      Q k' = KField.add
        (fsum (fun r : Fin N =>
          KField.mul (KField.mul (polyEval a (alpha r)) (polyEval b (alpha r)))
                     (if hk : k'.val < N then lagrRaw r ⟨k'.val, hk⟩ else KField.zero)))
        (KField.mul (KField.mul (a ⟨m - 1, by omega⟩) (b ⟨n - 1, by omega⟩)) (M k')) := by
    intro k'
    unfold Q
    rw [fsum_cast hD, fsum_snoc]
    congr 1
    · apply fsum_congr; intro r
      have hcast_r : Fin.cast hD.symm r.castSucc = ⟨r.val, by have := r.isLt; omega⟩ := by ext; rfl
      rw [hcast_r, hu_lt r, hv_lt r]
      simp only [w, r.isLt, dite_true]
    · have hcast_N : Fin.cast hD.symm ⟨N, Nat.lt_succ_self N⟩ = ⟨N, by omega⟩ := by ext; rfl
      rw [hcast_N, hu_top, hv_top]
      simp only [w, Nat.lt_irrefl, dite_false]
  -- Step A: Leading coefficient (k' = N) matches: Q N = P N = a_{m-1} * b_{n-1}
  have htop_eq : Q ⟨N, Nat.lt_succ_self N⟩ = P ⟨N, Nat.lt_succ_self N⟩ := by
    rw [hQ_split]
    have h0 : fsum (fun r : Fin N =>
        KField.mul (KField.mul (polyEval a (alpha r)) (polyEval b (alpha r)))
                   (if hk : N < N then lagrRaw r ⟨N, hk⟩ else KField.zero)) = KField.zero := by
      conv => rhs; rw [← fsum_zero N]
      apply fsum_congr; intro r
      simp only [Nat.lt_irrefl, dite_false, fmul_zero]
    rw [h0, KField.zero_add]
    change KField.mul (KField.mul (a ⟨m - 1, by omega⟩) (b ⟨n - 1, by omega⟩)) (prodLinear N alpha ⟨N, Nat.lt_succ_self N⟩) = P ⟨N, Nat.lt_succ_self N⟩
    rw [prodLinear_top, fmul_one]
    unfold P polyMulCoeff
    rw [fsum_single ⟨m - 1, by omega⟩]
    · rw [fsum_single ⟨n - 1, by omega⟩]
      · have hsumN : (m - 1) + (n - 1) = N := by omega
        simp only [hsumN, ite_true]
      · intro j hj
        have hne : (m - 1) + j.val ≠ N := by
          have := j.isLt; intro heq; apply hj; ext; simp only []; omega
        simp only [hne, ite_false]
    · intro i hi
      conv => rhs; rw [← fsum_zero n]
      apply fsum_congr; intro j
      have hne : i.val + j.val ≠ N := by
        have := i.isLt; have := j.isLt; intro heq; apply hi; ext; simp only []; omega
      simp only [hne, ite_false]
  -- Step B: At every alpha s (s : Fin N), polyEval Q (alpha s) = polyEval P (alpha s)
  have heval_eq : forall s : Fin N, polyEval Q (alpha s) = polyEval P (alpha s) := by
    intro s
    have hP_eval : polyEval P (alpha s) = KField.mul (polyEval a (alpha s)) (polyEval b (alpha s)) := by
      have h1 : polyEval P (alpha s) = polyEval (polyMulCoeff m n a b) (alpha s) := by
        unfold polyEval P
        rw [fsum_cast hD.symm]
        apply fsum_congr; intro i
        rfl
      rw [h1]; exact polyEval_mul hm hn a b (alpha s)
    rw [hP_eval]
    unfold polyEval
    rw [fsum_congr (fun k' => by rw [hQ_split k', fright_distrib]), fsum_add]
    have hM0 : fsum (fun k' : Fin (N + 1) =>
        KField.mul (KField.mul (KField.mul (a ⟨m - 1, by omega⟩) (b ⟨n - 1, by omega⟩)) (M k')) (fpow (alpha s) k'.val)) =
        KField.zero := by
      have hpull : fsum (fun k' : Fin (N + 1) =>
          KField.mul (KField.mul (KField.mul (a ⟨m - 1, by omega⟩) (b ⟨n - 1, by omega⟩)) (M k')) (fpow (alpha s) k'.val)) =
          KField.mul (KField.mul (a ⟨m - 1, by omega⟩) (b ⟨n - 1, by omega⟩)) (polyEval M (alpha s)) := by
        unfold polyEval; rw [← fsum_mul_left]; apply fsum_congr; intro k'; rw [KField.mul_assoc]
      rw [hpull, polyEval_prodLinear_zero N alpha s, fmul_zero]
    rw [hM0, fadd_zero]
    -- Swap sums over k' and r
    have hswap : fsum (fun k' : Fin (N + 1) =>
        KField.mul (fsum (fun r : Fin N =>
          KField.mul (KField.mul (polyEval a (alpha r)) (polyEval b (alpha r)))
                     (if hk : k'.val < N then lagrRaw r ⟨k'.val, hk⟩ else KField.zero)))
          (fpow (alpha s) k'.val)) =
        fsum (fun r : Fin N =>
          KField.mul (KField.mul (polyEval a (alpha r)) (polyEval b (alpha r)))
                     (polyEval (lagrRaw r) (alpha s))) := by
      have ha : (fun k' : Fin (N + 1) =>
          KField.mul (fsum (fun r : Fin N =>
            KField.mul (KField.mul (polyEval a (alpha r)) (polyEval b (alpha r)))
                       (if hk : k'.val < N then lagrRaw r ⟨k'.val, hk⟩ else KField.zero)))
            (fpow (alpha s) k'.val)) =
          (fun k' => fsum (fun r : Fin N =>
            KField.mul (KField.mul (polyEval a (alpha r)) (polyEval b (alpha r)))
                       (KField.mul (if hk : k'.val < N then lagrRaw r ⟨k'.val, hk⟩ else KField.zero)
                                   (fpow (alpha s) k'.val)))) := by
        funext k'; rw [← fsum_mul_right]; apply fsum_congr; intro r; rw [KField.mul_assoc]
      rw [ha, fsum_comm]
      apply fsum_congr; intro r
      rw [fsum_mul_left]
      congr 1
      rw [fsum_snoc]
      simp only [Nat.lt_irrefl, dite_false, fzero_mul, fadd_zero]
      unfold polyEval
      apply fsum_congr; intro k'
      simp only [Fin.val_castSucc, k'.isLt, dite_true]
    rw [hswap, fsum_single s]
    · rw [hlagr_eval s s]; simp only [ite_true, fmul_one]; rfl
    · intro r hr
      rw [hlagr_eval r s]
      have hne : s ≠ r := hr.symm
      simp only [hne, ite_false, fmul_zero]
  -- Step C: D_trunc = (Q - P) restricted to Fin N has degree < N and vanishes at all N distinct alpha s -> identically 0!
  let D_trunc : Fin N -> F := fun j => fsub (Q j.castSucc) (P j.castSucc)
  have hD_roots : forall s : Fin N, polyEval D_trunc (alpha s) = KField.zero := by
    intro s
    have hfull : polyEval (fun k' : Fin (N + 1) => fsub (Q k') (P k')) (alpha s) = KField.zero := by
      rw [polyEval_sub, heval_eq s, fsub_self]
    unfold polyEval at hfull ⊢
    rw [fsum_snoc] at hfull
    dsimp only at hfull
    rw [htop_eq, fsub_self, fzero_mul, fadd_zero] at hfull
    exact hfull
  have hD_zero : forall j : Fin N, D_trunc j = KField.zero :=
    poly_zero_of_roots N D_trunc alpha hinj hD_roots
  -- Conclude Q ⟨k.val, _⟩ = P ⟨k.val, _⟩
  by_cases hk : k.val < N
  · have h0 := fsub_eq_zero (hD_zero ⟨k.val, hk⟩)
    exact h0
  · have hkN : k.val = N := by omega
    have hfin : (⟨k.val, by omega⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := by ext; exact hkN
    have h0 := htop_eq
    rw [← hfin] at h0
    exact h0

/-- COMPLETE WINOGRAD (1977) / FIDUCCIA-ZALCSTEIN (1977) EXACT DICHOTOMY THEOREM:
    For ALL `m, n >= 2` and EVERY field `F`, full polynomial multiplication `P_{m,n}`
    has a minimal-rank `(m + n - 1)` bilinear scheme IF AND ONLY IF `F` has at least
    `m + n - 2` distinct elements. -/
theorem winograd_poly_exact_dichotomy {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Nonempty (PolyScheme F m n (m + n - 1)) ↔
    exists alpha : Fin (m + n - 2) -> F, Function.Injective alpha := by
  constructor
  · rintro ⟨S⟩
    exact winograd_field_cardinality_obstruction hm hn S
  · rintro ⟨alpha, hinj⟩
    exact ⟨toom_cook_upper (by omega) (by omega) alpha hinj⟩

/-- Exact rank `2 * d - 1` for truncated polynomial algebra `F[X]/(X^d)` whenever `|F| >= 2 * d - 2`. -/
theorem trunc_exact_rank_of_large_field {d : Nat} (hd : 0 < d)
    (alpha : Fin (2 * d - 2) -> F) (hinj : Function.Injective alpha) :
    Nonempty (TruncScheme F d (2 * d - 1)) ∧
    (forall R, TruncScheme F d R -> 2 * d - 1 ≤ R) := by
  have hcast : d + d - 2 = 2 * d - 2 := by omega
  have hcast1 : d + d - 1 = 2 * d - 1 := by omega
  let Sfull : PolyScheme F d d (d + d - 1) :=
    toom_cook_upper hd hd (fun i => alpha (Fin.cast hcast i)) (fun i1 i2 h => by
      have h1 : Fin.cast hcast i1 = Fin.cast hcast i2 := hinj h
      exact Fin.ext (congrArg (fun x : Fin (2 * d - 2) => x.val) h1))
  refine ⟨⟨?_⟩, fun R S => trunc_rank_ge d hd R S⟩
  have Str := polyScheme_to_trunc hd Sfull
  rw [hcast1] at Str
  exact Str

end FieldBasics

/-! ## Section 8: Concrete Finite Fields `F_2`, `F_3`, `F_5`, Strict Cardinality Splitting & 5 Negative Controls -/

/-- Prime field `F_2 = Bool`. -/
instance instKFieldF2 : KField Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  zero_ne_one := by decide
  decEq := inferInstance

/-- Prime field `F_3 = Fin 3`. -/
instance instKFieldF3 : KField (Fin 3) where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by omega)⟩
  inv a := a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  zero_ne_one := by decide
  decEq := inferInstance

/-- Prime field `F_5 = Fin 5`. -/
instance instKFieldF5 : KField (Fin 5) where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(5 - a.val) % 5, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by omega)⟩
  inv a := match a.val with
    | 1 => ⟨1, by omega⟩
    | 2 => ⟨3, by omega⟩
    | 3 => ⟨2, by omega⟩
    | 4 => ⟨4, by omega⟩
    | _ => ⟨0, by omega⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  zero_ne_one := by decide
  decEq := inferInstance

/-- Explicit rank-6 bilinear scheme for `P_{3,3}` over `F_2` (2-level Karatsuba / Winograd):
    m0 = a0*b0, m1 = a1*b1, m2 = a2*b2,
    m3 = (a0+a1)(b0+b1), m4 = (a0+a2)(b0+b2), m5 = (a1+a2)(b1+b2).
    c0 = m0, c1 = m3+m0+m1, c2 = m4+m0+m1+m2, c3 = m5+m1+m2, c4 = m2. -/
def f2_p33_rank6_witness : PolyScheme Bool 3 3 6 where
  u := fun r i => match r.val, i.val with
    | 0, 0 => true
    | 1, 1 => true
    | 2, 2 => true
    | 3, 0 => true | 3, 1 => true
    | 4, 0 => true | 4, 2 => true
    | 5, 1 => true | 5, 2 => true
    | _, _ => false
  v := fun r j => match r.val, j.val with
    | 0, 0 => true
    | 1, 1 => true
    | 2, 2 => true
    | 3, 0 => true | 3, 1 => true
    | 4, 0 => true | 4, 2 => true
    | 5, 1 => true | 5, 2 => true
    | _, _ => false
  w := fun r k => match r.val, k.val with
    | 0, 0 => true | 0, 1 => true | 0, 2 => true
    | 1, 1 => true | 1, 2 => true | 1, 3 => true
    | 2, 2 => true | 2, 3 => true | 2, 4 => true
    | 3, 1 => true
    | 4, 2 => true
    | 5, 3 => true
    | _, _ => false
  valid := by
    intro a b k
    have ha : a = fun i => match i.val with | 0 => a ⟨0, by omega⟩ | 1 => a ⟨1, by omega⟩ | _ => a ⟨2, by omega⟩ := by
      funext i
      rcases i with ⟨iv, hiv⟩
      match iv, hiv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    have hb : b = fun j => match j.val with | 0 => b ⟨0, by omega⟩ | 1 => b ⟨1, by omega⟩ | _ => b ⟨2, by omega⟩ := by
      funext j
      rcases j with ⟨jv, hjv⟩
      match jv, hjv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    rw [ha, hb]
    generalize a ⟨0, by omega⟩ = a0
    generalize a ⟨1, by omega⟩ = a1
    generalize a ⟨2, by omega⟩ = a2
    generalize b ⟨0, by omega⟩ = b0
    generalize b ⟨1, by omega⟩ = b1
    generalize b ⟨2, by omega⟩ = b2
    rcases k with ⟨kv, hkv⟩
    match kv, hkv with
    | 0, _ => cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> rfl
    | 1, _ => cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> rfl
    | 2, _ => cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> rfl
    | 3, _ => cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> rfl
    | 4, _ => cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> rfl

/-- Pigeonhole helper: no injection `Fin 4 -> Bool`. -/
theorem no_inj_fin4_bool : ¬ exists alpha : Fin 4 -> Bool, Function.Injective alpha := by
  rintro ⟨alpha, hinj⟩
  have h01 : alpha ⟨0, by omega⟩ ≠ alpha ⟨1, by omega⟩ := fun h => by
    have hv := congrArg Fin.val (hinj h); simp at hv
  have h02 : alpha ⟨0, by omega⟩ ≠ alpha ⟨2, by omega⟩ := fun h => by
    have hv := congrArg Fin.val (hinj h); simp at hv
  have h12 : alpha ⟨1, by omega⟩ ≠ alpha ⟨2, by omega⟩ := fun h => by
    have hv := congrArg Fin.val (hinj h); simp at hv
  cases ha0 : alpha ⟨0, by omega⟩ <;> cases ha1 : alpha ⟨1, by omega⟩ <;> cases ha2 : alpha ⟨2, by omega⟩ <;>
    simp_all

/-- Pigeonhole helper: no injection `Fin 4 -> Fin 3`. -/
theorem no_inj_fin4_fin3 : ¬ exists alpha : Fin 4 -> Fin 3, Function.Injective alpha := by
  rintro ⟨alpha, hinj⟩
  have hne : forall i j : Fin 4, i ≠ j -> alpha i ≠ alpha j := fun i j hij h => hij (hinj h)
  have h01 := hne ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
  have h02 := hne ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
  have h03 := hne ⟨0, by omega⟩ ⟨3, by omega⟩ (by decide)
  have h12 := hne ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide)
  have h13 := hne ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide)
  have h23 := hne ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide)
  have hb0 := (alpha ⟨0, by omega⟩).isLt
  have hb1 := (alpha ⟨1, by omega⟩).isLt
  have hb2 := (alpha ⟨2, by omega⟩).isLt
  have hb3 := (alpha ⟨3, by omega⟩).isLt
  have hv01 : (alpha ⟨0, by omega⟩).val ≠ (alpha ⟨1, by omega⟩).val := fun h => h01 (Fin.ext h)
  have hv02 : (alpha ⟨0, by omega⟩).val ≠ (alpha ⟨2, by omega⟩).val := fun h => h02 (Fin.ext h)
  have hv03 : (alpha ⟨0, by omega⟩).val ≠ (alpha ⟨3, by omega⟩).val := fun h => h03 (Fin.ext h)
  have hv12 : (alpha ⟨1, by omega⟩).val ≠ (alpha ⟨2, by omega⟩).val := fun h => h12 (Fin.ext h)
  have hv13 : (alpha ⟨1, by omega⟩).val ≠ (alpha ⟨3, by omega⟩).val := fun h => h13 (Fin.ext h)
  have hv23 : (alpha ⟨2, by omega⟩).val ≠ (alpha ⟨3, by omega⟩).val := fun h => h23 (Fin.ext h)
  omega

/-- Strict Field-Cardinality Splitting Theorem for `P_{3,3}`:
    - Over `F_2`: exact rank `R_{F_2}(P_{3,3}) = 6` (witness of rank 6, and every scheme has `R >= 6`).
    - Over `F_3`: every scheme has `R >= 6`.
    - Over `F_5` (and every field with `|F| >= 4`): exact rank `R_{F_5}(P_{3,3}) = 5`. -/
theorem strict_cardinality_splitting_p33 :
    Nonempty (PolyScheme Bool 3 3 6) ∧
    (forall R, PolyScheme Bool 3 3 R -> 6 ≤ R) ∧
    (forall R, PolyScheme (Fin 3) 3 3 R -> 6 ≤ R) ∧
    Nonempty (PolyScheme (Fin 5) 3 3 5) := by
  refine ⟨⟨f2_p33_rank6_witness⟩, ?_, ?_, ?_⟩
  · intro R S
    have hge := poly_rank_ge (by omega : 0 < 3) (by omega : 0 < 3) S
    by_cases h5 : R = 5
    · subst h5
      exact absurd (winograd_field_cardinality_obstruction (by omega) (by omega) S) no_inj_fin4_bool
    · omega
  · intro R S
    have hge := poly_rank_ge (by omega : 0 < 3) (by omega : 0 < 3) S
    by_cases h5 : R = 5
    · subst h5
      exact absurd (winograd_field_cardinality_obstruction (by omega) (by omega) S) no_inj_fin4_fin3
    · omega
  · exact (winograd_poly_exact_dichotomy (F := Fin 5) (m := 3) (n := 3) (by omega) (by omega)).mpr
      ⟨fun i => ⟨i.val, by omega⟩, fun i1 i2 h => Fin.ext (congrArg (fun x : Fin 5 => x.val) h)⟩

/-! ## Section 9: Five Literal Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: `P_{3,3}` cannot have rank `4` (`< 5 = 3 + 3 - 1`) over any field `F`. -/
theorem neg_ctrl_p33_rank4_impossible {F : Type} [KField F] :
    ¬ Nonempty (PolyScheme F 3 3 4) := by
  rintro ⟨S⟩
  have h := poly_rank_ge (by omega : 0 < 3) (by omega : 0 < 3) S
  omega

/-- Negative Control 2: `P_{3,3}` cannot have rank `5` over `F_2` (`|F_2| = 2 < 4`). -/
theorem neg_ctrl_f2_p33_rank5_impossible :
    ¬ Nonempty (PolyScheme Bool 3 3 5) := by
  rintro ⟨S⟩
  have h := strict_cardinality_splitting_p33.2.1 5 S
  omega

/-- Negative Control 3: `P_{3,3}` cannot have rank `5` over `F_3` (`|F_3| = 3 < 4`). -/
theorem neg_ctrl_f3_p33_rank5_impossible :
    ¬ Nonempty (PolyScheme (Fin 3) 3 3 5) := by
  rintro ⟨S⟩
  have h := strict_cardinality_splitting_p33.2.2.1 5 S
  omega

/-- Negative Control 4: Truncated algebra `F[X]/(X^3)` cannot have rank `4` (`< 5 = 2*3 - 1`) over any field `F`. -/
theorem neg_ctrl_trunc3_rank4_impossible {F : Type} [KField F] :
    ¬ Nonempty (TruncScheme F 3 4) := by
  rintro ⟨S⟩
  have h := trunc_rank_ge 3 (by omega) 4 S
  omega

/-- Negative Control 5: A non-geometric Hankel functional `f = (1, 0, 1, 0, 0)` on `P_{3,3}` over `F_5`
    cannot be rank-1 (violates the `2 x 2` Hankel minor `f_0 f_2 = f_1^2`). -/
theorem neg_ctrl_non_geometric_hankel_not_rank1 :
    ¬ IsRank1Hankel (F := Fin 5) (m := 3) (n := 3)
        (fun k => match k.val with | 0 => ⟨1, by omega⟩ | 2 => ⟨1, by omega⟩ | _ => ⟨0, by omega⟩) := by
  intro h
  have hm := rank1_hankel_step (by omega : 2 ≤ 3) (by omega : 2 ≤ 3) h 1 (by omega) (by omega)
  have hneq : KField.mul (⟨1, by omega⟩ : Fin 5) ⟨1, by omega⟩ ≠
              KField.mul (⟨0, by omega⟩ : Fin 5) ⟨0, by omega⟩ := by decide
  exact hneq hm

#print axioms poly_rank_ge
#print axioms trunc_rank_ge
#print axioms rank1_hankel_classify
#print axioms winograd_field_cardinality_obstruction
#print axioms winograd_poly_exact_dichotomy
#print axioms trunc_exact_rank_of_large_field
#print axioms strict_cardinality_splitting_p33
#print axioms neg_ctrl_p33_rank4_impossible
#print axioms neg_ctrl_f2_p33_rank5_impossible
#print axioms neg_ctrl_f3_p33_rank5_impossible
#print axioms neg_ctrl_trunc3_rank4_impossible
#print axioms neg_ctrl_non_geometric_hankel_not_rank1

end WinogradPolyRankW21

