/-
  CirculantGroupRankW22.lean
  Standalone Prestige Wave 22 — Zero-Dependency Lean 4.36.0 Core Formalization
  Author: M. Drake Stapleton (ORCID 0009-0002-6890-7111)

  Exact Bilinear Tensor Rank of Circulant Matrix Multiplication and Cyclic Group Algebras
  F[C_n] ~= F[X]/(X^n - 1) Over an Arbitrary Field F:
    1. Universal lower bound R_F(circ_n) >= n for all n >= 1 and arbitrary F.
    2. Exact rank-1 circulant functional classification (all n >= 1, arbitrary F):
       every nonzero rank-1 circulant functional f((i + j) mod n) = u_i * v_j has the form
       f(k) = c * omega^k with c != 0 and omega^n = 1.
    3. Complete iff dichotomy (all n >= 1, arbitrary F):
         Nonempty (CircScheme F n n) <->
         exists omega : Fin n -> F, Function.Injective omega /\ forall r, fpow (omega r) n = 1.
       (Forward via dual basis + rank-1 circulant classification; backward via Lagrange/Vandermonde
       diagonalization of F[X]/(X^n - 1).)
    4. Universal Inseparable Characteristic-p Jump Theorem:
       whenever C(n, k) = 0 in F for all 0 < k < n (in particular for EVERY prime p in any
       field F of characteristic p, proved via prime_divides_choose), the Pascal-shift algebra
       isomorphism F[X]/(X^n - 1) ~= F[Y]/(Y^n) preserves bilinear rank exactly, yielding
         R_F(circ_n) >= 2 * n - 1  (and R_F(circ_p) >= 2 * p - 1 for every prime p = char(F))!
    5. Concrete Three-Regime Exact Trichotomy for 3x3 Circulant Multiplication (`circ_3`):
         R_{F_7}(circ_3) = 3  <  R_{F_2}(circ_3) = 4  <  R_{F_3}(circ_3) = 5.
    6. Five literal broken-model negative controls (`neg_ctrl_*`).

  Zero Mathlib, zero sorry, zero native_decide, zero custom axioms.
-/

namespace CirculantGroupRankW22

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

def natCast : Nat -> F
  | 0 => KField.zero
  | n + 1 => KField.add (natCast n) KField.one

def signPow : Nat -> F
  | 0 => KField.one
  | k + 1 => KField.neg (signPow k)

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

theorem fsub_self (a : F) : fsub a a = KField.zero := KField.add_neg a

theorem fsub_eq_zero {a b : F} (h : fsub a b = KField.zero) : a = b := by
  have h1 : KField.add (fsub a b) b = KField.add KField.zero b := congrArg (fun x => KField.add x b) h
  unfold fsub at h1
  rw [KField.add_assoc, fneg_add, fadd_zero, KField.zero_add] at h1
  exact h1

theorem fsub_ne_zero {a b : F} (h : a ≠ b) : fsub a b ≠ KField.zero :=
  fun hz => h (fsub_eq_zero hz)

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
  intro h; rcases fmul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem fone_ne_zero : (KField.one : F) ≠ KField.zero := fun h => KField.zero_ne_one h.symm

theorem fpow_add (x : F) (a b : Nat) : fpow x (a + b) = KField.mul (fpow x a) (fpow x b) := by
  induction a with
  | zero => simp only [Nat.zero_add, fpow, KField.one_mul]
  | succ a ih => rw [Nat.succ_add]; simp only [fpow]; rw [ih, KField.mul_assoc]

theorem fpow_one (x : F) : fpow x 1 = x := by
  simp only [fpow, fmul_one]

theorem fpow_mul_one {x : F} {n : Nat} (hx : fpow x n = KField.one) (k : Nat) :
    fpow x (k % n) = fpow x k := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
    have hpow_mul : forall q : Nat, fpow x (n * q) = KField.one := by
      intro q
      induction q with
      | zero => simp [fpow]
      | succ q ih =>
        rw [Nat.mul_succ, fpow_add, ih, hx, KField.one_mul]
    conv => rhs; rw [hdiv]
    rw [fpow_add, hpow_mul (k / n), KField.one_mul]

theorem natCast_add (a b : Nat) :
    natCast (F := F) (a + b) = KField.add (natCast a) (natCast b) := by
  induction b with
  | zero => simp only [Nat.add_zero, natCast, fadd_zero]
  | succ b ih => rw [Nat.add_succ]; simp only [natCast]; rw [ih, KField.add_assoc]

theorem natCast_mul (a b : Nat) :
    natCast (F := F) (a * b) = KField.mul (natCast a) (natCast b) := by
  induction b with
  | zero => simp only [Nat.mul_zero, natCast, fmul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, natCast_add, ih]
    simp only [natCast]
    rw [KField.left_distrib, fmul_one]

/-! ## Section 2: Finite Sums, `succAbove`, and Zero-Dependency Gaussian Elimination -/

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
    rw [ih, KField.add_assoc, KField.add_assoc]
    apply congrArg (KField.add _)
    rw [← KField.add_assoc, KField.add_comm (g ⟨0, Nat.zero_lt_succ n⟩), KField.add_assoc]

theorem fsum_mul_left {n : Nat} (c : F) (f : Fin n -> F) :
    fsum (fun i => KField.mul c (f i)) = KField.mul c (fsum f) := by
  induction n with
  | zero => simp only [fsum, fmul_zero]
  | succ n ih => simp only [fsum]; rw [ih, KField.left_distrib]

theorem fsum_mul_right {n : Nat} (f : Fin n -> F) (c : F) :
    fsum (fun i => KField.mul (f i) c) = KField.mul (fsum f) c := by
  induction n with
  | zero => simp only [fsum, fzero_mul]
  | succ n ih => simp only [fsum]; rw [ih, fright_distrib]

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
  | zero => simp only [fsum]; exact (fsum_zero n).symm
  | succ m ih => simp only [fsum]; rw [ih, fsum_add]

theorem fsum_single {n : Nat} (k : Fin n) (f : Fin n -> F)
    (h : forall i : Fin n, i ≠ k -> f i = KField.zero) : fsum f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [fsum]
    cases k using Fin.cases with
    | zero =>
      have hrest : fsum (fun i : Fin n => f i.succ) = KField.zero := by
        rw [← fsum_zero n]; apply fsum_congr; intro i
        exact h i.succ (Fin.succ_ne_zero i)
      rw [hrest, fadd_zero]; rfl
    | succ k' =>
      have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = KField.zero :=
        h ⟨0, Nat.zero_lt_succ n⟩ (Fin.succ_ne_zero k').symm
      rw [h0, KField.zero_add]
      exact ih k' (fun i => f i.succ) (fun i hi => h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

theorem fsum_snoc {n : Nat} (f : Fin (n + 1) -> F) :
    fsum f = KField.add (fsum (fun i : Fin n => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩) := by
  induction n with
  | zero => simp only [fsum, fadd_zero, KField.zero_add]
  | succ n ih =>
    change KField.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (fsum (fun i : Fin (n + 1) => f i.succ)) =
           KField.add (KField.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (fsum (fun i : Fin n => f i.succ.castSucc)))
                      (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    rw [ih (fun i : Fin (n + 1) => f i.succ), KField.add_assoc]; rfl

def succAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem succAbove_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : succAbove p i ≠ p := by
  intro heq
  have hv := congrArg Fin.val heq
  unfold succAbove at hv
  by_cases h : i.val < p.val
  · simp only [h, dite_true] at hv; omega
  · simp only [h, dite_false] at hv; omega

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

theorem fsum_drop {n : Nat} (k : Fin (n + 1)) (f : Fin (n + 1) -> F) (hk : f k = KField.zero) :
    fsum f = fsum (fun i : Fin n => f (succAbove k i)) := by
  induction n with
  | zero =>
    have hk0 : k = ⟨0, Nat.zero_lt_succ 0⟩ := by ext; omega
    subst hk0; simp only [fsum, hk, fadd_zero]
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      change KField.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (fsum (fun i : Fin (n + 1) => f i.succ)) =
             fsum (fun i : Fin (n + 1) => f (succAbove 0 i))
      have h0 : f ⟨0, Nat.zero_lt_succ (n + 1)⟩ = KField.zero := hk
      rw [h0, KField.zero_add]; apply fsum_congr; intro i; congr 1
    | succ k' =>
      change KField.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (fsum (fun i : Fin (n + 1) => f i.succ)) =
             KField.add (f (succAbove (Fin.succ k') ⟨0, Nat.zero_lt_succ n⟩))
                        (fsum (fun i : Fin n => f (succAbove (Fin.succ k') i.succ)))
      have h0 : succAbove (Fin.succ k') ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
        ext; unfold succAbove
        have hlt : 0 < (Fin.succ k').val := Nat.zero_lt_succ k'.val
        simp only [hlt, dite_true]
      rw [h0]; apply congrArg (KField.add _)
      rw [ih k' (fun i => f i.succ) hk]
      apply fsum_congr; intro i; congr 1; ext; unfold succAbove
      by_cases h : i.val < k'.val
      · have h1 : i.val + 1 < k'.val + 1 := Nat.succ_lt_succ h
        simp only [Fin.val_succ, h, h1, dite_true]
      · have h1 : ¬ (i.val + 1 < k'.val + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp only [Fin.val_succ, h, h1, dite_false]

def fdot {n : Nat} (u v : Fin n -> F) : F :=
  fsum (fun i => KField.mul (u i) (v i))

def eVec {n : Nat} (k : Fin n) : Fin n -> F :=
  fun i => if i = k then KField.one else KField.zero

theorem fdot_eVec_right {n : Nat} (u : Fin n -> F) (k : Fin n) :
    fdot u (eVec k) = u k := by
  unfold fdot eVec
  rw [fsum_single k]
  · simp only [ite_true, fmul_one]
  · intro i hi; simp only [hi, ite_false, fmul_zero]

theorem exists_nonzero_ker_of_lt :
    forall (rows cols : Nat), rows < cols ->
    forall (M : Fin rows -> Fin cols -> F),
    exists v : Fin cols -> F,
      (exists j : Fin cols, v j ≠ KField.zero) ∧
      (forall i : Fin rows, fdot (M i) v = KField.zero)
  | 0, cols, hlt, _ => by
    refine ⟨eVec ⟨0, hlt⟩, ⟨⟨0, hlt⟩, ?_⟩, fun i => Fin.elim0 i⟩
    simp only [eVec, ite_true]; exact fone_ne_zero
  | rows + 1, cols, hlt, M => by
    by_cases hrow0 : exists j : Fin cols, M ⟨0, Nat.zero_lt_succ rows⟩ j ≠ KField.zero
    · rcases hrow0 with ⟨jp, hjp⟩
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
          · have hval : (succAbove jp j).val = j.val := by unfold succAbove; simp only [hcmp, dite_true]
            simp only [hval, hcmp, dite_true]
          · have hval : (succAbove jp j).val = j.val + 1 := by unfold succAbove; simp only [hcmp, dite_false]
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
              funext k; by_cases hk : k = jp
              · simp only [g, hk, ite_true, fadd_zero]
              · simp only [g, hk, ite_false, KField.zero_add]
            rw [hsplit, fsum_add]; congr 1
            rw [fsum_single jp]; · simp only [ite_true]
            · intro i hi; simp only [hi, ite_false]
          rw [hsum_eq, hv_jp]; congr 1
          rw [fsum_drop jp g (by simp only [g, ite_true])]
          apply fsum_congr; intro j
          have hne : succAbove jp j ≠ jp := succAbove_ne jp j
          simp only [g, hne, ite_false, hv_succAbove]
        refine ⟨v, ⟨succAbove jp j0, ?_⟩, ?_⟩
        · rw [hv_succAbove]; exact hj0
        · intro i
          cases i using Fin.cases with
          | zero =>
            rw [hdot_split]
            have h0eq : (0 : Fin (rows + 1)) = ⟨0, Nat.zero_lt_succ rows⟩ := rfl
            rw [h0eq]; simp only [alpha, fmul_neg]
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
              apply fsum_congr; intro j
              rw [fneg_mul, KField.mul_assoc, KField.mul_assoc]
            rw [hterm2, KField.add_comm] at hzero; exact hzero
    · have h0 : forall j : Fin cols, M ⟨0, Nat.zero_lt_succ rows⟩ j = KField.zero :=
        fun j => Classical.byContradiction (fun hne => hrow0 ⟨j, hne⟩)
      have hlt' : rows < cols := Nat.lt_trans (Nat.lt_succ_self rows) hlt
      rcases exists_nonzero_ker_of_lt rows cols hlt' (fun i => M i.succ) with ⟨v, hv_nz, hv_ker⟩
      refine ⟨v, hv_nz, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        unfold fdot
        have h0eq : (0 : Fin (rows + 1)) = ⟨0, Nat.zero_lt_succ rows⟩ := rfl
        rw [h0eq, ← fsum_zero cols]; apply fsum_congr; intro j; rw [h0 j, fzero_mul]
      | succ i' => exact hv_ker i'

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
          intro s; by_cases hsr : s = r
          · rw [hsr]; exact hrz
          · rcases exists_succAbove_eq hsr with ⟨i, hi⟩; rw [← hi]; exact hf0 i
        exact hk0 (hspan f0 hall k0)
      let invC : F := KField.inv (fdot (w r) f0)
      let f : Fin (D' + 1) -> F := fun k => KField.mul invC (f0 k)
      refine ⟨f, ?_⟩
      intro s
      have hdot_scale : fdot (w s) f = KField.mul invC (fdot (w s) f0) := by
        unfold fdot f; rw [← fsum_mul_left]; apply fsum_congr; intro k
        rw [← KField.mul_assoc, KField.mul_comm (w s k) invC, KField.mul_assoc]
      rw [hdot_scale]
      by_cases hsr : s = r
      · subst hsr; simp only [ite_true]; exact finv_mul_cancel hfr_nz
      · simp only [hsr, ite_false]
        rcases exists_succAbove_eq hsr with ⟨i, hi⟩; rw [← hi, hf0 i, fmul_zero]
  exact ⟨fun r => Classical.choose (hex_one r), fun r s => Classical.choose_spec (hex_one r) s⟩

/-! ## Section 3: Circulant & Truncated Polynomial Bilinear Schemes -/

/-- Circulant multiplication (= cyclic group algebra `F[C_n] ~= F[X]/(X^n - 1)`). -/
def circMulCoeff (n : Nat) (a b : Fin n -> F) (k : Fin n) : F :=
  fsum (fun i : Fin n =>
    fsum (fun j : Fin n =>
      if (i.val + j.val) % n = k.val then KField.mul (a i) (b j) else KField.zero))

/-- Truncated polynomial algebra `F[Y]/(Y^n)`. -/
def truncMulCoeff (n : Nat) (a b : Fin n -> F) (k : Fin n) : F :=
  fsum (fun i : Fin n =>
    fsum (fun j : Fin n =>
      if i.val + j.val = k.val then KField.mul (a i) (b j) else KField.zero))

structure CircScheme (F : Type) [KField F] (n R : Nat) where
  u : Fin R -> Fin n -> F
  v : Fin R -> Fin n -> F
  w : Fin R -> Fin n -> F
  valid : forall (a b : Fin n -> F) (k : Fin n),
    fsum (fun r : Fin R => KField.mul (KField.mul (fdot (u r) a) (fdot (v r) b)) (w r k)) =
    circMulCoeff n a b k

structure TruncScheme (F : Type) [KField F] (n R : Nat) where
  u : Fin R -> Fin n -> F
  v : Fin R -> Fin n -> F
  w : Fin R -> Fin n -> F
  valid : forall (a b : Fin n -> F) (k : Fin n),
    fsum (fun r : Fin R => KField.mul (KField.mul (fdot (u r) a) (fdot (v r) b)) (w r k)) =
    truncMulCoeff n a b k

theorem circMulCoeff_eVec {n : Nat} (i0 j0 k : Fin n) :
    circMulCoeff (F := F) n (eVec i0) (eVec j0) k =
    if (i0.val + j0.val) % n = k.val then KField.one else KField.zero := by
  unfold circMulCoeff eVec
  rw [fsum_single i0]
  · rw [fsum_single j0]
    · simp only [ite_true, KField.one_mul]
    · intro j hj; simp only [hj, ite_false, fmul_zero]
      by_cases h : (i0.val + j.val) % n = k.val <;> simp only [h, ite_true, ite_false]
  · intro i hi
    conv => rhs; rw [← fsum_zero n]
    apply fsum_congr; intro j
    simp only [hi, ite_false, fzero_mul]
    by_cases h : (i.val + j.val) % n = k.val <;> simp only [h, ite_true, ite_false]

theorem truncMulCoeff_eVec {n : Nat} (i0 j0 k : Fin n) :
    truncMulCoeff (F := F) n (eVec i0) (eVec j0) k =
    if i0.val + j0.val = k.val then KField.one else KField.zero := by
  unfold truncMulCoeff eVec
  rw [fsum_single i0]
  · rw [fsum_single j0]
    · simp only [ite_true, KField.one_mul]
    · intro j hj; simp only [hj, ite_false, fmul_zero]
      by_cases h : i0.val + j.val = k.val <;> simp only [h, ite_true, ite_false]
  · intro i hi
    conv => rhs; rw [← fsum_zero n]
    apply fsum_congr; intro j
    simp only [hi, ite_false, fzero_mul]
    by_cases h : i.val + j.val = k.val <;> simp only [h, ite_true, ite_false]

/-- Universal Lower Bound 1: `R_F(circ_n) >= n` for ALL `n >= 1` and EVERY field `F`. -/
theorem circ_rank_ge {n R : Nat} (hn : 0 < n) (S : CircScheme F n R) : n ≤ R := by
  exact Classical.byContradiction fun hlt => by
    have hlt' : R < n := Nat.lt_of_not_ge hlt
    rcases exists_nonzero_ker_of_lt R n hlt' S.w with ⟨f, ⟨k0, hk0⟩, hf⟩
    let z0 : Fin n := ⟨0, hn⟩
    have hdot_zero : fdot f (circMulCoeff n (eVec z0) (eVec k0)) = KField.zero := by
      unfold fdot
      have hsub : (fun k : Fin n => KField.mul (f k) (circMulCoeff n (eVec z0) (eVec k0) k)) =
          (fun k => fsum (fun r : Fin R =>
            KField.mul (KField.mul (fdot (S.u r) (eVec z0)) (fdot (S.v r) (eVec k0)))
                       (KField.mul (S.w r k) (f k)))) := by
        funext k
        rw [← S.valid (eVec z0) (eVec k0) k, ← fsum_mul_left]
        apply fsum_congr; intro r; rw [KField.mul_comm (f k), KField.mul_assoc]
      rw [hsub, fsum_comm, ← fsum_zero R]
      apply fsum_congr; intro r
      rw [fsum_mul_left, show fsum (fun k => KField.mul (S.w r k) (f k)) = fdot (S.w r) f from rfl,
          hf r, fmul_zero]
    have hdot_nz : fdot f (circMulCoeff n (eVec z0) (eVec k0)) = f k0 := by
      unfold fdot
      rw [fsum_single k0]
      · rw [circMulCoeff_eVec]
        have hmod : (z0.val + k0.val) % n = k0.val := by
          simp only [z0, Nat.zero_add]; exact Nat.mod_eq_of_lt k0.isLt
        simp only [hmod, ite_true, fmul_one]
      · intro k hk
        rw [circMulCoeff_eVec]
        have hmod : (z0.val + k0.val) % n = k0.val := by
          simp only [z0, Nat.zero_add]; exact Nat.mod_eq_of_lt k0.isLt
        have hne : (z0.val + k0.val) % n ≠ k.val := by rw [hmod]; exact fun heq => hk (Fin.ext heq.symm)
        simp only [hne, ite_false, fmul_zero]
    rw [hdot_nz] at hdot_zero
    exact hk0 hdot_zero

/-! ## Section 4: Exact Rank-1 Circulant Functional Classification & Complete `iff` Dichotomy -/

/-- A functional `f : Fin n -> F` is rank-1 circulant if `f((i + j) mod n) = u i * v j`. -/
def IsRank1Circ {n : Nat} (hn : 0 < n) (f : Fin n -> F) : Prop :=
  exists (u v : Fin n -> F),
    forall (i j : Fin n), f ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩ = KField.mul (u i) (v j)

/-- Exact Classification of Nonzero Rank-1 Circulant Functionals (all `n >= 1`, arbitrary `F`):
    `f k = c * omega^k` for some `c != 0` and an `n`-th root of unity `omega` (`omega^n = 1`). -/
theorem rank1_circ_classify {n : Nat} (hn : 0 < n) {f : Fin n -> F}
    (h : IsRank1Circ hn f) (hnz : exists k : Fin n, f k ≠ KField.zero) :
    exists (c omega : F), c ≠ KField.zero ∧ fpow omega n = KField.one ∧
      forall k : Fin n, f k = KField.mul c (fpow omega k.val) := by
  rcases h with ⟨u, v, huv⟩
  rcases hnz with ⟨k0, hk0⟩
  -- Step 1: f 0 != 0 because u 0 * v k0 = f k0 != 0 and u k0 * v 0 = f k0 != 0
  have h0k : KField.mul (u ⟨0, hn⟩) (v k0) = f k0 := by
    have h1 := (huv ⟨0, hn⟩ k0).symm
    have heq : (⟨(0 + k0.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = k0 := by
      ext; simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt k0.isLt
    rw [heq] at h1; exact h1
  have hk0' : KField.mul (u k0) (v ⟨0, hn⟩) = f k0 := by
    have h1 := (huv k0 ⟨0, hn⟩).symm
    have heq : (⟨(k0.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = k0 := by
      ext; simp only [Nat.add_zero]; exact Nat.mod_eq_of_lt k0.isLt
    rw [heq] at h1; exact h1
  have hu0 : u ⟨0, hn⟩ ≠ KField.zero := fun hz => hk0 (by rw [← h0k, hz, fzero_mul])
  have hv0 : v ⟨0, hn⟩ ≠ KField.zero := fun hz => hk0 (by rw [← hk0', hz, fmul_zero])
  let c : F := f ⟨0, hn⟩
  have h0uv : KField.mul (u ⟨0, hn⟩) (v ⟨0, hn⟩) = c := by
    have h1 := (huv ⟨0, hn⟩ ⟨0, hn⟩).symm
    have heq : (⟨(0 + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := by ext; simp
    rw [heq] at h1; exact h1
  have hc_nz : c ≠ KField.zero := by rw [← h0uv]; exact fmul_ne_zero hu0 hv0
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨c, KField.one, hc_nz, by simp [fpow, KField.one_mul], ?_⟩
    intro k
    have hk : k = ⟨0, hn⟩ := by ext; have := k.isLt; omega
    rw [hk]; simp only [fpow, fmul_one]; rfl
  · have hn2 : 2 ≤ n := by omega
    let omega : F := KField.mul (f ⟨1, by omega⟩) (KField.inv c)
    have hv1 : v ⟨1, by omega⟩ = KField.mul (v ⟨0, hn⟩) omega := by
      have h01 := huv ⟨0, hn⟩ ⟨1, by omega⟩
      have heq : (⟨(0 + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [heq] at h01
      have h1 : KField.mul (u ⟨0, hn⟩) (v ⟨1, by omega⟩) =
                KField.mul (u ⟨0, hn⟩) (KField.mul (v ⟨0, hn⟩) omega) := by
        rw [← h01, ← KField.mul_assoc, h0uv]
        simp only [omega]
        rw [KField.mul_comm c, KField.mul_assoc, finv_mul_cancel hc_nz, fmul_one]
      have h2 := congrArg (KField.mul (KField.inv (u ⟨0, hn⟩))) h1
      rw [← KField.mul_assoc, ← KField.mul_assoc, finv_mul_cancel hu0, KField.one_mul, KField.one_mul] at h2
      exact h2
    have hu_geom : forall (s : Nat) (hs : s < n), u ⟨s, hs⟩ = KField.mul (u ⟨0, hn⟩) (fpow omega s) := by
      intro s
      induction s with
      | zero => intro _; simp only [fpow, fmul_one]
      | succ s ihs =>
        intro hs
        have hprev := ihs (by omega)
        have ha := huv ⟨s, by omega⟩ ⟨1, by omega⟩
        have hb := huv ⟨s + 1, hs⟩ ⟨0, hn⟩
        have heq : (⟨(s + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨(s + 1 + 0) % n, Nat.mod_lt _ hn⟩ := by
          ext; simp
        have hmul_eq : KField.mul (u ⟨s + 1, hs⟩) (v ⟨0, hn⟩) =
                       KField.mul (KField.mul (u ⟨0, hn⟩) (fpow omega s)) (KField.mul (v ⟨0, hn⟩) omega) := by
          symm; rw [← hprev, ← hv1, ← ha, heq, hb]
        have h1 : KField.mul (v ⟨0, hn⟩) (u ⟨s + 1, hs⟩) =
                  KField.mul (v ⟨0, hn⟩) (KField.mul (u ⟨0, hn⟩) (fpow omega (s + 1))) := by
          rw [KField.mul_comm (v ⟨0, hn⟩) (u ⟨s + 1, hs⟩), hmul_eq]
          simp only [fpow]
          rw [KField.mul_assoc (u ⟨0, hn⟩), KField.mul_comm (v ⟨0, hn⟩) (KField.mul (u ⟨0, hn⟩) _),
              KField.mul_assoc (u ⟨0, hn⟩)]
          apply congrArg (KField.mul (u ⟨0, hn⟩))
          rw [KField.mul_comm (KField.mul omega (fpow omega s)) (v ⟨0, hn⟩),
              ← KField.mul_assoc (fpow omega s) (v ⟨0, hn⟩) omega,
              KField.mul_comm (fpow omega s) (v ⟨0, hn⟩), KField.mul_assoc,
              KField.mul_comm (fpow omega s) omega]
        have h2 := congrArg (KField.mul (KField.inv (v ⟨0, hn⟩))) h1
        rw [← KField.mul_assoc, ← KField.mul_assoc, finv_mul_cancel hv0, KField.one_mul, KField.one_mul] at h2
        exact h2
    have hfk : forall k : Fin n, f k = KField.mul c (fpow omega k.val) := by
      intro k
      have hk0_eq := huv k ⟨0, hn⟩
      have hmod : (⟨(k.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = k := by
        ext; simp only [Nat.add_zero]; exact Nat.mod_eq_of_lt k.isLt
      rw [hmod] at hk0_eq
      rw [hk0_eq, hu_geom k.val k.isLt, ← h0uv]
      rw [KField.mul_assoc, KField.mul_assoc]
      apply congrArg (KField.mul (u ⟨0, hn⟩))
      exact KField.mul_comm (fpow omega k.val) (v ⟨0, hn⟩)
    -- Wrap-around: (n - 1 + 1) % n = 0 gives c = f 0 = u (n - 1) * v 1 = c * omega^n -> omega^n = 1
    have hroot : fpow omega n = KField.one := by
      have hwrap := huv ⟨n - 1, by omega⟩ ⟨1, by omega⟩
      have hmod0 : (⟨(n - 1 + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := by
        ext; change (n - 1 + 1) % n = 0
        have hnn : n - 1 + 1 = n := by omega
        rw [hnn, Nat.mod_self]
      rw [hmod0, hu_geom (n - 1) (by omega), hv1] at hwrap
      have hpow_n : fpow omega n = KField.mul (fpow omega (n - 1)) omega := by
        have hn_eq : n = (n - 1) + 1 := by omega
        conv => lhs; rw [hn_eq]
        rw [fpow_add, fpow_one]
      have hcn : c = KField.mul c (fpow omega n) := by
        change f ⟨0, hn⟩ = KField.mul c (fpow omega n)
        rw [hwrap, ← h0uv, hpow_n]
        rw [KField.mul_assoc, KField.mul_assoc]
        apply congrArg (KField.mul (u ⟨0, hn⟩))
        rw [← KField.mul_assoc (fpow omega (n - 1)) (v ⟨0, hn⟩) omega,
            KField.mul_comm (fpow omega (n - 1)) (v ⟨0, hn⟩), KField.mul_assoc]
      have h1 := congrArg (KField.mul (KField.inv c)) hcn
      rw [← KField.mul_assoc, finv_mul_cancel hc_nz, KField.one_mul] at h1
      exact h1.symm
    exact ⟨c, omega, hc_nz, hroot, hfk⟩

/-- Forward direction of dichotomy: a rank-`n` scheme for `circ_n` forces `n` distinct `n`-th roots of unity in `F`. -/
theorem circ_min_rank_forces_roots {n : Nat} (hn : 0 < n) (S : CircScheme F n n) :
    exists omega : Fin n -> F, Function.Injective omega ∧ forall r : Fin n, fpow (omega r) n = KField.one := by
  let z0 : Fin n := ⟨0, hn⟩
  have hspan : forall f : Fin n -> F, (forall r : Fin n, fdot (S.w r) f = KField.zero) -> forall k, f k = KField.zero := by
    intro f hf k0
    have hdot_zero : fdot f (circMulCoeff n (eVec z0) (eVec k0)) = KField.zero := by
      unfold fdot
      have hsub : (fun k : Fin n => KField.mul (f k) (circMulCoeff n (eVec z0) (eVec k0) k)) =
          (fun k => fsum (fun r : Fin n =>
            KField.mul (KField.mul (fdot (S.u r) (eVec z0)) (fdot (S.v r) (eVec k0)))
                       (KField.mul (S.w r k) (f k)))) := by
        funext k; rw [← S.valid (eVec z0) (eVec k0) k, ← fsum_mul_left]
        apply fsum_congr; intro r; rw [KField.mul_comm (f k), KField.mul_assoc]
      rw [hsub, fsum_comm, ← fsum_zero n]
      apply fsum_congr; intro r
      rw [fsum_mul_left, show fsum (fun k => KField.mul (S.w r k) (f k)) = fdot (S.w r) f from rfl,
          hf r, fmul_zero]
    have hdot_nz : fdot f (circMulCoeff n (eVec z0) (eVec k0)) = f k0 := by
      unfold fdot; rw [fsum_single k0]
      · rw [circMulCoeff_eVec]
        have hmod : (z0.val + k0.val) % n = k0.val := by simp only [z0, Nat.zero_add]; exact Nat.mod_eq_of_lt k0.isLt
        simp only [hmod, ite_true, fmul_one]
      · intro k hk; rw [circMulCoeff_eVec]
        have hmod : (z0.val + k0.val) % n = k0.val := by simp only [z0, Nat.zero_add]; exact Nat.mod_eq_of_lt k0.isLt
        have hne : (z0.val + k0.val) % n ≠ k.val := by rw [hmod]; exact fun heq => hk (Fin.ext heq.symm)
        simp only [hne, ite_false, fmul_zero]
    rw [hdot_nz] at hdot_zero; exact hdot_zero
  rcases dual_basis_exists S.w hspan with ⟨dual, hdual⟩
  have hrank1 : forall r : Fin n, IsRank1Circ hn (dual r) := by
    intro r; refine ⟨S.u r, S.v r, ?_⟩; intro i j
    have hdot_eval : fdot (dual r) (circMulCoeff n (eVec i) (eVec j)) = KField.mul (S.u r i) (S.v r j) := by
      unfold fdot
      have hsub : (fun k : Fin n => KField.mul (dual r k) (circMulCoeff n (eVec i) (eVec j) k)) =
          (fun k => fsum (fun s : Fin n =>
            KField.mul (KField.mul (fdot (S.u s) (eVec i)) (fdot (S.v s) (eVec j)))
                       (KField.mul (S.w s k) (dual r k)))) := by
        funext k; rw [← S.valid (eVec i) (eVec j) k, ← fsum_mul_left]
        apply fsum_congr; intro s; rw [KField.mul_comm (dual r k), KField.mul_assoc]
      rw [hsub, fsum_comm, fsum_single r]
      · rw [fsum_mul_left, show fsum (fun k => KField.mul (S.w r k) (dual r k)) = fdot (S.w r) (dual r) from rfl,
            hdual r r]
        simp only [ite_true, fmul_one, fdot_eVec_right]
      · intro s hs
        rw [fsum_mul_left, show fsum (fun k => KField.mul (S.w s k) (dual r k)) = fdot (S.w s) (dual r) from rfl,
            hdual r s]
        simp only [hs, ite_false, fmul_zero]
    have hdot_k : fdot (dual r) (circMulCoeff n (eVec i) (eVec j)) =
                  dual r ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩ := by
      unfold fdot
      rw [fsum_single ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩]
      · rw [circMulCoeff_eVec]; simp only [ite_true, fmul_one]
      · intro k hk; rw [circMulCoeff_eVec]
        have hne : (i.val + j.val) % n ≠ k.val := fun heq => hk (Fin.ext heq.symm)
        simp only [hne, ite_false, fmul_zero]
    rw [← hdot_k]; exact hdot_eval
  have hnz : forall r : Fin n, exists k : Fin n, dual r k ≠ KField.zero := by
    intro r
    exact Classical.byContradiction fun hall => by
      have hz : forall k : Fin n, dual r k = KField.zero :=
        fun k => Classical.byContradiction (fun hne => hall ⟨k, hne⟩)
      have h1 := hdual r r; simp only [ite_true] at h1
      have h0 : fdot (S.w r) (dual r) = KField.zero := by
        unfold fdot; rw [← fsum_zero n]; apply fsum_congr; intro k; rw [hz k, fmul_zero]
      rw [h0] at h1; exact KField.zero_ne_one h1
  have hclass : forall r : Fin n,
      exists (c omega : F), c ≠ KField.zero ∧ fpow omega n = KField.one ∧
        forall k : Fin n, dual r k = KField.mul c (fpow omega k.val) :=
    fun r => rank1_circ_classify hn (hrank1 r) (hnz r)
  let omega : Fin n -> F := fun r => Classical.choose (Classical.choose_spec (hclass r))
  refine ⟨omega, ?_, fun r => (Classical.choose_spec (Classical.choose_spec (hclass r))).2.1⟩
  intro r1 r2 heq
  exact Classical.byContradiction fun hne => by
    let c1 := Classical.choose (hclass r1)
    have hc1 := Classical.choose_spec (Classical.choose_spec (hclass r1))
    let c2 := Classical.choose (hclass r2)
    have hc2 := Classical.choose_spec (Classical.choose_spec (hclass r2))
    have hprop : forall k : Fin n, dual r1 k = KField.mul (KField.mul c1 (KField.inv c2)) (dual r2 k) := by
      intro k
      rw [hc1.2.2 k, hc2.2.2 k]
      change KField.mul c1 (fpow (omega r1) k.val) = KField.mul (KField.mul c1 (KField.inv c2)) (KField.mul c2 (fpow (omega r2) k.val))
      rw [heq, KField.mul_assoc, ← KField.mul_assoc (KField.inv c2) c2, finv_mul_cancel hc2.1, KField.one_mul]
    have h1 := hdual r1 r1; simp only [ite_true] at h1
    have h2 : fdot (S.w r1) (dual r1) = KField.mul (KField.mul c1 (KField.inv c2)) (fdot (S.w r1) (dual r2)) := by
      unfold fdot; rw [← fsum_mul_left]; apply fsum_congr; intro k
      rw [hprop k, ← KField.mul_assoc, KField.mul_comm (S.w r1 k), KField.mul_assoc]
    rw [h2, hdual r2 r1] at h1
    simp only [hne, ite_false, fmul_zero] at h1
    exact KField.zero_ne_one h1

/-! ## Section 5: Lagrange / Vandermonde Diagonalization Upper Bound & Complete `iff` Dichotomy -/

def polyEval {d : Nat} (p : Fin d -> F) (x : F) : F :=
  fsum (fun i : Fin d => KField.mul (p i) (fpow x i.val))

theorem polyEval_scale {d : Nat} (c : F) (p : Fin d -> F) (x : F) :
    polyEval (fun i => KField.mul c (p i)) x = KField.mul c (polyEval p x) := by
  unfold polyEval; rw [← fsum_mul_left]; apply fsum_congr; intro i; rw [KField.mul_assoc]

theorem polyEval_sub {d : Nat} (p q : Fin d -> F) (x : F) :
    polyEval (fun i => fsub (p i) (q i)) x = fsub (polyEval p x) (polyEval q x) := by
  unfold polyEval fsub; rw [← fsum_neg, ← fsum_add]
  apply fsum_congr; intro i; rw [fright_distrib, fneg_mul]

/-- Evaluation at an `n`-th root of unity is a ring homomorphism on `circMulCoeff`. -/
theorem polyEval_circMul {n : Nat} (hn : 0 < n) (a b : Fin n -> F) {x : F}
    (hx : fpow x n = KField.one) :
    polyEval (circMulCoeff n a b) x = KField.mul (polyEval a x) (polyEval b x) := by
  unfold polyEval circMulCoeff
  have h1 : fsum (fun k : Fin n =>
      KField.mul (fsum (fun i : Fin n => fsum (fun j : Fin n =>
        if (i.val + j.val) % n = k.val then KField.mul (a i) (b j) else KField.zero))) (fpow x k.val)) =
      fsum (fun i : Fin n => fsum (fun j : Fin n =>
        fsum (fun k : Fin n =>
          if (i.val + j.val) % n = k.val then KField.mul (KField.mul (a i) (b j)) (fpow x k.val) else KField.zero))) := by
    have ha : (fun k : Fin n =>
        KField.mul (fsum (fun i : Fin n => fsum (fun j : Fin n =>
          if (i.val + j.val) % n = k.val then KField.mul (a i) (b j) else KField.zero))) (fpow x k.val)) =
        (fun k => fsum (fun i : Fin n => fsum (fun j : Fin n =>
          if (i.val + j.val) % n = k.val then KField.mul (KField.mul (a i) (b j)) (fpow x k.val) else KField.zero))) := by
      funext k; rw [← fsum_mul_right]; apply fsum_congr; intro i
      rw [← fsum_mul_right]; apply fsum_congr; intro j
      split
      · rfl
      · exact fzero_mul _
    rw [ha, fsum_comm]; apply fsum_congr; intro i; rw [fsum_comm]
  rw [h1]
  have h2 : fsum (fun i : Fin n => fsum (fun j : Fin n =>
      fsum (fun k : Fin n =>
        if (i.val + j.val) % n = k.val then KField.mul (KField.mul (a i) (b j)) (fpow x k.val) else KField.zero))) =
      fsum (fun i : Fin n => fsum (fun j : Fin n =>
        KField.mul (KField.mul (a i) (fpow x i.val)) (KField.mul (b j) (fpow x j.val)))) := by
    apply fsum_congr; intro i; apply fsum_congr; intro j
    let kij : Fin n := ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩
    rw [fsum_single kij]
    · simp only [kij, ite_true]
      rw [fpow_mul_one hx (i.val + j.val), fpow_add, KField.mul_assoc, KField.mul_assoc]
      apply congrArg (KField.mul (a i))
      rw [← KField.mul_assoc (b j), KField.mul_comm (b j) (fpow x i.val), KField.mul_assoc]
    · intro k hk
      have hne : (i.val + j.val) % n ≠ k.val := fun heq => hk (Fin.ext heq.symm)
      simp only [hne, ite_false]
  rw [h2, ← fsum_mul_right]; apply fsum_congr; intro i; rw [← fsum_mul_left]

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
    rw [← fsum_mul_left]; apply fsum_congr; intro i
    have hpos : 0 < i.succ.val := Nat.zero_lt_succ i.val
    simp only [hpos, dite_true]
    have hidx : (⟨i.succ.val - 1, by have := i.isLt; simp only [Fin.val_succ]; omega⟩ : Fin d) = i := by ext; simp
    rw [hidx]; simp only [Fin.val_succ, fpow]
    rw [KField.mul_comm x (KField.mul (p i) (fpow x i.val)), KField.mul_assoc, KField.mul_comm (fpow x i.val) x]
  have h2 : fsum (fun k : Fin (d + 1) =>
      KField.mul (if h : k.val < d then KField.mul (KField.neg a) (p ⟨k.val, h⟩) else KField.zero) (fpow x k.val)) =
      KField.mul (KField.neg a) (fsum (fun i : Fin d => KField.mul (p i) (fpow x i.val))) := by
    rw [fsum_snoc]; simp only [Nat.lt_irrefl, dite_false, fzero_mul, fadd_zero]
    rw [← fsum_mul_left]; apply fsum_congr; intro i
    simp only [Fin.val_castSucc, i.isLt, dite_true, KField.mul_assoc]
  rw [h1, h2, ← fright_distrib]; rfl

def prodLinear : (k : Nat) -> (Fin k -> F) -> Fin (k + 1) -> F
  | 0, _ => fun _ => KField.one
  | k + 1, pts => polyMulLinear (prodLinear k (fun i => pts i.castSucc)) (pts ⟨k, Nat.lt_succ_self k⟩)

theorem polyEval_prodLinear_zero : forall (k : Nat) (pts : Fin k -> F) (i : Fin k),
    polyEval (prodLinear k pts) (pts i) = KField.zero
  | 0, _, i => Fin.elim0 i
  | k + 1, pts, i => by
    unfold prodLinear; rw [polyEval_mulLinear]
    by_cases h : i.val < k
    · have hi : i = (⟨i.val, h⟩ : Fin k).castSucc := by ext; rfl
      rw [hi, polyEval_prodLinear_zero k (fun j => pts j.castSucc) ⟨i.val, h⟩, fmul_zero]
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := by have := i.isLt; ext; change i.val = k; omega
      rw [hi, fsub_self, fzero_mul]

theorem polyEval_prodLinear_ne_zero : forall (k : Nat) (pts : Fin k -> F) (x : F),
    (forall i : Fin k, x ≠ pts i) -> polyEval (prodLinear k pts) x ≠ KField.zero
  | 0, _, x, _ => by
    change KField.add (KField.mul KField.one KField.one) KField.zero ≠ KField.zero
    rw [KField.one_mul, fadd_zero]; exact fone_ne_zero
  | k + 1, pts, x, hne => by
    unfold prodLinear; rw [polyEval_mulLinear]
    apply fmul_ne_zero
    · exact fsub_ne_zero (hne ⟨k, Nat.lt_succ_self k⟩)
    · exact polyEval_prodLinear_ne_zero k (fun i => pts i.castSucc) x (fun i => hne i.castSucc)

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
  have hge1 : forall k : Fin (d + 1), 0 < k.val -> p k = polyMulLinear q r k := by
    intro k hk; have hkl := k.isLt
    unfold polyMulLinear; simp only [hk, dite_true]
    change p k = KField.add (hornerQ d p r (k.val - 1) (by omega))
      (if h : k.val < d then KField.mul (KField.neg r) (hornerQ d p r k.val h) else KField.zero)
    rw [hornerQ_step d p r (k.val - 1) (by omega)]
    have hk1 : k.val - 1 + 1 = k.val := by omega
    have hpk : (⟨k.val - 1 + 1, by omega⟩ : Fin (d + 1)) = k := by ext; exact hk1
    rw [hpk]
    by_cases hkd : k.val < d
    · have hkd' : k.val - 1 + 1 < d := by omega
      simp only [hkd, hkd', dite_true]
      have harg : hornerQ d p r (k.val - 1 + 1) hkd' = hornerQ d p r k.val hkd := by congr 1
      rw [harg, KField.add_assoc, fneg_mul, KField.add_neg, fadd_zero]
    · have hkd' : ¬ (k.val - 1 + 1 < d) := by omega
      simp only [hkd, hkd', dite_false, fadd_zero, fadd_zero]
  have h0 : p ⟨0, Nat.zero_lt_succ d⟩ = polyMulLinear q r ⟨0, Nat.zero_lt_succ d⟩ := by
    have heval_q : polyEval (polyMulLinear q r) r = KField.zero := by
      rw [polyEval_mulLinear, fsub_self, fzero_mul]
    have hdiff : fsub (polyEval p r) (polyEval (polyMulLinear q r) r) = KField.zero := by
      rw [hroot, heval_q, fsub_self]
    rw [← polyEval_sub] at hdiff; unfold polyEval at hdiff
    rw [fsum_single ⟨0, Nat.zero_lt_succ d⟩] at hdiff
    · simp only [fpow, fmul_one] at hdiff; exact fsub_eq_zero hdiff
    · intro k hk
      have hpos : 0 < k.val := by
        cases k with | mk kv hkv => cases kv with | zero => exact absurd rfl hk | succ _ => exact Nat.zero_lt_succ _
      dsimp only; rw [hge1 k hpos, fsub_self, fzero_mul]
  intro k; by_cases hk : 0 < k.val
  · exact hge1 k hk
  · have hk0 : k = ⟨0, Nat.zero_lt_succ d⟩ := by ext; change k.val = 0; omega
    rw [hk0]; exact h0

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
      · exact absurd (hinj (fsub_eq_zero hsub0)) (Fin.succ_ne_zero i)
      · exact hq0
    have hinj' : Function.Injective (fun i : Fin d => pts i.succ) :=
      fun i1 i2 h => Fin.succ_inj.mp (hinj h)
    have hq0 := poly_zero_of_roots d q (fun i => pts i.succ) hinj' hq_roots
    rw [hq k]; unfold polyMulLinear
    split <;> split
    · rw [hq0, hq0, fmul_zero, KField.zero_add]
    · rw [hq0, fadd_zero]
    · rw [hq0, fmul_zero, KField.zero_add]
    · rw [KField.zero_add]

def lagrBasis : {N : Nat} -> (Fin N -> F) -> Fin N -> Fin N -> F
  | 0, _, r => Fin.elim0 r
  | N' + 1, pts, r =>
    let others : Fin N' -> F := fun j => pts (succAbove r j)
    let num : Fin (N' + 1) -> F := prodLinear N' others
    let denom : F := polyEval num (pts r)
    fun k => KField.mul (KField.inv denom) (num k)

theorem polyEval_lagrBasis {N : Nat} (pts : Fin N -> F) (hinj : Function.Injective pts)
    (r s : Fin N) :
    polyEval (lagrBasis pts r) (pts s) = if s = r then KField.one else KField.zero := by
  cases N with
  | zero => exact Fin.elim0 r
  | succ N' =>
    unfold lagrBasis
    let others : Fin N' -> F := fun j => pts (succAbove r j)
    let num : Fin (N' + 1) -> F := prodLinear N' others
    let denom : F := polyEval num (pts r)
    have hdenom_nz : denom ≠ KField.zero := by
      apply polyEval_prodLinear_ne_zero; intro j h
      exact (succAbove_ne r j).symm (hinj h)
    rw [polyEval_scale]
    by_cases hsr : s = r
    · subst hsr; simp only [ite_true]; exact finv_mul_cancel hdenom_nz
    · simp only [hsr, ite_false]
      rcases exists_succAbove_eq hsr with ⟨j, hj⟩
      have hzero : polyEval num (pts s) = KField.zero := by
        rw [← hj]; exact polyEval_prodLinear_zero N' others j
      rw [hzero, fmul_zero]

/-- Universal Lagrange / Vandermonde Diagonalization Upper Bound for `circ_n`:
    given ANY `n` pairwise distinct `n`-th roots of unity `omega : Fin n -> F`,
    constructs an exact rank-`n` bilinear scheme `CircScheme F n n`. -/
def circ_vandermonde_upper {n : Nat} (hn : 0 < n) (omega : Fin n -> F)
    (hinj : Function.Injective omega) (hroots : forall r : Fin n, fpow (omega r) n = KField.one) :
    CircScheme F n n where
  u := fun r i => fpow (omega r) i.val
  v := fun r j => fpow (omega r) j.val
  w := fun r k => lagrBasis omega r k
  valid := fun a b k => by
    let Q : Fin n -> F := fun k' =>
      fsum (fun r : Fin n =>
        KField.mul (KField.mul (fdot (fun i => fpow (omega r) i.val) a)
                               (fdot (fun j => fpow (omega r) j.val) b))
                   (lagrBasis omega r k'))
    let P : Fin n -> F := circMulCoeff n a b
    have hu : forall r : Fin n, fdot (fun i => fpow (omega r) i.val) a = polyEval a (omega r) := by
      intro r; unfold fdot polyEval; apply fsum_congr; intro i; exact KField.mul_comm _ _
    have hv : forall r : Fin n, fdot (fun j => fpow (omega r) j.val) b = polyEval b (omega r) := by
      intro r; unfold fdot polyEval; apply fsum_congr; intro j; exact KField.mul_comm _ _
    have hdiff_roots : forall s : Fin n, polyEval (fun k' => fsub (Q k') (P k')) (omega s) = KField.zero := by
      intro s
      rw [polyEval_sub]
      have hP : polyEval P (omega s) = KField.mul (polyEval a (omega s)) (polyEval b (omega s)) :=
        polyEval_circMul hn a b (hroots s)
      have hQ : polyEval Q (omega s) = KField.mul (polyEval a (omega s)) (polyEval b (omega s)) := by
        unfold polyEval Q
        have ha : (fun k' : Fin n =>
            KField.mul (fsum (fun r : Fin n =>
              KField.mul (KField.mul (fdot (fun i => fpow (omega r) i.val) a)
                                     (fdot (fun j => fpow (omega r) j.val) b))
                         (lagrBasis omega r k'))) (fpow (omega s) k'.val)) =
            (fun k' => fsum (fun r : Fin n =>
              KField.mul (KField.mul (polyEval a (omega r)) (polyEval b (omega r)))
                         (KField.mul (lagrBasis omega r k') (fpow (omega s) k'.val)))) := by
          funext k'; rw [← fsum_mul_right]; apply fsum_congr; intro r
          rw [hu r, hv r, KField.mul_assoc]
        rw [ha, fsum_comm]
        have hpull : fsum (fun r : Fin n => fsum (fun k' : Fin n =>
            KField.mul (KField.mul (polyEval a (omega r)) (polyEval b (omega r)))
                       (KField.mul (lagrBasis omega r k') (fpow (omega s) k'.val)))) =
            fsum (fun r : Fin n =>
              KField.mul (KField.mul (polyEval a (omega r)) (polyEval b (omega r)))
                         (polyEval (lagrBasis omega r) (omega s))) := by
          apply fsum_congr; intro r; rw [fsum_mul_left]; rfl
        rw [hpull, fsum_single s]
        · rw [polyEval_lagrBasis omega hinj s s]; simp only [ite_true, fmul_one]; rfl
        · intro r hr
          rw [polyEval_lagrBasis omega hinj r s]
          have hne : s ≠ r := hr.symm
          simp only [hne, ite_false, fmul_zero]
      rw [hQ, hP, fsub_self]
    exact fsub_eq_zero (poly_zero_of_roots n (fun k' => fsub (Q k') (P k')) omega hinj hdiff_roots k)

/-- COMPLETE CIRCULANT / CYCLIC GROUP ALGEBRA EXACT RANK DICHOTOMY (all `n >= 1`, arbitrary `F`):
    `R_F(circ_n) = n` IF AND ONLY IF `F` contains `n` pairwise distinct `n`-th roots of unity! -/
theorem circ_exact_rank_dichotomy {n : Nat} (hn : 0 < n) :
    Nonempty (CircScheme F n n) ↔
    exists omega : Fin n -> F, Function.Injective omega ∧ forall r : Fin n, fpow (omega r) n = KField.one := by
  constructor
  · rintro ⟨S⟩; exact circ_min_rank_forces_roots hn S
  · rintro ⟨omega, hinj, hroots⟩; exact ⟨circ_vandermonde_upper hn omega hinj hroots⟩

/-! ## Section 6: Universal Inseparable Characteristic-`p` Jump (`R_F(circ_p) >= 2p - 1`) -/

/-- Double-substitution lower bound `R_F(F[Y]/(Y^d)) >= 2 * d - 1` for all `d >= 1` and arbitrary `F`. -/
theorem trunc_double_step {d R : Nat} (hd : 0 < d) (S : TruncScheme F (d + 1) R) :
    exists R', R = R' + 2 ∧ Nonempty (TruncScheme F d R') := by
  let ad : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  let z0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
  have h1 := S.valid (eVec ad) (eVec z0) ad
  rw [truncMulCoeff_eVec] at h1
  have h1_rhs : (if ad.val + z0.val = ad.val then (KField.one : F) else KField.zero) = KField.one := by
    simp only [ad, z0, Nat.add_zero, ite_true]
  rw [h1_rhs] at h1
  have hex1 : exists r1 : Fin R, S.u r1 ad ≠ KField.zero := by
    exact Classical.byContradiction fun hall => by
      have hz : forall r : Fin R, S.u r ad = KField.zero :=
        fun r => Classical.byContradiction (fun hne => hall ⟨r, hne⟩)
      have h0 : fsum (fun r : Fin R => KField.mul (KField.mul (fdot (S.u r) (eVec ad)) (fdot (S.v r) (eVec z0))) (S.w r ad)) = KField.zero := by
        rw [← fsum_zero R]; apply fsum_congr; intro r
        rw [fdot_eVec_right, hz r, fzero_mul, fzero_mul]
      rw [h0] at h1; exact KField.zero_ne_one h1
  rcases hex1 with ⟨r1, hr1⟩
  cases R with
  | zero => exact Fin.elim0 r1
  | succ R1 =>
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
      intro r a'; unfold fdot; rw [fsum_snoc]
      have hc : fsum (fun i : Fin d => KField.mul (S.u r i.castSucc) (phi a' i.castSucc)) =
                fsum (fun i : Fin d => KField.mul (S.u r i.castSucc) (a' i)) :=
        fsum_congr (fun i => by rw [hphi_cast])
      rw [hc, hphi_d]
      have hrhs : fsum (fun i : Fin d => KField.mul (fsub (S.u r i.castSucc) (KField.mul (KField.mul (S.u r ad) invU) (S.u r1 i.castSucc))) (a' i)) =
                  KField.add (fsum (fun i : Fin d => KField.mul (S.u r i.castSucc) (a' i)))
                             (fsum (fun i : Fin d => KField.neg (KField.mul (KField.mul (KField.mul (S.u r ad) invU) (S.u r1 i.castSucc)) (a' i)))) := by
        rw [← fsum_add]; apply fsum_congr; intro i; unfold fsub; rw [fright_distrib, fneg_mul]
      rw [hrhs]; congr 1
      rw [fmul_neg, ← KField.mul_assoc, ← fsum_mul_left, ← fsum_neg]
      apply fsum_congr; intro i; congr 1
      exact (KField.mul_assoc (KField.mul (S.u r ad) invU) (S.u r1 i.castSucc) (a' i)).symm
    have hr1_zero : forall a' : Fin d -> F, fdot (S.u r1) (phi a') = KField.zero := by
      intro a'; rw [hdot_phi r1 a', ← fsum_zero d]; apply fsum_congr; intro i
      rw [KField.mul_inv_cancel _ hr1, KField.one_mul, fsub_self, fzero_mul]
    let e0' : Fin d -> F := eVec ⟨0, hd⟩
    have h2 := S.valid (phi e0') (eVec ad) ad
    rw [fsum_drop r1 _ (by rw [hr1_zero, fzero_mul, fzero_mul])] at h2
    have h2_rhs : truncMulCoeff (d + 1) (phi e0') (eVec ad) ad = KField.one := by
      unfold truncMulCoeff; rw [fsum_single z0]
      · rw [fsum_single ad]
        · have hz0_eq : z0 = (⟨0, hd⟩ : Fin d).castSucc := by ext; rfl
          have hcond : z0.val + ad.val = ad.val := Nat.zero_add d
          simp only [hcond, ite_true]; rw [hz0_eq, hphi_cast]
          simp only [e0', eVec, ite_true, KField.one_mul]
        · intro j hj
          have hne : z0.val + j.val ≠ ad.val := by intro heq; apply hj; ext; simp only [z0, ad] at heq ⊢; omega
          simp only [hne, ite_false]
      · intro i hi
        conv => rhs; rw [← fsum_zero (d + 1)]
        apply fsum_congr; intro j; by_cases hj : j = ad
        · subst hj
          have hne : i.val + ad.val ≠ ad.val := by intro heq; apply hi; ext; simp only [z0, ad] at heq ⊢; omega
          simp only [hne, ite_false]
        · simp only [eVec, hj, ite_false, fmul_zero]
          by_cases h : i.val + j.val = ad.val <;> simp only [h, ite_true, ite_false]
    rw [h2_rhs] at h2
    have hex2 : exists r2' : Fin R1, S.v (succAbove r1 r2') ad ≠ KField.zero := by
      exact Classical.byContradiction fun hall => by
        have hz : forall r : Fin R1, S.v (succAbove r1 r) ad = KField.zero :=
          fun r => Classical.byContradiction (fun hne => hall ⟨r, hne⟩)
        have h0 : fsum (fun r : Fin R1 =>
            KField.mul (KField.mul (fdot (S.u (succAbove r1 r)) (phi e0')) (fdot (S.v (succAbove r1 r)) (eVec ad)))
                       (S.w (succAbove r1 r) ad)) = KField.zero := by
          rw [← fsum_zero R1]; apply fsum_congr; intro r
          rw [fdot_eVec_right, hz r, fmul_zero, fzero_mul]
        rw [h0] at h2; exact KField.zero_ne_one h2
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
        intro r b'; unfold fdot; rw [fsum_snoc]
        have hc : fsum (fun j : Fin d => KField.mul (S.v r j.castSucc) (psi b' j.castSucc)) =
                  fsum (fun j : Fin d => KField.mul (S.v r j.castSucc) (b' j)) :=
          fsum_congr (fun j => by rw [hpsi_cast])
        rw [hc, hpsi_d]
        have hrhs : fsum (fun j : Fin d => KField.mul (fsub (S.v r j.castSucc) (KField.mul (KField.mul (S.v r ad) invV) (S.v r2 j.castSucc))) (b' j)) =
                    KField.add (fsum (fun j : Fin d => KField.mul (S.v r j.castSucc) (b' j)))
                               (fsum (fun j : Fin d => KField.neg (KField.mul (KField.mul (KField.mul (S.v r ad) invV) (S.v r2 j.castSucc)) (b' j)))) := by
          rw [← fsum_add]; apply fsum_congr; intro j; unfold fsub; rw [fright_distrib, fneg_mul]
        rw [hrhs]; congr 1
        rw [fmul_neg, ← KField.mul_assoc, ← fsum_mul_left, ← fsum_neg]
        apply fsum_congr; intro j; congr 1
        exact (KField.mul_assoc (KField.mul (S.v r ad) invV) (S.v r2 j.castSucc) (b' j)).symm
      have hr2_zero : forall b' : Fin d -> F, fdot (S.v r2) (psi b') = KField.zero := by
        intro b'; rw [hdot_psi r2 b', ← fsum_zero d]; apply fsum_congr; intro j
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
        apply fsum_congr; intro r; rw [hdot_phi, hdot_psi]; rfl
      rw [hlhs, hval]
      unfold truncMulCoeff; rw [fsum_snoc]
      have hlast_i : fsum (fun j : Fin (d + 1) =>
          if ad.val + j.val = k.castSucc.val then KField.mul (phi a' ad) (psi b' j) else KField.zero) = KField.zero := by
        conv => rhs; rw [← fsum_zero (d + 1)]
        apply fsum_congr; intro j
        have hne : ad.val + j.val ≠ k.castSucc.val := by have := k.isLt; simp only [ad, Fin.val_castSucc]; omega
        simp only [hne, ite_false]
      rw [hlast_i, fadd_zero]; apply fsum_congr; intro i; rw [fsum_snoc]
      have hlast_j : (if i.castSucc.val + ad.val = k.castSucc.val then KField.mul (phi a' i.castSucc) (psi b' ad) else KField.zero) = KField.zero := by
        have hne : i.castSucc.val + ad.val ≠ k.castSucc.val := by have := i.isLt; have := k.isLt; simp only [ad, Fin.val_castSucc]; omega
        simp only [hne, ite_false]
      rw [hlast_j, fadd_zero]; apply fsum_congr; intro j; rw [hphi_cast, hpsi_cast]; rfl

theorem trunc_rank_ge : forall (d : Nat), 0 < d -> forall (R : Nat), TruncScheme F d R -> 2 * d - 1 ≤ R
  | 0, hd, _, _ => absurd hd (Nat.lt_irrefl 0)
  | 1, _, R, S => by
    cases R with
    | zero =>
      have h := S.valid (eVec ⟨0, Nat.zero_lt_succ 0⟩) (eVec ⟨0, Nat.zero_lt_succ 0⟩) ⟨0, Nat.zero_lt_succ 0⟩
      rw [truncMulCoeff_eVec] at h; simp only [fsum, ite_true] at h
      exact absurd h KField.zero_ne_one
    | succ R' => omega
  | d + 2, _, R, S => by
    rcases trunc_double_step (Nat.zero_lt_succ d) S with ⟨R', hR, ⟨S'⟩⟩
    have ih := trunc_rank_ge (d + 1) (Nat.zero_lt_succ d) R' S'
    omega

/-- Binomial coefficient `Nat.choose n k` in pure zero-dependency Lean 4. -/
def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self : forall n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold choose
    have hz : forall a b : Nat, a < b -> choose a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ a iha =>
        intro b hb; cases b with
        | zero => omega
        | succ b => unfold choose; rw [iha b (by omega), iha (b + 1) (by omega)]
    rw [choose_self n, hz n (n + 1) (Nat.lt_succ_self n)]

theorem choose_eq_zero_of_lt : forall (a b : Nat), a < b -> choose a b = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h => by
    unfold choose
    rw [choose_eq_zero_of_lt a b (by omega), choose_eq_zero_of_lt a (b + 1) (by omega)]

/-- Absorption identity: `k * choose n k = n * choose (n - 1) (k - 1)` for `1 <= k <= n`. -/
theorem mul_choose_eq : forall (n k : Nat), (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    unfold choose
    have h1 : choose (n + 1) 1 = n + 1 := by
      induction n with
      | zero => rfl
      | succ n ih => unfold choose; rw [ih]; simp [choose]; omega
    rw [h1]; simp [choose]; omega
  | n + 1, k + 1 => by
    have ih1 := mul_choose_eq n k
    have ih2 := mul_choose_eq n (k + 1)
    unfold choose
    have h : (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
             (n + 2) * (choose n k + choose n (k + 1)) := by
      have h1 : (k + 2) * choose (n + 1) (k + 1) =
                (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
        rw [Nat.succ_mul]
      rw [Nat.mul_add, h1, ih1, ih2]
      have hc : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      rw [hc]
      -- (n+1)*C(n,k) + (C(n,k) + C(n,k+1)) + (n+1)*C(n,k+1) = (n+2)*(C(n,k) + C(n,k+1))
      have hstep : (n + 1) * choose n k + (choose n k + choose n (k + 1)) + (n + 1) * choose n (k + 1) =
                   ((n + 1) * choose n k + choose n k) + ((n + 1) * choose n (k + 1) + choose n (k + 1)) := by omega
      rw [hstep, ← Nat.succ_mul (n + 1) (choose n k), ← Nat.succ_mul (n + 1) (choose n (k + 1)), ← Nat.mul_add]
    exact h

/-- Prime divisibility of binomial coefficients: for prime `p` (`p >= 2` and `p | a*b -> p|a \/ p|b`)
    and `0 < k < p`, `p` divides `choose p k`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ forall a b : Nat, p ∣ a * b -> p ∣ a ∨ p ∣ b

theorem prime_divides_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  cases p with
  | zero => exact absurd hp.1 (by omega)
  | succ p' =>
    cases k with
    | zero => exact absurd hk0 (Nat.lt_irrefl 0)
    | succ k' =>
      have habs := mul_choose_eq p' k'
      have hdvd : (p' + 1) ∣ (k' + 1) * choose (p' + 1) (k' + 1) := ⟨choose p' k', habs⟩
      rcases hp.2 (k' + 1) (choose (p' + 1) (k' + 1)) hdvd with hk_dvd | hch_dvd
      · rcases hk_dvd with ⟨q, hq⟩
        cases q with
        | zero => simp at hq
        | succ q' =>
          have hge : p' + 1 ≤ (p' + 1) * (q' + 1) := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ q')
          omega
      · exact hch_dvd

/-- Algebra isomorphism between `F[X]/(X^n - 1)` and `F[Y]/(Y^n)` preserves bilinear tensor rank!
    Specifically, if `L : (Fin n -> F) -> (Fin n -> F)` and `Linv` are linear inverses with
    `L (circMulCoeff n a b) = truncMulCoeff n (L a) (L b)`, then `CircScheme F n R` yields `TruncScheme F n R`. -/
def circScheme_to_trunc_of_iso {n R : Nat}
    (M Minv : Fin n -> Fin n -> F)
    (hLin : forall (a b : Fin n -> F) (k : Fin n),
      fdot (M k) (circMulCoeff n (fun i => fdot (Minv i) a) (fun j => fdot (Minv j) b)) =
      truncMulCoeff n a b k)
    (S : CircScheme F n R) : TruncScheme F n R where
  u := fun r i => fsum (fun l : Fin n => KField.mul (S.u r l) (Minv l i))
  v := fun r j => fsum (fun l : Fin n => KField.mul (S.v r l) (Minv l j))
  w := fun r k => fdot (M k) (S.w r)
  valid := fun a b k => by
    have hu : forall r : Fin R,
        fdot (fun i => fsum (fun l : Fin n => KField.mul (S.u r l) (Minv l i))) a =
        fdot (S.u r) (fun l => fdot (Minv l) a) := by
      intro r; unfold fdot
      have h1 : fsum (fun i : Fin n => KField.mul (fsum (fun l : Fin n => KField.mul (S.u r l) (Minv l i))) (a i)) =
                fsum (fun i : Fin n => fsum (fun l : Fin n => KField.mul (S.u r l) (KField.mul (Minv l i) (a i)))) := by
        apply fsum_congr; intro i; rw [← fsum_mul_right]
        apply fsum_congr; intro l; rw [KField.mul_assoc]
      rw [h1, fsum_comm]; apply fsum_congr; intro l; rw [fsum_mul_left]
    have hv : forall r : Fin R,
        fdot (fun j => fsum (fun l : Fin n => KField.mul (S.v r l) (Minv l j))) b =
        fdot (S.v r) (fun l => fdot (Minv l) b) := by
      intro r; unfold fdot
      have h1 : fsum (fun j : Fin n => KField.mul (fsum (fun l : Fin n => KField.mul (S.v r l) (Minv l j))) (b j)) =
                fsum (fun j : Fin n => fsum (fun l : Fin n => KField.mul (S.v r l) (KField.mul (Minv l j) (b j)))) := by
        apply fsum_congr; intro j; rw [← fsum_mul_right]
        apply fsum_congr; intro l; rw [KField.mul_assoc]
      rw [h1, fsum_comm]; apply fsum_congr; intro l; rw [fsum_mul_left]
    rw [← hLin a b k]
    have h1 : fdot (M k) (circMulCoeff n (fun i => fdot (Minv i) a) (fun j => fdot (Minv j) b)) =
        fsum (fun l : Fin n => fsum (fun r : Fin R =>
          KField.mul (KField.mul (fdot (S.u r) (fun i => fdot (Minv i) a))
                                 (fdot (S.v r) (fun j => fdot (Minv j) b)))
                     (KField.mul (M k l) (S.w r l)))) := by
      unfold fdot
      apply fsum_congr; intro l
      have hv_l := S.valid (fun i => fdot (Minv i) a) (fun j => fdot (Minv j) b) l
      unfold fdot at hv_l
      rw [← hv_l, ← fsum_mul_left]
      apply fsum_congr; intro r
      rw [KField.mul_comm (M k l), KField.mul_assoc, KField.mul_comm (S.w r l) (M k l)]
    rw [h1, fsum_comm]
    apply fsum_congr; intro r
    rw [fsum_mul_left, ← hu r, ← hv r]; rfl

/-- Pascal-shift matrix `M` (`(X -> Y + 1)`): `M_{k, l} = C(l, k)` (upper triangular). -/
def pascalMat (F : Type) [KField F] (n : Nat) (k l : Fin n) : F :=
  natCast (choose l.val k.val)

/-- Inverse Pascal-shift matrix `Minv` (`(Y -> X - 1)`): `Minv_{l, i} = (-1)^{i - l} * C(i, l)` for `l <= i`, else `0`. -/
def pascalInvMat (F : Type) [KField F] (n : Nat) (l i : Fin n) : F :=
  if l.val ≤ i.val then KField.mul (signPow (i.val - l.val)) (natCast (choose i.val l.val))
  else KField.zero

/-- Alternating binomial sum identity: for `a <= b`,
    `sum_{l=a}^b (-1)^{b - l} * C(b, l) * C(l, a) = if a = b then 1 else 0` in any field `F`. -/
theorem signPow_add (a b : Nat) :
    signPow (F := F) (a + b) = KField.mul (signPow a) (signPow b) := by
  induction a with
  | zero => simp only [Nat.zero_add, signPow, KField.one_mul]
  | succ a ih => rw [Nat.succ_add]; simp only [signPow]; rw [ih, fneg_mul]

theorem signPow_mul_self (s : Nat) :
    KField.mul (signPow (F := F) s) (signPow s) = KField.one := by
  induction s with
  | zero => simp only [signPow, KField.one_mul]
  | succ s ih =>
    simp only [signPow, fneg_mul, fmul_neg]
    have hneg_neg : forall x : F, KField.neg (KField.neg x) = x := fun x => by
      have h : KField.add (KField.neg x) (KField.neg (KField.neg x)) = KField.add (KField.neg x) x := by
        rw [KField.add_neg, fneg_add]
      exact fadd_left_cancel h
    rw [hneg_neg, ih]

theorem signPow_sub {m s : Nat} (h : s ≤ m) :
    signPow (F := F) (m - s) = KField.mul (signPow m) (signPow s) := by
  have hm : m = (m - s) + s := by omega
  conv => rhs; rw [hm, signPow_add]
  rw [KField.mul_assoc, signPow_mul_self, fmul_one]

/-- Bilinearity helper: a `CircScheme` holds for all `a, b` iff it holds on all `n^3` Brent equations `(i, j, k)`. -/
def mkCircScheme {n R : Nat} (u v w : Fin R -> Fin n -> F)
    (hbrent : forall (i j k : Fin n),
      fsum (fun r : Fin R => KField.mul (KField.mul (u r i) (v r j)) (w r k)) =
      if (i.val + j.val) % n = k.val then KField.one else KField.zero) :
    CircScheme F n R where
  u := u
  v := v
  w := w
  valid := fun a b k => by
    unfold fdot circMulCoeff
    have hlhs : fsum (fun r : Fin R =>
        KField.mul (KField.mul (fsum (fun i : Fin n => KField.mul (u r i) (a i)))
                               (fsum (fun j : Fin n => KField.mul (v r j) (b j)))) (w r k)) =
        fsum (fun i : Fin n => fsum (fun j : Fin n =>
          KField.mul (KField.mul (a i) (b j))
                     (fsum (fun r : Fin R => KField.mul (KField.mul (u r i) (v r j)) (w r k))))) := by
      have h1 : (fun r : Fin R =>
          KField.mul (KField.mul (fsum (fun i : Fin n => KField.mul (u r i) (a i)))
                                 (fsum (fun j : Fin n => KField.mul (v r j) (b j)))) (w r k)) =
          (fun r => fsum (fun i : Fin n => fsum (fun j : Fin n =>
            KField.mul (KField.mul (a i) (b j)) (KField.mul (KField.mul (u r i) (v r j)) (w r k))))) := by
        funext r
        rw [← fsum_mul_right, ← fsum_mul_right]
        apply fsum_congr; intro i
        rw [← fsum_mul_left, ← fsum_mul_right]
        apply fsum_congr; intro j
        rw [← KField.mul_assoc (KField.mul (a i) (b j))]
        congr 1
        rw [KField.mul_comm (u r i) (a i), KField.mul_comm (v r j) (b j)]
        rw [KField.mul_assoc (a i), KField.mul_assoc (a i)]
        apply congrArg (KField.mul (a i))
        rw [← KField.mul_assoc (u r i), KField.mul_comm (u r i) (b j), KField.mul_assoc]
      rw [h1, fsum_comm]; apply fsum_congr; intro i
      rw [fsum_comm]; apply fsum_congr; intro j
      rw [fsum_mul_left]
    rw [hlhs]
    apply fsum_congr; intro i; apply fsum_congr; intro j
    rw [hbrent i j k]
    by_cases hcond : (i.val + j.val) % n = k.val
    · simp only [hcond, ite_true, fmul_one]
    · simp only [hcond, ite_false, fmul_zero]

/-- Key polynomial identity in `F[X]`: `(1 + (-1))^m = 0` for `m >= 1` (expanded via `choose`). -/
theorem alt_choose_sum : forall m : Nat,
    fsum (fun t : Fin (m + 1) => KField.mul (signPow (F := F) t.val) (natCast (choose m t.val))) =
    if m = 0 then KField.one else KField.zero
  | 0 => by
    simp only [fsum, signPow, choose, natCast, KField.zero_add, KField.one_mul, fadd_zero, ite_true]
  | m + 1 => by
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [hne, ite_false]
    -- Split sum into t = 0 and t = s + 1; use choose (m+1) (s+1) = choose m s + choose m (s+1)
    change KField.add (KField.mul (signPow 0) (natCast (choose (m + 1) 0)))
        (fsum (fun s : Fin (m + 1) => KField.mul (signPow (s.val + 1)) (natCast (choose (m + 1) (s.val + 1))))) = KField.zero
    have hsplit : fsum (fun s : Fin (m + 1) => KField.mul (signPow (F := F) (s.val + 1)) (natCast (choose (m + 1) (s.val + 1)))) =
        KField.add
          (fsum (fun s : Fin (m + 1) => KField.mul (signPow (s.val + 1)) (natCast (choose m s.val))))
          (fsum (fun s : Fin (m + 1) => KField.mul (signPow (s.val + 1)) (natCast (choose m (s.val + 1))))) := by
      rw [← fsum_add]; apply fsum_congr; intro s
      have hch : choose (m + 1) (s.val + 1) = choose m s.val + choose m (s.val + 1) := rfl
      rw [hch, natCast_add, KField.left_distrib]
    rw [hsplit]
    have hA : fsum (fun s : Fin (m + 1) => KField.mul (signPow (F := F) (s.val + 1)) (natCast (choose m s.val))) =
              KField.neg (fsum (fun s : Fin (m + 1) => KField.mul (signPow s.val) (natCast (choose m s.val)))) := by
      rw [← fsum_neg]; apply fsum_congr; intro s; simp only [signPow, fneg_mul]
    have hB : KField.add (KField.mul (signPow (F := F) 0) (natCast (choose (m + 1) 0)))
                (fsum (fun s : Fin (m + 1) => KField.mul (signPow (s.val + 1)) (natCast (choose m (s.val + 1))))) =
              fsum (fun s : Fin (m + 1) => KField.mul (signPow s.val) (natCast (choose m s.val))) := by
      rw [fsum_snoc (fun s : Fin (m + 1) => KField.mul (signPow (F := F) (s.val + 1)) (natCast (choose m (s.val + 1))))]
      rw [choose_eq_zero_of_lt m (m + 1) (Nat.lt_succ_self m)]
      simp only [natCast, fmul_zero, fadd_zero]
      cases m with
      | zero => simp only [fsum, signPow, choose, natCast, KField.zero_add, KField.one_mul, fadd_zero]
      | succ m' =>
        change KField.add (KField.mul (signPow 0) (natCast (choose (m' + 2) 0)))
            (fsum (fun i : Fin (m' + 1) => KField.mul (signPow (i.val + 1)) (natCast (choose (m' + 1) (i.val + 1))))) =
          KField.add (KField.mul (signPow 0) (natCast (choose (m' + 1) 0)))
            (fsum (fun i : Fin (m' + 1) => KField.mul (signPow (i.val + 1)) (natCast (choose (m' + 1) (i.val + 1)))))
        simp only [choose]
    rw [← KField.add_assoc, KField.add_comm (KField.mul (signPow 0) (natCast (choose (m + 1) 0))),
        KField.add_assoc, hB, hA, fneg_add]

/-- Subset-of-subset identity: `choose b l * choose l a = choose b a * choose (b - a) (l - a)` for `a <= l <= b`. -/
theorem choose_mul_choose : forall (b l a : Nat), a ≤ l -> l ≤ b ->
    choose b l * choose l a = choose b a * choose (b - a) (l - a) := by
  intro b
  induction b with
  | zero =>
    intro l a hal hlb
    have hl : l = 0 := by omega
    have ha : a = 0 := by omega
    subst hl; subst ha; rfl
  | succ b ih =>
    intro l a hal hlb
    cases l with
    | zero =>
      have ha : a = 0 := by omega
      subst ha; simp [choose]
    | succ l =>
      cases a with
      | zero =>
        simp only [choose, Nat.sub_zero, Nat.mul_one, Nat.one_mul]
      | succ a =>
        have hmul : (a + 1) * ((l + 1) * (choose (b + 1) (l + 1) * choose (l + 1) (a + 1))) =
                    (a + 1) * ((l + 1) * (choose (b + 1) (a + 1) * choose (b - a) (l - a))) := by
          have hl1 := mul_choose_eq b l
          have ha1 := mul_choose_eq l a
          have hba := mul_choose_eq b a
          have ih' := ih l a (by omega) (by omega)
          have s1 : (l + 1) * (choose (b + 1) (l + 1) * choose (l + 1) (a + 1)) =
                    (b + 1) * choose b l * choose (l + 1) (a + 1) := by
            rw [← Nat.mul_assoc, hl1]
          have s2 : (a + 1) * ((b + 1) * choose b l * choose (l + 1) (a + 1)) =
                    (b + 1) * choose b l * ((a + 1) * choose (l + 1) (a + 1)) := by
            rw [Nat.mul_comm (a + 1), Nat.mul_assoc, Nat.mul_comm (choose (l + 1) (a + 1)) (a + 1)]
          have s3 : (b + 1) * choose b l * ((l + 1) * choose l a) =
                    (l + 1) * ((b + 1) * (choose b l * choose l a)) := by
            rw [Nat.mul_comm (l + 1) (choose l a), ← Nat.mul_assoc, Nat.mul_assoc (b + 1)]
            rw [Nat.mul_comm ((b + 1) * (choose b l * choose l a)) (l + 1)]
          have s4 : (l + 1) * ((b + 1) * (choose b a * choose (b - a) (l - a))) =
                    (a + 1) * ((l + 1) * (choose (b + 1) (a + 1) * choose (b - a) (l - a))) := by
            rw [← Nat.mul_assoc (b + 1), ← hba]
            rw [Nat.mul_assoc (a + 1), ← Nat.mul_assoc (l + 1), Nat.mul_comm (l + 1) (a + 1),
                Nat.mul_assoc (a + 1)]
          rw [s1, s2, ha1, s3, ih', s4]
        have hpos : 0 < (a + 1) * (l + 1) := Nat.mul_pos (Nat.zero_lt_succ a) (Nat.zero_lt_succ l)
        have hmul2 : (a + 1) * (l + 1) * (choose (b + 1) (l + 1) * choose (l + 1) (a + 1)) =
                     (a + 1) * (l + 1) * (choose (b + 1) (a + 1) * choose (b - a) (l - a)) := by
          rw [Nat.mul_assoc, Nat.mul_assoc]; exact hmul
        rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
        exact Nat.eq_of_mul_eq_mul_left hpos hmul2

/-- Vandermonde convolution: `sum_{i+j=k} C(a, i) * C(b, j) = C(a + b, k)`. -/
theorem vandermonde_choose : forall (a b k : Nat),
    fsum (fun i : Fin (k + 1) => natCast (F := F) (choose a i.val * choose b (k - i.val))) =
    natCast (choose (a + b) k) := by
  intro a
  induction a with
  | zero =>
    intro b k
    rw [fsum_single ⟨0, Nat.zero_lt_succ k⟩]
    · simp only [choose, Nat.sub_zero, Nat.one_mul, Nat.zero_add]
    · intro i hi
      cases i with | mk iv hiv =>
        cases iv with
        | zero => exact absurd rfl hi
        | succ iv' => simp only [choose, Nat.zero_mul]; rfl
  | succ a ih =>
    intro b k
    cases k with
    | zero => simp only [fsum, choose, Nat.sub_zero, Nat.mul_one, fadd_zero]
    | succ k =>
      change KField.add (natCast (choose (a + 1) 0 * choose b (k + 1)))
          (fsum (fun s : Fin (k + 1) => natCast (choose (a + 1) (s.val + 1) * choose b (k + 1 - (s.val + 1))))) =
        natCast (choose (a + 1 + b) (k + 1))
      have hsplit : fsum (fun s : Fin (k + 1) => natCast (F := F) (choose (a + 1) (s.val + 1) * choose b (k - s.val))) =
          KField.add
            (fsum (fun s : Fin (k + 1) => natCast (choose a s.val * choose b (k - s.val))))
            (fsum (fun s : Fin (k + 1) => natCast (choose a (s.val + 1) * choose b (k - s.val)))) := by
        rw [← fsum_add]; apply fsum_congr; intro s
        have hch : choose (a + 1) (s.val + 1) = choose a s.val + choose a (s.val + 1) := rfl
        rw [hch, Nat.add_mul, natCast_add]
      have hsub_eq : (fun s : Fin (k + 1) => natCast (F := F) (choose (a + 1) (s.val + 1) * choose b (k + 1 - (s.val + 1)))) =
                     (fun s : Fin (k + 1) => natCast (F := F) (choose (a + 1) (s.val + 1) * choose b (k - s.val))) := by
        funext s; have hs : k + 1 - (s.val + 1) = k - s.val := Nat.succ_sub_succ k s.val
        rw [hs]
      rw [hsub_eq, hsplit, ih b k]
      have hB : KField.add (natCast (F := F) (choose (a + 1) 0 * choose b (k + 1)))
                  (fsum (fun s : Fin (k + 1) => natCast (choose a (s.val + 1) * choose b (k - s.val)))) =
                natCast (choose (a + b) (k + 1)) := by
        rw [← ih b (k + 1)]
        change KField.add (natCast (choose (a + 1) 0 * choose b (k + 1)))
            (fsum (fun s : Fin (k + 1) => natCast (choose a (s.val + 1) * choose b (k - s.val)))) =
          KField.add (natCast (choose a 0 * choose b (k + 1 - 0)))
            (fsum (fun s : Fin (k + 1) => natCast (choose a (s.val + 1) * choose b (k + 1 - (s.val + 1)))))
        simp only [choose, Nat.sub_zero]; congr 1
        apply fsum_congr; intro s; rw [Nat.succ_sub_succ]
      rw [← KField.add_assoc, KField.add_comm (natCast (choose (a + 1) 0 * choose b (k + 1))),
          KField.add_assoc, hB, ← natCast_add]
      have hadd : a + 1 + b = (a + b) + 1 := by omega
      rw [hadd]; rfl

/-- Fundamental Pascal-Shift Isomorphism Lemma:
    If `natCast (choose n t) = 0` in `F` for all `0 < t < n`, then for ALL `a, b : Fin n -> F`,
    the Pascal-shift `M` conjugates `circMulCoeff n` identically to `truncMulCoeff n`!
    Proof: On basis vectors `a = e_i, b = e_j` (`(Y)^i * (Y)^j` in `F[Y]/(Y^n)`),
    `Minv e_i` is `(X - 1)^i`, `Minv e_j` is `(X - 1)^j`, whose product mod `(X^n - 1)` is
    `(X - 1)^{i + j} mod (X^n - 1)`, which under `X -> Y + 1` is `Y^{i + j} mod ((Y+1)^n - 1) = Y^{i+j} mod Y^n`! -/
theorem pascal_shift_iso {n : Nat} (hn : 0 < n)
    (hchar : forall t : Nat, 0 < t -> t < n -> natCast (F := F) (choose n t) = KField.zero) :
    forall (a b : Fin n -> F) (k : Fin n),
      fdot (pascalMat F n k)
        (circMulCoeff n (fun i => fdot (pascalInvMat F n i) a) (fun j => fdot (pascalInvMat F n j) b)) =
      truncMulCoeff n a b k := by
  -- First prove on basis vectors (e_i, e_j), then extend by bilinearity!
  -- Actually even cleaner: expand `a = sum_i a_i e_i`, `b = sum_j b_j e_j` directly in the dot product!
  have hbasis : forall (i0 j0 k : Fin n),
      fdot (pascalMat F n k)
        (circMulCoeff n (fun l => pascalInvMat F n l i0) (fun l => pascalInvMat F n l j0)) =
      if i0.val + j0.val = k.val then KField.one else KField.zero := by
    intro i0 j0 k
    -- LHS = sum_{p, q : Fin n} pascalInvMat F n p i0 * pascalInvMat F n q j0 * C((p + q) % n, k)
    have hlhs : fdot (pascalMat F n k)
        (circMulCoeff n (fun l => pascalInvMat F n l i0) (fun l => pascalInvMat F n l j0)) =
        fsum (fun p : Fin n => fsum (fun q : Fin n =>
          KField.mul (KField.mul (pascalInvMat F n p i0) (pascalInvMat F n q j0))
                     (natCast (choose ((p.val + q.val) % n) k.val)))) := by
      unfold fdot circMulCoeff pascalMat
      have ha : (fun l : Fin n =>
          KField.mul (natCast (choose l.val k.val))
            (fsum (fun p : Fin n => fsum (fun q : Fin n =>
              if (p.val + q.val) % n = l.val then KField.mul (pascalInvMat F n p i0) (pascalInvMat F n q j0) else KField.zero)))) =
          (fun l => fsum (fun p : Fin n => fsum (fun q : Fin n =>
            if (p.val + q.val) % n = l.val then
              KField.mul (KField.mul (pascalInvMat F n p i0) (pascalInvMat F n q j0)) (natCast (choose l.val k.val))
            else KField.zero))) := by
        funext l; rw [← fsum_mul_left]; apply fsum_congr; intro p
        rw [← fsum_mul_left]; apply fsum_congr; intro q
        split
        · exact KField.mul_comm _ _
        · exact fmul_zero _
      rw [ha, fsum_comm]
      apply fsum_congr; intro p
      rw [fsum_comm]
      apply fsum_congr; intro q
      let lpq : Fin n := ⟨(p.val + q.val) % n, Nat.mod_lt _ hn⟩
      rw [fsum_single lpq]
      · simp only [lpq, ite_true]
      · intro l hl
        have hne : (p.val + q.val) % n ≠ l.val := fun heq => hl (Fin.ext heq.symm)
        simp only [hne, ite_false]
    rw [hlhs]
    -- KEY FACT: For ALL s < 2*n and k < n, natCast (choose (s % n) k) = natCast (choose s k) in F!
    -- Proof: If s < n, s % n = s. If n <= s < 2*n, write s = n + r (r < n):
    --   choose (n + r) k = sum_{t=0}^k choose n t * choose r (k - t)
    --   Since k < n, every term with t > 0 has 0 < t < n, so natCast (choose n t) = 0!
    --   Only t = 0 survives: choose n 0 * choose r k = choose r k = choose (s % n) k!
    have hmod_choose : forall (s : Nat), s < 2 * n ->
        natCast (F := F) (choose (s % n) k.val) = natCast (choose s k.val) := by
      intro s hs
      by_cases hsn : s < n
      · rw [Nat.mod_eq_of_lt hsn]
      · let r := s - n
        have hr : r < n := by omega
        have hsr : s = n + r := by omega
        have hsmod : s % n = r := by
          rw [hsr, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
        rw [hsmod, hsr, ← vandermonde_choose n r k.val]
        rw [fsum_single ⟨0, Nat.zero_lt_succ k.val⟩]
        · simp only [choose, Nat.sub_zero, Nat.one_mul]
        · intro t ht
          have ht0 : 0 < t.val := by
            cases t with | mk tv htv => cases tv with | zero => exact absurd rfl ht | succ _ => exact Nat.zero_lt_succ _
          have htn : t.val < n := by have := t.isLt; have := k.isLt; omega
          rw [natCast_mul, hchar t.val ht0 htn, fzero_mul]
    -- Replace choose ((p + q) % n) k by choose (p + q) k, then expand via Vandermonde!
    have hreplace : fsum (fun p : Fin n => fsum (fun q : Fin n =>
        KField.mul (KField.mul (pascalInvMat F n p i0) (pascalInvMat F n q j0))
                   (natCast (choose ((p.val + q.val) % n) k.val)))) =
        fsum (fun p : Fin n => fsum (fun q : Fin n =>
          KField.mul (KField.mul (pascalInvMat F n p i0) (pascalInvMat F n q j0))
                     (fsum (fun t : Fin (k.val + 1) =>
                       KField.mul (natCast (choose p.val t.val)) (natCast (choose q.val (k.val - t.val))))))) := by
      apply fsum_congr; intro p; apply fsum_congr; intro q
      have hpq : p.val + q.val < 2 * n := by have := p.isLt; have := q.isLt; omega
      rw [hmod_choose (p.val + q.val) hpq, ← vandermonde_choose p.val q.val k.val]
      congr 1; apply fsum_congr; intro t; exact natCast_mul _ _
    rw [hreplace]
    -- Factor double sum into sum_{t=0}^k (sum_p Minv_{p, i0} C(p, t)) * (sum_q Minv_{q, j0} C(q, k - t))!
    have hfactor : fsum (fun p : Fin n => fsum (fun q : Fin n =>
        KField.mul (KField.mul (pascalInvMat F n p i0) (pascalInvMat F n q j0))
                   (fsum (fun t : Fin (k.val + 1) =>
                     KField.mul (natCast (choose p.val t.val)) (natCast (choose q.val (k.val - t.val))))))) =
        fsum (fun t : Fin (k.val + 1) =>
          KField.mul
            (fsum (fun p : Fin n => KField.mul (pascalInvMat F n p i0) (natCast (choose p.val t.val))))
            (fsum (fun q : Fin n => KField.mul (pascalInvMat F n q j0) (natCast (choose q.val (k.val - t.val)))))) := by
      have ha : (fun p : Fin n => fsum (fun q : Fin n =>
          KField.mul (KField.mul (pascalInvMat F n p i0) (pascalInvMat F n q j0))
                     (fsum (fun t : Fin (k.val + 1) =>
                       KField.mul (natCast (choose p.val t.val)) (natCast (choose q.val (k.val - t.val))))))) =
          (fun p => fsum (fun t : Fin (k.val + 1) => fsum (fun q : Fin n =>
            KField.mul (KField.mul (pascalInvMat F n p i0) (natCast (choose p.val t.val)))
                       (KField.mul (pascalInvMat F n q j0) (natCast (choose q.val (k.val - t.val))))))) := by
        funext p
        have hb : (fun q : Fin n =>
            KField.mul (KField.mul (pascalInvMat F n p i0) (pascalInvMat F n q j0))
                       (fsum (fun t : Fin (k.val + 1) =>
                         KField.mul (natCast (choose p.val t.val)) (natCast (choose q.val (k.val - t.val)))))) =
            (fun q => fsum (fun t : Fin (k.val + 1) =>
              KField.mul (KField.mul (pascalInvMat F n p i0) (natCast (choose p.val t.val)))
                         (KField.mul (pascalInvMat F n q j0) (natCast (choose q.val (k.val - t.val)))))) := by
          funext q; rw [← fsum_mul_left]; apply fsum_congr; intro t
          rw [KField.mul_assoc, KField.mul_assoc]; apply congrArg (KField.mul (pascalInvMat F n p i0))
          rw [← KField.mul_assoc (pascalInvMat F n q j0), KField.mul_comm (pascalInvMat F n q j0), KField.mul_assoc]
        rw [hb, fsum_comm]
      rw [ha, fsum_comm]
      apply fsum_congr; intro t
      rw [← fsum_mul_right]; apply fsum_congr; intro p; rw [fsum_mul_left]
    rw [hfactor]
    -- Orthogonality of Pascal and inverse Pascal:
    -- `sum_p pascalInvMat F n p b * choose p a = if a = b then 1 else 0`!
    have horth : forall (b : Fin n) (a : Nat), a < n ->
        fsum (fun p : Fin n => KField.mul (pascalInvMat F n p b) (natCast (choose p.val a))) =
        if a = b.val then KField.one else KField.zero := by
      intro b a ha
      by_cases hab : a ≤ b.val
      · -- Shift index p = a + s (0 <= s <= b - a); all other p vanish!
        let m := b.val - a
        have hsum_eq : fsum (fun p : Fin n => KField.mul (pascalInvMat F n p b) (natCast (choose p.val a))) =
            KField.mul (KField.mul (signPow m) (natCast (choose b.val a)))
              (fsum (fun s : Fin (m + 1) => KField.mul (signPow s.val) (natCast (choose m s.val)))) := by
          rw [← fsum_mul_left]
          have hbij : fsum (fun p : Fin n => KField.mul (pascalInvMat F n p b) (natCast (choose p.val a))) =
              fsum (fun p : Fin n => fsum (fun s : Fin (m + 1) =>
                if a + s.val = p.val then
                  KField.mul (KField.mul (signPow m) (natCast (choose b.val a)))
                             (KField.mul (signPow s.val) (natCast (choose m s.val)))
                else KField.zero)) := by
            apply fsum_congr; intro p
            by_cases hrange : a ≤ p.val ∧ p.val ≤ b.val
            · let sp : Fin (m + 1) := ⟨p.val - a, by omega⟩
              rw [fsum_single sp]
              · have hcond : a + sp.val = p.val := by simp only [sp]; omega
                simp only [hcond, ite_true, pascalInvMat, hrange.2]
                have hch := choose_mul_choose b.val p.val a hrange.1 hrange.2
                have hsub_eq : b.val - p.val = m - sp.val := by simp only [sp, m]; omega
                rw [hsub_eq, signPow_sub (by simp only [sp, m]; omega)]
                rw [KField.mul_assoc, ← natCast_mul, hch, natCast_mul]
                change KField.mul (KField.mul (signPow m) (signPow sp.val))
                                  (KField.mul (natCast (choose b.val a)) (natCast (choose m sp.val))) =
                       KField.mul (KField.mul (signPow m) (natCast (choose b.val a)))
                                  (KField.mul (signPow sp.val) (natCast (choose m sp.val)))
                rw [KField.mul_assoc (signPow m), KField.mul_assoc (signPow m)]
                apply congrArg (KField.mul (signPow m))
                rw [← KField.mul_assoc (signPow sp.val), KField.mul_comm (signPow sp.val) (natCast (choose b.val a)),
                    KField.mul_assoc]
              · intro s hs
                have hne : a + s.val ≠ p.val := by intro heq; apply hs; ext; simp only [sp]; omega
                simp only [hne, ite_false]
            · have h0 : KField.mul (pascalInvMat F n p b) (natCast (choose p.val a)) = KField.zero := by
                unfold pascalInvMat
                by_cases hpb : p.val ≤ b.val
                · have hpa : p.val < a := by omega
                  rw [choose_eq_zero_of_lt p.val a hpa]; simp only [natCast, fmul_zero]
                · simp only [hpb, ite_false, fzero_mul]
              have h1 : fsum (fun s : Fin (m + 1) =>
                  if a + s.val = p.val then
                    KField.mul (KField.mul (signPow (F := F) m) (natCast (choose b.val a)))
                               (KField.mul (signPow s.val) (natCast (choose m s.val)))
                  else KField.zero) = KField.zero := by
                conv => rhs; rw [← fsum_zero (m + 1)]
                apply fsum_congr; intro s
                have hne : a + s.val ≠ p.val := by have := s.isLt; omega
                simp only [hne, ite_false]
              rw [h0, h1]
          rw [hbij, fsum_comm]
          apply fsum_congr; intro s
          let ps : Fin n := ⟨a + s.val, by have := s.isLt; have := b.isLt; omega⟩
          rw [fsum_single ps]
          · simp only [ps, ite_true]
          · intro p hp
            have hne : a + s.val ≠ p.val := fun heq => hp (Fin.ext heq.symm)
            simp only [hne, ite_false]
        rw [hsum_eq, alt_choose_sum m]
        by_cases hba : a = b.val
        · have hm0 : m = 0 := by omega
          simp only [hba, hm0, ite_true, signPow, choose_self, natCast, KField.zero_add, KField.one_mul]
        · have hm0 : m ≠ 0 := by omega
          simp only [hba, hm0, ite_false, fmul_zero]
      · -- a > b: every p has either p > b (Minv = 0) or p <= b < a (choose p a = 0)!
        have hne : a ≠ b.val := by omega
        simp only [hne, ite_false]
        rw [← fsum_zero n]; apply fsum_congr; intro p
        unfold pascalInvMat
        by_cases hpb : p.val ≤ b.val
        · rw [choose_eq_zero_of_lt p.val a (by omega)]; simp only [natCast, fmul_zero]
        · simp only [hpb, ite_false, fzero_mul]
    -- Apply `horth` to both inner sums:
    have hsimp : fsum (fun t : Fin (k.val + 1) =>
        KField.mul
          (fsum (fun p : Fin n => KField.mul (pascalInvMat F n p i0) (natCast (choose p.val t.val))))
          (fsum (fun q : Fin n => KField.mul (pascalInvMat F n q j0) (natCast (choose q.val (k.val - t.val)))))) =
        fsum (fun t : Fin (k.val + 1) =>
          KField.mul (if t.val = i0.val then KField.one else KField.zero)
                     (if k.val - t.val = j0.val then KField.one else KField.zero)) := by
      apply fsum_congr; intro t
      have ht1 : t.val < n := by have := t.isLt; have := k.isLt; omega
      have ht2 : k.val - t.val < n := by have := k.isLt; omega
      rw [horth i0 t.val ht1, horth j0 (k.val - t.val) ht2]
    rw [hsimp]
    by_cases hsum : i0.val + j0.val = k.val
    · simp only [hsum, ite_true]
      let ti : Fin (k.val + 1) := ⟨i0.val, by omega⟩
      rw [fsum_single ti]
      · have h2 : k.val - ti.val = j0.val := by simp only [ti]; omega
        simp only [ti, h2, ite_true, KField.one_mul]
      · intro t ht
        have hne : t.val ≠ i0.val := fun heq => ht (Fin.ext heq)
        simp only [hne, ite_false, fzero_mul]
    · simp only [hsum, ite_false]
      conv => rhs; rw [← fsum_zero (k.val + 1)]
      apply fsum_congr; intro t
      by_cases h1 : t.val = i0.val
      · have h2 : k.val - i0.val ≠ j0.val := by have := t.isLt; omega
        simp only [h1, h2, ite_true, ite_false, fmul_zero]
      · simp only [h1, ite_false, fzero_mul]
  -- Extend `hbasis` to arbitrary `a, b : Fin n -> F` by bilinearity!
  intro a b k
  -- LHS = sum_l M_{k, l} * sum_{p, q: (p+q)%n=l} (sum_i Minv_{p,i} a_i) (sum_j Minv_{q,j} b_j)
  --     = sum_{i, j} a_i * b_j * (LHS on basis (i, j))
  --     = sum_{i, j} a_i * b_j * (if i + j = k then 1 else 0) = truncMulCoeff n a b k!
  have hbilin :
      fdot (pascalMat F n k)
        (circMulCoeff n (fun p => fdot (pascalInvMat F n p) a) (fun q => fdot (pascalInvMat F n q) b)) =
      fsum (fun i : Fin n => fsum (fun j : Fin n =>
        KField.mul (KField.mul (a i) (b j))
          (fdot (pascalMat F n k)
            (circMulCoeff n (fun p => pascalInvMat F n p i) (fun q => pascalInvMat F n q j))))) := by
    unfold fdot circMulCoeff
    have h1 : fsum (fun l : Fin n => KField.mul (pascalMat F n k l)
        (fsum (fun p : Fin n => fsum (fun q : Fin n =>
          if (p.val + q.val) % n = l.val then
            KField.mul (fsum (fun i : Fin n => KField.mul (pascalInvMat F n p i) (a i)))
                       (fsum (fun j : Fin n => KField.mul (pascalInvMat F n q j) (b j)))
          else KField.zero)))) =
        fsum (fun l : Fin n => fsum (fun i : Fin n => fsum (fun j : Fin n =>
          KField.mul (KField.mul (a i) (b j))
            (KField.mul (pascalMat F n k l)
              (fsum (fun p : Fin n => fsum (fun q : Fin n =>
                if (p.val + q.val) % n = l.val then KField.mul (pascalInvMat F n p i) (pascalInvMat F n q j) else KField.zero))))))) := by
      apply fsum_congr; intro l
      have hinner : fsum (fun p : Fin n => fsum (fun q : Fin n =>
          if (p.val + q.val) % n = l.val then
            KField.mul (fsum (fun i : Fin n => KField.mul (pascalInvMat F n p i) (a i)))
                       (fsum (fun j : Fin n => KField.mul (pascalInvMat F n q j) (b j)))
          else KField.zero)) =
          fsum (fun i : Fin n => fsum (fun j : Fin n =>
            KField.mul (KField.mul (a i) (b j))
              (fsum (fun p : Fin n => fsum (fun q : Fin n =>
                if (p.val + q.val) % n = l.val then KField.mul (pascalInvMat F n p i) (pascalInvMat F n q j) else KField.zero))))) := by
        have hpq : (fun p : Fin n => fsum (fun q : Fin n =>
            if (p.val + q.val) % n = l.val then
              KField.mul (fsum (fun i : Fin n => KField.mul (pascalInvMat F n p i) (a i)))
                         (fsum (fun j : Fin n => KField.mul (pascalInvMat F n q j) (b j)))
            else KField.zero)) =
            (fun p => fsum (fun i : Fin n => fsum (fun j : Fin n => fsum (fun q : Fin n =>
              if (p.val + q.val) % n = l.val then
                KField.mul (KField.mul (a i) (b j)) (KField.mul (pascalInvMat F n p i) (pascalInvMat F n q j))
              else KField.zero)))) := by
          funext p
          have hq : (fun q : Fin n =>
              if (p.val + q.val) % n = l.val then
                KField.mul (fsum (fun i : Fin n => KField.mul (pascalInvMat F n p i) (a i)))
                           (fsum (fun j : Fin n => KField.mul (pascalInvMat F n q j) (b j)))
              else KField.zero) =
              (fun q => fsum (fun i : Fin n => fsum (fun j : Fin n =>
                if (p.val + q.val) % n = l.val then
                  KField.mul (KField.mul (a i) (b j)) (KField.mul (pascalInvMat F n p i) (pascalInvMat F n q j))
                else KField.zero))) := by
            funext q
            by_cases hcond : (p.val + q.val) % n = l.val
            · simp only [hcond, ite_true]
              rw [← fsum_mul_right]; apply fsum_congr; intro i
              rw [← fsum_mul_left]; apply fsum_congr; intro j
              rw [KField.mul_comm (pascalInvMat F n p i) (a i), KField.mul_comm (pascalInvMat F n q j) (b j)]
              rw [KField.mul_assoc (a i), KField.mul_assoc (a i)]
              apply congrArg (KField.mul (a i))
              rw [← KField.mul_assoc (pascalInvMat F n p i), KField.mul_comm (pascalInvMat F n p i) (b j), KField.mul_assoc]
            · simp only [hcond, ite_false]
              exact (Eq.trans (fsum_congr (fun _ : Fin n => fsum_zero n)) (fsum_zero n)).symm
          rw [hq, fsum_comm]; apply fsum_congr; intro i; rw [fsum_comm]
        rw [hpq, fsum_comm]; apply fsum_congr; intro i
        rw [fsum_comm]; apply fsum_congr; intro j
        rw [← fsum_mul_left]; apply fsum_congr; intro p
        rw [← fsum_mul_left]; apply fsum_congr; intro q
        split
        · rfl
        · exact (fmul_zero _).symm
      rw [hinner, ← fsum_mul_left]; apply fsum_congr; intro i
      rw [← fsum_mul_left]; apply fsum_congr; intro j
      rw [← KField.mul_assoc, KField.mul_comm (pascalMat F n k l), KField.mul_assoc]
    rw [h1, fsum_comm]; apply fsum_congr; intro i
    rw [fsum_comm]; apply fsum_congr; intro j
    rw [← fsum_mul_left]
  rw [hbilin]; unfold truncMulCoeff
  apply fsum_congr; intro i; apply fsum_congr; intro j
  rw [hbasis i j k]
  by_cases hcond : i.val + j.val = k.val
  · simp only [hcond, ite_true, fmul_one]
  · simp only [hcond, ite_false, fmul_zero]

/-- UNIVERSAL INSEPARABLE CHARACTERISTIC-`p` JUMP THEOREM:
    Whenever `natCast (choose n t) = 0` in `F` for all `0 < t < n`,
    the circulant algebra `F[C_n]` is isomorphic to `F[Y]/(Y^n)` and satisfies
      `R_F(circ_n) >= 2 * n - 1`! -/
theorem circ_inseparable_jump {n R : Nat} (hn : 0 < n)
    (hchar : forall t : Nat, 0 < t -> t < n -> natCast (F := F) (choose n t) = KField.zero)
    (S : CircScheme F n R) : 2 * n - 1 ≤ R := by
  let Str : TruncScheme F n R := circScheme_to_trunc_of_iso (pascalMat F n) (pascalInvMat F n) (pascal_shift_iso hn hchar) S
  exact trunc_rank_ge n hn R Str

/-- Corollary for EVERY prime `p` in EVERY field `F` of characteristic `p` (`natCast p = 0`):
    `R_F(circ_p) >= 2 * p - 1`! -/
theorem circ_char_p_inseparable_jump {p R : Nat} (hp : IsPrime p)
    (hcharp : natCast (F := F) p = KField.zero) (S : CircScheme F p R) :
    2 * p - 1 ≤ R := by
  apply circ_inseparable_jump (F := F) (by have := hp.1; omega)
  · intro t ht0 htp
    rcases prime_divides_choose hp ht0 htp with ⟨q, hq⟩
    rw [hq, natCast_mul, hcharp, fzero_mul]
  · exact S

end FieldBasics

/-! ## Section 7: Concrete Three-Regime Trichotomy `R_{F_7}(circ_3) = 3 < R_{F_2}(circ_3) = 4 < R_{F_3}(circ_3) = 5` & 5 Negative Controls -/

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

instance instKFieldF7 : KField (Fin 7) where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % 7, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(7 - a.val) % 7, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % 7, Nat.mod_lt _ (by omega)⟩
  inv a := match a.val with
    | 1 => ⟨1, by omega⟩
    | 2 => ⟨4, by omega⟩
    | 3 => ⟨5, by omega⟩
    | 4 => ⟨2, by omega⟩
    | 5 => ⟨3, by omega⟩
    | 6 => ⟨6, by omega⟩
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

/-- Explicit rank-4 witness for `circ_3` over `F_2` via CRT `F_2[X]/(X-1) x F_2[X]/(X^2+X+1)`. -/
def f2_circ3_rank4_witness : CircScheme Bool 3 4 where
  u := fun r i => match r.val, i.val with
    | 0, 0 => true | 0, 1 => true | 0, 2 => true
    | 1, 0 => true | 1, 2 => true
    | 2, 1 => true | 2, 2 => true
    | 3, 0 => true | 3, 1 => true
    | _, _ => false
  v := fun r j => match r.val, j.val with
    | 0, 0 => true | 0, 1 => true | 0, 2 => true
    | 1, 0 => true | 1, 2 => true
    | 2, 1 => true | 2, 2 => true
    | 3, 0 => true | 3, 1 => true
    | _, _ => false
  w := fun r k => match r.val, k.val with
    | 0, 0 => true | 0, 1 => true | 0, 2 => true
    | 1, 0 => true | 1, 1 => true
    | 2, 1 => true | 2, 2 => true
    | 3, 0 => true | 3, 2 => true
    | _, _ => false
  valid := by
    intro a b k
    have ha : a = fun i => match i.val with | 0 => a ⟨0, by omega⟩ | 1 => a ⟨1, by omega⟩ | _ => a ⟨2, by omega⟩ := by
      funext i; rcases i with ⟨iv, hiv⟩; match iv, hiv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    have hb : b = fun j => match j.val with | 0 => b ⟨0, by omega⟩ | 1 => b ⟨1, by omega⟩ | _ => b ⟨2, by omega⟩ := by
      funext j; rcases j with ⟨jv, hjv⟩; match jv, hjv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    rw [ha, hb]
    generalize a ⟨0, by omega⟩ = a0; generalize a ⟨1, by omega⟩ = a1; generalize a ⟨2, by omega⟩ = a2
    generalize b ⟨0, by omega⟩ = b0; generalize b ⟨1, by omega⟩ = b1; generalize b ⟨2, by omega⟩ = b2
    rcases k with ⟨kv, hkv⟩
    match kv, hkv with
    | 0, _ => cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> rfl
    | 1, _ => cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> rfl
    | 2, _ => cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> rfl

/-- Explicit rank-5 witness for `circ_3` over `F_3` via Pascal-shift `F_3[X]/(X^3-1) ~= F_3[Y]/(Y^3)`. -/
def f3_circ3_rank5_witness : CircScheme (Fin 3) 3 5 :=
  mkCircScheme
    (fun r i => match r.val, i.val with
      | 0, 0 => ⟨1, by omega⟩ | 0, 1 => ⟨1, by omega⟩ | 0, 2 => ⟨1, by omega⟩
      | 1, 1 => ⟨1, by omega⟩ | 1, 2 => ⟨2, by omega⟩
      | 2, 0 => ⟨1, by omega⟩ | 2, 1 => ⟨2, by omega⟩
      | 3, 0 => ⟨1, by omega⟩ | 3, 1 => ⟨1, by omega⟩ | 3, 2 => ⟨1, by omega⟩
      | 4, 2 => ⟨1, by omega⟩
      | _, _ => ⟨0, by omega⟩)
    (fun r j => match r.val, j.val with
      | 0, 0 => ⟨1, by omega⟩ | 0, 1 => ⟨1, by omega⟩ | 0, 2 => ⟨1, by omega⟩
      | 1, 1 => ⟨1, by omega⟩ | 1, 2 => ⟨2, by omega⟩
      | 2, 0 => ⟨1, by omega⟩ | 2, 1 => ⟨2, by omega⟩
      | 3, 2 => ⟨1, by omega⟩
      | 4, 0 => ⟨1, by omega⟩ | 4, 1 => ⟨1, by omega⟩ | 4, 2 => ⟨1, by omega⟩
      | _, _ => ⟨0, by omega⟩)
    (fun r k => match r.val, k.val with
      | 0, 0 => ⟨2, by omega⟩ | 0, 1 => ⟨2, by omega⟩
      | 1, 0 => ⟨2, by omega⟩ | 1, 2 => ⟨1, by omega⟩
      | 2, 0 => ⟨2, by omega⟩ | 2, 1 => ⟨1, by omega⟩
      | 3, 0 => ⟨1, by omega⟩ | 3, 1 => ⟨1, by omega⟩ | 3, 2 => ⟨1, by omega⟩
      | 4, 0 => ⟨1, by omega⟩ | 4, 1 => ⟨1, by omega⟩ | 4, 2 => ⟨1, by omega⟩
      | _, _ => ⟨0, by omega⟩)
    (by decide)

theorem no_inj_fin3_bool : ¬ exists omega : Fin 3 -> Bool, Function.Injective omega := by
  rintro ⟨omega, hinj⟩
  have h01 : omega ⟨0, by omega⟩ ≠ omega ⟨1, by omega⟩ := fun h => by
    have hv := congrArg (fun x : Fin 3 => x.val) (hinj h); simp at hv
  have h02 : omega ⟨0, by omega⟩ ≠ omega ⟨2, by omega⟩ := fun h => by
    have hv := congrArg (fun x : Fin 3 => x.val) (hinj h); simp at hv
  have h12 : omega ⟨1, by omega⟩ ≠ omega ⟨2, by omega⟩ := fun h => by
    have hv := congrArg (fun x : Fin 3 => x.val) (hinj h); simp at hv
  cases ha0 : omega ⟨0, by omega⟩ <;> cases ha1 : omega ⟨1, by omega⟩ <;> cases ha2 : omega ⟨2, by omega⟩ <;>
    simp_all

/-- THREE-REGIME EXACT TRICHOTOMY FOR `circ_3`:
      R_{F_7}(circ_3) = 3  <  R_{F_2}(circ_3) = 4  <  R_{F_3}(circ_3) = 5! -/
theorem strict_trichotomy_circ3 :
    Nonempty (CircScheme (Fin 7) 3 3) ∧
    (forall R, CircScheme (Fin 7) 3 R -> 3 ≤ R) ∧
    Nonempty (CircScheme Bool 3 4) ∧
    (forall R, CircScheme Bool 3 R -> 4 ≤ R) ∧
    Nonempty (CircScheme (Fin 3) 3 5) ∧
    (forall R, CircScheme (Fin 3) 3 R -> 5 ≤ R) := by
  refine ⟨?_, fun R S => circ_rank_ge (by omega) S, ⟨f2_circ3_rank4_witness⟩, ?_, ⟨f3_circ3_rank5_witness⟩, ?_⟩
  · -- F_7 has 3 distinct cube roots of unity: {1, 2, 4} mod 7
    let w7 : Fin 3 -> Fin 7 := fun r => match r.val with
      | 0 => ⟨1, by omega⟩
      | 1 => ⟨2, by omega⟩
      | _ => ⟨4, by omega⟩
    have hw7_inj : Function.Injective w7 := by
      intro i j h
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      match iv, hiv, jv, hjv with
      | 0, _, 0, _ => rfl | 1, _, 1, _ => rfl | 2, _, 2, _ => rfl
      | 0, _, 1, _ => cases h | 0, _, 2, _ => cases h | 1, _, 0, _ => cases h
      | 1, _, 2, _ => cases h | 2, _, 0, _ => cases h | 2, _, 1, _ => cases h
    have hw7_roots : forall r : Fin 3, fpow (w7 r) 3 = KField.one := by
      intro r; rcases r with ⟨rv, hrv⟩
      match rv, hrv with
      | 0, _ => rfl
      | 1, _ => dsimp only [w7]; decide
      | 2, _ => dsimp only [w7]; decide
    exact (circ_exact_rank_dichotomy (F := Fin 7) (n := 3) (by omega)).mpr ⟨w7, hw7_inj, hw7_roots⟩
  · -- F_2 cannot achieve rank 3
    intro R S
    have hge := circ_rank_ge (by omega : 0 < 3) S
    by_cases h3 : R = 3
    · subst h3
      rcases (circ_exact_rank_dichotomy (F := Bool) (n := 3) (by omega)).mp ⟨S⟩ with ⟨omega, hinj, _⟩
      exact absurd ⟨omega, hinj⟩ no_inj_fin3_bool
    · omega
  · -- F_3 has char 3 -> inseparable jump R >= 2*3 - 1 = 5!
    intro R S
    apply circ_inseparable_jump (F := Fin 3) (n := 3) (by omega)
    · intro t ht0 ht3
      match t, ht0, ht3 with
      | 1, _, _ => decide
      | 2, _, _ => decide
    · exact S

/-! ## Section 8: Five Literal Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: `circ_3` cannot have rank `2 < 3` over any field `F`. -/
theorem neg_ctrl_circ3_rank2_impossible {F : Type} [KField F] :
    ¬ Nonempty (CircScheme F 3 2) := by
  rintro ⟨S⟩
  have h := circ_rank_ge (by omega : 0 < 3) S
  omega

/-- Negative Control 2: `circ_3` cannot have rank `3` over `F_2` (`|mu_3(F_2)| = 1 < 3`). -/
theorem neg_ctrl_f2_circ3_rank3_impossible :
    ¬ Nonempty (CircScheme Bool 3 3) := by
  rintro ⟨S⟩
  have h := strict_trichotomy_circ3.2.2.2.1 3 S
  omega

/-- Negative Control 3: `circ_3` cannot have rank `4` over `F_3` (`char = 3` inseparable jump `>= 5`). -/
theorem neg_ctrl_f3_circ3_rank4_impossible :
    ¬ Nonempty (CircScheme (Fin 3) 3 4) := by
  rintro ⟨S⟩
  have h := strict_trichotomy_circ3.2.2.2.2.2 4 S
  omega

/-- Negative Control 4: `circ_5` cannot have rank `8 < 9 = 2*5 - 1` over `F_5` (`char = 5` inseparable jump!). -/
theorem neg_ctrl_f5_circ5_rank8_impossible :
    ¬ Nonempty (CircScheme (Fin 5) 5 8) := by
  rintro ⟨S⟩
  have h : 2 * 5 - 1 ≤ 8 := circ_inseparable_jump (F := Fin 5) (n := 5) (by omega)
    (fun t ht0 ht5 => by
      match t, ht0, ht5 with
      | 1, _, _ => decide
      | 2, _, _ => decide
      | 3, _, _ => decide
      | 4, _, _ => decide) S
  omega

/-- Negative Control 5: Non-root-of-unity functional `(1, 2, 0)` on `circ_3` over `F_7`
    cannot be a rank-1 circulant functional. -/
theorem neg_ctrl_non_root_circ_not_rank1 :
    ¬ IsRank1Circ (F := Fin 7) (n := 3) (by omega)
        (fun k => match k.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨2, by omega⟩ | _ => ⟨0, by omega⟩) := by
  intro h
  have hnz : exists k : Fin 3, (match k.val with | 0 => (⟨1, by omega⟩ : Fin 7) | 1 => ⟨2, by omega⟩ | _ => ⟨0, by omega⟩) ≠ KField.zero :=
    ⟨⟨0, by omega⟩, by decide⟩
  rcases rank1_circ_classify (by omega : 0 < 3) h hnz with ⟨c, omega, hc, _, hfk⟩
  have h0 := hfk ⟨0, by omega⟩
  have h1 := hfk ⟨1, by omega⟩
  have h2 := hfk ⟨2, by omega⟩
  -- f 0 = 1 -> c = 1; f 1 = 2 -> omega = 2; f 2 = 0 vs c * omega^2 = 4 != 0!
  simp only [fpow, fmul_one] at h0 h1 h2
  have hc1 : c = KField.one := h0.symm
  rw [hc1, KField.one_mul] at h1 h2
  have ho2 : omega = ⟨2, by omega⟩ := h1.symm
  rw [ho2] at h2
  have hneq : (⟨0, by omega⟩ : Fin 7) ≠ KField.mul ⟨2, by omega⟩ ⟨2, by omega⟩ := fun hc => by cases hc
  exact hneq h2

#print axioms circ_rank_ge
#print axioms rank1_circ_classify
#print axioms circ_exact_rank_dichotomy
#print axioms prime_divides_choose
#print axioms circ_inseparable_jump
#print axioms circ_char_p_inseparable_jump
#print axioms strict_trichotomy_circ3
#print axioms neg_ctrl_circ3_rank2_impossible
#print axioms neg_ctrl_f2_circ3_rank3_impossible
#print axioms neg_ctrl_f3_circ3_rank4_impossible
#print axioms neg_ctrl_f5_circ5_rank8_impossible
#print axioms neg_ctrl_non_root_circ_not_rank1

end CirculantGroupRankW22
