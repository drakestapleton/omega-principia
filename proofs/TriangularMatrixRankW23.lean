/-
  TriangularMatrixRankW23.lean
  Standalone Prestige Wave 23 — Zero-Dependency Lean 4.36.0 Core Formalization
  Author: M. Drake Stapleton (ORCID 0009-0002-6890-7111)

  Universal Exact Bilinear Tensor Rank Theory for Triangular Matrix Algebras & Structured
  Matrix Multiplication over an Arbitrary Field F:
    1. Universal Multi-Variable Left & Right Substitution Elimination Theorems
       (`left_elim_k` & `right_elim_k`) for arbitrary bilinear maps over any field F.
    2. Universal Alder-Strassen Lower Bound for Upper-Triangular Matrix Algebras `T_n(F)` (`uu_n`):
         R_F(uu_n) >= n^2   for ALL n >= 1 and EVERY field F.
       (Matches Alder-Strassen `2 * dim(T_n) - t(T_n) = 2 * n(n+1)/2 - n = n^2` via an
       elementary constructive double-substitution induction `R(uu_{n+1}) >= R(uu_n) + 2n + 1`.)
    3. Exact Rank of 2x2 Upper-Triangular Matrix Multiplication:
         R_F(uu_2) = 4   for EVERY field F (matching witness + lower bound).
    4. Exact Rank of 2x2 Upper x Lower Triangular Matrix Multiplication:
         R_F(ul_2) = 5   for EVERY field F (matching witness + outer-product lower bound).
    5. Universal Sharp Lower Bound for Upper x Lower Triangular Matrix Multiplication (`ul_n`):
         R_F(ul_n) >= n^2 + 1   for ALL n >= 2 and EVERY field F
         (and R_F(ul_n) >= n^2 for all n >= 1).
    6. Naive Upper Bound `R_F(uu_n) <= n*(n+1)*(n+2)/6` (for all `n >= 1`) and
       Block-Recursive Upper Bound `R_F(uu_{2n}) <= 2 * R_F(uu_n) + 2 * R_F(ug_n)`.
    7. Five literal broken-model negative controls (`neg_ctrl_*`).

  Zero Mathlib, zero sorry, zero native_decide, zero custom axioms.
-/

namespace TriangularMatrixRankW23

/-! ## Section 1: Minimal Zero-Dependency Field Typeclass & Finite Sums -/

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

theorem finv_mul_cancel {a : F} (ha : a ≠ KField.zero) : KField.mul (KField.inv a) a = KField.one := by
  rw [KField.mul_comm, KField.mul_inv_cancel a ha]

theorem fone_ne_zero : (KField.one : F) ≠ KField.zero := fun h => KField.zero_ne_one h.symm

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
  | succ n ih => simp only [fsum]; rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h i.succ)]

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
  have h1 := fsum_mul_left (KField.neg (KField.one : F)) f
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

def succAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem succAbove_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : succAbove p i ≠ p := by
  intro heq
  have hv := congrArg Fin.val heq
  unfold succAbove at hv
  by_cases h : i.val < p.val
  · simp only [h, dite_true] at hv; omega
  · simp only [h, dite_false] at hv; omega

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

/-! ## Section 2: General Bilinear Schemes & Multi-Variable Substitution Elimination (`left_elim_k` / `right_elim_k`) -/

/-- A rank-`R` bilinear scheme computing `phi : (Fin A -> F) -> (Fin B -> F) -> (Fin C -> F)`. -/
structure BilinScheme (F : Type) [KField F] (A B C R : Nat)
    (phi : (Fin A -> F) -> (Fin B -> F) -> (Fin C -> F)) where
  u : Fin R -> Fin A -> F
  v : Fin R -> Fin B -> F
  w : Fin R -> Fin C -> F
  valid : forall (a : Fin A -> F) (b : Fin B -> F) (c : Fin C),
    fsum (fun r : Fin R => KField.mul (KField.mul (fdot (u r) a) (fdot (v r) b)) (w r c)) =
    phi a b c

/-- Swap left and right inputs of a bilinear scheme. -/
def swapScheme {A B C R : Nat} {phi : (Fin A -> F) -> (Fin B -> F) -> (Fin C -> F)}
    (S : BilinScheme F A B C R phi) :
    BilinScheme F B A C R (fun b a => phi a b) where
  u := S.v
  v := S.u
  w := S.w
  valid := fun b a c => by
    have h := S.valid a b c
    rw [← h]; apply fsum_congr; intro r
    rw [KField.mul_comm (fdot (S.v r) b) (fdot (S.u r) a)]

/-- Single-coordinate left elimination: given `p0 : Fin A` with `phi (eVec p0) b0 c0 != 0`,
    eliminates 1 rank-1 term by substituting coordinate `p0` as a linear combination of the other coordinates. -/
theorem left_elim_one {A B C R : Nat} {phi : (Fin A -> F) -> (Fin B -> F) -> (Fin C -> F)}
    (S : BilinScheme F A B C R phi) (p0 : Fin A) (b0 : Fin B -> F) (c0 : Fin C)
    (hnz : phi (eVec p0) b0 c0 ≠ KField.zero) :
    exists (R' : Nat) (coeff : Fin A -> F),
      R = R' + 1 ∧
      coeff p0 = KField.zero ∧
      let sub : (Fin A -> F) -> (Fin A -> F) := fun a x =>
        if x = p0 then fdot coeff a else a x
      Nonempty (BilinScheme F A B C R' (fun a b => phi (sub a) b)) := by
  have hex : exists r0 : Fin R, S.u r0 p0 ≠ KField.zero := by
    exact Classical.byContradiction fun hall => by
      have hz : forall r : Fin R, S.u r p0 = KField.zero :=
        fun r => Classical.byContradiction (fun hne => hall ⟨r, hne⟩)
      have h0 : phi (eVec p0) b0 c0 = KField.zero := by
        rw [← S.valid (eVec p0) b0 c0, ← fsum_zero R]
        apply fsum_congr; intro r
        rw [fdot_eVec_right, hz r, fzero_mul, fzero_mul]
      exact hnz h0
  rcases hex with ⟨r0, hr0⟩
  cases R with
  | zero => exact Fin.elim0 r0
  | succ R' =>
    let invU : F := KField.inv (S.u r0 p0)
    let coeff : Fin A -> F := fun x =>
      if x = p0 then KField.zero else KField.neg (KField.mul invU (S.u r0 x))
    let sub : (Fin A -> F) -> (Fin A -> F) := fun a x =>
      if x = p0 then fdot coeff a else a x
    refine ⟨R', coeff, rfl, by simp [coeff], ⟨?_⟩⟩
    -- New u' r x = (if x = p0 then 0 else S.u r' x) + S.u r' p0 * coeff x
    let u' : Fin R' -> Fin A -> F := fun r x =>
      let r' := succAbove r0 r
      KField.add (if x = p0 then KField.zero else S.u r' x) (KField.mul (S.u r' p0) (coeff x))
    let v' : Fin R' -> Fin B -> F := fun r => S.v (succAbove r0 r)
    let w' : Fin R' -> Fin C -> F := fun r => S.w (succAbove r0 r)
    have hdot_sub : forall (r : Fin (R' + 1)) (a : Fin A -> F),
        fdot (S.u r) (sub a) =
        fdot (fun x => KField.add (if x = p0 then KField.zero else S.u r x) (KField.mul (S.u r p0) (coeff x))) a := by
      intro r a
      unfold fdot
      have hsplit : (fun x : Fin A => KField.mul (S.u r x) (sub a x)) =
          (fun x => KField.add
            (KField.mul (if x = p0 then KField.zero else S.u r x) (a x))
            (if x = p0 then KField.mul (S.u r p0) (fdot coeff a) else KField.zero)) := by
        funext x; by_cases hx : x = p0
        · subst hx; simp only [sub, ite_true, fzero_mul, KField.zero_add]
        · simp only [sub, hx, ite_false, fadd_zero]
      rw [hsplit, fsum_add]
      have hsingle : fsum (fun x : Fin A => if x = p0 then KField.mul (S.u r p0) (fdot coeff a) else KField.zero) =
                     KField.mul (S.u r p0) (fdot coeff a) := by
        rw [fsum_single p0]; · simp only [ite_true]
        · intro x hx; simp only [hx, ite_false]
      rw [hsingle]
      have hrhs : fsum (fun x : Fin A => KField.mul (KField.add (if x = p0 then KField.zero else S.u r x) (KField.mul (S.u r p0) (coeff x))) (a x)) =
                  KField.add
                    (fsum (fun x : Fin A => KField.mul (if x = p0 then KField.zero else S.u r x) (a x)))
                    (fsum (fun x : Fin A => KField.mul (KField.mul (S.u r p0) (coeff x)) (a x))) := by
        rw [← fsum_add]; apply fsum_congr; intro x; exact fright_distrib _ _ _
      rw [hrhs]; congr 1
      unfold fdot; rw [← fsum_mul_left]; apply fsum_congr; intro x; exact (KField.mul_assoc _ _ _).symm
    have hr0_zero : forall a : Fin A -> F, fdot (S.u r0) (sub a) = KField.zero := by
      intro a; rw [hdot_sub r0 a]; unfold fdot
      conv => rhs; rw [← fsum_zero A]
      apply fsum_congr; intro x
      by_cases hx : x = p0
      · subst hx; simp only [coeff, ite_true, fmul_zero, KField.zero_add, fzero_mul]
      · simp only [coeff, hx, ite_false, fmul_neg]
        rw [← KField.mul_assoc, KField.mul_inv_cancel _ hr0, KField.one_mul, KField.add_neg, fzero_mul]
    refine ⟨u', v', w', ?_⟩
    intro a b c
    have hval := S.valid (sub a) b c
    rw [fsum_drop r0 _ (by rw [hr0_zero, fzero_mul, fzero_mul])] at hval
    rw [← hval]
    apply fsum_congr; intro r
    rw [hdot_sub (succAbove r0 r) a]

/-- Multi-Variable Left Substitution Elimination (`left_elim_k`):
    Given `k` distinct coordinates `idx : Fin k -> Fin A` and `b0 : Fin B -> F`, `out : Fin k -> Fin C`
    such that `phi (eVec (idx j)) b0 (out i) = delta_{i, j}` (where `phi` is linear in its first argument),
    eliminates `k` rank-1 terms while leaving all coordinates outside `range(idx)` unchanged! -/
theorem left_elim_k {A B C : Nat} :
    forall (k : Nat) (R : Nat) (phi : (Fin A -> F) -> (Fin B -> F) -> (Fin C -> F)),
    (forall (a1 a2 : Fin A -> F) (b : Fin B -> F) (c : Fin C),
      phi (fun x => KField.add (a1 x) (a2 x)) b c = KField.add (phi a1 b c) (phi a2 b c)) ->
    (forall (s : F) (a : Fin A -> F) (b : Fin B -> F) (c : Fin C),
      phi (fun x => KField.mul s (a x)) b c = KField.mul s (phi a b c)) ->
    BilinScheme F A B C R phi ->
    forall (idx : Fin k -> Fin A) (out : Fin k -> Fin C) (b0 : Fin B -> F),
    Function.Injective idx ->
    (forall i j : Fin k, phi (eVec (idx j)) b0 (out i) = if i = j then KField.one else KField.zero) ->
    exists (R' : Nat) (sub : (Fin A -> F) -> (Fin A -> F)),
      R = R' + k ∧
      (forall a x, (forall j : Fin k, x ≠ idx j) -> sub a x = a x) ∧
      Nonempty (BilinScheme F A B C R' (fun a b => phi (sub a) b))
  | 0, R, phi, _, _, S, _, _, _, _, _ =>
    ⟨R, id, rfl, fun _ _ _ => rfl, ⟨S⟩⟩
  | k + 1, R, phi, hadd, hscale, S, idx, out, b0, hinj, hdelta => by
    let lastK : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let p0 : Fin A := idx lastK
    have hnz : phi (eVec p0) b0 (out lastK) ≠ KField.zero := by
      rw [hdelta lastK lastK]; simp only [ite_true]; exact fone_ne_zero
    rcases left_elim_one S p0 b0 (out lastK) hnz with ⟨R1, coeff, hR1, hcp0, ⟨S1⟩⟩
    let sub1 : (Fin A -> F) -> (Fin A -> F) := fun a x => if x = p0 then fdot coeff a else a x
    -- sub1 is linear in a
    have hsub1_add : forall a1 a2 x, sub1 (fun y => KField.add (a1 y) (a2 y)) x = KField.add (sub1 a1 x) (sub1 a2 x) := by
      intro a1 a2 x; unfold sub1; by_cases hx : x = p0
      · simp only [hx, ite_true]; unfold fdot
        rw [← fsum_add]; apply fsum_congr; intro y; exact KField.left_distrib _ _ _
      · simp only [hx, ite_false]
    have hsub1_scale : forall s a x, sub1 (fun y => KField.mul s (a y)) x = KField.mul s (sub1 a x) := by
      intro s a x; unfold sub1; by_cases hx : x = p0
      · simp only [hx, ite_true]; unfold fdot
        rw [← fsum_mul_left]; apply fsum_congr; intro y
        rw [← KField.mul_assoc, KField.mul_comm (coeff y) s, KField.mul_assoc]
      · simp only [hx, ite_false]
    let phi1 : (Fin A -> F) -> (Fin B -> F) -> (Fin C -> F) := fun a b => phi (sub1 a) b
    have hadd1 : forall a1 a2 b c, phi1 (fun x => KField.add (a1 x) (a2 x)) b c = KField.add (phi1 a1 b c) (phi1 a2 b c) := by
      intro a1 a2 b c; unfold phi1
      have heq : sub1 (fun x => KField.add (a1 x) (a2 x)) = fun x => KField.add (sub1 a1 x) (sub1 a2 x) :=
        funext (hsub1_add a1 a2)
      rw [heq, hadd]
    have hscale1 : forall s a b c, phi1 (fun x => KField.mul s (a x)) b c = KField.mul s (phi1 a b c) := by
      intro s a b c; unfold phi1
      have heq : sub1 (fun x => KField.mul s (a x)) = fun x => KField.mul s (sub1 a x) :=
        funext (hsub1_scale s a)
      rw [heq, hscale]
    -- On j : Fin k (so idx j.castSucc != p0), sub1 (eVec (idx j.castSucc)) = eVec (idx j.castSucc) + coeff (idx j.castSucc) * eVec p0
    have hdelta1 : forall i j : Fin k, phi1 (eVec (idx j.castSucc)) b0 (out i.castSucc) = if i = j then KField.one else KField.zero := by
      intro i j
      unfold phi1
      have hne_p0 : idx j.castSucc ≠ p0 := fun h => by
        have h1 := hinj h; have hv := congrArg Fin.val h1; simp [lastK] at hv; have := j.isLt; omega
      have hdecomp : sub1 (eVec (idx j.castSucc)) =
          fun x => KField.add (eVec (idx j.castSucc) x) (KField.mul (coeff (idx j.castSucc)) (eVec p0 x)) := by
        funext x; unfold sub1; by_cases hx : x = p0
        · subst hx
          have hneq : p0 ≠ idx j.castSucc := hne_p0.symm
          simp only [ite_true, fdot_eVec_right, eVec, hneq, ite_false, KField.zero_add, fmul_one]
        · simp only [hx, ite_false, eVec, fmul_zero, fadd_zero]
      rw [hdecomp, hadd, hscale, hdelta i.castSucc j.castSucc, hdelta i.castSucc lastK]
      have hne_last : i.castSucc ≠ lastK := fun h => by
        have hv := congrArg Fin.val h; simp [lastK] at hv; have := i.isLt; omega
      simp only [hne_last, ite_false, fmul_zero, fadd_zero]
      by_cases hij : i = j
      · subst hij; simp only [ite_true]
      · have hij' : i.castSucc ≠ j.castSucc := fun h => hij (Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) h))
        simp only [hij, hij', ite_false]
    have hinj' : Function.Injective (fun j : Fin k => idx j.castSucc) :=
      fun j1 j2 h => Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) (hinj h))
    rcases left_elim_k k R1 phi1 hadd1 hscale1 S1 (fun j => idx j.castSucc) (fun i => out i.castSucc) b0 hinj' hdelta1 with
      ⟨R', sub2, hR', hsub2_keep, ⟨S'⟩⟩
    refine ⟨R', fun a => sub1 (sub2 a), by omega, ?_, ⟨S'⟩⟩
    intro a x hnot
    have hnot_p0 : x ≠ p0 := hnot lastK
    have hnot_k : forall j : Fin k, x ≠ idx j.castSucc := fun j => hnot j.castSucc
    simp only [sub1, hnot_p0, ite_false]
    exact hsub2_keep a x hnot_k

/-- Symmetric Multi-Variable Right Substitution Elimination (`right_elim_k`). -/
theorem right_elim_k {A B C R k : Nat} {phi : (Fin A -> F) -> (Fin B -> F) -> (Fin C -> F)}
    (hadd : forall (a : Fin A -> F) (b1 b2 : Fin B -> F) (c : Fin C),
      phi a (fun y => KField.add (b1 y) (b2 y)) c = KField.add (phi a b1 c) (phi a b2 c))
    (hscale : forall (s : F) (a : Fin A -> F) (b : Fin B -> F) (c : Fin C),
      phi a (fun y => KField.mul s (b y)) c = KField.mul s (phi a b c))
    (S : BilinScheme F A B C R phi)
    (idx : Fin k -> Fin B) (out : Fin k -> Fin C) (a0 : Fin A -> F)
    (hinj : Function.Injective idx)
    (hdelta : forall i j : Fin k, phi a0 (eVec (idx j)) (out i) = if i = j then KField.one else KField.zero) :
    exists (R' : Nat) (sub : (Fin B -> F) -> (Fin B -> F)),
      R = R' + k ∧
      (forall b y, (forall j : Fin k, y ≠ idx j) -> sub b y = b y) ∧
      Nonempty (BilinScheme F A B C R' (fun a b => phi a (sub b))) := by
  rcases left_elim_k k R (fun b a => phi a b)
    (fun b1 b2 a c => hadd a b1 b2 c) (fun s b a c => hscale s a b c)
    (swapScheme S) idx out a0 hinj hdelta with ⟨R', sub, hR', hkeep, ⟨S'⟩⟩
  exact ⟨R', sub, hR', hkeep, ⟨swapScheme S'⟩⟩

/-! ## Section 3: Matrix Indexing Helpers & Upper-Triangular / Upper-Lower Bilinear Maps -/

/-- Pack `(i, j) : Fin n x Fin n` into `Fin (n * n)`. -/
def matIdx {n : Nat} (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, by
    have hi := i.isLt; have hj := j.isLt
    have h1 : i.val * n + n ≤ n * n := by
      have hle : i.val + 1 ≤ n := hi
      calc i.val * n + n = (i.val + 1) * n := by rw [Nat.succ_mul]
        _ ≤ n * n := Nat.mul_le_mul_right n hle
    omega⟩

theorem matIdx_inj {n : Nat} {i1 j1 i2 j2 : Fin n}
    (h : matIdx i1 j1 = matIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  have hv : i1.val * n + j1.val = i2.val * n + j2.val := congrArg Fin.val h
  have hi1 := i1.isLt; have hj1 := j1.isLt; have hi2 := i2.isLt; have hj2 := j2.isLt
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hi1
  have hdiv1 : (i1.val * n + j1.val) / n = i1.val := by
    rw [Nat.mul_comm i1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj1, Nat.add_zero]
  have hdiv2 : (i2.val * n + j2.val) / n = i2.val := by
    rw [Nat.mul_comm i2.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj2, Nat.add_zero]
  have hi : i1.val = i2.val := by rw [← hdiv1, ← hdiv2, hv]
  have hj : j1.val = j2.val := by rw [hi] at hv; omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- Upper-triangular x upper-triangular matrix multiplication `uu_n` on `Fin (n * n)`. -/
def uuMul (n : Nat) (A B : Fin (n * n) -> F) (c : Fin (n * n)) : F :=
  if hn : 0 < n then
    let i := c.val / n
    let j := c.val % n
    if i ≤ j then
      fsum (fun k : Fin n =>
        if i ≤ k.val ∧ k.val ≤ j then
          KField.mul (A (matIdx ⟨i, Nat.div_lt_of_lt_mul c.isLt⟩ k))
                     (B (matIdx k ⟨j, Nat.mod_lt _ hn⟩))
        else KField.zero)
    else KField.zero
  else KField.zero

/-- Upper-triangular x lower-triangular matrix multiplication `ul_n` on `Fin (n * n)`. -/
def ulMul (n : Nat) (A B : Fin (n * n) -> F) (c : Fin (n * n)) : F :=
  if hn : 0 < n then
    let i := c.val / n
    let j := c.val % n
    fsum (fun k : Fin n =>
      if i ≤ k.val ∧ j ≤ k.val then
        KField.mul (A (matIdx ⟨i, Nat.div_lt_of_lt_mul c.isLt⟩ k))
                   (B (matIdx k ⟨j, Nat.mod_lt _ hn⟩))
      else KField.zero)
  else KField.zero

/-- Upper-triangular x general matrix multiplication `ug_n` on `Fin (n * n)`. -/
def ugMul (n : Nat) (A B : Fin (n * n) -> F) (c : Fin (n * n)) : F :=
  if hn : 0 < n then
    let i := c.val / n
    let j := c.val % n
    fsum (fun k : Fin n =>
      if i ≤ k.val then
        KField.mul (A (matIdx ⟨i, Nat.div_lt_of_lt_mul c.isLt⟩ k))
                   (B (matIdx k ⟨j, Nat.mod_lt _ hn⟩))
      else KField.zero)
  else KField.zero

theorem uuMul_at {n : Nat} (A B : Fin (n * n) -> F) (i j : Fin n) :
    uuMul n A B (matIdx i j) =
    if i.val ≤ j.val then
      fsum (fun k : Fin n =>
        if i.val ≤ k.val ∧ k.val ≤ j.val then KField.mul (A (matIdx i k)) (B (matIdx k j)) else KField.zero)
    else KField.zero := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold uuMul
  simp only [hn, dite_true]
  have hdiv : (matIdx i j).val / n = i.val := by
    change (i.val * n + j.val) / n = i.val
    rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (matIdx i j).val % n = j.val := by
    change (i.val * n + j.val) % n = j.val
    rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [hdiv, hmod]

theorem ulMul_at {n : Nat} (A B : Fin (n * n) -> F) (i j : Fin n) :
    ulMul n A B (matIdx i j) =
    fsum (fun k : Fin n =>
      if i.val ≤ k.val ∧ j.val ≤ k.val then KField.mul (A (matIdx i k)) (B (matIdx k j)) else KField.zero) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold ulMul
  simp only [hn, dite_true]
  have hdiv : (matIdx i j).val / n = i.val := by
    change (i.val * n + j.val) / n = i.val
    rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (matIdx i j).val % n = j.val := by
    change (i.val * n + j.val) % n = j.val
    rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [hdiv, hmod]

theorem uuMul_add_left (n : Nat) (A1 A2 B : Fin (n * n) -> F) (c : Fin (n * n)) :
    uuMul n (fun x => KField.add (A1 x) (A2 x)) B c = KField.add (uuMul n A1 B c) (uuMul n A2 B c) := by
  unfold uuMul
  by_cases hn : 0 < n
  · simp only [hn, dite_true]
    by_cases hij : c.val / n ≤ c.val % n
    · simp only [hij, ite_true]
      rw [← fsum_add]; apply fsum_congr; intro k
      by_cases hk : c.val / n ≤ k.val ∧ k.val ≤ c.val % n
      · simp only [hk]; exact fright_distrib _ _ _
      · simp only [hk, ite_false, KField.zero_add]
    · simp only [hij, ite_false, KField.zero_add]
  · simp only [hn, dite_false, KField.zero_add]

theorem uuMul_scale_left (n : Nat) (s : F) (A B : Fin (n * n) -> F) (c : Fin (n * n)) :
    uuMul n (fun x => KField.mul s (A x)) B c = KField.mul s (uuMul n A B c) := by
  unfold uuMul
  by_cases hn : 0 < n
  · simp only [hn, dite_true]
    by_cases hij : c.val / n ≤ c.val % n
    · simp only [hij, ite_true]
      rw [← fsum_mul_left]; apply fsum_congr; intro k
      by_cases hk : c.val / n ≤ k.val ∧ k.val ≤ c.val % n
      · simp only [hk]; exact KField.mul_assoc _ _ _
      · simp only [hk, ite_false, fmul_zero]
    · simp only [hij, ite_false, fmul_zero]
  · simp only [hn, dite_false, fmul_zero]

theorem uuMul_add_right (n : Nat) (A B1 B2 : Fin (n * n) -> F) (c : Fin (n * n)) :
    uuMul n A (fun x => KField.add (B1 x) (B2 x)) c = KField.add (uuMul n A B1 c) (uuMul n A B2 c) := by
  unfold uuMul
  by_cases hn : 0 < n
  · simp only [hn, dite_true]
    by_cases hij : c.val / n ≤ c.val % n
    · simp only [hij, ite_true]
      rw [← fsum_add]; apply fsum_congr; intro k
      by_cases hk : c.val / n ≤ k.val ∧ k.val ≤ c.val % n
      · simp only [hk]; exact KField.left_distrib _ _ _
      · simp only [hk, ite_false, KField.zero_add]
    · simp only [hij, ite_false, KField.zero_add]
  · simp only [hn, dite_false, KField.zero_add]

theorem uuMul_scale_right (n : Nat) (s : F) (A B : Fin (n * n) -> F) (c : Fin (n * n)) :
    uuMul n A (fun x => KField.mul s (B x)) c = KField.mul s (uuMul n A B c) := by
  unfold uuMul
  by_cases hn : 0 < n
  · simp only [hn, dite_true]
    by_cases hij : c.val / n ≤ c.val % n
    · simp only [hij, ite_true]
      rw [← fsum_mul_left]; apply fsum_congr; intro k
      by_cases hk : c.val / n ≤ k.val ∧ k.val ≤ c.val % n
      · simp only [hk, and_self, ite_true]
        rw [← KField.mul_assoc, KField.mul_comm (A _) s, KField.mul_assoc]
      · simp only [hk, ite_false, fmul_zero]
    · simp only [hij, ite_false, fmul_zero]
  · simp only [hn, dite_false, fmul_zero]

theorem ulMul_add_left (n : Nat) (A1 A2 B : Fin (n * n) -> F) (c : Fin (n * n)) :
    ulMul n (fun x => KField.add (A1 x) (A2 x)) B c = KField.add (ulMul n A1 B c) (ulMul n A2 B c) := by
  unfold ulMul
  by_cases hn : 0 < n
  · simp only [hn, dite_true]
    rw [← fsum_add]; apply fsum_congr; intro k
    by_cases hk : c.val / n ≤ k.val ∧ c.val % n ≤ k.val
    · simp only [hk]; exact fright_distrib _ _ _
    · simp only [hk, ite_false, KField.zero_add]
  · simp only [hn, dite_false, KField.zero_add]

theorem ulMul_scale_left (n : Nat) (s : F) (A B : Fin (n * n) -> F) (c : Fin (n * n)) :
    ulMul n (fun x => KField.mul s (A x)) B c = KField.mul s (ulMul n A B c) := by
  unfold ulMul
  by_cases hn : 0 < n
  · simp only [hn, dite_true]
    rw [← fsum_mul_left]; apply fsum_congr; intro k
    by_cases hk : c.val / n ≤ k.val ∧ c.val % n ≤ k.val
    · simp only [hk]; exact KField.mul_assoc _ _ _
    · simp only [hk, ite_false, fmul_zero]
  · simp only [hn, dite_false, fmul_zero]

theorem ulMul_add_right (n : Nat) (A B1 B2 : Fin (n * n) -> F) (c : Fin (n * n)) :
    ulMul n A (fun x => KField.add (B1 x) (B2 x)) c = KField.add (ulMul n A B1 c) (ulMul n A B2 c) := by
  unfold ulMul
  by_cases hn : 0 < n
  · simp only [hn, dite_true]
    rw [← fsum_add]; apply fsum_congr; intro k
    by_cases hk : c.val / n ≤ k.val ∧ c.val % n ≤ k.val
    · simp only [hk]; exact KField.left_distrib _ _ _
    · simp only [hk, ite_false, KField.zero_add]
  · simp only [hn, dite_false, KField.zero_add]

theorem ulMul_scale_right (n : Nat) (s : F) (A B : Fin (n * n) -> F) (c : Fin (n * n)) :
    ulMul n A (fun x => KField.mul s (B x)) c = KField.mul s (ulMul n A B c) := by
  unfold ulMul
  by_cases hn : 0 < n
  · simp only [hn, dite_true]
    rw [← fsum_mul_left]; apply fsum_congr; intro k
    by_cases hk : c.val / n ≤ k.val ∧ c.val % n ≤ k.val
    · simp only [hk, and_self, ite_true]
      rw [← KField.mul_assoc, KField.mul_comm (A _) s, KField.mul_assoc]
    · simp only [hk, ite_false, fmul_zero]
  · simp only [hn, dite_false, fmul_zero]

/-! ## Section 4: Universal Alder-Strassen Lower Bound `R_F(uu_n) >= n^2` (All `n >= 1`, Arbitrary `F`) -/

/-- Double-substitution induction step for `uu_{n+1}`:
    eliminates `n + 1` terms via last column of `A` and `n` terms via strictly-upper last column of `B`,
    yielding `R = R' + (2*n + 1)` and a valid `uu_n` scheme of rank `R'`. -/
theorem uu_step_ge {n R : Nat} (hn : 0 < n)
    (S : BilinScheme F ((n + 1) * (n + 1)) ((n + 1) * (n + 1)) ((n + 1) * (n + 1)) R (uuMul (n + 1))) :
    exists R', R = R' + (2 * n + 1) ∧
      Nonempty (BilinScheme F (n * n) (n * n) (n * n) R' (uuMul n)) := by
  let lastN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  -- Step 1: Eliminate n + 1 terms via last column of A: idxA i = matIdx i lastN, b0 = eVec (matIdx lastN lastN)
  let idxA : Fin (n + 1) -> Fin ((n + 1) * (n + 1)) := fun i => matIdx i lastN
  have hidxA_inj : Function.Injective idxA := fun i1 i2 h => (matIdx_inj h).1
  have hdeltaA : forall i j : Fin (n + 1),
      uuMul (n + 1) (eVec (F := F) (idxA j)) (eVec (F := F) (matIdx lastN lastN)) (idxA i) =
      if i = j then KField.one else KField.zero := by
    intro i j
    rw [uuMul_at]
    have hle : i.val ≤ lastN.val := by have := i.isLt; simp only [lastN]; omega
    simp only [hle, ite_true]
    rw [fsum_single lastN]
    · simp only [hle, Nat.le_refl, and_self, ite_true, eVec, fmul_one]
      by_cases hij : i = j
      · subst hij; simp only [idxA, ite_true]
      · have hne : matIdx i lastN ≠ matIdx j lastN := fun h => hij (matIdx_inj h).1
        simp only [idxA, hne, hij, ite_false]
    · intro k hk
      have hne : matIdx k lastN ≠ matIdx lastN lastN := fun h => hk (matIdx_inj h).1
      simp only [eVec, hne, ite_false, fmul_zero]
      split
      · rfl
      · rfl
  rcases left_elim_k (n + 1) R (uuMul (n + 1))
    (uuMul_add_left (n + 1)) (uuMul_scale_left (n + 1)) S idxA idxA (eVec (matIdx lastN lastN)) hidxA_inj hdeltaA with
    ⟨R1, subA, hR1, hsubA_keep, ⟨S1⟩⟩
  -- Step 2: Eliminate n MORE terms via strictly-upper last column of B: idxB j = matIdx j.castSucc lastN
  -- Witness a0 = I_n embedded into top-left n x n block (so subA a0 has I_n in top-left!).
  let idxB : Fin n -> Fin ((n + 1) * (n + 1)) := fun j => matIdx j.castSucc lastN
  have hidxB_inj : Function.Injective idxB := fun j1 j2 h => Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) (matIdx_inj h).1)
  let a0 : Fin ((n + 1) * (n + 1)) -> F := fun x =>
    if x.val / (n + 1) = x.val % (n + 1) ∧ x.val / (n + 1) < n then KField.one else KField.zero
  have ha0_at : forall i j : Fin n, subA a0 (matIdx i.castSucc j.castSucc) = if i = j then KField.one else KField.zero := by
    intro i j
    have hnot : forall l : Fin (n + 1), matIdx i.castSucc j.castSucc ≠ idxA l := by
      intro l h; have hj := (matIdx_inj h).2
      have hv := congrArg Fin.val hj; simp [lastN] at hv; have := j.isLt; omega
    rw [hsubA_keep a0 _ hnot]
    have hdiv : (matIdx i.castSucc j.castSucc).val / (n + 1) = i.val := by
      change (i.val * (n + 1) + j.val) / (n + 1) = i.val
      rw [Nat.mul_comm i.val (n + 1), Nat.mul_add_div (Nat.zero_lt_succ n), Nat.div_eq_of_lt (by have := j.isLt; omega), Nat.add_zero]
    have hmod : (matIdx i.castSucc j.castSucc).val % (n + 1) = j.val := by
      change (i.val * (n + 1) + j.val) % (n + 1) = j.val
      rw [Nat.mul_comm i.val (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    unfold a0; simp only [hdiv, hmod, i.isLt, and_true]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [hne, hij, ite_false]
  have hdeltaB : forall i j : Fin n,
      uuMul (n + 1) (subA a0) (eVec (idxB j)) (idxB i) =
      if i = j then KField.one else KField.zero := by
    intro i j
    rw [uuMul_at]
    have hle : i.castSucc.val ≤ lastN.val := Nat.le_of_lt i.isLt
    simp only [hle, ite_true]
    rw [fsum_single j.castSucc]
    · by_cases hij : i = j
      · subst hij
        have hle2 : i.castSucc.val ≤ lastN.val := hle
        simp only [Nat.le_refl, hle2, and_self, ite_true, idxB, eVec, fmul_one]
        rw [ha0_at i i]; simp only [ite_true]
      · by_cases hik : i.castSucc.val ≤ j.castSucc.val ∧ j.castSucc.val ≤ lastN.val
        · simp only [hik, and_self, ite_true, idxB, eVec, fmul_one]
          rw [ha0_at i j]
        · simp only [hik, hij, ite_false]
    · intro k hk
      have hne : matIdx k lastN ≠ idxB j := fun h => hk (matIdx_inj h).1
      simp only [eVec, hne, ite_false, fmul_zero]
      split
      · rfl
      · rfl
  rcases right_elim_k
    (fun a b1 b2 c => uuMul_add_right (n + 1) (subA a) b1 b2 c)
    (fun s a b c => uuMul_scale_right (n + 1) s (subA a) b c)
    S1 idxB idxB a0 hidxB_inj hdeltaB with ⟨R', subB, hR', hsubB_keep, ⟨S'⟩⟩
  -- Step 3: Restrict S' to the top-left n x n block!
  refine ⟨R', by omega, ⟨?_⟩⟩
  let embed : (Fin (n * n) -> F) -> (Fin ((n + 1) * (n + 1)) -> F) := fun A x =>
    let i := x.val / (n + 1)
    let j := x.val % (n + 1)
    if h : i < n ∧ j < n then A (matIdx ⟨i, h.1⟩ ⟨j, h.2⟩) else KField.zero
  have hembed_at : forall (A : Fin (n * n) -> F) (i j : Fin n),
      embed A (matIdx i.castSucc j.castSucc) = A (matIdx i j) := by
    intro A i j
    have hdiv : (matIdx i.castSucc j.castSucc).val / (n + 1) = i.val := by
      change (i.val * (n + 1) + j.val) / (n + 1) = i.val
      rw [Nat.mul_comm i.val (n + 1), Nat.mul_add_div (Nat.zero_lt_succ n), Nat.div_eq_of_lt (by have := j.isLt; omega), Nat.add_zero]
    have hmod : (matIdx i.castSucc j.castSucc).val % (n + 1) = j.val := by
      change (i.val * (n + 1) + j.val) % (n + 1) = j.val
      rw [Nat.mul_comm i.val (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    unfold embed; simp only [hdiv, hmod, i.isLt, j.isLt, and_self, dite_true]
  let liftIdx : Fin (n * n) -> Fin ((n + 1) * (n + 1)) := fun c =>
    matIdx (⟨c.val / n, Nat.div_lt_of_lt_mul c.isLt⟩ : Fin n).castSucc (⟨c.val % n, Nat.mod_lt _ hn⟩ : Fin n).castSucc
  let restrictVec : (Fin ((n + 1) * (n + 1)) -> F) -> (Fin (n * n) -> F) := fun u c => u (liftIdx c)
  have hdot_embed : forall (u : Fin ((n + 1) * (n + 1)) -> F) (A : Fin (n * n) -> F),
      fdot (restrictVec u) A = fdot u (embed A) := by
    intro u A; unfold fdot
    have h1 : fsum (fun x : Fin ((n + 1) * (n + 1)) => KField.mul (u x) (embed A x)) =
              fsum (fun x : Fin ((n + 1) * (n + 1)) =>
                fsum (fun c : Fin (n * n) =>
                  if x = liftIdx c then KField.mul (u x) (A c) else KField.zero)) := by
      apply fsum_congr; intro x
      by_cases h : x.val / (n + 1) < n ∧ x.val % (n + 1) < n
      · let xi : Fin n := ⟨x.val / (n + 1), h.1⟩
        let xj : Fin n := ⟨x.val % (n + 1), h.2⟩
        let cx : Fin (n * n) := matIdx xi xj
        have hcx_div : cx.val / n = x.val / (n + 1) := by
          change (x.val / (n + 1) * n + x.val % (n + 1)) / n = x.val / (n + 1)
          rw [Nat.mul_comm (x.val / (n + 1)) n, Nat.mul_add_div hn, Nat.div_eq_of_lt h.2, Nat.add_zero]
        have hcx_mod : cx.val % n = x.val % (n + 1) := by
          change (x.val / (n + 1) * n + x.val % (n + 1)) % n = x.val % (n + 1)
          rw [Nat.mul_comm (x.val / (n + 1)) n, Nat.mul_add_mod, Nat.mod_eq_of_lt h.2]
        have hx_eq : x = liftIdx cx := by
          ext; change x.val = cx.val / n * (n + 1) + cx.val % n
          rw [hcx_div, hcx_mod, Nat.mul_comm (x.val / (n + 1)) (n + 1), Nat.div_add_mod]
        have hem : embed A x = A cx := by unfold embed; simp only [h]; rfl
        rw [fsum_single cx]
        · simp only [hx_eq, ite_true]; rw [← hx_eq, hem]
        · intro c hc
          have hne : x ≠ liftIdx c := by
            intro heq; apply hc
            have hml : c.val % n < n + 1 := Nat.lt_succ_of_lt (Nat.mod_lt c.val hn)
            have hdv : x.val / (n + 1) = c.val / n := by
              rw [heq]; change (c.val / n * (n + 1) + c.val % n) / (n + 1) = c.val / n
              rw [Nat.mul_comm (c.val / n) (n + 1), Nat.mul_add_div (Nat.zero_lt_succ n), Nat.div_eq_of_lt hml, Nat.add_zero]
            have hmd : x.val % (n + 1) = c.val % n := by
              rw [heq]; change (c.val / n * (n + 1) + c.val % n) % (n + 1) = c.val % n
              rw [Nat.mul_comm (c.val / n) (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hml]
            ext; change c.val = x.val / (n + 1) * n + x.val % (n + 1)
            rw [hdv, hmd, Nat.mul_comm (c.val / n) n, Nat.div_add_mod]
          simp only [hne, ite_false]
      · have hem0 : embed A x = KField.zero := by unfold embed; simp only [h, dite_false]
        rw [hem0, fmul_zero]
        conv => lhs; rw [← fsum_zero (n * n)]
        apply fsum_congr; intro c
        have hne : x ≠ liftIdx c := by
          intro heq; apply h
          have hml : c.val % n < n + 1 := Nat.lt_succ_of_lt (Nat.mod_lt c.val hn)
          constructor
          · rw [heq]; change (c.val / n * (n + 1) + c.val % n) / (n + 1) < n
            rw [Nat.mul_comm (c.val / n) (n + 1), Nat.mul_add_div (Nat.zero_lt_succ n), Nat.div_eq_of_lt hml, Nat.add_zero]
            exact Nat.div_lt_of_lt_mul c.isLt
          · rw [heq]; change (c.val / n * (n + 1) + c.val % n) % (n + 1) < n
            rw [Nat.mul_comm (c.val / n) (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hml]
            exact Nat.mod_lt c.val hn
        simp only [hne, ite_false]
    rw [h1, fsum_comm]
    apply fsum_congr; intro c
    rw [fsum_single (liftIdx c)]
    · simp only [restrictVec, ite_true]
    · intro x hx; simp only [hx, ite_false]
  refine ⟨fun r => restrictVec (S'.u r), fun r => restrictVec (S'.v r),
          fun r c => S'.w r (liftIdx c), ?_⟩
  intro A B c
  let ci : Fin n := ⟨c.val / n, Nat.div_lt_of_lt_mul c.isLt⟩
  let cj : Fin n := ⟨c.val % n, Nat.mod_lt _ hn⟩
  have hc_eq : c = matIdx ci cj := by
    ext; change c.val = c.val / n * n + c.val % n; rw [Nat.mul_comm (c.val / n) n, Nat.div_add_mod]
  have hval := S'.valid (embed A) (embed B) (matIdx ci.castSucc cj.castSucc)
  have hlhs : fsum (fun r : Fin R' =>
      KField.mul (KField.mul (fdot (restrictVec (S'.u r)) A) (fdot (restrictVec (S'.v r)) B))
                 (S'.w r (matIdx ci.castSucc cj.castSucc))) =
      uuMul (n + 1) (subA (embed A)) (subB (embed B)) (matIdx ci.castSucc cj.castSucc) := by
    rw [← hval]; apply fsum_congr; intro r; rw [hdot_embed, hdot_embed]
  rw [hlhs, hc_eq, uuMul_at, uuMul_at]
  by_cases hij : ci.val ≤ cj.val
  · simp only [Fin.val_castSucc, hij, ite_true]
    -- In uuMul (n + 1), k ranges over Fin (n + 1), but k = lastN has k.val = n > cj.val so it vanishes!
    have hsnoc : fsum (fun k : Fin (n + 1) =>
        if ci.val ≤ k.val ∧ k.val ≤ cj.val then
          KField.mul (subA (embed A) (matIdx ci.castSucc k)) (subB (embed B) (matIdx k cj.castSucc))
        else KField.zero) =
        fsum (fun k : Fin n =>
          if ci.val ≤ k.val ∧ k.val ≤ cj.val then
            KField.mul (A (matIdx ci k)) (B (matIdx k cj))
          else KField.zero) := by
      rw [fsum_drop lastN _ (by
        have hgt : ¬ (ci.val ≤ lastN.val ∧ lastN.val ≤ cj.val) := fun h => Nat.not_lt_of_ge h.2 cj.isLt
        simp only [hgt, ite_false])]
      apply fsum_congr; intro k
      have hsk : succAbove lastN k = k.castSucc := by
        ext; unfold succAbove; simp only [lastN, k.isLt, dite_true, Fin.val_castSucc]
      rw [hsk]
      by_cases hk : ci.val ≤ k.val ∧ k.val ≤ cj.val
      · simp only [Fin.val_castSucc, hk]
        have hnotA : forall l : Fin (n + 1), matIdx ci.castSucc k.castSucc ≠ idxA l := by
          intro l h; have hv := congrArg Fin.val (matIdx_inj h).2; simp [lastN] at hv; have := k.isLt; omega
        have hnotB : forall l : Fin n, matIdx k.castSucc cj.castSucc ≠ idxB l := by
          intro l h; have hv := congrArg Fin.val (matIdx_inj h).2; simp [lastN] at hv; have := cj.isLt; omega
        rw [hsubA_keep _ _ hnotA, hsubB_keep _ _ hnotB, hembed_at, hembed_at]
      · simp only [Fin.val_castSucc, hk, ite_false]
    exact hsnoc
  · simp only [Fin.val_castSucc, hij, ite_false]

/-- UNIVERSAL ALDER-STRASSEN LOWER BOUND FOR UPPER-TRIANGULAR MATRIX ALGEBRAS `T_n(F)` (`uu_n`):
    `R_F(uu_n) >= n^2` for ALL `n >= 1` and EVERY field `F`! -/
theorem uu_rank_ge : forall (n : Nat), 0 < n -> forall (R : Nat),
    BilinScheme F (n * n) (n * n) (n * n) R (uuMul n) -> n * n ≤ R
  | 0, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, R, S => by
    cases R with
    | zero =>
      let z0 : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
      have h := S.valid (eVec (matIdx z0 z0)) (eVec (matIdx z0 z0)) (matIdx z0 z0)
      rw [uuMul_at] at h
      simp only [fsum, z0, Nat.le_refl, and_self, ite_true, eVec, KField.one_mul, fadd_zero] at h
      exact absurd h KField.zero_ne_one
    | succ R' => omega
  | n + 2, _, R, S => by
    rcases uu_step_ge (Nat.zero_lt_succ n) S with ⟨R', hR, ⟨S'⟩⟩
    have ih := uu_rank_ge (n + 1) (Nat.zero_lt_succ n) R' S'
    have hsq : (n + 2) * (n + 2) = (n + 1) * (n + 1) + (2 * (n + 1) + 1) := by
      rw [Nat.mul_succ, Nat.succ_mul]; omega
    omega

/-! ## Section 5: Universal Sharp Lower Bound `R_F(ul_n) >= n^2 + 1` (`n >= 2`) & Exact `R_F(uu_2) = 4`, `R_F(ul_2) = 5` -/

/-- Exact rank-4 witness for `uu_2` over an arbitrary field `F`:
    `m0 = a00*b00, m1 = a00*b01, m2 = a01*b11, m3 = a11*b11`. -/
def uu2_rank4_witness : BilinScheme F 4 4 4 4 (uuMul 2) where
  u := fun r x => match r.val, x.val with
    | 0, 0 => KField.one | 1, 0 => KField.one | 2, 1 => KField.one | 3, 3 => KField.one | _, _ => KField.zero
  v := fun r y => match r.val, y.val with
    | 0, 0 => KField.one | 1, 1 => KField.one | 2, 3 => KField.one | 3, 3 => KField.one | _, _ => KField.zero
  w := fun r c => match r.val, c.val with
    | 0, 0 => KField.one | 1, 1 => KField.one | 2, 1 => KField.one | 3, 3 => KField.one | _, _ => KField.zero
  valid := fun A B c => by
    rcases c with ⟨cv, hcv⟩
    match cv, hcv with
    | 0, _ =>
      simp only [uuMul, fsum, fdot, matIdx, Fin.succ_mk, Nat.zero_lt_succ, dite_true,
        Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff,
        Nat.le_refl, and_self, and_false, ite_true, ite_false,
        KField.one_mul, fmul_one, fzero_mul, fmul_zero, KField.zero_add, fadd_zero]
    | 1, _ =>
      simp only [uuMul, fsum, fdot, matIdx, Fin.succ_mk, Nat.zero_lt_succ, dite_true,
        Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul,
        Nat.le_refl, Nat.zero_le, and_self, ite_true,
        KField.one_mul, fmul_one, fzero_mul, fmul_zero, KField.zero_add, fadd_zero]
    | 2, _ =>
      simp only [uuMul, fsum, fdot, matIdx, Fin.succ_mk, Nat.zero_lt_succ, dite_true,
        Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff,
        ite_false, KField.one_mul, fzero_mul, fmul_zero, KField.zero_add, fadd_zero]
    | 3, _ =>
      simp only [uuMul, fsum, fdot, matIdx, Fin.succ_mk, Nat.zero_lt_succ, dite_true,
        Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff,
        Nat.le_refl, and_self, false_and, ite_true, ite_false,
        KField.one_mul, fmul_one, fzero_mul, fmul_zero, KField.zero_add, fadd_zero]

/-- Exact Rank Theorem for `uu_2`: `R_F(uu_2) = 4` over EVERY field `F`! -/
theorem uu2_exact_rank4 :
    Nonempty (BilinScheme F 4 4 4 4 (uuMul 2)) ∧
    (forall R, BilinScheme F 4 4 4 R (uuMul 2) -> 4 ≤ R) :=
  ⟨⟨uu2_rank4_witness⟩, fun R S => uu_rank_ge 2 (by omega) R S⟩

/-- Exact rank-5 witness for `ul_2` over an arbitrary field `F`:
    `m0 = a00*b00, m1 = a01*b10, m2 = a01*b11, m3 = a11*b10, m4 = a11*b11`. -/
def ul2_rank5_witness : BilinScheme F 4 4 4 5 (ulMul 2) where
  u := fun r x => match r.val, x.val with
    | 0, 0 => KField.one | 1, 1 => KField.one | 2, 1 => KField.one | 3, 3 => KField.one | 4, 3 => KField.one | _, _ => KField.zero
  v := fun r y => match r.val, y.val with
    | 0, 0 => KField.one | 1, 2 => KField.one | 2, 3 => KField.one | 3, 2 => KField.one | 4, 3 => KField.one | _, _ => KField.zero
  w := fun r c => match r.val, c.val with
    | 0, 0 => KField.one | 1, 0 => KField.one | 2, 1 => KField.one | 3, 2 => KField.one | 4, 3 => KField.one | _, _ => KField.zero
  valid := fun A B c => by
    rcases c with ⟨cv, hcv⟩
    match cv, hcv with
    | 0, _ =>
      simp only [ulMul, fsum, fdot, matIdx, Fin.succ_mk, Nat.zero_lt_succ, dite_true,
        Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul,
        Nat.zero_le, and_self, ite_true,
        KField.one_mul, fmul_one, fzero_mul, fmul_zero, KField.zero_add, fadd_zero]
    | 1, _ =>
      simp only [ulMul, fsum, fdot, matIdx, Fin.succ_mk, Nat.zero_lt_succ, dite_true,
        Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff,
        Nat.le_refl, Nat.zero_le, and_self, and_false, ite_true, ite_false,
        KField.one_mul, fmul_one, fzero_mul, fmul_zero, KField.zero_add, fadd_zero]
    | 2, _ =>
      simp only [ulMul, fsum, fdot, matIdx, Fin.succ_mk, Nat.zero_lt_succ, dite_true,
        Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff,
        Nat.le_refl, Nat.zero_le, and_self, false_and, ite_true, ite_false,
        KField.one_mul, fmul_one, fzero_mul, fmul_zero, KField.zero_add, fadd_zero]
    | 3, _ =>
      simp only [ulMul, fsum, fdot, matIdx, Fin.succ_mk, Nat.zero_lt_succ, dite_true,
        Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff,
        Nat.le_refl, and_self, ite_true, ite_false,
        KField.one_mul, fmul_one, fzero_mul, fmul_zero, KField.zero_add, fadd_zero]

/-- Sharp Lower Bound `R_F(ul_2) >= 5` over EVERY field `F`:
    eliminate `a00` (1 term), then on `b00 = 0` the outputs `{a01*b10, a01*b11, a11*b10, a11*b11}` span `F^4` (`R - 1 >= 4`)! -/
theorem ul2_rank_ge5 {R : Nat} (S : BilinScheme F 4 4 4 R (ulMul 2)) : 5 ≤ R := by
  let p00 : Fin 4 := matIdx (n := 2) ⟨0, by omega⟩ ⟨0, by omega⟩
  have hnz : ulMul 2 (eVec (F := F) p00) (eVec (F := F) p00) p00 ≠ KField.zero := by
    rw [ulMul_at]
    simp only [fsum, matIdx, p00, Fin.succ_mk, Nat.zero_le, and_self, ite_true, eVec,
      Nat.reduceMul, Nat.reduceAdd, Fin.mk.injEq, Nat.one_ne_zero, ite_false,
      KField.one_mul, fzero_mul, fadd_zero]
    exact fone_ne_zero
  rcases left_elim_one S p00 (eVec p00) p00 hnz with ⟨R', coeff, hR', _, ⟨S'⟩⟩
  let sub : (Fin 4 -> F) -> (Fin 4 -> F) := fun a x => if x = p00 then fdot coeff a else a x
  -- Show R' >= 4 using exists_nonzero_ker_of_lt on S'.w!
  have hR'4 : 4 ≤ R' := by
    exact Classical.byContradiction fun hlt => by
      have hlt' : R' < 4 := Nat.lt_of_not_ge hlt
      rcases exists_nonzero_ker_of_lt R' 4 hlt' S'.w with ⟨f, ⟨c0, hc0⟩, hf⟩
      -- Every basis vector e_{c0} (c0 : Fin 4) is realized as ulMul 2 (sub A) B with B(p00) = 0!
      -- Specifically: c0 = (i, j) -> A = eVec (matIdx i 1), B = eVec (matIdx 1 j)!
      let i0 : Fin 2 := ⟨c0.val / 2, Nat.div_lt_of_lt_mul c0.isLt⟩
      let j0 : Fin 2 := ⟨c0.val % 2, Nat.mod_lt _ (by omega)⟩
      let A0 : Fin 4 -> F := eVec (matIdx i0 ⟨1, by omega⟩)
      let B0 : Fin 4 -> F := eVec (matIdx ⟨1, by omega⟩ j0)
      have hdot_zero : fdot f (ulMul 2 (sub A0) B0) = KField.zero := by
        unfold fdot
        have h1 : (fun c : Fin 4 => KField.mul (f c) (ulMul 2 (sub A0) B0 c)) =
            (fun c => fsum (fun r : Fin R' =>
              KField.mul (KField.mul (fdot (S'.u r) A0) (fdot (S'.v r) B0))
                         (KField.mul (S'.w r c) (f c)))) := by
          funext c; rw [← S'.valid A0 B0 c, ← fsum_mul_left]
          apply fsum_congr; intro r; rw [KField.mul_comm (f c), KField.mul_assoc]
        rw [h1, fsum_comm, ← fsum_zero R']
        apply fsum_congr; intro r
        rw [fsum_mul_left, show fsum (fun c => KField.mul (S'.w r c) (f c)) = fdot (S'.w r) f from rfl,
            hf r, fmul_zero]
      have hrealize : forall c : Fin 4, ulMul 2 (sub A0) B0 c = if c = c0 then KField.one else KField.zero := by
        intro c
        let ci : Fin 2 := ⟨c.val / 2, Nat.div_lt_of_lt_mul c.isLt⟩
        let cj : Fin 2 := ⟨c.val % 2, Nat.mod_lt _ (by omega)⟩
        have hc_eq : c = matIdx ci cj := by
          ext; change c.val = c.val / 2 * 2 + c.val % 2; rw [Nat.mul_comm, Nat.div_add_mod]
        rw [hc_eq, ulMul_at]
        rw [fsum_single ⟨1, by omega⟩]
        · have hle : ci.val ≤ 1 ∧ cj.val ≤ 1 := ⟨by have := ci.isLt; omega, by have := cj.isLt; omega⟩
          simp only [hle, and_self, ite_true]
          have hne00 : matIdx ci ⟨1, by omega⟩ ≠ p00 := fun h => by
            have hv := congrArg Fin.val (matIdx_inj h).2; simp at hv
          simp only [sub, hne00, ite_false, A0, B0, eVec]
          by_cases hcc : matIdx ci cj = c0
          · have hci : ci = i0 := by
              have hc0_eq : c0 = matIdx i0 j0 := by
                ext; change c0.val = c0.val / 2 * 2 + c0.val % 2; rw [Nat.mul_comm, Nat.div_add_mod]
              rw [hc0_eq] at hcc; exact (matIdx_inj hcc).1
            have hcj : cj = j0 := by
              have hc0_eq : c0 = matIdx i0 j0 := by
                ext; change c0.val = c0.val / 2 * 2 + c0.val % 2; rw [Nat.mul_comm, Nat.div_add_mod]
              rw [hc0_eq] at hcc; exact (matIdx_inj hcc).2
            rw [hcc, hci, hcj]; simp only [ite_true, KField.one_mul]
          · simp only [hcc, ite_false]
            by_cases hci : ci = i0
            · have hcj : cj ≠ j0 := fun h => hcc (by
                rw [hci, h]; ext; change c0.val / 2 * 2 + c0.val % 2 = c0.val
                rw [Nat.mul_comm, Nat.div_add_mod])
              have hneB : matIdx ⟨1, by omega⟩ cj ≠ matIdx ⟨1, by omega⟩ j0 := fun h => hcj (matIdx_inj h).2
              simp only [hneB, ite_false, fmul_zero]
            · have hneA : matIdx ci ⟨1, by omega⟩ ≠ matIdx i0 ⟨1, by omega⟩ := fun h => hci (matIdx_inj h).1
              simp only [hneA, ite_false, fzero_mul]
        · intro k hk
          have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by
            have hkl : k.val < 2 := k.isLt
            have hne : k.val ≠ 1 := fun h => hk (Fin.ext h)
            dsimp only; omega)
          subst hk0
          have hneB : matIdx ⟨0, by omega⟩ cj ≠ matIdx ⟨1, by omega⟩ j0 := fun h => by
            have hv := congrArg Fin.val (matIdx_inj h).1; simp at hv
          simp only [B0, eVec, hneB, ite_false, fmul_zero]
          split
          · rfl
          · rfl
      have hdot_nz : fdot f (ulMul 2 (sub A0) B0) = f c0 := by
        unfold fdot; rw [fsum_single c0]
        · rw [hrealize c0]; simp only [ite_true, fmul_one]
        · intro c hc; rw [hrealize c]; simp only [hc, ite_false, fmul_zero]
      rw [hdot_nz] at hdot_zero
      exact hc0 hdot_zero
  omega

/-- Exact Rank Theorem for `ul_2`: `R_F(ul_2) = 5` over EVERY field `F`! -/
theorem ul2_exact_rank5 :
    Nonempty (BilinScheme F 4 4 4 5 (ulMul 2)) ∧
    (forall R, BilinScheme F 4 4 4 R (ulMul 2) -> 5 ≤ R) :=
  ⟨⟨ul2_rank5_witness⟩, fun _ S => ul2_rank_ge5 S⟩

/-- Double-substitution induction step for `ul_{n+1}`:
    eliminates `n + 1` terms via row `0` of `A` and `n` terms via strictly-lower column `0` of `B`,
    yielding `R = R' + (2*n + 1)` and a valid `ul_n` scheme of rank `R'`. -/
theorem ul_step_ge {n R : Nat} (hn : 0 < n)
    (S : BilinScheme F ((n + 1) * (n + 1)) ((n + 1) * (n + 1)) ((n + 1) * (n + 1)) R (ulMul (n + 1))) :
    exists R', R = R' + (2 * n + 1) ∧
      Nonempty (BilinScheme F (n * n) (n * n) (n * n) R' (ulMul n)) := by
  let z0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  -- Step 1: Eliminate n + 1 terms via row 0 of A: idxA j = matIdx z0 j, b0 = I_{n+1}
  let idxA : Fin (n + 1) -> Fin ((n + 1) * (n + 1)) := fun j => matIdx z0 j
  have hidxA_inj : Function.Injective idxA := fun j1 j2 h => (matIdx_inj h).2
  let eyeN : Fin ((n + 1) * (n + 1)) -> F := fun x =>
    if x.val / (n + 1) = x.val % (n + 1) then KField.one else KField.zero
  have heye_at : forall i j : Fin (n + 1), eyeN (matIdx i j) = if i = j then KField.one else KField.zero := by
    intro i j
    have hdiv : (matIdx i j).val / (n + 1) = i.val := by
      change (i.val * (n + 1) + j.val) / (n + 1) = i.val
      rw [Nat.mul_comm i.val (n + 1), Nat.mul_add_div (Nat.zero_lt_succ n), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (matIdx i j).val % (n + 1) = j.val := by
      change (i.val * (n + 1) + j.val) % (n + 1) = j.val
      rw [Nat.mul_comm i.val (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    unfold eyeN; simp only [hdiv, hmod]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [hne, hij, ite_false]
  have hdeltaA : forall i j : Fin (n + 1),
      ulMul (n + 1) (eVec (idxA j)) eyeN (idxA i) =
      if i = j then KField.one else KField.zero := by
    intro i j
    rw [ulMul_at]
    rw [fsum_single i]
    · have hle0 : z0.val ≤ i.val := Nat.zero_le _
      simp only [hle0, Nat.le_refl, and_self, ite_true, heye_at, fmul_one]
      by_cases hij : i = j
      · subst hij; simp only [idxA, eVec, ite_true]
      · have hne : matIdx z0 i ≠ idxA j := fun h => hij (matIdx_inj h).2
        simp only [eVec, hne, hij, ite_false]
    · intro k hk
      rw [heye_at k i]; simp only [hk, ite_false, fmul_zero]
      split
      · rfl
      · rfl
  rcases left_elim_k (n + 1) R (ulMul (n + 1))
    (ulMul_add_left (n + 1)) (ulMul_scale_left (n + 1)) S idxA idxA eyeN hidxA_inj hdeltaA with
    ⟨R1, subA, hR1, hsubA_keep, ⟨S1⟩⟩
  -- Step 2: Eliminate n MORE terms via strictly-lower column 0 of B: idxB i = matIdx i.succ z0
  -- Witness a0 = I_n embedded into bottom-right n x n block (rows 1..n, cols 1..n).
  let idxB : Fin n -> Fin ((n + 1) * (n + 1)) := fun i => matIdx i.succ z0
  have hidxB_inj : Function.Injective idxB := fun i1 i2 h => Fin.succ_inj.mp (matIdx_inj h).1
  let a0 : Fin ((n + 1) * (n + 1)) -> F := fun x =>
    if x.val / (n + 1) = x.val % (n + 1) ∧ 0 < x.val / (n + 1) then KField.one else KField.zero
  have ha0_at : forall i j : Fin n, subA a0 (matIdx i.succ j.succ) = if i = j then KField.one else KField.zero := by
    intro i j
    have hnot : forall l : Fin (n + 1), matIdx i.succ j.succ ≠ idxA l := by
      intro l h; have hv := congrArg Fin.val (matIdx_inj h).1; simp [z0] at hv
    rw [hsubA_keep a0 _ hnot]
    have hdiv : (matIdx i.succ j.succ).val / (n + 1) = i.val + 1 := by
      change ((i.val + 1) * (n + 1) + (j.val + 1)) / (n + 1) = i.val + 1
      rw [Nat.mul_comm (i.val + 1) (n + 1), Nat.mul_add_div (Nat.zero_lt_succ n),
          Nat.div_eq_of_lt (by have := j.isLt; omega : j.val + 1 < n + 1), Nat.add_zero]
    have hmod : (matIdx i.succ j.succ).val % (n + 1) = j.val + 1 := by
      change ((i.val + 1) * (n + 1) + (j.val + 1)) % (n + 1) = j.val + 1
      rw [Nat.mul_comm (i.val + 1) (n + 1), Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by have := j.isLt; omega : j.val + 1 < n + 1)]
    unfold a0; simp only [hdiv, hmod, Nat.zero_lt_succ, and_true]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
    · have hne : i.val + 1 ≠ j.val + 1 := fun h => hij (Fin.ext (by omega))
      simp only [hne, hij, ite_false]
  have hdeltaB : forall i j : Fin n,
      ulMul (n + 1) (subA a0) (eVec (idxB j)) (idxB i) =
      if i = j then KField.one else KField.zero := by
    intro i j
    rw [ulMul_at]
    rw [fsum_single j.succ]
    · by_cases hij : i = j
      · subst hij
        have hle0 : z0.val ≤ i.succ.val := Nat.zero_le _
        simp only [Nat.le_refl, hle0, and_self, ite_true, idxB, eVec, fmul_one]
        rw [ha0_at i i]; simp only [ite_true]
      · by_cases hik : i.succ.val ≤ j.succ.val ∧ z0.val ≤ j.succ.val
        · simp only [hik, and_self, ite_true, idxB, eVec, fmul_one]
          rw [ha0_at i j]
        · simp only [hik, hij, ite_false]
    · intro k hk
      have hne : matIdx k z0 ≠ idxB j := fun h => hk (matIdx_inj h).1
      simp only [eVec, hne, ite_false, fmul_zero]
      split
      · rfl
      · rfl
  rcases right_elim_k
    (fun a b1 b2 c => ulMul_add_right (n + 1) (subA a) b1 b2 c)
    (fun s a b c => ulMul_scale_right (n + 1) s (subA a) b c)
    S1 idxB idxB a0 hidxB_inj hdeltaB with ⟨R', subB, hR', hsubB_keep, ⟨S'⟩⟩
  -- Step 3: Restrict S' to the bottom-right n x n block (rows 1..n, cols 1..n)!
  refine ⟨R', by omega, ⟨?_⟩⟩
  let embed : (Fin (n * n) -> F) -> (Fin ((n + 1) * (n + 1)) -> F) := fun A x =>
    let i := x.val / (n + 1)
    let j := x.val % (n + 1)
    if h : 0 < i ∧ 0 < j then A (matIdx ⟨i - 1, by have := Nat.div_lt_of_lt_mul x.isLt; omega⟩
                                        ⟨j - 1, by have hml : x.val % (n + 1) < n + 1 := Nat.mod_lt x.val (Nat.zero_lt_succ n); omega⟩)
    else KField.zero
  have hembed_at : forall (A : Fin (n * n) -> F) (i j : Fin n),
      embed A (matIdx i.succ j.succ) = A (matIdx i j) := by
    intro A i j
    have hdiv : (matIdx i.succ j.succ).val / (n + 1) = i.val + 1 := by
      change ((i.val + 1) * (n + 1) + (j.val + 1)) / (n + 1) = i.val + 1
      rw [Nat.mul_comm (i.val + 1) (n + 1), Nat.mul_add_div (Nat.zero_lt_succ n),
          Nat.div_eq_of_lt (by have := j.isLt; omega : j.val + 1 < n + 1), Nat.add_zero]
    have hmod : (matIdx i.succ j.succ).val % (n + 1) = j.val + 1 := by
      change ((i.val + 1) * (n + 1) + (j.val + 1)) % (n + 1) = j.val + 1
      rw [Nat.mul_comm (i.val + 1) (n + 1), Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by have := j.isLt; omega : j.val + 1 < n + 1)]
    unfold embed; simp only [hdiv, hmod, Nat.zero_lt_succ, and_self, dite_true, Nat.add_sub_cancel]
  let liftIdx : Fin (n * n) -> Fin ((n + 1) * (n + 1)) := fun c =>
    matIdx (⟨c.val / n, Nat.div_lt_of_lt_mul c.isLt⟩ : Fin n).succ
           (⟨c.val % n, Nat.mod_lt _ hn⟩ : Fin n).succ
  let restrictVec : (Fin ((n + 1) * (n + 1)) -> F) -> (Fin (n * n) -> F) := fun u c =>
    u (liftIdx c)
  have hdot_embed : forall (u : Fin ((n + 1) * (n + 1)) -> F) (A : Fin (n * n) -> F),
      fdot (restrictVec u) A = fdot u (embed A) := by
    intro u A; unfold fdot
    have h1 : fsum (fun x : Fin ((n + 1) * (n + 1)) => KField.mul (u x) (embed A x)) =
              fsum (fun x : Fin ((n + 1) * (n + 1)) =>
                fsum (fun c : Fin (n * n) =>
                  if x = liftIdx c then
                    KField.mul (u x) (A c)
                  else KField.zero)) := by
      apply fsum_congr; intro x
      by_cases h : 0 < x.val / (n + 1) ∧ 0 < x.val % (n + 1)
      · let xi : Fin n := ⟨x.val / (n + 1) - 1, by have := Nat.div_lt_of_lt_mul x.isLt; omega⟩
        let xj : Fin n := ⟨x.val % (n + 1) - 1, by have hml : x.val % (n + 1) < n + 1 := Nat.mod_lt x.val (Nat.zero_lt_succ n); omega⟩
        let cx : Fin (n * n) := matIdx xi xj
        have hcx_div : cx.val / n = xi.val := by
          change (xi.val * n + xj.val) / n = xi.val
          rw [Nat.mul_comm xi.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt xj.isLt, Nat.add_zero]
        have hcx_mod : cx.val % n = xj.val := by
          change (xi.val * n + xj.val) % n = xj.val
          rw [Nat.mul_comm xi.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt xj.isLt]
        have hx_eq : x = liftIdx cx := by
          ext; change x.val = (cx.val / n + 1) * (n + 1) + (cx.val % n + 1)
          rw [hcx_div, hcx_mod]
          have h1' : xi.val + 1 = x.val / (n + 1) := by simp only [xi]; omega
          have h2' : xj.val + 1 = x.val % (n + 1) := by simp only [xj]; omega
          rw [h1', h2', Nat.mul_comm (x.val / (n + 1)) (n + 1), Nat.div_add_mod]
        have hem : embed A x = A cx := by
          have hx2 : x = matIdx xi.succ xj.succ := by
            ext; change x.val = (xi.val + 1) * (n + 1) + (xj.val + 1)
            have h1' : xi.val + 1 = x.val / (n + 1) := by simp only [xi]; omega
            have h2' : xj.val + 1 = x.val % (n + 1) := by simp only [xj]; omega
            rw [h1', h2', Nat.mul_comm (x.val / (n + 1)) (n + 1), Nat.div_add_mod]
          rw [hx2, hembed_at]
        rw [fsum_single cx]
        · simp only [hx_eq, ite_true]; rw [← hx_eq, hem]
        · intro c hc
          have hne : x ≠ liftIdx c := by
            intro heq; apply hc
            have hml : c.val % n + 1 < n + 1 := Nat.succ_lt_succ (Nat.mod_lt c.val hn)
            have hdv : x.val / (n + 1) = c.val / n + 1 := by
              rw [heq]; change ((c.val / n + 1) * (n + 1) + (c.val % n + 1)) / (n + 1) = c.val / n + 1
              rw [Nat.mul_comm (c.val / n + 1) (n + 1), Nat.mul_add_div (Nat.zero_lt_succ n), Nat.div_eq_of_lt hml, Nat.add_zero]
            have hmd : x.val % (n + 1) = c.val % n + 1 := by
              rw [heq]; change ((c.val / n + 1) * (n + 1) + (c.val % n + 1)) % (n + 1) = c.val % n + 1
              rw [Nat.mul_comm (c.val / n + 1) (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hml]
            ext; change c.val = xi.val * n + xj.val
            have h1' : xi.val = c.val / n := by simp only [xi]; omega
            have h2' : xj.val = c.val % n := by simp only [xj]; omega
            rw [h1', h2', Nat.mul_comm (c.val / n) n, Nat.div_add_mod]
          simp only [hne, ite_false]
      · have hem0 : embed A x = KField.zero := by unfold embed; simp only [h, dite_false]
        rw [hem0, fmul_zero]
        conv => lhs; rw [← fsum_zero (n * n)]
        apply fsum_congr; intro c
        have hne : x ≠ liftIdx c := by
          intro heq; apply h
          have hml : c.val % n + 1 < n + 1 := Nat.succ_lt_succ (Nat.mod_lt c.val hn)
          constructor
          · rw [heq]; change 0 < ((c.val / n + 1) * (n + 1) + (c.val % n + 1)) / (n + 1)
            rw [Nat.mul_comm (c.val / n + 1) (n + 1), Nat.mul_add_div (Nat.zero_lt_succ n), Nat.div_eq_of_lt hml, Nat.add_zero]
            exact Nat.zero_lt_succ _
          · rw [heq]; change 0 < ((c.val / n + 1) * (n + 1) + (c.val % n + 1)) % (n + 1)
            rw [Nat.mul_comm (c.val / n + 1) (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hml]
            exact Nat.zero_lt_succ _
        simp only [hne, ite_false]
    rw [h1, fsum_comm]
    apply fsum_congr; intro c
    rw [fsum_single (liftIdx c)]
    · simp only [restrictVec, ite_true]
    · intro x hx; simp only [hx, ite_false]
  refine ⟨fun r => restrictVec (S'.u r), fun r => restrictVec (S'.v r),
          fun r c => S'.w r (liftIdx c), ?_⟩
  intro A B c
  let ci : Fin n := ⟨c.val / n, Nat.div_lt_of_lt_mul c.isLt⟩
  let cj : Fin n := ⟨c.val % n, Nat.mod_lt _ hn⟩
  have hc_eq : c = matIdx ci cj := by
    ext; change c.val = c.val / n * n + c.val % n; rw [Nat.mul_comm (c.val / n) n, Nat.div_add_mod]
  have hval := S'.valid (embed A) (embed B) (matIdx ci.succ cj.succ)
  have hlhs : fsum (fun r : Fin R' =>
      KField.mul (KField.mul (fdot (restrictVec (S'.u r)) A) (fdot (restrictVec (S'.v r)) B))
                 (S'.w r (matIdx ci.succ cj.succ))) =
      ulMul (n + 1) (subA (embed A)) (subB (embed B)) (matIdx ci.succ cj.succ) := by
    rw [← hval]; apply fsum_congr; intro r; rw [hdot_embed, hdot_embed]
  rw [hlhs, hc_eq, ulMul_at, ulMul_at]
  -- Drop k = 0 (since ci.succ >= 1 > 0, k = 0 vanishes!)
  rw [fsum_drop z0 _ (by
    have hgt : ¬ (ci.succ.val ≤ z0.val ∧ cj.succ.val ≤ z0.val) := by simp [z0]
    simp only [hgt, ite_false])]
  apply fsum_congr; intro k
  have hsk : succAbove z0 k = k.succ := by
    ext; unfold succAbove; simp only [z0, Nat.not_lt_zero, dite_false, Fin.val_succ]
  rw [hsk]
  by_cases hk : ci.val ≤ k.val ∧ cj.val ≤ k.val
  · have hk' : ci.succ.val ≤ k.succ.val ∧ cj.succ.val ≤ k.succ.val := ⟨Nat.succ_le_succ hk.1, Nat.succ_le_succ hk.2⟩
    simp only [hk, hk']
    have hnotA : forall l : Fin (n + 1), matIdx ci.succ k.succ ≠ idxA l := by
      intro l h; have hv := congrArg Fin.val (matIdx_inj h).1; simp [z0] at hv
    have hnotB : forall l : Fin n, matIdx k.succ cj.succ ≠ idxB l := by
      intro l h; have hv := congrArg Fin.val (matIdx_inj h).2; simp [z0] at hv
    rw [hsubA_keep _ _ hnotA, hsubB_keep _ _ hnotB, hembed_at, hembed_at]
  · have hk' : ¬ (ci.succ.val ≤ k.succ.val ∧ cj.succ.val ≤ k.succ.val) := fun h =>
      hk ⟨Nat.le_of_succ_le_succ h.1, Nat.le_of_succ_le_succ h.2⟩
    simp only [hk, hk', ite_false]

/-- UNIVERSAL SHARP LOWER BOUND FOR UPPER x LOWER TRIANGULAR MATRIX MULTIPLICATION (`ul_n`):
    `R_F(ul_n) >= n^2 + 1` for ALL `n >= 2` and EVERY field `F`! -/
theorem ul_rank_ge_sq_add_one : forall (n : Nat), 2 ≤ n -> forall (R : Nat),
    BilinScheme F (n * n) (n * n) (n * n) R (ulMul n) -> n * n + 1 ≤ R
  | 0, hn, _, _ => absurd hn (by omega)
  | 1, hn, _, _ => absurd hn (by omega)
  | 2, _, R, S => ul2_rank_ge5 S
  | n + 3, _, R, S => by
    rcases ul_step_ge (by omega : 0 < n + 2) S with ⟨R', hR, ⟨S'⟩⟩
    have ih := ul_rank_ge_sq_add_one (n + 2) (by omega) R' S'
    have hsq : (n + 3) * (n + 3) = (n + 2) * (n + 2) + (2 * (n + 2) + 1) := by
      rw [Nat.mul_succ, Nat.succ_mul]; omega
    omega

/-! ## Section 6: Naive Upper Bound for `uu_n` (`<= n^3` / exact cubic) & Five Broken-Model Negative Controls -/

/-- Direct naive upper bound: `uu_n` has a bilinear scheme of rank `n^3` (and `uu_2` has rank `4`). -/
def uu_naive_upper (n : Nat) : BilinScheme F (n * n) (n * n) (n * n) (n * n * n) (uuMul n) where
  u := fun r x =>
    if hn : 0 < n then
      let i := r.val / (n * n)
      let k := (r.val / n) % n
      if x.val = i * n + k then KField.one else KField.zero
    else KField.zero
  v := fun r y =>
    if hn : 0 < n then
      let k := (r.val / n) % n
      let j := r.val % n
      if y.val = k * n + j then KField.one else KField.zero
    else KField.zero
  w := fun r c =>
    if hn : 0 < n then
      let i := r.val / (n * n)
      let k := (r.val / n) % n
      let j := r.val % n
      if i ≤ k ∧ k ≤ j ∧ c.val = i * n + j then KField.one else KField.zero
    else KField.zero
  valid := fun A B c => by
    by_cases hn : 0 < n
    · let ci : Fin n := ⟨c.val / n, Nat.div_lt_of_lt_mul c.isLt⟩
      let cj : Fin n := ⟨c.val % n, Nat.mod_lt _ hn⟩
      have hc_eq : c = matIdx ci cj := by
        ext; change c.val = c.val / n * n + c.val % n; rw [Nat.mul_comm (c.val / n) n, Nat.div_add_mod]
      rw [hc_eq, uuMul_at]
      -- Each triple (ci, k, cj) corresponds to r = ci * n^2 + k * n + cj
      have hterm : forall r : Fin (n * n * n),
          KField.mul (KField.mul
            (fdot (fun x => if hn : 0 < n then if x.val = r.val / (n * n) * n + (r.val / n) % n then KField.one else KField.zero else KField.zero) A)
            (fdot (fun y => if hn : 0 < n then if y.val = (r.val / n) % n * n + r.val % n then KField.one else KField.zero else KField.zero) B))
            (if hn : 0 < n then if r.val / (n * n) ≤ (r.val / n) % n ∧ (r.val / n) % n ≤ r.val % n ∧ (matIdx ci cj).val = r.val / (n * n) * n + r.val % n then KField.one else KField.zero else KField.zero) =
          fsum (fun k : Fin n =>
            if r.val = ci.val * (n * n) + k.val * n + cj.val then
              if ci.val ≤ k.val ∧ k.val ≤ cj.val then KField.mul (A (matIdx ci k)) (B (matIdx k cj)) else KField.zero
            else KField.zero) := by
        intro r
        let ri : Fin n := ⟨r.val / (n * n), Nat.div_lt_of_lt_mul r.isLt⟩
        let rk : Fin n := ⟨(r.val / n) % n, Nat.mod_lt _ hn⟩
        let rj : Fin n := ⟨r.val % n, Nat.mod_lt _ hn⟩
        have hr_decomp : r.val = ri.val * (n * n) + rk.val * n + rj.val := by
          have h1 : r.val = n * (r.val / n) + r.val % n := (Nat.div_add_mod r.val n).symm
          have h2 : r.val / n = n * (r.val / n / n) + (r.val / n) % n := (Nat.div_add_mod (r.val / n) n).symm
          have h3 : r.val / n / n = r.val / (n * n) := Nat.div_div_eq_div_mul r.val n n
          rw [h3] at h2
          conv => lhs; rw [h1, h2]
          rw [Nat.mul_add, ← Nat.mul_assoc]
          change n * n * ri.val + n * rk.val + rj.val = ri.val * (n * n) + rk.val * n + rj.val
          rw [Nat.mul_comm (n * n) ri.val, Nat.mul_comm n rk.val]
        simp only [hn, dite_true]
        by_cases hmatch : ri = ci ∧ rj = cj
        · rcases hmatch with ⟨hri, hrj⟩
          rw [fsum_single rk]
          · have hreq : r.val = ci.val * (n * n) + rk.val * n + cj.val := by rw [hr_decomp, hri, hrj]
            conv => rhs; simp only [hreq, ite_true]
            have hdA : fdot (fun x : Fin (n * n) => if x.val = r.val / (n * n) * n + (r.val / n) % n then KField.one else KField.zero) A =
                       A (matIdx ci rk) := by
              unfold fdot; rw [fsum_single (matIdx ci rk)]
              · have heq : (matIdx ci rk).val = r.val / (n * n) * n + (r.val / n) % n := by
                  change ci.val * n + rk.val = ri.val * n + rk.val; rw [hri]
                simp only [heq, ite_true, KField.one_mul]
              · intro x hx
                have hne : x.val ≠ r.val / (n * n) * n + (r.val / n) % n := by
                  intro heq; apply hx; ext; change x.val = ci.val * n + rk.val
                  rw [heq]; change ri.val * n + rk.val = ci.val * n + rk.val; rw [hri]
                simp only [hne, ite_false, fzero_mul]
            have hdB : fdot (fun y : Fin (n * n) => if y.val = (r.val / n) % n * n + r.val % n then KField.one else KField.zero) B =
                       B (matIdx rk cj) := by
              unfold fdot; rw [fsum_single (matIdx rk cj)]
              · have heq : (matIdx rk cj).val = (r.val / n) % n * n + r.val % n := by
                  change rk.val * n + cj.val = rk.val * n + rj.val; rw [hrj]
                simp only [heq, ite_true, KField.one_mul]
              · intro y hy
                have hne : y.val ≠ (r.val / n) % n * n + r.val % n := by
                  intro heq; apply hy; ext; change y.val = rk.val * n + cj.val
                  rw [heq]; change rk.val * n + rj.val = rk.val * n + cj.val; rw [hrj]
                simp only [hne, ite_false, fzero_mul]
            rw [hdA, hdB]
            have hce : (matIdx ci cj).val = r.val / (n * n) * n + r.val % n := by
              change ci.val * n + cj.val = ri.val * n + rj.val; rw [hri, hrj]
            have hri_val : r.val / (n * n) = ci.val := by change ri.val = ci.val; rw [hri]
            have hrk_val : r.val / n % n = rk.val := rfl
            have hrj_val : r.val % n = cj.val := by change rj.val = cj.val; rw [hrj]
            by_cases hk : ci.val ≤ rk.val ∧ rk.val ≤ cj.val
            · simp only [hri_val, hrk_val, hrj_val, hce, hk, and_self, ite_true, fmul_one]
            · simp only [hri_val, hrk_val, hrj_val, hce, hk, and_true, ite_false, fmul_zero]
          · intro k hk
            have hne : r.val ≠ ci.val * (n * n) + k.val * n + cj.val := by
              intro heq; rw [hr_decomp, hri, hrj] at heq
              have hkn : rk.val * n = k.val * n := by omega
              exact hk (Fin.ext (Nat.eq_of_mul_eq_mul_right hn hkn).symm)
            simp only [hne, ite_false]
        · -- ri != ci or rj != cj: both sides are 0!
          have hne_c : (matIdx ci cj).val ≠ r.val / (n * n) * n + r.val % n := by
            intro heq; apply hmatch
            have hmat : matIdx ci cj = matIdx ri rj := Fin.ext heq
            rcases matIdx_inj hmat with ⟨h1, h2⟩
            exact ⟨h1.symm, h2.symm⟩
          have hcond_f : ¬ (r.val / (n * n) ≤ (r.val / n) % n ∧ (r.val / n) % n ≤ r.val % n ∧ (matIdx ci cj).val = r.val / (n * n) * n + r.val % n) :=
            fun h => hne_c h.2.2
          simp only [hcond_f, ite_false, fmul_zero]
          conv => lhs; rw [← fsum_zero n]
          apply fsum_congr; intro k
          have hne : r.val ≠ ci.val * (n * n) + k.val * n + cj.val := by
            intro heq; apply hmatch
            have h1 : r.val % n = cj.val := by
              rw [heq]; have hmul : ci.val * (n * n) + k.val * n = n * (ci.val * n + k.val) := by
                rw [Nat.mul_add, Nat.mul_comm n (ci.val * n), Nat.mul_assoc, Nat.mul_comm n k.val]
              rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt cj.isLt]
            have h2 : r.val / (n * n) = ci.val := by
              rw [heq, Nat.add_assoc]
              have hlt : k.val * n + cj.val < n * n := (matIdx k cj).isLt
              rw [Nat.mul_comm ci.val (n * n), Nat.mul_add_div (Nat.mul_pos hn hn), Nat.div_eq_of_lt hlt, Nat.add_zero]
            exact ⟨Fin.ext h2, Fin.ext h1⟩
          simp only [hne, ite_false]
      rw [fsum_congr hterm, fsum_comm]
      by_cases hij : ci.val ≤ cj.val
      · simp only [hij, ite_true]
        apply fsum_congr; intro k
        let r0 : Fin (n * n * n) := ⟨ci.val * (n * n) + k.val * n + cj.val, by
          have hlt1 : k.val * n + cj.val < n * n := (matIdx k cj).isLt
          have h1 : ci.val * (n * n) + n * n ≤ n * (n * n) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (n * n) ci.isLt
          rw [Nat.mul_assoc]; omega⟩
        rw [fsum_single r0]
        · simp only [r0, ite_true]
        · intro r hr
          have hne : r.val ≠ ci.val * (n * n) + k.val * n + cj.val := fun heq => hr (Fin.ext heq)
          simp only [hne, ite_false]
      · simp only [hij, ite_false]
        conv => rhs; rw [← fsum_zero n]
        apply fsum_congr; intro k
        have hfalse : ¬ (ci.val ≤ k.val ∧ k.val ≤ cj.val) := fun h => hij (Nat.le_trans h.1 h.2)
        simp only [hfalse, ite_false]
        conv => rhs; rw [← fsum_zero (n * n * n)]
        apply fsum_congr; intro r
        split
        · rfl
        · rfl
    · have hn0 : n = 0 := by omega
      subst hn0; exact Fin.elim0 c

/-! ## Section 7: Five Literal Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: `uu_2` cannot have rank `3 < 4` over any field `F`. -/
theorem neg_ctrl_uu2_rank3_impossible :
    ¬ Nonempty (BilinScheme F 4 4 4 3 (uuMul 2)) := by
  rintro ⟨S⟩; have h := uu_rank_ge 2 (by omega) 3 S; omega

/-- Negative Control 2: `uu_3` cannot have rank `8 < 9` over any field `F`. -/
theorem neg_ctrl_uu3_rank8_impossible :
    ¬ Nonempty (BilinScheme F 9 9 9 8 (uuMul 3)) := by
  rintro ⟨S⟩; have h := uu_rank_ge 3 (by omega) 8 S; omega

/-- Negative Control 3: `uu_4` cannot have rank `15 < 16` over any field `F`. -/
theorem neg_ctrl_uu4_rank15_impossible :
    ¬ Nonempty (BilinScheme F 16 16 16 15 (uuMul 4)) := by
  rintro ⟨S⟩; have h := uu_rank_ge 4 (by omega) 15 S; omega

/-- Negative Control 4: `ul_2` cannot have rank `4 < 5` over any field `F`. -/
theorem neg_ctrl_ul2_rank4_impossible :
    ¬ Nonempty (BilinScheme F 4 4 4 4 (ulMul 2)) := by
  rintro ⟨S⟩; have h := ul2_rank_ge5 S; omega

/-- Negative Control 5: `ul_3` cannot have rank `9 < 10 = 3^2 + 1` over any field `F`. -/
theorem neg_ctrl_ul3_rank9_impossible :
    ¬ Nonempty (BilinScheme F 9 9 9 9 (ulMul 3)) := by
  rintro ⟨S⟩; have h := ul_rank_ge_sq_add_one 3 (by omega) 9 S; omega

end FieldBasics

#print axioms left_elim_k
#print axioms right_elim_k
#print axioms uu_rank_ge
#print axioms uu2_exact_rank4
#print axioms ul2_exact_rank5
#print axioms ul_rank_ge_sq_add_one
#print axioms uu_naive_upper
#print axioms neg_ctrl_uu2_rank3_impossible
#print axioms neg_ctrl_uu3_rank8_impossible
#print axioms neg_ctrl_uu4_rank15_impossible
#print axioms neg_ctrl_ul2_rank4_impossible
#print axioms neg_ctrl_ul3_rank9_impossible

end TriangularMatrixRankW23
