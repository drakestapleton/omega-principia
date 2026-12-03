/-
  QuaternionRankDichotomyW25.lean
  Standalone Prestige Wave 25 — Zero-Dependency Lean 4.36.0 Core (Zero Mathlib)

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  License: Apache-2.0 WITH LLVM-exception

  Main Results (De Groote 1975 / Howell-Lafon 1975 Exact Bilinear Tensor Rank Dichotomy
  for Hamilton Quaternions `H_F` Over Arbitrary Fields `F`):
  1. Universal Exact Rank-8 Upper Bound (`quat_rank8_of_two_ne_zero`):
     Over EVERY field `F` with `2 != 0`, `Nonempty (QuatScheme F 8)` via the explicit
     8-multiplication Howell-Lafon / de Groote bilinear scheme.
  2. Explicit Split Algebra Isomorphism & Rank-7 Collapse (`quat_iso_mat2_of_sq_sum_neg_one`,
     `quat_rank7_of_split`):
     Whenever a field `F` with `2 != 0` satisfies `exists x y : F, x^2 + y^2 + 1 = 0`,
     `H_F ~= M_2(F)` via an explicit `F`-algebra isomorphism, lifting Strassen's `<2,2,2>:7`
     scheme directly to `Nonempty (QuatScheme F 7)` (instantiated concretely on `F_3`, `F_5`, `F_7`).
  3. De Groote's Universal Division-Algebra Lower Bound (`quat_rank_ge8_of_four_sq`,
     `quat_exact_rank8_of_four_sq`):
     For EVERY field `F` satisfying the 4-square positivity condition
     (`forall a b c d : F, a^2 + b^2 + c^2 + d^2 = 0 -> a = 0 /\ b = 0 /\ c = 0 /\ d = 0`,
     which holds in `Q`, `R`, and every formally real field),
     `R_F(H_F) = 8` EXACTLY (both `Nonempty (QuatScheme F 8)` and `forall R, QuatScheme F R -> 8 <= R`)!
  4. Concrete Rational Field `QRat` & Strict Field-Splitting Theorem (`quat_strict_split_F3_vs_Q`):
     Constructs `QRat` from scratch in zero-Mathlib Lean 4, proves `four_sq_QRat`, and establishes
     `R_{F_3}(H_{F_3}) <= 7 < 8 = R_Q(H_Q)` (and likewise `R_{F_5}(H_{F_5}) <= 7`, `R_{F_7}(H_{F_7}) <= 7`).
  5. Five Literal Broken-Model Negative Controls (`neg_ctrl_*`):
     - `neg_ctrl_quat_Q_rank7_impossible`
     - `neg_ctrl_quat_four_sq_rank6_impossible`
     - `neg_ctrl_quat_drop_t0_fails`
     - `neg_ctrl_F3_not_four_sq` (explaining why `H_{F_3}` collapses to rank 7)
     - `neg_ctrl_F5_not_four_sq` (explaining why `H_{F_5}` collapses to rank 7)
-/

namespace QuaternionRankDichotomyW25

set_option linter.unusedSimpArgs false

/-! ## Section 1: Minimal Field Class `KField`, Finite Sums, & Zero-Dependency Gaussian Elimination -/

class KField (F : Type) where
  zero : F
  one : F
  add : F -> F -> F
  neg : F -> F
  mul : F -> F -> F
  inv : F -> F
  add_assoc : forall a b c : F, add (add a b) c = add a (add b c)
  add_comm : forall a b : F, add a b = add b a
  zero_add : forall a : F, add zero a = a
  add_left_neg : forall a : F, add (neg a) a = zero
  mul_assoc : forall a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : forall a b : F, mul a b = mul b a
  one_mul : forall a : F, mul one a = a
  left_distrib : forall a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : forall a : F, a ≠ zero -> mul a (inv a) = one
  zero_ne_one : zero ≠ one

section FieldBasics

variable {F : Type} [KField F]

def fsub (a b : F) : F := KField.add a (KField.neg b)

theorem fadd_zero (a : F) : KField.add a KField.zero = a := by
  rw [KField.add_comm, KField.zero_add]

theorem fadd_right_neg (a : F) : KField.add a (KField.neg a) = KField.zero := by
  rw [KField.add_comm, KField.add_left_neg]

theorem fmul_one (a : F) : KField.mul a KField.one = a := by
  rw [KField.mul_comm, KField.one_mul]

theorem fright_distrib (a b c : F) :
    KField.mul (KField.add a b) c = KField.add (KField.mul a c) (KField.mul b c) := by
  rw [KField.mul_comm, KField.left_distrib, KField.mul_comm c a, KField.mul_comm c b]

theorem fadd_left_cancel {a b c : F} (h : KField.add a b = KField.add a c) : b = c := by
  have h1 := congrArg (KField.add (KField.neg a)) h
  rw [← KField.add_assoc, ← KField.add_assoc, KField.add_left_neg, KField.zero_add, KField.zero_add] at h1
  exact h1

theorem fmul_zero (a : F) : KField.mul a KField.zero = KField.zero := by
  apply fadd_left_cancel (a := KField.mul a KField.zero)
  rw [← KField.left_distrib, KField.zero_add, fadd_zero]

theorem fzero_mul (a : F) : KField.mul KField.zero a = KField.zero := by
  rw [KField.mul_comm, fmul_zero]

theorem fneg_eq_of_add_eq_zero {a b : F} (h : KField.add a b = KField.zero) : KField.neg a = b := by
  apply fadd_left_cancel (a := a)
  rw [fadd_right_neg, h]

theorem fneg_zero : KField.neg (KField.zero : F) = KField.zero :=
  fneg_eq_of_add_eq_zero (KField.zero_add _)

theorem fneg_neg (a : F) : KField.neg (KField.neg a) = a :=
  fneg_eq_of_add_eq_zero (KField.add_left_neg a)

theorem fneg_add (a b : F) :
    KField.neg (KField.add a b) = KField.add (KField.neg a) (KField.neg b) := by
  apply fneg_eq_of_add_eq_zero
  rw [KField.add_assoc, ← KField.add_assoc b (KField.neg a), KField.add_comm b (KField.neg a),
      KField.add_assoc (KField.neg a), fadd_right_neg, fadd_zero, fadd_right_neg]

theorem fmul_neg (a b : F) : KField.mul a (KField.neg b) = KField.neg (KField.mul a b) := by
  symm; apply fneg_eq_of_add_eq_zero
  rw [← KField.left_distrib, fadd_right_neg, fmul_zero]

theorem fneg_mul (a b : F) : KField.mul (KField.neg a) b = KField.neg (KField.mul a b) := by
  rw [KField.mul_comm, fmul_neg, KField.mul_comm]

theorem fneg_mul_neg (a b : F) : KField.mul (KField.neg a) (KField.neg b) = KField.mul a b := by
  rw [fneg_mul, fmul_neg, fneg_neg]

theorem finv_mul_cancel {a : F} (ha : a ≠ KField.zero) : KField.mul (KField.inv a) a = KField.one := by
  rw [KField.mul_comm]; exact KField.mul_inv_cancel a ha

theorem fone_ne_zero : (KField.one : F) ≠ KField.zero := fun h => KField.zero_ne_one h.symm

theorem fmul_eq_zero {a b : F} (h : KField.mul a b = KField.zero) : a = KField.zero ∨ b = KField.zero := by
  by_cases ha : a = KField.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (KField.mul (KField.inv a)) h
    rw [← KField.mul_assoc, finv_mul_cancel ha, KField.one_mul, fmul_zero] at h1
    exact h1

theorem fmul_ne_zero {a b : F} (ha : a ≠ KField.zero) (hb : b ≠ KField.zero) :
    KField.mul a b ≠ KField.zero := fun h => by
  rcases fmul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem fsub_self (a : F) : fsub a a = KField.zero := fadd_right_neg a

theorem fsub_eq_zero {a b : F} (h : fsub a b = KField.zero) : a = b := by
  have h1 := congrArg (KField.add · b) h
  dsimp only [fsub] at h1
  rw [KField.add_assoc, KField.add_left_neg, fadd_zero, KField.zero_add] at h1
  exact h1

def fsum : forall {n : Nat}, (Fin n -> F) -> F
  | 0, _ => KField.zero
  | _ + 1, f => KField.add (f ⟨0, Nat.zero_lt_succ _⟩) (fsum (fun i => f i.succ))

theorem fsum_congr {n : Nat} {f g : Fin n -> F} (h : forall i, f i = g i) :
    fsum f = fsum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum, h ⟨0, Nat.zero_lt_succ _⟩]
    congr 1; exact ih (fun i => h i.succ)

theorem fsum_zero : forall (n : Nat), fsum (fun _ : Fin n => (KField.zero : F)) = KField.zero
  | 0 => rfl
  | n + 1 => by simp only [fsum, fsum_zero n, KField.zero_add]

theorem fsum_add : forall {n : Nat} (f g : Fin n -> F),
    fsum (fun i => KField.add (f i) (g i)) = KField.add (fsum f) (fsum g)
  | 0, _, _ => (KField.zero_add _).symm
  | _ + 1, f, g => by
    simp only [fsum, fsum_add]
    rw [KField.add_assoc, ← KField.add_assoc (g _), KField.add_comm (g _),
        KField.add_assoc (fsum _), ← KField.add_assoc]

theorem fsum_mul_left : forall {n : Nat} (c : F) (f : Fin n -> F),
    KField.mul c (fsum f) = fsum (fun i => KField.mul c (f i))
  | 0, c, _ => fmul_zero c
  | _ + 1, c, f => by simp only [fsum, KField.left_distrib, fsum_mul_left]

theorem fsum_mul_right : forall {n : Nat} (f : Fin n -> F) (c : F),
    KField.mul (fsum f) c = fsum (fun i => KField.mul (f i) c)
  | 0, _, c => fzero_mul c
  | _ + 1, f, c => by simp only [fsum, fright_distrib, fsum_mul_right]

theorem fsum_comm : forall {m n : Nat} (f : Fin m -> Fin n -> F),
    fsum (fun i => fsum (fun j => f i j)) = fsum (fun j => fsum (fun i => f i j))
  | 0, n, _ => (fsum_zero n).symm
  | _ + 1, _, f => by simp only [fsum, fsum_add]; rw [fsum_comm]

theorem fsum_single : forall {n : Nat} (k : Fin n) (f : Fin n -> F),
    (forall i, i ≠ k -> f i = KField.zero) -> fsum f = f k
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, k, f, h => by
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      simp only [fsum]
      have hrest : fsum (fun i : Fin n => f i.succ) = KField.zero := by
        rw [← fsum_zero n]; apply fsum_congr; intro i
        exact h i.succ (fun heq => by have := congrArg Fin.val heq; simp at this)
      rw [hrest, fadd_zero]
    | succ kv' =>
      simp only [fsum]
      have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = KField.zero :=
        h ⟨0, Nat.zero_lt_succ n⟩ (fun heq => by have := congrArg Fin.val heq; simp at this)
      rw [h0, KField.zero_add]
      exact fsum_single ⟨kv', Nat.lt_of_succ_lt_succ hkv⟩ (fun i => f i.succ)
        (fun i hi => h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

def fdot {n : Nat} (u v : Fin n -> F) : F :=
  fsum (fun i => KField.mul (u i) (v i))

theorem fdot_comm {n : Nat} (u v : Fin n -> F) : fdot u v = fdot v u := by
  unfold fdot; apply fsum_congr; intro i; exact KField.mul_comm _ _

theorem fdot_add_right {n : Nat} (u v1 v2 : Fin n -> F) :
    fdot u (fun i => KField.add (v1 i) (v2 i)) = KField.add (fdot u v1) (fdot u v2) := by
  unfold fdot; rw [← fsum_add]; apply fsum_congr; intro i; exact KField.left_distrib _ _ _

theorem fdot_scale_right {n : Nat} (u : Fin n -> F) (c : F) (v : Fin n -> F) :
    fdot u (fun i => KField.mul c (v i)) = KField.mul c (fdot u v) := by
  unfold fdot; rw [fsum_mul_left]; apply fsum_congr; intro i
  rw [← KField.mul_assoc, KField.mul_comm (u i) c, KField.mul_assoc]

theorem fdot_zero_right {n : Nat} (u : Fin n -> F) :
    fdot u (fun _ => KField.zero) = KField.zero := by
  unfold fdot; conv => rhs; rw [← fsum_zero n]
  apply fsum_congr; intro i; exact fmul_zero _

def eVec {n : Nat} (k : Fin n) : Fin n -> F :=
  fun i => if i = k then KField.one else KField.zero

theorem fdot_eVec_right {n : Nat} (u : Fin n -> F) (k : Fin n) : fdot u (eVec k) = u k := by
  unfold fdot; rw [fsum_single k]
  · simp only [eVec, ite_true, fmul_one]
  · intro i hi; simp only [eVec, hi, ite_false, fmul_zero]

theorem fsum_neg : forall {n : Nat} (f : Fin n -> F),
    KField.neg (fsum f) = fsum (fun i => KField.neg (f i))
  | 0, _ => fneg_zero
  | _ + 1, f => by simp only [fsum, fneg_add, fsum_neg]

theorem exists_nonzero_ker_of_lt : forall (m n : Nat), m < n ->
    forall (M : Fin m -> Fin n -> F),
      exists x : Fin n -> F, (exists j, x j ≠ KField.zero) ∧
        (forall i : Fin m, fdot (M i) x = KField.zero)
  | 0, n, hlt, _ => by
    let j0 : Fin n := ⟨0, hlt⟩
    refine ⟨eVec (F := F) j0, ⟨j0, by simp only [eVec, ite_true]; exact fone_ne_zero⟩, fun i => Fin.elim0 i⟩
  | m + 1, n, hlt, M => by
    by_cases hrow0 : exists j0 : Fin n, M ⟨0, Nat.zero_lt_succ m⟩ j0 ≠ KField.zero
    · rcases hrow0 with ⟨j0, hj0⟩
      cases n with
      | zero => omega
      | succ n' =>
        have hlt' : m < n' := Nat.lt_of_succ_lt_succ hlt
        let skip : Fin n' -> Fin (n' + 1) := fun k =>
          if h : k.val < j0.val then ⟨k.val, Nat.lt_trans h j0.isLt⟩ else k.succ
        have hskip_ne : forall k : Fin n', skip k ≠ j0 := fun k heq => by
          unfold skip at heq
          by_cases hk : k.val < j0.val
          · simp only [hk, dite_true] at heq; have := congrArg Fin.val heq; simp at this; omega
          · simp only [hk, dite_false] at heq; have := congrArg Fin.val heq; simp at this; omega
        let piv := M ⟨0, Nat.zero_lt_succ m⟩ j0
        let M' : Fin m -> Fin n' -> F := fun i k =>
          fsub (M i.succ (skip k))
               (KField.mul (M i.succ j0) (KField.mul (KField.inv piv) (M ⟨0, Nat.zero_lt_succ m⟩ (skip k))))
        rcases exists_nonzero_ker_of_lt m n' hlt' M' with ⟨y, ⟨ky, hky⟩, hy⟩
        -- Reconstruct x : Fin (n' + 1) -> F with x(skip k) = y k and x(j0) = -piv^{-1} * sum_k M_0(skip k) * y k
        let x0 : F := KField.neg (KField.mul (KField.inv piv)
          (fsum (fun k : Fin n' => KField.mul (M ⟨0, Nat.zero_lt_succ m⟩ (skip k)) (y k))))
        let x : Fin (n' + 1) -> F := fun j =>
          if h : j = j0 then x0
          else if hltj : j.val < j0.val then y ⟨j.val, by have := j0.isLt; omega⟩
          else y ⟨j.val - 1, by have := j.isLt; have hne : j.val ≠ j0.val := fun e => h (Fin.ext e); omega⟩
        have hx_j0 : x j0 = x0 := by unfold x; simp only [dite_true]
        have hx_skip : forall k : Fin n', x (skip k) = y k := by
          intro k; unfold x; simp only [hskip_ne k, dite_false]
          unfold skip
          by_cases hk : k.val < j0.val
          · simp only [hk, dite_true]
          · simp only [hk, dite_false]
            have hnot : ¬ (k.val + 1 < j0.val) := by omega
            simp only [Fin.val_succ, hnot, dite_false, Nat.add_sub_cancel]
        -- Helper: split fsum over Fin (n'+1) into j0 + sum over skip k
        have hsplit : forall (g : Fin (n' + 1) -> F),
            fsum g = KField.add (g j0) (fsum (fun k : Fin n' => g (skip k))) := by
          intro g
          have h1 : fsum g = fsum (fun j : Fin (n' + 1) =>
              KField.add (if j = j0 then g j else KField.zero)
                         (fsum (fun k : Fin n' => if j = skip k then g j else KField.zero))) := by
            apply fsum_congr; intro j
            by_cases hj : j = j0
            · rw [hj]; simp only [ite_true]
              have hrest : fsum (fun k : Fin n' => if j0 = skip k then g j0 else KField.zero) = KField.zero := by
                conv => rhs; rw [← fsum_zero n']
                apply fsum_congr; intro k
                have hne : j0 ≠ skip k := fun h => hskip_ne k h.symm
                simp only [hne, ite_false]
              rw [hrest, fadd_zero]
            · simp only [hj, ite_false, KField.zero_add]
              by_cases hltj : j.val < j0.val
              · let kj : Fin n' := ⟨j.val, by have := j0.isLt; omega⟩
                rw [fsum_single kj]
                · have hsk : skip kj = j := by ext; unfold skip; simp only [kj, hltj, dite_true]
                  simp only [hsk, ite_true]
                · intro k hk
                  have hne : j ≠ skip k := by
                    intro heq; apply hk; unfold skip at heq
                    by_cases hkv : k.val < j0.val
                    · simp only [hkv, dite_true] at heq; exact Fin.ext (congrArg Fin.val heq).symm
                    · simp only [hkv, dite_false] at heq; have := congrArg Fin.val heq; simp at this; omega
                  simp only [hne, ite_false]
              · have hne_v : j.val ≠ j0.val := fun e => hj (Fin.ext e)
                let kj : Fin n' := ⟨j.val - 1, by have := j.isLt; omega⟩
                rw [fsum_single kj]
                · have hsk : skip kj = j := by
                    ext; unfold skip
                    have hnot : ¬ (kj.val < j0.val) := by simp only [kj]; omega
                    simp only [hnot, dite_false, Fin.val_succ, kj]; omega
                  simp only [hsk, ite_true]
                · intro k hk
                  have hne : j ≠ skip k := by
                    intro heq; apply hk; unfold skip at heq
                    by_cases hkv : k.val < j0.val
                    · simp only [hkv, dite_true] at heq; have := congrArg Fin.val heq; simp at this; omega
                    · simp only [hkv, dite_false] at heq; have := congrArg Fin.val heq; simp at this
                      exact Fin.ext (by simp only [kj]; omega)
                  simp only [hne, ite_false]
          rw [h1, fsum_add, fsum_single j0 _ (fun j hj => by simp only [hj, ite_false])]
          simp only [ite_true]; congr 1
          rw [fsum_comm]; apply fsum_congr; intro k
          rw [fsum_single (skip k)]
          · simp only [ite_true]
          · intro j hj; simp only [hj, ite_false]
        refine ⟨x, ⟨skip ky, by rw [hx_skip ky]; exact hky⟩, ?_⟩
        intro i
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero =>
          unfold fdot; rw [hsplit, hx_j0]
          have hrest : fsum (fun k : Fin n' => KField.mul (M ⟨0, Nat.zero_lt_succ m⟩ (skip k)) (x (skip k))) =
                       fsum (fun k : Fin n' => KField.mul (M ⟨0, Nat.zero_lt_succ m⟩ (skip k)) (y k)) :=
            fsum_congr (fun k => by rw [hx_skip k])
          rw [hrest]
          simp only [x0, fmul_neg, ← KField.mul_assoc]
          change KField.add (KField.neg (KField.mul (KField.mul piv (KField.inv piv)) _)) _ = KField.zero
          rw [KField.mul_inv_cancel piv hj0, KField.one_mul, KField.add_left_neg]
        | succ iv' =>
          let i' : Fin m := ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
          have hi_eq : (⟨iv' + 1, hiv⟩ : Fin (m + 1)) = i'.succ := rfl
          rw [hi_eq]; unfold fdot; rw [hsplit, hx_j0]
          have hsum_eq : KField.add (KField.mul (M i'.succ j0) x0)
                (fsum (fun k : Fin n' => KField.mul (M i'.succ (skip k)) (x (skip k)))) =
                fdot (M' i') y := by
            unfold fdot M' fsub
            have h1 : fsum (fun k : Fin n' => KField.mul (M i'.succ (skip k)) (x (skip k))) =
                      fsum (fun k : Fin n' => KField.mul (M i'.succ (skip k)) (y k)) :=
              fsum_congr (fun k => by rw [hx_skip k])
            rw [h1]
            have h2 : KField.mul (M i'.succ j0) x0 =
                      fsum (fun k : Fin n' =>
                        KField.mul (KField.neg (KField.mul (M i'.succ j0) (KField.mul (KField.inv piv) (M ⟨0, Nat.zero_lt_succ m⟩ (skip k))))) (y k)) := by
              simp only [x0, fmul_neg, fsum_mul_left, fsum_neg]
              apply fsum_congr; intro k
              rw [fneg_mul, KField.mul_assoc, KField.mul_assoc]
            rw [h2, KField.add_comm, ← fsum_add]
            apply fsum_congr; intro k
            rw [fright_distrib]
          rw [hsum_eq, hy i']
    · -- Row 0 is identically zero; recurse on remaining m rows!
      have h0 : forall j : Fin n, M ⟨0, Nat.zero_lt_succ m⟩ j = KField.zero := fun j =>
        Classical.byContradiction fun hne => hrow0 ⟨j, hne⟩
      rcases exists_nonzero_ker_of_lt m n (Nat.lt_trans (Nat.lt_succ_self m) hlt) (fun i => M i.succ) with
        ⟨x, hnz, hx⟩
      refine ⟨x, hnz, fun i => ?_⟩
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
        unfold fdot; rw [← fsum_zero n]; apply fsum_congr; intro j
        rw [h0 j, fzero_mul]
      | succ iv' => exact hx ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩

/-! ## Section 2: Hamilton Quaternions `H_F`, Bilinear Schemes, & Universal Rank-8 Upper Bound (`2 != 0`) -/

/-- Hamilton quaternion multiplication `H_F` on `Fin 4 -> F` (`0=1, 1=i, 2=j, 3=k`):
    `(a + bi + cj + dk)(e + fi + gj + hk) =
      (ae - bf - cg - dh) + (af + be + ch - dg)i + (ag - bh + ce + df)j + (ah + bg - cf + de)k`. -/
def qMul (A B : Fin 4 -> F) : Fin 4 -> F := fun c =>
  match c.val with
  | 0 => fsub (fsub (fsub (KField.mul (A ⟨0, by omega⟩) (B ⟨0, by omega⟩))
                          (KField.mul (A ⟨1, by omega⟩) (B ⟨1, by omega⟩)))
                    (KField.mul (A ⟨2, by omega⟩) (B ⟨2, by omega⟩)))
              (KField.mul (A ⟨3, by omega⟩) (B ⟨3, by omega⟩))
  | 1 => fsub (KField.add (KField.add (KField.mul (A ⟨0, by omega⟩) (B ⟨1, by omega⟩))
                                      (KField.mul (A ⟨1, by omega⟩) (B ⟨0, by omega⟩)))
                          (KField.mul (A ⟨2, by omega⟩) (B ⟨3, by omega⟩)))
              (KField.mul (A ⟨3, by omega⟩) (B ⟨2, by omega⟩))
  | 2 => KField.add (KField.add (fsub (KField.mul (A ⟨0, by omega⟩) (B ⟨2, by omega⟩))
                                      (KField.mul (A ⟨1, by omega⟩) (B ⟨3, by omega⟩)))
                                (KField.mul (A ⟨2, by omega⟩) (B ⟨0, by omega⟩)))
                    (KField.mul (A ⟨3, by omega⟩) (B ⟨1, by omega⟩))
  | _ => KField.add (fsub (KField.add (KField.mul (A ⟨0, by omega⟩) (B ⟨3, by omega⟩))
                                      (KField.mul (A ⟨1, by omega⟩) (B ⟨2, by omega⟩)))
                          (KField.mul (A ⟨2, by omega⟩) (B ⟨1, by omega⟩)))
                    (KField.mul (A ⟨3, by omega⟩) (B ⟨0, by omega⟩))

/-- A rank-`R` bilinear scheme for Hamilton quaternion multiplication `H_F`. -/
structure QuatScheme (F : Type) [KField F] (R : Nat) where
  u : Fin R -> Fin 4 -> F
  v : Fin R -> Fin 4 -> F
  w : Fin R -> Fin 4 -> F
  valid : forall (A B : Fin 4 -> F) (c : Fin 4),
    fsum (fun r : Fin R => KField.mul (KField.mul (fdot (u r) A) (fdot (v r) B)) (w r c)) = qMul A B c

/-- Canonical ring homomorphism `Int -> F` (for clean lifting of integer tables). -/
def natCastF : Nat -> F
  | 0 => KField.zero
  | n + 1 => KField.add (natCastF n) KField.one

def intCastF : Int -> F
  | Int.ofNat n => natCastF n
  | Int.negSucc n => KField.neg (natCastF (n + 1))

theorem natCastF_add (a b : Nat) :
    (natCastF (a + b) : F) = KField.add (natCastF a) (natCastF b) := by
  induction b with
  | zero => rw [Nat.add_zero]; exact (fadd_zero _).symm
  | succ b ih =>
    rw [Nat.add_succ]
    change KField.add (natCastF (a + b)) KField.one = KField.add (natCastF a) (KField.add (natCastF b) KField.one)
    rw [ih, KField.add_assoc]

theorem natCastF_mul (a b : Nat) :
    (natCastF (a * b) : F) = KField.mul (natCastF a) (natCastF b) := by
  induction b with
  | zero => rw [Nat.mul_zero]; exact (fmul_zero _).symm
  | succ b ih =>
    rw [Nat.mul_succ, natCastF_add, ih]
    change KField.add (KField.mul (natCastF a) (natCastF b)) (natCastF a) =
           KField.mul (natCastF a) (KField.add (natCastF b) KField.one)
    rw [KField.left_distrib, fmul_one]

theorem intCastF_zero : (intCastF 0 : F) = KField.zero := rfl
theorem intCastF_one : (intCastF 1 : F) = KField.one := KField.zero_add _
theorem intCastF_two : (intCastF 2 : F) = KField.add KField.one KField.one := by
  change KField.add (KField.add KField.zero KField.one) KField.one = KField.add KField.one KField.one
  rw [KField.zero_add]

theorem intCastF_subNatNat (a b : Nat) :
    (intCastF (Int.subNatNat a b) : F) = KField.add (natCastF a) (KField.neg (natCastF b)) := by
  unfold Int.subNatNat
  cases h : b - a with
  | zero =>
    have hle : b ≤ a := Nat.le_of_sub_eq_zero h
    have hsub' : KField.add (natCastF (a - b) : F) (natCastF b) = natCastF a := by
      rw [← natCastF_add, Nat.sub_add_cancel hle]
    change (natCastF (a - b) : F) = KField.add (natCastF a) (KField.neg (natCastF b))
    rw [← hsub', KField.add_assoc, fadd_right_neg, fadd_zero]
  | succ k =>
    have hbk : b = a + (k + 1) := by omega
    change KField.neg (natCastF (k + 1) : F) = KField.add (natCastF a) (KField.neg (natCastF b))
    rw [hbk, natCastF_add a (k + 1), fneg_add (natCastF a) (natCastF (k + 1)),
        ← KField.add_assoc, fadd_right_neg, KField.zero_add]

theorem intCastF_add (x y : Int) :
    (intCastF (x + y) : F) = KField.add (intCastF x) (intCastF y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact natCastF_add a b
    | negSucc b => exact intCastF_subNatNat a (b + 1)
  | negSucc a =>
    cases y with
    | ofNat b =>
      change (intCastF (Int.subNatNat b (a + 1)) : F) = KField.add (KField.neg (natCastF (a + 1))) (natCastF b)
      rw [intCastF_subNatNat b (a + 1), KField.add_comm]
    | negSucc b =>
      change KField.neg (natCastF ((a + b + 1) + 1) : F) =
             KField.add (KField.neg (natCastF (a + 1))) (KField.neg (natCastF (b + 1)))
      have heq : (a + b + 1) + 1 = (a + 1) + (b + 1) := by omega
      rw [heq, natCastF_add, fneg_add]

theorem intCastF_mul (x y : Int) :
    (intCastF (x * y) : F) = KField.mul (intCastF x) (intCastF y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact natCastF_mul a b
    | negSucc b =>
      change (intCastF (Int.negOfNat (a * (b + 1))) : F) = KField.mul (natCastF a) (KField.neg (natCastF (b + 1)))
      rw [fmul_neg, ← natCastF_mul]
      cases h : a * (b + 1) with
      | zero => exact fneg_zero.symm
      | succ k => rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      change (intCastF (Int.negOfNat ((a + 1) * b)) : F) = KField.mul (KField.neg (natCastF (a + 1))) (natCastF b)
      rw [fneg_mul, ← natCastF_mul]
      cases h : (a + 1) * b with
      | zero => exact fneg_zero.symm
      | succ k => rfl
    | negSucc b =>
      change (natCastF ((a + 1) * (b + 1)) : F) =
             KField.mul (KField.neg (natCastF (a + 1))) (KField.neg (natCastF (b + 1)))
      rw [fneg_mul_neg, natCastF_mul]

def isum : forall {n : Nat}, (Fin n -> Int) -> Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + isum (fun i => f i.succ)

theorem intCastF_isum : forall {n : Nat} (f : Fin n -> Int),
    (intCastF (isum f) : F) = fsum (fun i => intCastF (f i))
  | 0, _ => rfl
  | _ + 1, f => by simp only [isum, fsum, intCastF_add]; rw [intCastF_isum]

/-- Exact integer structure constants of Hamilton quaternion multiplication `H` (`qDelta x y c in {-1, 0, +1}`). -/
def qDelta (x y c : Fin 4) : Int :=
  match c.val, x.val, y.val with
  | 0, 0, 0 => 1  | 0, 1, 1 => -1 | 0, 2, 2 => -1 | 0, 3, 3 => -1
  | 1, 0, 1 => 1  | 1, 1, 0 => 1  | 1, 2, 3 => 1  | 1, 3, 2 => -1
  | 2, 0, 2 => 1  | 2, 1, 3 => -1 | 2, 2, 0 => 1  | 2, 3, 1 => 1
  | 3, 0, 3 => 1  | 3, 1, 2 => 1  | 3, 2, 1 => -1 | 3, 3, 0 => 1
  | _, _, _ => 0

theorem qMul_eq_fsum (A B : Fin 4 -> F) (c : Fin 4) :
    qMul A B c = fsum (fun x : Fin 4 => fsum (fun y : Fin 4 =>
      KField.mul (intCastF (qDelta x y c)) (KField.mul (A x) (B y)))) := by
  have hneg1 : (intCastF (-1) : F) = KField.neg KField.one := by
    change KField.neg (natCastF 1) = KField.neg KField.one
    rw [show (natCastF 1 : F) = KField.one from KField.zero_add _]
  rcases c with ⟨cv, hcv⟩
  match cv, hcv with
  | 0, _ =>
    simp only [qMul, fsum, qDelta, fsub, Fin.succ_mk, intCastF_zero, intCastF_one, hneg1,
      KField.one_mul, fneg_mul, fzero_mul, KField.zero_add, fadd_zero, KField.add_assoc]
  | 1, _ =>
    simp only [qMul, fsum, qDelta, fsub, Fin.succ_mk, intCastF_zero, intCastF_one, hneg1,
      KField.one_mul, fneg_mul, fzero_mul, KField.zero_add, fadd_zero, KField.add_assoc]
  | 2, _ =>
    simp only [qMul, fsum, qDelta, fsub, Fin.succ_mk, intCastF_zero, intCastF_one, hneg1,
      KField.one_mul, fneg_mul, fzero_mul, KField.zero_add, fadd_zero, KField.add_assoc]
  | 3, _ =>
    simp only [qMul, fsum, qDelta, fsub, Fin.succ_mk, intCastF_zero, intCastF_one, hneg1,
      KField.one_mul, fneg_mul, fzero_mul, KField.zero_add, fadd_zero, KField.add_assoc]

/-- Exact 8-multiplication Howell-Lafon / de Groote integer tables for `2 * H_F`. -/
def q8U : Fin 8 -> Fin 4 -> Int
  | ⟨0, _⟩, ⟨2, _⟩ => -1 | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1  | ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨3, _⟩, ⟨2, _⟩ => 1  | ⟨3, _⟩, ⟨3, _⟩ => 1
  | ⟨4, _⟩, ⟨1, _⟩ => -1 | ⟨4, _⟩, ⟨3, _⟩ => 1
  | ⟨5, _⟩, ⟨1, _⟩ => 1  | ⟨5, _⟩, ⟨3, _⟩ => 1
  | ⟨6, _⟩, ⟨0, _⟩ => 1  | ⟨6, _⟩, ⟨2, _⟩ => 1
  | ⟨7, _⟩, ⟨0, _⟩ => 1  | ⟨7, _⟩, ⟨2, _⟩ => -1
  | _, _ => 0

def q8V : Fin 8 -> Fin 4 -> Int
  | ⟨0, _⟩, ⟨2, _⟩ => 1  | ⟨0, _⟩, ⟨3, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => 1  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1  | ⟨2, _⟩, ⟨3, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 1  | ⟨3, _⟩, ⟨1, _⟩ => -1
  | ⟨4, _⟩, ⟨1, _⟩ => 1  | ⟨4, _⟩, ⟨2, _⟩ => -1
  | ⟨5, _⟩, ⟨1, _⟩ => 1  | ⟨5, _⟩, ⟨2, _⟩ => 1
  | ⟨6, _⟩, ⟨0, _⟩ => 1  | ⟨6, _⟩, ⟨3, _⟩ => -1
  | ⟨7, _⟩, ⟨0, _⟩ => 1  | ⟨7, _⟩, ⟨3, _⟩ => 1
  | _, _ => 0

def q8W2 : Fin 8 -> Fin 4 -> Int
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨2, _⟩, ⟨2, _⟩ => 2
  | ⟨3, _⟩, ⟨3, _⟩ => 2
  | ⟨4, _⟩, ⟨0, _⟩ => 1  | ⟨4, _⟩, ⟨1, _⟩ => 1  | ⟨4, _⟩, ⟨2, _⟩ => 1  | ⟨4, _⟩, ⟨3, _⟩ => 1
  | ⟨5, _⟩, ⟨0, _⟩ => -1 | ⟨5, _⟩, ⟨1, _⟩ => -1 | ⟨5, _⟩, ⟨2, _⟩ => 1  | ⟨5, _⟩, ⟨3, _⟩ => 1
  | ⟨6, _⟩, ⟨0, _⟩ => 1  | ⟨6, _⟩, ⟨1, _⟩ => -1 | ⟨6, _⟩, ⟨2, _⟩ => 1  | ⟨6, _⟩, ⟨3, _⟩ => -1
  | ⟨7, _⟩, ⟨0, _⟩ => 1  | ⟨7, _⟩, ⟨1, _⟩ => -1 | ⟨7, _⟩, ⟨2, _⟩ => -1 | ⟨7, _⟩, ⟨3, _⟩ => 1
  | _, _ => 0

theorem q8_Z_valid : forall (x y c : Fin 4),
    isum (fun r : Fin 8 => q8U r x * q8V r y * q8W2 r c) = 2 * qDelta x y c := by
  decide

/-- UNIVERSAL RANK-8 UPPER BOUND FOR HAMILTON QUATERNIONS `H_F`:
    Over EVERY field `F` with `1 + 1 ≠ 0`, `H_F` has an explicit rank-8 bilinear scheme! -/
def quat_rank8_of_two_ne_zero (h2 : KField.add (KField.one : F) KField.one ≠ KField.zero) :
    QuatScheme F 8 where
  u := fun r x => intCastF (q8U r x)
  v := fun r y => intCastF (q8V r y)
  w := fun r c => KField.mul (KField.inv (KField.add KField.one KField.one)) (intCastF (q8W2 r c))
  valid := fun A B c => by
    let two : F := KField.add KField.one KField.one
    let inv2 : F := KField.inv two
    have h1 : fsum (fun r : Fin 8 =>
        KField.mul (KField.mul (fdot (fun x => intCastF (q8U r x)) A) (fdot (fun y => intCastF (q8V r y)) B))
                   (KField.mul inv2 (intCastF (q8W2 r c)))) =
        KField.mul inv2 (fsum (fun x : Fin 4 => fsum (fun y : Fin 4 =>
          KField.mul (intCastF (isum (fun r : Fin 8 => q8U r x * q8V r y * q8W2 r c)))
                     (KField.mul (A x) (B y))))) := by
      rw [fsum_mul_left]
      have he : fsum (fun r : Fin 8 =>
          KField.mul (KField.mul (fdot (fun x => intCastF (q8U r x)) A) (fdot (fun y => intCastF (q8V r y)) B))
                     (KField.mul inv2 (intCastF (q8W2 r c)))) =
          fsum (fun r : Fin 8 => fsum (fun x : Fin 4 => fsum (fun y : Fin 4 =>
            KField.mul inv2
              (KField.mul (KField.mul (KField.mul (intCastF (q8U r x)) (intCastF (q8V r y))) (intCastF (q8W2 r c)))
                          (KField.mul (A x) (B y)))))) := by
        apply fsum_congr; intro r
        unfold fdot
        rw [fsum_mul_right, fsum_mul_right]
        apply fsum_congr; intro x
        rw [fsum_mul_left, fsum_mul_right]
        apply fsum_congr; intro y
        let ux : F := intCastF (q8U r x); let vy : F := intCastF (q8V r y); let wc : F := intCastF (q8W2 r c)
        let ax := A x; let by_ := B y
        change KField.mul (KField.mul (KField.mul ux ax) (KField.mul vy by_)) (KField.mul inv2 wc) =
               KField.mul inv2 (KField.mul (KField.mul (KField.mul ux vy) wc) (KField.mul ax by_))
        have hmid : KField.mul (KField.mul ux ax) (KField.mul vy by_) =
                    KField.mul (KField.mul ux vy) (KField.mul ax by_) := by
          rw [KField.mul_assoc, ← KField.mul_assoc ax, KField.mul_comm ax vy,
              KField.mul_assoc vy, ← KField.mul_assoc]
        rw [hmid, KField.mul_comm inv2 wc, ← KField.mul_assoc,
            KField.mul_assoc (KField.mul ux vy), KField.mul_comm (KField.mul ax by_) wc,
            ← KField.mul_assoc, KField.mul_comm _ inv2]
      rw [he, fsum_comm]
      apply fsum_congr; intro x
      rw [fsum_mul_left, fsum_comm]
      apply fsum_congr; intro y
      rw [← fsum_mul_left, intCastF_isum, fsum_mul_right]
      congr 1; apply fsum_congr; intro r
      rw [intCastF_mul, intCastF_mul]
    rw [h1, qMul_eq_fsum, fsum_mul_left]
    apply fsum_congr; intro x
    rw [fsum_mul_left]
    apply fsum_congr; intro y
    rw [q8_Z_valid x y c, intCastF_mul, intCastF_two, ← KField.mul_assoc inv2, ← KField.mul_assoc inv2,
        finv_mul_cancel h2, KField.one_mul]

/-! ## Section 3: Explicit Split Algebra Isomorphism `H_F ~= M_2(F)` & Rank-7 Collapse (`x^2 + y^2 + 1 = 0`) -/

/-- `2 x 2` matrix multiplication over `F` on `Fin 4 -> F` (`0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1)`). -/
def mat2Mul (A B : Fin 4 -> F) : Fin 4 -> F := fun c =>
  match c.val with
  | 0 => KField.add (KField.mul (A ⟨0, by omega⟩) (B ⟨0, by omega⟩)) (KField.mul (A ⟨1, by omega⟩) (B ⟨2, by omega⟩))
  | 1 => KField.add (KField.mul (A ⟨0, by omega⟩) (B ⟨1, by omega⟩)) (KField.mul (A ⟨1, by omega⟩) (B ⟨3, by omega⟩))
  | 2 => KField.add (KField.mul (A ⟨2, by omega⟩) (B ⟨0, by omega⟩)) (KField.mul (A ⟨3, by omega⟩) (B ⟨2, by omega⟩))
  | _ => KField.add (KField.mul (A ⟨2, by omega⟩) (B ⟨1, by omega⟩)) (KField.mul (A ⟨3, by omega⟩) (B ⟨3, by omega⟩))

def mat2Delta (x y c : Fin 4) : Int :=
  match c.val, x.val, y.val with
  | 0, 0, 0 => 1 | 0, 1, 2 => 1
  | 1, 0, 1 => 1 | 1, 1, 3 => 1
  | 2, 2, 0 => 1 | 2, 3, 2 => 1
  | 3, 2, 1 => 1 | 3, 3, 3 => 1
  | _, _, _ => 0

def strassenU : Fin 7 -> Fin 4 -> Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1 | ⟨1, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => 1
  | ⟨4, _⟩, ⟨0, _⟩ => 1 | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨5, _⟩, ⟨2, _⟩ => 1 | ⟨5, _⟩, ⟨0, _⟩ => -1
  | ⟨6, _⟩, ⟨1, _⟩ => 1 | ⟨6, _⟩, ⟨3, _⟩ => -1
  | _, _ => 0

def strassenV : Fin 7 -> Fin 4 -> Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨3, _⟩ => -1
  | ⟨3, _⟩, ⟨2, _⟩ => 1 | ⟨3, _⟩, ⟨0, _⟩ => -1
  | ⟨4, _⟩, ⟨3, _⟩ => 1
  | ⟨5, _⟩, ⟨0, _⟩ => 1 | ⟨5, _⟩, ⟨1, _⟩ => 1
  | ⟨6, _⟩, ⟨2, _⟩ => 1 | ⟨6, _⟩, ⟨3, _⟩ => 1
  | _, _ => 0

def strassenW : Fin 7 -> Fin 4 -> Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1 | ⟨1, _⟩, ⟨3, _⟩ => -1
  | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨3, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 1 | ⟨3, _⟩, ⟨2, _⟩ => 1
  | ⟨4, _⟩, ⟨0, _⟩ => -1 | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨5, _⟩, ⟨3, _⟩ => 1
  | ⟨6, _⟩, ⟨0, _⟩ => 1
  | _, _ => 0

theorem strassen_mat2_valid : forall (x y c : Fin 4),
    isum (fun r : Fin 7 => strassenU r x * strassenV r y * strassenW r c) = mat2Delta x y c := by
  decide

/-- Strassen's `<2,2,2>:7` identity for `mat2Mul` over ANY field `F`. -/
theorem strassen_mat2_eq (A B : Fin 4 -> F) (c : Fin 4) :
    fsum (fun r : Fin 7 =>
      KField.mul (KField.mul (fdot (fun x => intCastF (strassenU r x)) A)
                             (fdot (fun y => intCastF (strassenV r y)) B))
                 (intCastF (strassenW r c))) = mat2Mul A B c := by
  have h1 : fsum (fun r : Fin 7 =>
      KField.mul (KField.mul (fdot (fun x => intCastF (strassenU r x)) A)
                             (fdot (fun y => intCastF (strassenV r y)) B))
                 (intCastF (strassenW r c))) =
      fsum (fun x : Fin 4 => fsum (fun y : Fin 4 =>
        KField.mul (intCastF (isum (fun r : Fin 7 => strassenU r x * strassenV r y * strassenW r c)))
                   (KField.mul (A x) (B y)))) := by
    have he : fsum (fun r : Fin 7 =>
        KField.mul (KField.mul (fdot (fun x => intCastF (strassenU r x)) A)
                               (fdot (fun y => intCastF (strassenV r y)) B))
                   (intCastF (strassenW r c))) =
        fsum (fun r : Fin 7 => fsum (fun x : Fin 4 => fsum (fun y : Fin 4 =>
          KField.mul (KField.mul (KField.mul (intCastF (strassenU r x)) (intCastF (strassenV r y)))
                                 (intCastF (strassenW r c)))
                     (KField.mul (A x) (B y))))) := by
      apply fsum_congr; intro r
      unfold fdot; rw [fsum_mul_right, fsum_mul_right]
      apply fsum_congr; intro x
      rw [fsum_mul_left, fsum_mul_right]
      apply fsum_congr; intro y
      let ux : F := intCastF (strassenU r x); let vy : F := intCastF (strassenV r y); let wc : F := intCastF (strassenW r c)
      let ax := A x; let by_ := B y
      change KField.mul (KField.mul (KField.mul ux ax) (KField.mul vy by_)) wc =
             KField.mul (KField.mul (KField.mul ux vy) wc) (KField.mul ax by_)
      have hmid : KField.mul (KField.mul ux ax) (KField.mul vy by_) =
                  KField.mul (KField.mul ux vy) (KField.mul ax by_) := by
        rw [KField.mul_assoc, ← KField.mul_assoc ax, KField.mul_comm ax vy,
            KField.mul_assoc vy, ← KField.mul_assoc]
      rw [hmid, KField.mul_assoc, KField.mul_comm (KField.mul ax by_) wc, ← KField.mul_assoc]
    rw [he, fsum_comm]
    apply fsum_congr; intro x
    rw [fsum_comm]
    apply fsum_congr; intro y
    rw [intCastF_isum, fsum_mul_right]
    apply fsum_congr; intro r
    rw [intCastF_mul, intCastF_mul]
  rw [h1]
  have h2 : fsum (fun x : Fin 4 => fsum (fun y : Fin 4 =>
        KField.mul (intCastF (isum (fun r : Fin 7 => strassenU r x * strassenV r y * strassenW r c)))
                   (KField.mul (A x) (B y)))) =
      fsum (fun x : Fin 4 => fsum (fun y : Fin 4 =>
        KField.mul (intCastF (mat2Delta x y c)) (KField.mul (A x) (B y)))) := by
    apply fsum_congr; intro x; apply fsum_congr; intro y; rw [strassen_mat2_valid x y c]
  rw [h2]
  rcases c with ⟨cv, hcv⟩
  match cv, hcv with
  | 0, _ => simp only [mat2Mul, fsum, mat2Delta, Fin.succ_mk, intCastF_zero, intCastF_one, KField.one_mul, fzero_mul, KField.zero_add, fadd_zero]
  | 1, _ => simp only [mat2Mul, fsum, mat2Delta, Fin.succ_mk, intCastF_zero, intCastF_one, KField.one_mul, fzero_mul, KField.zero_add, fadd_zero]
  | 2, _ => simp only [mat2Mul, fsum, mat2Delta, Fin.succ_mk, intCastF_zero, intCastF_one, KField.one_mul, fzero_mul, KField.zero_add, fadd_zero]
  | 3, _ => simp only [mat2Mul, fsum, mat2Delta, Fin.succ_mk, intCastF_zero, intCastF_one, KField.one_mul, fzero_mul, KField.zero_add, fadd_zero]

/-- Explicit `4 x 4` change-of-basis matrix `phiMat x y : Fin 4 -> Fin 4 -> F` realizing
    `phi(a + bi + cj + dk) = [[a + bx + dy, by - c - dx], [by + c - dx, a - bx - dy]]`
    when `x^2 + y^2 + 1 = 0`. -/
def phiMat (x y : F) : Fin 4 -> Fin 4 -> F := fun row col =>
  match row.val, col.val with
  | 0, 0 => KField.one  | 0, 1 => x            | 0, 2 => KField.zero      | 0, 3 => y
  | 1, 0 => KField.zero | 1, 1 => y            | 1, 2 => KField.neg KField.one | 1, 3 => KField.neg x
  | 2, 0 => KField.zero | 2, 1 => y            | 2, 2 => KField.one       | 2, 3 => KField.neg x
  | 3, 0 => KField.one  | 3, 1 => KField.neg x | 3, 2 => KField.zero      | 3, 3 => KField.neg y
  | _, _ => KField.zero

def phiInvMat (x y inv2 : F) : Fin 4 -> Fin 4 -> F := fun row col =>
  match row.val, col.val with
  | 0, 0 => inv2 | 0, 1 => KField.zero | 0, 2 => KField.zero | 0, 3 => inv2
  | 1, 0 => KField.mul inv2 (KField.neg x) | 1, 1 => KField.mul inv2 (KField.neg y)
  | 1, 2 => KField.mul inv2 (KField.neg y) | 1, 3 => KField.mul inv2 x
  | 2, 0 => KField.zero | 2, 1 => KField.neg inv2 | 2, 2 => inv2 | 2, 3 => KField.zero
  | 3, 0 => KField.mul inv2 (KField.neg y) | 3, 1 => KField.mul inv2 x
  | 3, 2 => KField.mul inv2 x | 3, 3 => KField.mul inv2 y
  | _, _ => KField.zero

def matVec4 (M : Fin 4 -> Fin 4 -> F) (v : Fin 4 -> F) : Fin 4 -> F :=
  fun i => fdot (M i) v

/-- Helper: `2 * inv2 = 1` when `2 != 0`. -/
theorem add_inv2_self {inv2 : F} (h : KField.mul (KField.add KField.one KField.one) inv2 = KField.one) :
    KField.add inv2 inv2 = KField.one := by
  rw [fright_distrib, KField.one_mul] at h; exact h

/-- Direct basis multiplication check for `phiMat x y`: `phi(e_p) * phi(e_q) = phi(e_p * e_q)`. -/
theorem phiMat_mul_basis (x y : F)
    (hxy : KField.add (KField.add (KField.mul x x) (KField.mul y y)) KField.one = KField.zero)
    (p q : Fin 4) :
    mat2Mul (matVec4 (phiMat x y) (eVec p)) (matVec4 (phiMat x y) (eVec q)) =
    matVec4 (phiMat x y) (qMul (eVec p) (eVec q)) := by
  have hxx_yy : KField.add (KField.mul x x) (KField.mul y y) = KField.neg KField.one := by
    have h1 : KField.add KField.one (KField.add (KField.mul x x) (KField.mul y y)) = KField.zero := by
      rw [KField.add_comm]; exact hxy
    exact (fneg_eq_of_add_eq_zero h1).symm
  have hnx2_ny2 : KField.add (KField.neg (KField.mul x x)) (KField.neg (KField.mul y y)) = KField.one := by
    rw [← fneg_add, hxx_yy, fneg_neg]
  have hyx_xy : KField.add (KField.mul y y) (KField.mul x x) = KField.neg KField.one := by
    rw [KField.add_comm]; exact hxx_yy
  have hmv : forall k : Fin 4, matVec4 (phiMat x y) (eVec k) = fun i => phiMat x y i k := fun k => by
    funext i; exact fdot_eVec_right (phiMat x y i) k
  rw [hmv p, hmv q]
  funext r
  rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩; rcases r with ⟨rv, hrv⟩
  -- Split by pv (4 cases), then qv (4 cases) — each case takes < 1ms!
  match pv, hpv with
  | 0, _ =>
    have hq0 : qMul (eVec (F := F) ⟨0, by omega⟩) (eVec ⟨qv, hqv⟩) = eVec ⟨qv, hqv⟩ := by
      funext c; rcases c with ⟨cv, hcv⟩; match cv, hcv with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
          KField.one_mul, fzero_mul, fneg_zero, KField.zero_add, fadd_zero]
    rw [hq0, hmv ⟨qv, hqv⟩]
    match rv, hrv with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [mat2Mul, phiMat, KField.one_mul, fzero_mul, KField.zero_add, fadd_zero]
  | 1, _ =>
    match qv, hqv with
    | 0, _ =>
      have hq10 : qMul (eVec (F := F) ⟨1, by omega⟩) (eVec ⟨0, by omega⟩) = eVec ⟨1, by omega⟩ := by
        funext c; rcases c with ⟨cv, hcv⟩; match cv, hcv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
            KField.one_mul, fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero]
      rw [hq10, hmv ⟨1, by omega⟩]
      match rv, hrv with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [mat2Mul, phiMat, fmul_one, fmul_zero, KField.zero_add, fadd_zero]
    | 1, _ =>
      have hq11 : qMul (eVec (F := F) ⟨1, by omega⟩) (eVec ⟨1, by omega⟩) = fun c => if c.val = 0 then KField.neg KField.one else KField.zero := by
        funext c; rcases c with ⟨cv, hcv⟩; match cv, hcv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
            KField.one_mul, fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero]
      rw [hq11]
      match rv, hrv with
      | 0, _ | 3, _ =>
        simp only [mat2Mul, matVec4, fdot, fsum, phiMat, Fin.succ_mk, Nat.reduceEqDiff, ite_true, ite_false,
          KField.one_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero, fneg_mul_neg, hxx_yy, hyx_xy]
      | 1, _ | 2, _ =>
        simp only [mat2Mul, matVec4, fdot, fsum, phiMat, Fin.succ_mk, Nat.reduceEqDiff, ite_true, ite_false,
          fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero, fmul_neg, fneg_mul, KField.mul_comm y x,
          fadd_right_neg, KField.add_left_neg]
    | 2, _ =>
      have hq12 : qMul (eVec (F := F) ⟨1, by omega⟩) (eVec ⟨2, by omega⟩) = eVec ⟨3, by omega⟩ := by
        funext c; rcases c with ⟨cv, hcv⟩; match cv, hcv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
            KField.one_mul, fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero]
      rw [hq12, hmv ⟨3, by omega⟩]
      match rv, hrv with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [mat2Mul, phiMat, fmul_one, fmul_zero, fmul_neg, fneg_mul_neg, KField.zero_add, fadd_zero]
    | 3, _ =>
      have hq13 : qMul (eVec (F := F) ⟨1, by omega⟩) (eVec ⟨3, by omega⟩) = fun c => if c.val = 2 then KField.neg KField.one else KField.zero := by
        funext c; rcases c with ⟨cv, hcv⟩; match cv, hcv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
            KField.one_mul, fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero]
      rw [hq13]
      match rv, hrv with
      | 0, _ | 3, _ =>
        simp only [mat2Mul, matVec4, fdot, fsum, phiMat, Fin.succ_mk, Nat.reduceEqDiff, ite_true, ite_false,
          fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero, fmul_neg, fneg_mul, fneg_mul_neg,
          KField.mul_comm y x, fadd_right_neg, KField.add_left_neg]
      | 1, _ =>
        simp only [mat2Mul, matVec4, fdot, fsum, phiMat, Fin.succ_mk, Nat.reduceEqDiff, ite_true, ite_false,
          fmul_zero, fneg_zero, KField.zero_add, fadd_zero, fmul_neg, fneg_mul, fneg_mul_neg, fneg_neg,
          KField.one_mul, fmul_one, hnx2_ny2]
      | 2, _ =>
        simp only [mat2Mul, matVec4, fdot, fsum, phiMat, Fin.succ_mk, Nat.reduceEqDiff, ite_true, ite_false,
          fmul_zero, fneg_zero, KField.zero_add, fadd_zero, fmul_neg, fneg_mul, fneg_mul_neg, fneg_neg,
          KField.one_mul, hxx_yy, hyx_xy]
  | 2, _ =>
    match qv, hqv with
    | 0, _ =>
      have hq20 : qMul (eVec (F := F) ⟨2, by omega⟩) (eVec ⟨0, by omega⟩) = eVec ⟨2, by omega⟩ := by
        funext c; rcases c with ⟨cv, hcv⟩; match cv, hcv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
            KField.one_mul, fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero]
      rw [hq20, hmv ⟨2, by omega⟩]
      match rv, hrv with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [mat2Mul, phiMat, fmul_one, fmul_zero, KField.zero_add, fadd_zero]
    | 1, _ =>
      have hq21 : qMul (eVec (F := F) ⟨2, by omega⟩) (eVec ⟨1, by omega⟩) = fun c => if c.val = 3 then KField.neg KField.one else KField.zero := by
        funext c; rcases c with ⟨cv, hcv⟩; match cv, hcv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
            KField.one_mul, fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero]
      rw [hq21]
      match rv, hrv with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [mat2Mul, matVec4, fdot, fsum, phiMat, Fin.succ_mk, Nat.reduceEqDiff, ite_true, ite_false,
          KField.one_mul, fmul_one, fzero_mul, fmul_zero, fmul_neg, fneg_mul, fneg_mul_neg, fneg_neg, fneg_zero,
          KField.zero_add, fadd_zero]
    | 2, _ =>
      have hq22 : qMul (eVec (F := F) ⟨2, by omega⟩) (eVec ⟨2, by omega⟩) = fun c => if c.val = 0 then KField.neg KField.one else KField.zero := by
        funext c; rcases c with ⟨cv, hcv⟩; match cv, hcv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
            KField.one_mul, fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero]
      rw [hq22]
      match rv, hrv with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [mat2Mul, matVec4, fdot, fsum, phiMat, Fin.succ_mk, Nat.reduceEqDiff, ite_true, ite_false,
          KField.one_mul, fmul_one, fzero_mul, fmul_zero, fmul_neg, fneg_mul, fneg_zero, KField.zero_add, fadd_zero]
    | 3, _ =>
      have hq23 : qMul (eVec (F := F) ⟨2, by omega⟩) (eVec ⟨3, by omega⟩) = eVec ⟨1, by omega⟩ := by
        funext c; rcases c with ⟨cv, hcv⟩; match cv, hcv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
            KField.one_mul, fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero]
      rw [hq23, hmv ⟨1, by omega⟩]
      match rv, hrv with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [mat2Mul, phiMat, KField.one_mul, fzero_mul, fneg_mul, fneg_mul_neg, fneg_neg, fneg_zero, KField.zero_add, fadd_zero]
  | 3, _ =>
    match qv, hqv with
    | 0, _ =>
      have hq30 : qMul (eVec (F := F) ⟨3, by omega⟩) (eVec ⟨0, by omega⟩) = eVec ⟨3, by omega⟩ := by
        funext c; rcases c with ⟨cv, hcv⟩; match cv, hcv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
            KField.one_mul, fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero]
      rw [hq30, hmv ⟨3, by omega⟩]
      match rv, hrv with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [mat2Mul, phiMat, fmul_one, fmul_zero, KField.zero_add, fadd_zero]
    | 1, _ =>
      have hq31 : qMul (eVec (F := F) ⟨3, by omega⟩) (eVec ⟨1, by omega⟩) = eVec ⟨2, by omega⟩ := by
        funext c; rcases c with ⟨cv, hcv⟩; match cv, hcv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
            KField.one_mul, fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero]
      rw [hq31, hmv ⟨2, by omega⟩]
      match rv, hrv with
      | 0, _ | 3, _ =>
        simp only [mat2Mul, phiMat, fmul_neg, fneg_mul, fneg_mul_neg, KField.mul_comm y x,
          fadd_right_neg, KField.add_left_neg]
      | 1, _ =>
        simp only [mat2Mul, phiMat, fmul_neg, fneg_mul, fneg_mul_neg, fneg_neg, hxx_yy, hyx_xy]
      | 2, _ =>
        simp only [mat2Mul, phiMat, fmul_neg, fneg_mul, hnx2_ny2]
    | 2, _ =>
      have hq32 : qMul (eVec (F := F) ⟨3, by omega⟩) (eVec ⟨2, by omega⟩) = fun c => if c.val = 1 then KField.neg KField.one else KField.zero := by
        funext c; rcases c with ⟨cv, hcv⟩; match cv, hcv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
            KField.one_mul, fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero]
      rw [hq32]
      match rv, hrv with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [mat2Mul, matVec4, fdot, fsum, phiMat, Fin.succ_mk, Nat.reduceEqDiff, ite_true, ite_false,
          KField.one_mul, fmul_one, fzero_mul, fmul_zero, fmul_neg, fneg_mul, fneg_mul_neg, fneg_neg, fneg_zero,
          KField.zero_add, fadd_zero]
    | 3, _ =>
      have hq33 : qMul (eVec (F := F) ⟨3, by omega⟩) (eVec ⟨3, by omega⟩) = fun c => if c.val = 0 then KField.neg KField.one else KField.zero := by
        funext c; rcases c with ⟨cv, hcv⟩; match cv, hcv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
            KField.one_mul, fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero]
      rw [hq33]
      match rv, hrv with
      | 0, _ | 3, _ =>
        simp only [mat2Mul, matVec4, fdot, fsum, phiMat, Fin.succ_mk, Nat.reduceEqDiff, ite_true, ite_false,
          KField.one_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero, fneg_mul_neg, hxx_yy, hyx_xy]
      | 1, _ | 2, _ =>
        simp only [mat2Mul, matVec4, fdot, fsum, phiMat, Fin.succ_mk, Nat.reduceEqDiff, ite_true, ite_false,
          fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero, fmul_neg, fneg_mul, KField.mul_comm y x,
          fadd_right_neg, KField.add_left_neg]

/-- EXPLICIT SPLIT ALGEBRA ISOMORPHISM `H_F ~= M_2(F)` WHENEVER `2 != 0` AND `x^2 + y^2 + 1 = 0`:
    `phiInv (mat2Mul (phi A) (phi B)) = qMul A B`! -/
theorem quat_iso_mat2_of_sq_sum_neg_one (x y : F)
    (h2 : KField.add (KField.one : F) KField.one ≠ KField.zero)
    (hxy : KField.add (KField.add (KField.mul x x) (KField.mul y y)) KField.one = KField.zero) :
    let inv2 := KField.inv (KField.add KField.one KField.one)
    forall (A B : Fin 4 -> F) (c : Fin 4),
      matVec4 (phiInvMat x y inv2) (mat2Mul (matVec4 (phiMat x y) A) (matVec4 (phiMat x y) B)) c =
      qMul A B c := by
  intro inv2 A B c
  have h2inv : KField.mul (KField.add KField.one KField.one) inv2 = KField.one := KField.mul_inv_cancel _ h2
  have hhalf : KField.add inv2 inv2 = KField.one := add_inv2_self h2inv
  have hxy_neg : KField.add (KField.mul x x) (KField.mul y y) = KField.neg KField.one := by
    have h1 : KField.add KField.one (KField.add (KField.mul x x) (KField.mul y y)) = KField.zero := by
      rw [KField.add_comm]; exact hxy
    exact (fneg_eq_of_add_eq_zero h1).symm
  have hphi_mul : forall (p q : Fin 4),
      mat2Mul (matVec4 (phiMat x y) (eVec p)) (matVec4 (phiMat x y) (eVec q)) =
      matVec4 (phiMat x y) (qMul (eVec p) (eVec q)) := phiMat_mul_basis x y hxy
  -- Left-inverse property: phiInv (phi v) = v!
  have hinv : forall (v : Fin 4 -> F) (r : Fin 4),
      matVec4 (phiInvMat x y inv2) (matVec4 (phiMat x y) v) r = v r := by
    intro v r
    have hbasis : forall (k : Fin 4), matVec4 (phiInvMat x y inv2) (matVec4 (phiMat x y) (eVec k)) r = eVec k r := by
      intro k
      have hmv : matVec4 (phiMat x y) (eVec k) = fun i => phiMat x y i k := by
        funext i; exact fdot_eVec_right (phiMat x y i) k
      rw [hmv]
      rcases k with ⟨kv, hkv⟩; rcases r with ⟨rv, hrv⟩
      have hxx_yy : KField.add (KField.mul x x) (KField.mul y y) = KField.neg KField.one := hxy_neg
      have hnx2_ny2 : KField.add (KField.neg (KField.mul x x)) (KField.neg (KField.mul y y)) = KField.one := by
        rw [← fneg_add, hxx_yy, fneg_neg]
      have h2inv_xy : KField.add (KField.mul (KField.mul inv2 (KField.neg x)) x)
                                 (KField.add (KField.mul (KField.mul inv2 (KField.neg y)) y)
                                 (KField.add (KField.mul (KField.mul inv2 (KField.neg y)) y)
                                             (KField.mul (KField.mul inv2 x) (KField.neg x)))) = KField.one := by
        have h1 : KField.mul (KField.mul inv2 (KField.neg x)) x = KField.mul inv2 (KField.neg (KField.mul x x)) := by
          rw [KField.mul_assoc, fneg_mul]
        have h2' : KField.mul (KField.mul inv2 (KField.neg y)) y = KField.mul inv2 (KField.neg (KField.mul y y)) := by
          rw [KField.mul_assoc, fneg_mul]
        have h3 : KField.mul (KField.mul inv2 x) (KField.neg x) = KField.mul inv2 (KField.neg (KField.mul x x)) := by
          rw [KField.mul_assoc, fmul_neg]
        rw [h1, h2', h3, ← KField.left_distrib, ← KField.left_distrib, ← KField.left_distrib]
        let a := KField.neg (KField.mul x x); let b := KField.neg (KField.mul y y)
        change KField.mul inv2 (KField.add a (KField.add b (KField.add b a))) = KField.one
        rw [← KField.add_assoc a b, hnx2_ny2, KField.add_comm b a, hnx2_ny2, KField.left_distrib, fmul_one, hhalf]
      have h2inv_yx : KField.add (KField.mul (KField.mul inv2 (KField.neg y)) y)
                                 (KField.add (KField.mul (KField.mul inv2 x) (KField.neg x))
                                 (KField.add (KField.mul (KField.mul inv2 x) (KField.neg x))
                                             (KField.mul (KField.mul inv2 y) (KField.neg y)))) = KField.one := by
        have h1 : KField.mul (KField.mul inv2 (KField.neg y)) y = KField.mul inv2 (KField.neg (KField.mul y y)) := by
          rw [KField.mul_assoc, fneg_mul]
        have h2' : KField.mul (KField.mul inv2 x) (KField.neg x) = KField.mul inv2 (KField.neg (KField.mul x x)) := by
          rw [KField.mul_assoc, fmul_neg]
        have h3 : KField.mul (KField.mul inv2 y) (KField.neg y) = KField.mul inv2 (KField.neg (KField.mul y y)) := by
          rw [KField.mul_assoc, fmul_neg]
        rw [h1, h2', h3, ← KField.left_distrib, ← KField.left_distrib, ← KField.left_distrib]
        let a := KField.neg (KField.mul x x); let b := KField.neg (KField.mul y y)
        change KField.mul inv2 (KField.add b (KField.add a (KField.add a b))) = KField.one
        rw [← KField.add_assoc b a, KField.add_comm b a, hnx2_ny2, KField.left_distrib, fmul_one, hhalf]
      match kv, hkv, rv, hrv with
      | 0, _, 0, _ | 2, _, 2, _ =>
        simp only [matVec4, fdot, fsum, phiInvMat, phiMat, eVec, Fin.succ_mk,
          Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
          KField.one_mul, fmul_one, fzero_mul, fmul_zero, KField.zero_add, fadd_zero,
          fmul_neg, fneg_mul, fneg_neg, hhalf]
      | 1, _, 1, _ =>
        simp only [matVec4, fdot, fsum, phiInvMat, phiMat, eVec, Fin.succ_mk,
          Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
          KField.one_mul, fmul_one, fzero_mul, fmul_zero, KField.zero_add, fadd_zero, h2inv_xy]
      | 3, _, 3, _ =>
        simp only [matVec4, fdot, fsum, phiInvMat, phiMat, eVec, Fin.succ_mk,
          Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
          KField.one_mul, fmul_one, fzero_mul, fmul_zero, KField.zero_add, fadd_zero, h2inv_yx]
      | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
      | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
      | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
        simp only [matVec4, fdot, fsum, phiInvMat, phiMat, eVec, Fin.succ_mk,
          Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
          KField.one_mul, fmul_one, fzero_mul, fmul_zero, fneg_zero, KField.zero_add, fadd_zero,
          fmul_neg, fneg_mul, fneg_mul_neg, fneg_neg, KField.mul_assoc, KField.mul_comm y x,
          fadd_right_neg, KField.add_left_neg]
        -- Remaining 2-pair cancellations of form `a + (-a) + (b + (-b))` or `(-a) + a`
        try rw [KField.add_assoc, fadd_right_neg, fadd_zero]
        try rw [← KField.add_assoc, KField.add_left_neg, KField.zero_add]
        try rw [KField.add_comm (KField.neg _), fadd_right_neg]
        try (rw [← KField.add_assoc, KField.add_comm (KField.mul inv2 (KField.mul x y)),
                 KField.add_assoc, KField.add_left_neg, fadd_zero, fadd_right_neg])
        try (rw [← KField.add_assoc, KField.add_comm (KField.neg (KField.mul inv2 (KField.mul x y))),
                 KField.add_assoc, fadd_right_neg, fadd_zero, KField.add_left_neg])
    -- Expand v = sum_k v k * eVec k by linearity of matVec4!
    have hcomp : matVec4 (phiInvMat x y inv2) (matVec4 (phiMat x y) v) r =
        fsum (fun k : Fin 4 => KField.mul (v k) (matVec4 (phiInvMat x y inv2) (matVec4 (phiMat x y) (eVec k)) r)) := by
      unfold matVec4
      have h1 : fdot (phiInvMat x y inv2 r) (fun i => fdot (phiMat x y i) v) =
                fsum (fun i : Fin 4 => fsum (fun k : Fin 4 => KField.mul (v k) (KField.mul (phiInvMat x y inv2 r i) (phiMat x y i k)))) := by
        unfold fdot; apply fsum_congr; intro i; rw [fsum_mul_left]; apply fsum_congr; intro k
        rw [KField.mul_comm (phiMat x y i k) (v k), ← KField.mul_assoc, KField.mul_comm (phiInvMat x y inv2 r i) (v k), KField.mul_assoc]
      rw [h1, fsum_comm]; apply fsum_congr; intro k
      unfold fdot; rw [fsum_mul_left]; apply fsum_congr; intro i
      show KField.mul (v k) (KField.mul (phiInvMat x y inv2 r i) (phiMat x y i k)) =
           KField.mul (v k) (KField.mul (phiInvMat x y inv2 r i) (fdot (phiMat x y i) (eVec k)))
      rw [fdot_eVec_right]
    rw [hcomp]; rw [fsum_single r]
    · rw [hbasis r]; simp only [eVec, ite_true, fmul_one]
    · intro k hk; rw [hbasis k]; have hk' : r ≠ k := hk.symm; simp only [eVec, hk', ite_false, fmul_zero]
  -- Now prove phi(A) * phi(B) = phi(qMul A B) by bilinearity from hphi_mul!
  have hhom : forall (i : Fin 4),
      mat2Mul (matVec4 (phiMat x y) A) (matVec4 (phiMat x y) B) i =
      matVec4 (phiMat x y) (qMul A B) i := by
    intro i
    -- Expand both sides as double sums over (p, q : Fin 4) using linearity!
    have hL : mat2Mul (matVec4 (phiMat x y) A) (matVec4 (phiMat x y) B) i =
        fsum (fun p : Fin 4 => fsum (fun q : Fin 4 =>
          KField.mul (KField.mul (A p) (B q))
            (mat2Mul (matVec4 (phiMat x y) (eVec p)) (matVec4 (phiMat x y) (eVec q)) i))) := by
      have hmv : forall (u : Fin 4 -> F) (j : Fin 4),
          matVec4 (phiMat x y) u j = fsum (fun p : Fin 4 => KField.mul (u p) (matVec4 (phiMat x y) (eVec p) j)) := by
        intro u j
        show fsum (fun p : Fin 4 => KField.mul (phiMat x y j p) (u p)) =
             fsum (fun p : Fin 4 => KField.mul (u p) (fdot (phiMat x y j) (eVec p)))
        apply fsum_congr; intro p; rw [fdot_eVec_right, KField.mul_comm]
      have hbil : forall (j1 j2 : Fin 4),
          KField.mul (matVec4 (phiMat x y) A j1) (matVec4 (phiMat x y) B j2) =
          fsum (fun p : Fin 4 => fsum (fun q : Fin 4 =>
            KField.mul (KField.mul (A p) (B q))
              (KField.mul (matVec4 (phiMat x y) (eVec p) j1) (matVec4 (phiMat x y) (eVec q) j2)))) := by
        intro j1 j2; rw [hmv A j1, hmv B j2, fsum_mul_right]
        apply fsum_congr; intro p; rw [fsum_mul_left]; apply fsum_congr; intro q
        rw [KField.mul_assoc, ← KField.mul_assoc (matVec4 _ _ j1), KField.mul_comm (matVec4 _ _ j1) (B q),
            KField.mul_assoc (B q), ← KField.mul_assoc]
      rcases i with ⟨iv, hiv⟩
      match iv, hiv with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [mat2Mul, hbil, ← fsum_add]
        apply fsum_congr; intro p; apply fsum_congr; intro q
        rw [← KField.left_distrib]
    have hR : matVec4 (phiMat x y) (qMul A B) i =
        fsum (fun p : Fin 4 => fsum (fun q : Fin 4 =>
          KField.mul (KField.mul (A p) (B q))
            (matVec4 (phiMat x y) (qMul (eVec p) (eVec q)) i))) := by
      unfold matVec4 fdot
      have hq : forall j : Fin 4,
          qMul A B j = fsum (fun p : Fin 4 => fsum (fun q : Fin 4 =>
            KField.mul (KField.mul (A p) (B q)) (qMul (eVec p) (eVec q) j))) := by
        intro j; rw [qMul_eq_fsum]
        apply fsum_congr; intro p; apply fsum_congr; intro q
        rw [qMul_eq_fsum, fsum_single p]
        · rw [fsum_single q]
          · simp only [eVec, ite_true, KField.one_mul, fmul_one, KField.mul_comm]
          · intro q' hq'; simp only [eVec, hq', ite_false, fmul_zero]
        · intro p' hp'; rw [← fsum_zero 4]; apply fsum_congr; intro q'
          simp only [eVec, hp', ite_false, fzero_mul, fmul_zero]
      have h1 : fsum (fun j : Fin 4 => KField.mul (phiMat x y i j) (qMul A B j)) =
                fsum (fun j : Fin 4 => fsum (fun p : Fin 4 => fsum (fun q : Fin 4 =>
                  KField.mul (KField.mul (A p) (B q)) (KField.mul (phiMat x y i j) (qMul (eVec p) (eVec q) j))))) := by
        apply fsum_congr; intro j; rw [hq j, fsum_mul_left]; apply fsum_congr; intro p
        rw [fsum_mul_left]; apply fsum_congr; intro q
        rw [← KField.mul_assoc, KField.mul_comm (phiMat x y i j), KField.mul_assoc]
      rw [h1, fsum_comm]; apply fsum_congr; intro p
      rw [fsum_comm]; apply fsum_congr; intro q
      rw [fsum_mul_left]
    rw [hL, hR]; apply fsum_congr; intro p; apply fsum_congr; intro q
    rw [hphi_mul p q]
  have hhom_fun : mat2Mul (matVec4 (phiMat x y) A) (matVec4 (phiMat x y) B) =
                  matVec4 (phiMat x y) (qMul A B) := funext hhom
  rw [hhom_fun, hinv (qMul A B) c]

/-- RANK-7 SPLIT COLLAPSE THEOREM FOR HAMILTON QUATERNIONS `H_F`:
    Whenever `2 != 0` and `exists x y : F, x^2 + y^2 + 1 = 0`, `H_F` has an explicit
    rank-7 bilinear scheme (lifted from Strassen's `<2,2,2>:7` via `H_F ~= M_2(F)`)! -/
def quat_rank7_of_split (x y : F)
    (h2 : KField.add (KField.one : F) KField.one ≠ KField.zero)
    (hxy : KField.add (KField.add (KField.mul x x) (KField.mul y y)) KField.one = KField.zero) :
    QuatScheme F 7 :=
  let inv2 := KField.inv (KField.add KField.one KField.one)
  { u := fun r a => fsum (fun i : Fin 4 => KField.mul (intCastF (strassenU r i)) (phiMat x y i a))
    v := fun r b => fsum (fun j : Fin 4 => KField.mul (intCastF (strassenV r j)) (phiMat x y j b))
    w := fun r c => fsum (fun k : Fin 4 => KField.mul (phiInvMat x y inv2 c k) (intCastF (strassenW r k)))
    valid := fun A B c => by
      have hu : forall r : Fin 7,
          fdot (fun a => fsum (fun i : Fin 4 => KField.mul (intCastF (strassenU r i)) (phiMat x y i a))) A =
          fdot (fun i => intCastF (strassenU r i)) (matVec4 (phiMat x y) A) := by
        intro r; unfold fdot matVec4
        have h1 : fsum (fun a : Fin 4 => KField.mul (fsum (fun i : Fin 4 => KField.mul (intCastF (strassenU r i)) (phiMat x y i a))) (A a)) =
                  fsum (fun a : Fin 4 => fsum (fun i : Fin 4 => KField.mul (intCastF (strassenU r i)) (KField.mul (phiMat x y i a) (A a)))) := by
          apply fsum_congr; intro a; rw [fsum_mul_right]; apply fsum_congr; intro i; rw [KField.mul_assoc]
        rw [h1, fsum_comm]; apply fsum_congr; intro i; rw [← fsum_mul_left]; rfl
      have hv : forall r : Fin 7,
          fdot (fun b => fsum (fun j : Fin 4 => KField.mul (intCastF (strassenV r j)) (phiMat x y j b))) B =
          fdot (fun j => intCastF (strassenV r j)) (matVec4 (phiMat x y) B) := by
        intro r; unfold fdot matVec4
        have h1 : fsum (fun b : Fin 4 => KField.mul (fsum (fun j : Fin 4 => KField.mul (intCastF (strassenV r j)) (phiMat x y j b))) (B b)) =
                  fsum (fun b : Fin 4 => fsum (fun j : Fin 4 => KField.mul (intCastF (strassenV r j)) (KField.mul (phiMat x y j b) (B b)))) := by
          apply fsum_congr; intro b; rw [fsum_mul_right]; apply fsum_congr; intro j; rw [KField.mul_assoc]
        rw [h1, fsum_comm]; apply fsum_congr; intro j; rw [← fsum_mul_left]; rfl
      have hw : fsum (fun r : Fin 7 =>
          KField.mul (KField.mul (fdot (fun i => intCastF (strassenU r i)) (matVec4 (phiMat x y) A))
                                 (fdot (fun j => intCastF (strassenV r j)) (matVec4 (phiMat x y) B)))
                     (fsum (fun k : Fin 4 => KField.mul (phiInvMat x y inv2 c k) (intCastF (strassenW r k))))) =
          matVec4 (phiInvMat x y inv2) (mat2Mul (matVec4 (phiMat x y) A) (matVec4 (phiMat x y) B)) c := by
        have h1 : fsum (fun r : Fin 7 =>
            KField.mul (KField.mul (fdot (fun i => intCastF (strassenU r i)) (matVec4 (phiMat x y) A))
                                   (fdot (fun j => intCastF (strassenV r j)) (matVec4 (phiMat x y) B)))
                       (fsum (fun k : Fin 4 => KField.mul (phiInvMat x y inv2 c k) (intCastF (strassenW r k))))) =
            fsum (fun r : Fin 7 => fsum (fun k : Fin 4 =>
              KField.mul (phiInvMat x y inv2 c k)
                (KField.mul (KField.mul (fdot (fun i => intCastF (strassenU r i)) (matVec4 (phiMat x y) A))
                                        (fdot (fun j => intCastF (strassenV r j)) (matVec4 (phiMat x y) B)))
                            (intCastF (strassenW r k))))) := by
          apply fsum_congr; intro r; rw [fsum_mul_left]; apply fsum_congr; intro k
          rw [← KField.mul_assoc, KField.mul_comm _ (phiInvMat x y inv2 c k), KField.mul_assoc]
        rw [h1, fsum_comm]
        change fsum (fun k : Fin 4 => fsum (fun r : Fin 7 =>
            KField.mul (phiInvMat x y inv2 c k)
              (KField.mul (KField.mul (fdot (fun i => intCastF (strassenU r i)) (matVec4 (phiMat x y) A))
                                      (fdot (fun j => intCastF (strassenV r j)) (matVec4 (phiMat x y) B)))
                          (intCastF (strassenW r k))))) =
          fsum (fun k : Fin 4 => KField.mul (phiInvMat x y inv2 c k)
            (mat2Mul (matVec4 (phiMat x y) A) (matVec4 (phiMat x y) B) k))
        apply fsum_congr; intro k
        rw [← fsum_mul_left, strassen_mat2_eq]
      have hlhs : fsum (fun r : Fin 7 =>
          KField.mul (KField.mul (fdot (fun a => fsum (fun i : Fin 4 => KField.mul (intCastF (strassenU r i)) (phiMat x y i a))) A)
                                 (fdot (fun b => fsum (fun j : Fin 4 => KField.mul (intCastF (strassenV r j)) (phiMat x y j b))) B))
                     (fsum (fun k : Fin 4 => KField.mul (phiInvMat x y inv2 c k) (intCastF (strassenW r k))))) =
          fsum (fun r : Fin 7 =>
            KField.mul (KField.mul (fdot (fun i => intCastF (strassenU r i)) (matVec4 (phiMat x y) A))
                                   (fdot (fun j => intCastF (strassenV r j)) (matVec4 (phiMat x y) B)))
                       (fsum (fun k : Fin 4 => KField.mul (phiInvMat x y inv2 c k) (intCastF (strassenW r k))))) :=
        fsum_congr (fun r => by rw [hu r, hv r])
      rw [hlhs, hw, quat_iso_mat2_of_sq_sum_neg_one x y h2 hxy A B c] }

/-! ## Section 4: De Groote's Universal Lower Bound `R_F(H_F) >= 8` Over Every 4-Square-Positive Field `F` -/

/-- The 4-square positivity condition: `a^2 + b^2 + c^2 + d^2 = 0 -> a = b = c = d = 0`.
    Holds for `Q`, `R`, and EVERY formally real / ordered field! -/
def FourSqPos (F : Type) [KField F] : Prop :=
  forall a b c d : F,
    KField.add (KField.add (KField.add (KField.mul a a) (KField.mul b b)) (KField.mul c c)) (KField.mul d d) = KField.zero ->
    a = KField.zero ∧ b = KField.zero ∧ c = KField.zero ∧ d = KField.zero

theorem two_ne_zero_of_four_sq (hfs : FourSqPos F) :
    KField.add (KField.one : F) KField.one ≠ KField.zero := by
  intro h2
  have h := hfs KField.one KField.one KField.zero KField.zero (by
    simp only [KField.one_mul, fmul_zero, fadd_zero]; exact h2)
  exact fone_ne_zero h.1

/-- Norm `N(q) = q0^2 + q1^2 + q2^2 + q3^2` and conjugate `qConj(q) = (q0, -q1, -q2, -q3)`. -/
def qNorm (q : Fin 4 -> F) : F :=
  KField.add (KField.add (KField.add (KField.mul (q ⟨0, by omega⟩) (q ⟨0, by omega⟩))
                                     (KField.mul (q ⟨1, by omega⟩) (q ⟨1, by omega⟩)))
                         (KField.mul (q ⟨2, by omega⟩) (q ⟨2, by omega⟩)))
             (KField.mul (q ⟨3, by omega⟩) (q ⟨3, by omega⟩))

def qConj (q : Fin 4 -> F) : Fin 4 -> F := fun i =>
  if i.val = 0 then q i else KField.neg (q i)

def qScale (s : F) (q : Fin 4 -> F) : Fin 4 -> F := fun i => KField.mul s (q i)

def qAdd (p q : Fin 4 -> F) : Fin 4 -> F := fun i => KField.add (p i) (q i)

theorem qNorm_ne_zero_of_ne_zero (hfs : FourSqPos F) {q : Fin 4 -> F} (hq : exists i, q i ≠ KField.zero) :
    qNorm q ≠ KField.zero := by
  intro hz
  rcases hfs (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) (q ⟨2, by omega⟩) (q ⟨3, by omega⟩) hz with ⟨h0, h1, h2, h3⟩
  rcases hq with ⟨⟨iv, hiv⟩, hi⟩
  match iv, hiv with
  | 0, _ => exact hi h0
  | 1, _ => exact hi h1
  | 2, _ => exact hi h2
  | 3, _ => exact hi h3

/-- `qMul (qConj q) q = qNorm q * 1` (and `qMul q (qConj q) = qNorm q * 1`). -/
theorem qMul_conj_left (q : Fin 4 -> F) (c : Fin 4) :
    qMul (qConj q) q c = if c.val = 0 then qNorm q else KField.zero := by
  rcases c with ⟨cv, hcv⟩
  match cv, hcv with
  | 0, _ =>
    simp only [qMul, qConj, qNorm, fsub, ite_true, ite_false, Nat.reduceEqDiff, fneg_mul, fneg_neg]
  | 1, _ =>
    simp only [qMul, qConj, fsub, ite_true, ite_false, Nat.reduceEqDiff, fneg_mul, fneg_neg]
    rw [KField.mul_comm (q ⟨1, _⟩) (q ⟨0, _⟩), fadd_right_neg, KField.zero_add,
        KField.mul_comm (q ⟨3, _⟩) (q ⟨2, _⟩), KField.add_left_neg]
  | 2, _ =>
    simp only [qMul, qConj, fsub, ite_true, ite_false, Nat.reduceEqDiff, fneg_mul, fneg_neg]
    let a := KField.mul (q ⟨0, by omega⟩) (q ⟨2, by omega⟩)
    let b := KField.mul (q ⟨1, by omega⟩) (q ⟨3, by omega⟩)
    rw [KField.mul_comm (q ⟨2, _⟩) (q ⟨0, _⟩), KField.mul_comm (q ⟨3, _⟩) (q ⟨1, _⟩)]
    change KField.add (KField.add (KField.add a b) (KField.neg a)) (KField.neg b) = KField.zero
    rw [KField.add_comm a b, KField.add_assoc b a, fadd_right_neg, fadd_zero, fadd_right_neg]
  | 3, _ =>
    simp only [qMul, qConj, fsub, ite_true, ite_false, Nat.reduceEqDiff, fneg_mul, fneg_neg]
    let a := KField.mul (q ⟨0, by omega⟩) (q ⟨3, by omega⟩)
    let b := KField.mul (q ⟨1, by omega⟩) (q ⟨2, by omega⟩)
    rw [KField.mul_comm (q ⟨2, _⟩) (q ⟨1, _⟩), KField.mul_comm (q ⟨3, _⟩) (q ⟨0, _⟩)]
    change KField.add (KField.add (KField.add a (KField.neg b)) b) (KField.neg a) = KField.zero
    rw [KField.add_assoc a (KField.neg b) b, KField.add_left_neg, fadd_zero, fadd_right_neg]

/-- Quaternion multiplication is associative: `qMul (qMul A B) C = qMul A (qMul B C)`. -/
theorem qMul_assoc (A B C : Fin 4 -> F) (c : Fin 4) :
    qMul (qMul A B) C c = qMul A (qMul B C) c := by
  have hZ : forall x y z c : Fin 4,
      isum (fun t : Fin 4 => qDelta x y t * qDelta t z c) =
      isum (fun t : Fin 4 => qDelta x t c * qDelta y z t) := by decide
  -- Expand both sides as triple sums over (x, y, z) using qMul_eq_fsum!
  have hL : qMul (qMul A B) C c =
      fsum (fun x : Fin 4 => fsum (fun y : Fin 4 => fsum (fun z : Fin 4 =>
        KField.mul (intCastF (isum (fun t : Fin 4 => qDelta x y t * qDelta t z c)))
                   (KField.mul (KField.mul (A x) (B y)) (C z))))) := by
    rw [qMul_eq_fsum]
    have h1 : fsum (fun t : Fin 4 => fsum (fun z : Fin 4 =>
        KField.mul (intCastF (qDelta t z c)) (KField.mul (qMul A B t) (C z)))) =
        fsum (fun t : Fin 4 => fsum (fun z : Fin 4 => fsum (fun x : Fin 4 => fsum (fun y : Fin 4 =>
          KField.mul (KField.mul (intCastF (qDelta x y t)) (intCastF (qDelta t z c)))
                     (KField.mul (KField.mul (A x) (B y)) (C z)))))) := by
      apply fsum_congr; intro t; apply fsum_congr; intro z
      rw [qMul_eq_fsum, fsum_mul_right, fsum_mul_left]; apply fsum_congr; intro x
      rw [fsum_mul_right, fsum_mul_left]; apply fsum_congr; intro y
      let d1 : F := intCastF (qDelta x y t); let d2 : F := intCastF (qDelta t z c)
      let ax := A x; let by_ := B y; let cz := C z
      change KField.mul d2 (KField.mul (KField.mul d1 (KField.mul ax by_)) cz) =
             KField.mul (KField.mul d1 d2) (KField.mul (KField.mul ax by_) cz)
      rw [KField.mul_assoc d1, ← KField.mul_assoc d2, KField.mul_comm d2 d1]
    rw [h1]
    conv => lhs; arg 1; ext t; rw [fsum_comm]
    rw [fsum_comm]
    apply fsum_congr; intro x
    conv => lhs; arg 1; ext t; rw [fsum_comm]
    rw [fsum_comm]
    apply fsum_congr; intro y
    rw [fsum_comm]
    apply fsum_congr; intro z
    rw [intCastF_isum, fsum_mul_right]
    apply fsum_congr; intro t; rw [intCastF_mul]
  have hR : qMul A (qMul B C) c =
      fsum (fun x : Fin 4 => fsum (fun y : Fin 4 => fsum (fun z : Fin 4 =>
        KField.mul (intCastF (isum (fun t : Fin 4 => qDelta x t c * qDelta y z t)))
                   (KField.mul (KField.mul (A x) (B y)) (C z))))) := by
    rw [qMul_eq_fsum]
    apply fsum_congr; intro x
    have h1 : fsum (fun t : Fin 4 => KField.mul (intCastF (qDelta x t c)) (KField.mul (A x) (qMul B C t))) =
        fsum (fun t : Fin 4 => fsum (fun y : Fin 4 => fsum (fun z : Fin 4 =>
          KField.mul (KField.mul (intCastF (qDelta x t c)) (intCastF (qDelta y z t)))
                     (KField.mul (KField.mul (A x) (B y)) (C z))))) := by
      apply fsum_congr; intro t
      rw [qMul_eq_fsum, fsum_mul_left, fsum_mul_left]; apply fsum_congr; intro y
      rw [fsum_mul_left, fsum_mul_left]; apply fsum_congr; intro z
      let d1 : F := intCastF (qDelta x t c); let d2 : F := intCastF (qDelta y z t)
      let ax := A x; let by_ := B y; let cz := C z
      change KField.mul d1 (KField.mul ax (KField.mul d2 (KField.mul by_ cz))) =
             KField.mul (KField.mul d1 d2) (KField.mul (KField.mul ax by_) cz)
      rw [← KField.mul_assoc ax d2, KField.mul_comm ax d2, KField.mul_assoc d2 ax,
          ← KField.mul_assoc d1 d2, ← KField.mul_assoc ax by_ cz]
    rw [h1, fsum_comm]
    apply fsum_congr; intro y
    rw [fsum_comm]
    apply fsum_congr; intro z
    rw [intCastF_isum, fsum_mul_right]
    apply fsum_congr; intro t; rw [intCastF_mul]
  rw [hL, hR]; apply fsum_congr; intro x; apply fsum_congr; intro y; apply fsum_congr; intro z
  rw [hZ x y z c]

theorem qMul_one_left (B : Fin 4 -> F) (c : Fin 4) : qMul (eVec ⟨0, by omega⟩) B c = B c := by
  rcases c with ⟨cv, hcv⟩
  match cv, hcv with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
      KField.one_mul, fzero_mul, fneg_zero, KField.zero_add, fadd_zero]

theorem qMul_scale_left (s : F) (A B : Fin 4 -> F) (c : Fin 4) :
    qMul (qScale s A) B c = KField.mul s (qMul A B c) := by
  rw [qMul_eq_fsum, qMul_eq_fsum, fsum_mul_left]; apply fsum_congr; intro x
  rw [fsum_mul_left]; apply fsum_congr; intro y
  simp only [qScale]
  rw [← KField.mul_assoc s, KField.mul_comm s (intCastF _), KField.mul_assoc, KField.mul_assoc]

theorem qMul_add_left (A1 A2 B : Fin 4 -> F) (c : Fin 4) :
    qMul (qAdd A1 A2) B c = KField.add (qMul A1 B c) (qMul A2 B c) := by
  rw [qMul_eq_fsum, qMul_eq_fsum, qMul_eq_fsum, ← fsum_add]; apply fsum_congr; intro x
  rw [← fsum_add]; apply fsum_congr; intro y
  simp only [qAdd, fright_distrib, KField.left_distrib]

theorem qMul_inv_left (hfs : FourSqPos F) {a : Fin 4 -> F} (ha : exists i, a i ≠ KField.zero)
    (B : Fin 4 -> F) (c : Fin 4) :
    qMul (qScale (KField.inv (qNorm a)) (qConj a)) (qMul a B) c = B c := by
  rw [← qMul_assoc]
  have h1 : qMul (qScale (KField.inv (qNorm a)) (qConj a)) a = eVec ⟨0, by omega⟩ := by
    funext i; rw [qMul_scale_left, qMul_conj_left]; unfold eVec
    by_cases hi : i.val = 0
    · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
      simp only [hi, hi', ite_true]
      exact finv_mul_cancel (qNorm_ne_zero_of_ne_zero hfs ha)
    · have hi' : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
      simp only [hi, hi', ite_false, fmul_zero]
  rw [h1, qMul_one_left]

/-- Pure imaginary quaternion (`q 0 = 0`) squares to `-(q1^2 + q2^2 + q3^2) * 1`. -/
theorem qMul_pure_sq {q : Fin 4 -> F} (h0 : q ⟨0, by omega⟩ = KField.zero) (B : Fin 4 -> F) (c : Fin 4) :
    qMul q (qMul q B) c = KField.mul (KField.neg (qNorm q)) (B c) := by
  rw [← qMul_assoc]
  have hq : qConj q = qScale (KField.neg KField.one) q := by
    funext i; unfold qConj qScale
    by_cases hi : i.val = 0
    · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
      simp only [hi, hi', ite_true, h0, fmul_zero]
    · simp only [hi, ite_false, fneg_mul, KField.one_mul]
  have hsq : qMul q q = qScale (KField.neg (qNorm q)) (eVec ⟨0, by omega⟩) := by
    funext i
    have h1 := qMul_conj_left q i
    rw [hq, qMul_scale_left] at h1
    have h2 := congrArg (KField.mul (KField.neg KField.one)) h1
    rw [← KField.mul_assoc, fneg_mul_neg, KField.one_mul, KField.one_mul] at h2
    rw [h2]; unfold qScale eVec
    by_cases hi : i.val = 0
    · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
      simp only [hi, hi', ite_true, fneg_mul, KField.one_mul, fmul_one]
    · have hi' : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
      simp only [hi, hi', ite_false, fmul_zero]
  rw [hsq, qMul_scale_left, qMul_one_left]

/-- DE GROOTE'S (1975) UNIVERSAL QUATERNION LOWER BOUND:
    Over EVERY 4-square-positive field `F` (including `Q`, `R`, and every formally real field),
    every bilinear scheme for Hamilton quaternion multiplication `H_F` has rank `R >= 8`! -/
theorem quat_rank_ge8_of_four_sq (hfs : FourSqPos F) {R : Nat} (S : QuatScheme F R) : 8 ≤ R := by
  exact Classical.byContradiction fun hlt => by
    have hR7 : R ≤ 7 := by omega
    -- Pad S to exactly 7 terms by adding zero terms if R < 7!
    let u7 : Fin 7 -> Fin 4 -> F := fun r => if h : r.val < R then S.u ⟨r.val, h⟩ else fun _ => KField.zero
    let v7 : Fin 7 -> Fin 4 -> F := fun r => if h : r.val < R then S.v ⟨r.val, h⟩ else fun _ => KField.zero
    let w7 : Fin 7 -> Fin 4 -> F := fun r => if h : r.val < R then S.w ⟨r.val, h⟩ else fun _ => KField.zero
    have h7_valid : forall (A B : Fin 4 -> F) (c : Fin 4),
        fsum (fun r : Fin 7 => KField.mul (KField.mul (fdot (u7 r) A) (fdot (v7 r) B)) (w7 r c)) = qMul A B c := by
      intro A B c
      rw [← S.valid A B c]
      -- General pad lemma: sum over Fin 7 of padded f = sum over Fin R of f!
      have hpad : forall (k : Nat) (hk : k ≤ 7) (g : Fin k -> F),
          fsum (fun r : Fin 7 => if h : r.val < k then g ⟨r.val, h⟩ else KField.zero) = fsum g := by
        intro k hk g
        have h1 : fsum (fun r : Fin 7 => if h : r.val < k then g ⟨r.val, h⟩ else KField.zero) =
                  fsum (fun r : Fin 7 => fsum (fun i : Fin k => if r.val = i.val then g i else KField.zero)) := by
          apply fsum_congr; intro r
          by_cases h : r.val < k
          · simp only [h, dite_true]
            rw [fsum_single ⟨r.val, h⟩]
            · simp only [ite_true]
            · intro i hi; have hne : r.val ≠ i.val := fun e => hi (Fin.ext e.symm); simp only [hne, ite_false]
          · simp only [h, dite_false]
            conv => lhs; rw [← fsum_zero k]
            apply fsum_congr; intro i
            have hne : r.val ≠ i.val := by have := i.isLt; omega
            simp only [hne, ite_false]
        rw [h1, fsum_comm]; apply fsum_congr; intro i
        rw [fsum_single ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩]
        · simp only [ite_true]
        · intro r hr; have hne : r.val ≠ i.val := fun e => hr (Fin.ext e); simp only [hne, ite_false]
      rw [← hpad R hR7 (fun r => KField.mul (KField.mul (fdot (S.u r) A) (fdot (S.v r) B)) (S.w r c))]
      apply fsum_congr; intro r
      by_cases hr : r.val < R
      · simp only [u7, v7, w7, hr, dite_true]
      · simp only [u7, v7, w7, hr, dite_false, fmul_zero]
    -- Step 1: Pick nonzero a0 in ker(u7 0) ∩ ker(u7 1) ∩ ker(u7 2) (3 equations on F^4)!
    let M3 : Fin 3 -> Fin 4 -> F := fun i => u7 ⟨i.val, by have := i.isLt; omega⟩
    rcases exists_nonzero_ker_of_lt 3 4 (by omega) M3 with ⟨a0, ha0_nz, ha0_ker⟩
    have ha0_0 : fdot (u7 ⟨0, by omega⟩) a0 = KField.zero := ha0_ker ⟨0, by omega⟩
    have ha0_1 : fdot (u7 ⟨1, by omega⟩) a0 = KField.zero := ha0_ker ⟨1, by omega⟩
    have ha0_2 : fdot (u7 ⟨2, by omega⟩) a0 = KField.zero := ha0_ker ⟨2, by omega⟩
    -- On a0, only terms r = 3, 4, 5, 6 survive!
    -- Step 2: Pick a1 in ker(u7 0) ∩ ker(u7 1) linearly independent from a0!
    -- Choose index j0 with a0 j0 != 0, and require a1 j0 = 0 (3rd linear form = eVec j0)!
    rcases ha0_nz with ⟨j0, hj0⟩
    let M3' : Fin 3 -> Fin 4 -> F := fun i =>
      match i.val with
      | 0 => u7 ⟨0, by omega⟩
      | 1 => u7 ⟨1, by omega⟩
      | _ => eVec j0
    rcases exists_nonzero_ker_of_lt 3 4 (by omega) M3' with ⟨a1, ha1_nz, ha1_ker⟩
    have ha1_0 : fdot (u7 ⟨0, by omega⟩) a1 = KField.zero := by
      have h := ha1_ker ⟨0, by omega⟩; dsimp only [M3'] at h; exact h
    have ha1_1 : fdot (u7 ⟨1, by omega⟩) a1 = KField.zero := by
      have h := ha1_ker ⟨1, by omega⟩; dsimp only [M3'] at h; exact h
    have ha1_j0 : a1 j0 = KField.zero := by
      have h := ha1_ker ⟨2, by omega⟩; change fdot (eVec j0) a1 = KField.zero at h
      rw [fdot_comm, fdot_eVec_right] at h; exact h
    -- Step 3: Set q = a0^{-1} * a1, alpha = q 0, q_pure = q - alpha * 1, a1' = a1 - alpha * a0 = a0 * q_pure!
    let a0Inv : Fin 4 -> F := qScale (KField.inv (qNorm a0)) (qConj a0)
    let q : Fin 4 -> F := qMul a0Inv a1
    let alpha : F := q ⟨0, by omega⟩
    let q_pure : Fin 4 -> F := qAdd q (qScale (KField.neg alpha) (eVec ⟨0, by omega⟩))
    let a1' : Fin 4 -> F := qAdd a1 (qScale (KField.neg alpha) a0)
    have hq_pure0 : q_pure ⟨0, by omega⟩ = KField.zero := by
      simp only [q_pure, qAdd, qScale, eVec, ite_true, fmul_one, alpha, fadd_right_neg]
    have ha1'_eq : forall c : Fin 4, a1' c = qMul a0 q_pure c := by
      intro c
      have hr_add : forall (X Y1 Y2 : Fin 4 -> F) (k : Fin 4),
          qMul X (qAdd Y1 Y2) k = KField.add (qMul X Y1 k) (qMul X Y2 k) := by
        intro X Y1 Y2 k; rw [qMul_eq_fsum, qMul_eq_fsum, qMul_eq_fsum, ← fsum_add]
        apply fsum_congr; intro x; rw [← fsum_add]; apply fsum_congr; intro y
        simp only [qAdd, KField.left_distrib]
      have hr_scale : forall (X : Fin 4 -> F) (s : F) (Y : Fin 4 -> F) (k : Fin 4),
          qMul X (qScale s Y) k = KField.mul s (qMul X Y k) := by
        intro X s Y k; rw [qMul_eq_fsum, qMul_eq_fsum, fsum_mul_left]
        apply fsum_congr; intro x; rw [fsum_mul_left]; apply fsum_congr; intro y
        simp only [qScale]
        rw [← KField.mul_assoc s, KField.mul_comm s (intCastF _), KField.mul_assoc,
            ← KField.mul_assoc (X x), KField.mul_comm (X x) s, KField.mul_assoc]
      have hmul_one_r : forall (X : Fin 4 -> F) (k : Fin 4), qMul X (eVec ⟨0, by omega⟩) k = X k := by
        intro X k; rcases k with ⟨kv, hkv⟩
        match kv, hkv with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [qMul, fsub, eVec, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
            fmul_one, fmul_zero, fneg_zero, KField.zero_add, fadd_zero]
      have ha0_a0inv : forall k : Fin 4, qMul a0 (qMul a0Inv a1) k = a1 k := by
        intro k; rw [← qMul_assoc]
        have hc_r : forall i : Fin 4, qMul a0 (qConj a0) i = if i.val = 0 then qNorm a0 else KField.zero := by
          intro i
          have h1 := qMul_conj_left (qConj a0) i
          have hcc : qConj (qConj a0) = a0 := by
            funext j; unfold qConj; by_cases hj : j.val = 0
            · simp only [hj, ite_true]
            · simp only [hj, ite_false, fneg_neg]
          have hnc : qNorm (qConj a0) = qNorm a0 := by
            unfold qNorm qConj; simp only [ite_true, ite_false, Nat.reduceEqDiff, fneg_mul_neg]
          rw [hcc, hnc] at h1; exact h1
        have h1 : qMul a0 a0Inv = eVec ⟨0, by omega⟩ := by
          funext i; simp only [a0Inv]; rw [hr_scale, hc_r i]
          by_cases hi : i.val = 0
          · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
            simp only [hi, hi', ite_true, eVec]
            exact finv_mul_cancel (qNorm_ne_zero_of_ne_zero hfs ⟨j0, hj0⟩)
          · have hi' : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
            simp only [hi, hi', ite_false, eVec, fmul_zero]
        rw [h1, qMul_one_left]
      simp only [q_pure, q, a1', qAdd, qScale]
      rw [hr_add, hr_scale, ha0_a0inv c, hmul_one_r a0 c]
    -- Step 4: Show q_pure != 0 (otherwise a1 = alpha * a0, contradicting a1 j0 = 0 & a0 j0 != 0 & a1 != 0)!
    have hq_pure_nz : exists i, q_pure i ≠ KField.zero := by
      exact Classical.byContradiction fun h => by
        have hzero : forall i, q_pure i = KField.zero := fun i =>
          Classical.byContradiction fun hi => h ⟨i, hi⟩
        have ha1'_0 : forall c, a1' c = KField.zero := fun c => by
          rw [ha1'_eq c, qMul_eq_fsum, ← fsum_zero 4]; apply fsum_congr; intro x
          rw [← fsum_zero 4]; apply fsum_congr; intro y; rw [hzero y, fmul_zero, fmul_zero]
        -- At j0: a1 j0 + (-alpha) * a0 j0 = 0 -> alpha * a0 j0 = 0 -> alpha = 0!
        have halpha0 : alpha = KField.zero := by
          have hj := ha1'_0 j0
          simp only [a1', qAdd, qScale, ha1_j0, KField.zero_add, fneg_mul] at hj
          have h1 := congrArg KField.neg hj; rw [fneg_neg, fneg_zero] at h1
          rcases fmul_eq_zero h1 with hα | h0
          · exact hα
          · exact absurd h0 hj0
        -- Then a1 c = 0 for all c, contradicting ha1_nz!
        rcases ha1_nz with ⟨j1, hj1⟩
        have hj := ha1'_0 j1
        simp only [a1', qAdd, qScale, halpha0, fneg_zero, fzero_mul, fadd_zero] at hj
        exact hj1 hj
    -- Step 5: For r = 3, 4, 5, 6, u7 r a0 must ALL be nonzero (otherwise L_{a0} has <= 3 terms -> nontrivial kernel -> contradicts division algebra)!
    have hu_a0_nz : forall (k : Fin 4), fdot (u7 ⟨k.val + 3, by have := k.isLt; omega⟩) a0 ≠ KField.zero := by
      intro k hk
      -- If u7 (k+3) a0 = 0, then L_{a0}(B) uses only the OTHER 3 terms of {3, 4, 5, 6}!
      let idx3 : Fin 3 -> Fin 4 := fun i =>
        if h : i.val < k.val then ⟨i.val, Nat.lt_trans h k.isLt⟩ else i.succ
      let V3 : Fin 3 -> Fin 4 -> F := fun i => v7 ⟨(idx3 i).val + 3, by have := (idx3 i).isLt; omega⟩
      rcases exists_nonzero_ker_of_lt 3 4 (by omega) V3 with ⟨B0, hB0_nz, hB0_ker⟩
      -- Then qMul a0 B0 = 0!
      have hmul0 : forall c, qMul a0 B0 c = KField.zero := by
        intro c; rw [← h7_valid a0 B0 c, ← fsum_zero 7]; apply fsum_congr; intro r
        by_cases hr0 : r.val = 0
        · have hr : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [hr, ha0_0, fzero_mul, fzero_mul]
        · by_cases hr1 : r.val = 1
          · have hr : r = ⟨1, by omega⟩ := Fin.ext hr1; rw [hr, ha0_1, fzero_mul, fzero_mul]
          · by_cases hr2 : r.val = 2
            · have hr : r = ⟨2, by omega⟩ := Fin.ext hr2; rw [hr, ha0_2, fzero_mul, fzero_mul]
            · by_cases heq : r.val = k.val + 3
              · have hrk : r = ⟨k.val + 3, by have := k.isLt; omega⟩ := Fin.ext heq
                rw [hrk, hk, fzero_mul, fzero_mul]
              · have hge3 : 3 ≤ r.val := by omega
                by_cases hlt' : r.val - 3 < k.val
                · have hv0 := hB0_ker ⟨r.val - 3, by have := k.isLt; omega⟩
                  have hidx : (idx3 ⟨r.val - 3, by have := k.isLt; omega⟩).val + 3 = r.val := by
                    unfold idx3; simp only [hlt', dite_true]; omega
                  have hveq : V3 ⟨r.val - 3, by have := k.isLt; omega⟩ = v7 r := by
                    unfold V3; congr 1; exact Fin.ext hidx
                  rw [hveq] at hv0; rw [hv0, fmul_zero, fzero_mul]
                · have hv0 := hB0_ker ⟨r.val - 4, by have := r.isLt; omega⟩
                  have hidx : (idx3 ⟨r.val - 4, by have := r.isLt; omega⟩).val + 3 = r.val := by
                    unfold idx3
                    have hnot : ¬ (r.val - 4 < k.val) := by omega
                    simp only [hnot, dite_false, Fin.val_succ]; omega
                  have hveq : V3 ⟨r.val - 4, by have := r.isLt; omega⟩ = v7 r := by
                    unfold V3; congr 1; exact Fin.ext hidx
                  rw [hveq] at hv0; rw [hv0, fmul_zero, fzero_mul]
      -- Multiply on left by a0Inv to get B0 = 0, contradicting hB0_nz!
      rcases hB0_nz with ⟨j1, hj1⟩
      have hB0_0 := qMul_inv_left hfs ⟨j0, hj0⟩ B0 j1
      rw [show qMul a0 B0 = fun _ => KField.zero from funext hmul0] at hB0_0
      rw [qMul_eq_fsum] at hB0_0
      have hz : fsum (fun x : Fin 4 => fsum (fun y : Fin 4 =>
          KField.mul (intCastF (qDelta x y j1)) (KField.mul (qScale (KField.inv (qNorm a0)) (qConj a0) x) KField.zero))) = KField.zero := by
        refine Eq.trans ?_ (fsum_zero 4)
        apply fsum_congr; intro x
        refine Eq.trans ?_ (fsum_zero 4)
        apply fsum_congr; intro y; rw [fmul_zero, fmul_zero]
      rw [hz] at hB0_0; exact hj1 hB0_0.symm
    -- Step 6: Define scalars c_k = (u7 (k+3) a1') / (u7 (k+3) a0) for k : Fin 4!
    -- Notice: for EVERY B : Fin 4 -> F,
    --   qMul a0 B = sum_{k=0}^3 (u7 (k+3) a0) * (v7 (k+3) B) * w7 (k+3)
    --   qMul a1' B = sum_{k=0}^3 (u7 (k+3) a1') * (v7 (k+3) B) * w7 (k+3) + (u7 2 a1') * (v7 2 B) * w7 2
    -- Let M(B) := qMul q_pure B = qMul a0Inv (qMul a1' B).
    -- Apply exists_nonzero_ker_of_lt (2 < 4) to find a NONZERO B0 : Fin 4 -> F such that:
    --   (1) fdot (v7 2) B0 = 0
    --   (2) fdot (v7 2) (qMul q_pure B0) = 0 !!
    -- (Note: B |-> fdot (v7 2) (qMul q_pure B) is a linear functional on F^4!)
    let lin2 : Fin 4 -> F := fun b => fdot (v7 ⟨2, by omega⟩) (qMul q_pure (eVec b))
    let M2 : Fin 2 -> Fin 4 -> F := fun i =>
      match i.val with
      | 0 => v7 ⟨2, by omega⟩
      | _ => lin2
    rcases exists_nonzero_ker_of_lt 2 4 (by omega) M2 with ⟨B0, hB0_nz, hB0_ker⟩
    have hv2_B0 : fdot (v7 ⟨2, by omega⟩) B0 = KField.zero := by
      have h := hB0_ker ⟨0, by omega⟩; dsimp only [M2] at h; exact h
    have hv2_qB0 : fdot (v7 ⟨2, by omega⟩) (qMul q_pure B0) = KField.zero := by
      have hlin_eq : fdot (v7 ⟨2, by omega⟩) (qMul q_pure B0) = fdot lin2 B0 := by
        unfold fdot lin2
        have hq : forall c : Fin 4,
            qMul q_pure B0 c = fsum (fun b : Fin 4 => KField.mul (B0 b) (qMul q_pure (eVec b) c)) := by
          intro c; rw [qMul_eq_fsum, fsum_comm]; apply fsum_congr; intro b
          rw [qMul_eq_fsum, fsum_mul_left]; apply fsum_congr; intro x
          rw [fsum_single b]
          · simp only [eVec, ite_true, fmul_one]
            rw [KField.mul_comm (q_pure x) (B0 b), ← KField.mul_assoc, KField.mul_comm (intCastF _) (B0 b), KField.mul_assoc]
          · intro y hy; simp only [eVec, hy, ite_false, fmul_zero]
        have h1 : fsum (fun c : Fin 4 => KField.mul (v7 ⟨2, by omega⟩ c) (qMul q_pure B0 c)) =
                  fsum (fun c : Fin 4 => fsum (fun b : Fin 4 =>
                    KField.mul (KField.mul (v7 ⟨2, by omega⟩ c) (qMul q_pure (eVec b) c)) (B0 b))) := by
          apply fsum_congr; intro c; rw [hq c, fsum_mul_left]; apply fsum_congr; intro b
          rw [← KField.mul_assoc, KField.mul_comm (v7 _ c) (B0 b), KField.mul_assoc, KField.mul_comm (B0 b)]
        rw [h1, fsum_comm]; apply fsum_congr; intro b; rw [← fsum_mul_right]; rfl
      rw [hlin_eq]; have h := hB0_ker ⟨1, by omega⟩; dsimp only [M2] at h; exact h
    -- Step 7: On ANY B with fdot (v7 2) B = 0, qMul a1' B uses ONLY terms 3..6!
    -- Hence qMul q_pure B = sum_{k=0}^3 c_k * (fdot (v7 (k+3)) B) * (qMul a0Inv (w7 (k+3)))!
    -- Even better: define w̃_k = (u7 (k+3) a0) * qMul a0Inv (w7 (k+3)) and c_k = (u7 (k+3) a1') / (u7 (k+3) a0).
    -- Then for ANY B: B = sum_{k=0}^3 (v7 (k+3) B) * w̃_k, so {w̃_0, w̃_1, w̃_2, w̃_3} is a BASIS of F^4
    -- with dual functionals ṽ_k = v7 (k+3) (meaning fdot (v7 (j+3)) w̃_k = delta_{j,k})!!
    let uA0 : Fin 4 -> F := fun k => fdot (u7 ⟨k.val + 3, by have := k.isLt; omega⟩) a0
    let uA1 : Fin 4 -> F := fun k => fdot (u7 ⟨k.val + 3, by have := k.isLt; omega⟩) a1'
    let ck : Fin 4 -> F := fun k => KField.mul (uA1 k) (KField.inv (uA0 k))
    let wTilde : Fin 4 -> Fin 4 -> F := fun k => qScale (uA0 k) (qMul a0Inv (w7 ⟨k.val + 3, by have := k.isLt; omega⟩))
    have hB_decomp : forall (B : Fin 4 -> F) (c : Fin 4),
        B c = fsum (fun k : Fin 4 => KField.mul (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) B) (wTilde k c)) := by
      intro B c
      have h1 := qMul_inv_left hfs ⟨j0, hj0⟩ B c
      rw [← h1]
      have ha0B : qMul a0 B = fun d =>
          fsum (fun k : Fin 4 => KField.mul (KField.mul (uA0 k) (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) B))
                                            (w7 ⟨k.val + 3, by have := k.isLt; omega⟩ d)) := by
        funext d; rw [← h7_valid a0 B d]
        simp only [fsum, Fin.succ_mk, ha0_0, ha0_1, ha0_2, fzero_mul, KField.zero_add, uA0]
      rw [ha0B]
      -- Pull linear combination out of qMul a0Inv!
      rw [qMul_eq_fsum]
      have h2 : fsum (fun x : Fin 4 => fsum (fun y : Fin 4 =>
          KField.mul (intCastF (qDelta x y c))
            (KField.mul (a0Inv x)
              (fsum (fun k : Fin 4 => KField.mul (KField.mul (uA0 k) (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) B))
                                                 (w7 ⟨k.val + 3, by have := k.isLt; omega⟩ y)))))) =
          fsum (fun k : Fin 4 => KField.mul (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) B) (wTilde k c)) := by
        have he : fsum (fun x : Fin 4 => fsum (fun y : Fin 4 =>
            KField.mul (intCastF (qDelta x y c))
              (KField.mul (a0Inv x)
                (fsum (fun k : Fin 4 => KField.mul (KField.mul (uA0 k) (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) B))
                                                   (w7 ⟨k.val + 3, by have := k.isLt; omega⟩ y)))))) =
            fsum (fun x : Fin 4 => fsum (fun y : Fin 4 => fsum (fun k : Fin 4 =>
              KField.mul (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) B)
                (KField.mul (uA0 k) (KField.mul (intCastF (qDelta x y c))
                  (KField.mul (a0Inv x) (w7 ⟨k.val + 3, by have := k.isLt; omega⟩ y))))))) := by
          apply fsum_congr; intro x; apply fsum_congr; intro y
          rw [fsum_mul_left, fsum_mul_left]; apply fsum_congr; intro k
          let d : F := intCastF (qDelta x y c); let ax := a0Inv x; let u0 := uA0 k
          let vB := fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) B; let wy := w7 ⟨k.val + 3, by have := k.isLt; omega⟩ y
          change KField.mul d (KField.mul ax (KField.mul (KField.mul u0 vB) wy)) =
                 KField.mul vB (KField.mul u0 (KField.mul d (KField.mul ax wy)))
          rw [← KField.mul_assoc ax, KField.mul_comm ax (KField.mul u0 vB), KField.mul_assoc (KField.mul u0 vB),
              ← KField.mul_assoc d, KField.mul_comm d (KField.mul u0 vB), KField.mul_assoc (KField.mul u0 vB),
              KField.mul_comm u0 vB, KField.mul_assoc vB u0]
        rw [he]
        conv => lhs; arg 1; ext x; rw [fsum_comm]
        rw [fsum_comm]; apply fsum_congr; intro k
        unfold wTilde qScale; rw [qMul_eq_fsum, fsum_mul_left, fsum_mul_left]
        apply fsum_congr; intro x; rw [fsum_mul_left, fsum_mul_left]
      exact h2
    -- Step 8: For ANY B with fdot (v7 2) B = 0, qMul q_pure B = sum_k (c_k * fdot (v7 (k+3)) B) * wTilde k!
    have hqB_decomp : forall (B : Fin 4 -> F), fdot (v7 ⟨2, by omega⟩) B = KField.zero ->
        forall (c : Fin 4),
        qMul q_pure B c = fsum (fun k : Fin 4 =>
          KField.mul (KField.mul (ck k) (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) B)) (wTilde k c)) := by
      intro B hB2 c
      have ha1'_0 : fdot (u7 ⟨0, by omega⟩) a1' = KField.zero := by
        change fdot (u7 ⟨0, by omega⟩) (fun i => KField.add (a1 i) (KField.mul (KField.neg alpha) (a0 i))) = KField.zero
        rw [fdot_add_right, fdot_scale_right, ha1_0, ha0_0, fmul_zero, KField.zero_add]
      have ha1'_1 : fdot (u7 ⟨1, by omega⟩) a1' = KField.zero := by
        change fdot (u7 ⟨1, by omega⟩) (fun i => KField.add (a1 i) (KField.mul (KField.neg alpha) (a0 i))) = KField.zero
        rw [fdot_add_right, fdot_scale_right, ha1_1, ha0_1, fmul_zero, KField.zero_add]
      -- qMul q_pure B = qMul a0Inv (qMul a0 (qMul q_pure B)) = qMul a0Inv (qMul a1' B)!
      have h1 : qMul q_pure B c = qMul a0Inv (qMul a1' B) c := by
        have h := qMul_inv_left hfs ⟨j0, hj0⟩ (qMul q_pure B) c
        rw [← h]; congr 1; funext d; rw [← qMul_assoc]; congr 1; funext e; exact (ha1'_eq e).symm
      rw [h1]
      have ha1B : qMul a1' B = fun d =>
          fsum (fun k : Fin 4 => KField.mul (KField.mul (uA1 k) (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) B))
                                            (w7 ⟨k.val + 3, by have := k.isLt; omega⟩ d)) := by
        funext d; rw [← h7_valid a1' B d]
        simp only [fsum, Fin.succ_mk, ha1'_0, ha1'_1, hB2, fzero_mul, fmul_zero, KField.zero_add, uA1]
      rw [ha1B, qMul_eq_fsum]
      have he : fsum (fun x : Fin 4 => fsum (fun y : Fin 4 =>
          KField.mul (intCastF (qDelta x y c))
            (KField.mul (a0Inv x)
              (fsum (fun k : Fin 4 => KField.mul (KField.mul (uA1 k) (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) B))
                                                 (w7 ⟨k.val + 3, by have := k.isLt; omega⟩ y)))))) =
          fsum (fun x : Fin 4 => fsum (fun y : Fin 4 => fsum (fun k : Fin 4 =>
            KField.mul (KField.mul (ck k) (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) B))
              (KField.mul (uA0 k) (KField.mul (intCastF (qDelta x y c))
                (KField.mul (a0Inv x) (w7 ⟨k.val + 3, by have := k.isLt; omega⟩ y))))))) := by
        apply fsum_congr; intro x; apply fsum_congr; intro y
        rw [fsum_mul_left, fsum_mul_left]; apply fsum_congr; intro k
        have hck : KField.mul (ck k) (uA0 k) = uA1 k := by
          unfold ck; rw [KField.mul_assoc, finv_mul_cancel (hu_a0_nz k), fmul_one]
        let d : F := intCastF (qDelta x y c); let ax := a0Inv x; let u0 := uA0 k; let c_ := ck k
        let vB := fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) B; let wy := w7 ⟨k.val + 3, by have := k.isLt; omega⟩ y
        rw [← hck]
        change KField.mul d (KField.mul ax (KField.mul (KField.mul (KField.mul c_ u0) vB) wy)) =
               KField.mul (KField.mul c_ vB) (KField.mul u0 (KField.mul d (KField.mul ax wy)))
        rw [KField.mul_assoc c_ u0 vB, KField.mul_comm u0 vB, ← KField.mul_assoc c_ vB u0,
            KField.mul_assoc (KField.mul c_ vB) u0 wy,
            ← KField.mul_assoc ax, KField.mul_comm ax (KField.mul c_ vB), KField.mul_assoc (KField.mul c_ vB),
            ← KField.mul_assoc d, KField.mul_comm d (KField.mul c_ vB), KField.mul_assoc (KField.mul c_ vB),
            ← KField.mul_assoc ax u0, KField.mul_comm ax u0, KField.mul_assoc u0 ax,
            ← KField.mul_assoc d u0, KField.mul_comm d u0, KField.mul_assoc u0 d]
      rw [he]
      conv => lhs; arg 1; ext x; rw [fsum_comm]
      rw [fsum_comm]; apply fsum_congr; intro k
      unfold wTilde qScale; rw [qMul_eq_fsum, fsum_mul_left, fsum_mul_left]
      apply fsum_congr; intro x; rw [fsum_mul_left, fsum_mul_left]
    -- Step 9: Dual-basis property! Since B = sum_k (v7 (k+3) B) * wTilde k for ALL B in F^4,
    -- the 4 vectors wTilde k are linearly independent!
    have hwTilde_indep : forall (coeff : Fin 4 -> F),
        (forall c : Fin 4, fsum (fun k : Fin 4 => KField.mul (coeff k) (wTilde k c)) = KField.zero) ->
        forall k : Fin 4, coeff k = KField.zero := by
      intro coeff h0
      -- Any vector B in F^4 is in span(wTilde), so if coeff != 0, span(wTilde) has dim <= 3 -> contradiction!
      exact Classical.byContradiction fun hne => by
        -- Find k0 with coeff k0 != 0
        have hex : exists k0 : Fin 4, coeff k0 ≠ KField.zero :=
          Classical.byContradiction fun hall => hne (fun k => Classical.byContradiction fun hk => hall ⟨k, hk⟩)
        rcases hex with ⟨k0, hk0⟩
        -- Then wTilde k0 is a linear combination of the other 3 wTilde k!
        let idx3 : Fin 3 -> Fin 4 := fun i =>
          if h : i.val < k0.val then ⟨i.val, Nat.lt_trans h k0.isLt⟩ else i.succ
        let W3 : Fin 3 -> Fin 4 -> F := fun i => wTilde (idx3 i)
        rcases exists_nonzero_ker_of_lt 3 4 (by omega) W3 with ⟨f, ⟨cf, hcf⟩, hf⟩
        -- f is orthogonal to wTilde (idx3 i) for all i : Fin 3, AND hence also to wTilde k0 (via h0)!
        have hf_all : forall k : Fin 4, fdot f (wTilde k) = KField.zero := by
          intro k
          by_cases hk : k = k0
          · subst hk
            have hsum0 : fdot f (fun c => fsum (fun j : Fin 4 => KField.mul (coeff j) (wTilde j c))) = KField.zero := by
              rw [show (fun c => fsum (fun j : Fin 4 => KField.mul (coeff j) (wTilde j c))) = fun _ => KField.zero from funext h0]
              exact fdot_zero_right f
            have hswap : fdot f (fun c => fsum (fun j : Fin 4 => KField.mul (coeff j) (wTilde j c))) =
                         fsum (fun j : Fin 4 => KField.mul (coeff j) (fdot f (wTilde j))) := by
              unfold fdot
              have h1 : fsum (fun c : Fin 4 => KField.mul (f c) (fsum (fun j : Fin 4 => KField.mul (coeff j) (wTilde j c)))) =
                        fsum (fun c : Fin 4 => fsum (fun j : Fin 4 => KField.mul (coeff j) (KField.mul (f c) (wTilde j c)))) := by
                apply fsum_congr; intro c; rw [fsum_mul_left]; apply fsum_congr; intro j
                rw [← KField.mul_assoc, KField.mul_comm (f c) (coeff j), KField.mul_assoc]
              rw [h1, fsum_comm]; apply fsum_congr; intro j; rw [fsum_mul_left]
            rw [hswap, fsum_single k] at hsum0
            · rcases fmul_eq_zero hsum0 with hc0 | hf0
              · exact absurd hc0 hk0
              · exact hf0
            · intro j hj
              by_cases hlt' : j.val < k.val
              · have hfj := hf ⟨j.val, by have := k.isLt; omega⟩
                have hidx : idx3 ⟨j.val, by have := k.isLt; omega⟩ = j := by ext; unfold idx3; simp only [hlt', dite_true]
                simp only [W3, hidx] at hfj; rw [fdot_comm, hfj, fmul_zero]
              · have hne' : j.val ≠ k.val := fun e => hj (Fin.ext e)
                have hfj := hf ⟨j.val - 1, by have := j.isLt; omega⟩
                have hidx : idx3 ⟨j.val - 1, by have := j.isLt; omega⟩ = j := by
                  ext; unfold idx3
                  have hnot : ¬ (j.val - 1 < k.val) := by omega
                  simp only [hnot, dite_false, Fin.val_succ]; omega
                simp only [W3, hidx] at hfj; rw [fdot_comm, hfj, fmul_zero]
          · by_cases hlt' : k.val < k0.val
            · have hfk := hf ⟨k.val, by have := k0.isLt; omega⟩
              have hidx : idx3 ⟨k.val, by have := k0.isLt; omega⟩ = k := by ext; unfold idx3; simp only [hlt', dite_true]
              simp only [W3, hidx] at hfk; rw [fdot_comm]; exact hfk
            · have hne' : k.val ≠ k0.val := fun e => hk (Fin.ext e)
              have hfk := hf ⟨k.val - 1, by have := k.isLt; omega⟩
              have hidx : idx3 ⟨k.val - 1, by have := k.isLt; omega⟩ = k := by
                ext; unfold idx3
                have hnot : ¬ (k.val - 1 < k0.val) := by omega
                simp only [hnot, dite_false, Fin.val_succ]; omega
              simp only [W3, hidx] at hfk; rw [fdot_comm]; exact hfk
        -- Now dot f with eVec cf = sum_k (...) * wTilde k to get f cf = 0, contradicting hcf!
        have hf_cf : fdot f (eVec cf) = KField.zero := by
          have he : eVec cf = fun c => fsum (fun k : Fin 4 => KField.mul (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) (eVec cf)) (wTilde k c)) :=
            funext (hB_decomp (eVec cf))
          rw [he]
          change fsum (fun c : Fin 4 => KField.mul (f c) (fsum (fun k : Fin 4 => KField.mul (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) (eVec cf)) (wTilde k c)))) = KField.zero
          have h1 : fsum (fun c : Fin 4 => KField.mul (f c) (fsum (fun k : Fin 4 => KField.mul (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) (eVec cf)) (wTilde k c)))) =
                    fsum (fun c : Fin 4 => fsum (fun k : Fin 4 => KField.mul (fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) (eVec cf)) (KField.mul (f c) (wTilde k c)))) := by
            apply fsum_congr; intro c; rw [fsum_mul_left]; apply fsum_congr; intro k
            rw [← KField.mul_assoc, KField.mul_comm (f c), KField.mul_assoc]
          rw [h1, fsum_comm, ← fsum_zero 4]; apply fsum_congr; intro k
          rw [← fsum_mul_left, show fsum (fun c => KField.mul (f c) (wTilde k c)) = fdot f (wTilde k) from rfl,
              hf_all k, fmul_zero]
        rw [fdot_eVec_right] at hf_cf; exact hcf hf_cf
    -- Step 10: GRAND FINALE! Evaluate `qMul q_pure (qMul q_pure B0)` in two ways!
    -- Way 1 (pure imaginary square): `= -(qNorm q_pure) * B0 = sum_k (-(qNorm q_pure) * z_k) * wTilde k`!
    -- Way 2 (hqB_decomp twice, since v7 2 B0 = 0 AND v7 2 (qMul q_pure B0) = 0):
    --   First, `fdot (v7 (k+3)) (qMul q_pure B0) = ck k * z_k` (by hB_decomp uniqueness via hwTilde_indep)!
    --   Second, `qMul q_pure (qMul q_pure B0) = sum_k (ck k^2 * z_k) * wTilde k`!
    -- Therefore for ALL k : Fin 4, `(ck k^2 + qNorm q_pure) * z_k = 0`!
    let zk : Fin 4 -> F := fun k => fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) B0
    have hzk_q : forall k : Fin 4,
        fdot (v7 ⟨k.val + 3, by have := k.isLt; omega⟩) (qMul q_pure B0) = KField.mul (ck k) (zk k) := by
      intro k
      have hdiff : forall c : Fin 4,
          fsum (fun j : Fin 4 => KField.mul (fsub (fdot (v7 ⟨j.val + 3, by have := j.isLt; omega⟩) (qMul q_pure B0))
                                                  (KField.mul (ck j) (zk j))) (wTilde j c)) = KField.zero := by
        intro c
        have h1 : fsum (fun j : Fin 4 => KField.mul (fsub (fdot (v7 ⟨j.val + 3, by have := j.isLt; omega⟩) (qMul q_pure B0))
                                                          (KField.mul (ck j) (zk j))) (wTilde j c)) =
                  fsub (fsum (fun j : Fin 4 => KField.mul (fdot (v7 ⟨j.val + 3, by have := j.isLt; omega⟩) (qMul q_pure B0)) (wTilde j c)))
                       (fsum (fun j : Fin 4 => KField.mul (KField.mul (ck j) (zk j)) (wTilde j c))) := by
          unfold fsub; rw [fsum_neg, ← fsum_add]
          apply fsum_congr; intro j; rw [fright_distrib, fneg_mul]
        rw [h1, ← hB_decomp (qMul q_pure B0) c, ← hqB_decomp B0 hv2_B0 c, fsub_self]
      exact fsub_eq_zero (hwTilde_indep _ hdiff k)
    have hfinal : forall k : Fin 4,
        KField.mul (KField.add (KField.mul (ck k) (ck k)) (qNorm q_pure)) (zk k) = KField.zero := by
      intro k
      have hdiff : forall c : Fin 4,
          fsum (fun j : Fin 4 => KField.mul (KField.mul (KField.add (KField.mul (ck j) (ck j)) (qNorm q_pure)) (zk j)) (wTilde j c)) = KField.zero := by
        intro c
        have h1 := hqB_decomp (qMul q_pure B0) hv2_qB0 c
        rw [qMul_pure_sq hq_pure0 B0 c, hB_decomp B0 c, fsum_mul_left] at h1
        have h2 : fsum (fun j : Fin 4 => KField.mul (KField.mul (KField.mul (ck j) (ck j)) (zk j)) (wTilde j c)) =
                  fsum (fun j : Fin 4 => KField.mul (KField.neg (qNorm q_pure)) (KField.mul (zk j) (wTilde j c))) := by
          rw [h1]; apply fsum_congr; intro j; rw [hzk_q j, KField.mul_assoc (ck j) (ck j)]
        have h3 : fsum (fun j : Fin 4 => KField.mul (KField.mul (KField.add (KField.mul (ck j) (ck j)) (qNorm q_pure)) (zk j)) (wTilde j c)) =
                  KField.add (fsum (fun j : Fin 4 => KField.mul (KField.mul (KField.mul (ck j) (ck j)) (zk j)) (wTilde j c)))
                             (fsum (fun j : Fin 4 => KField.mul (KField.mul (qNorm q_pure) (zk j)) (wTilde j c))) := by
          rw [← fsum_add]; apply fsum_congr; intro j; rw [fright_distrib, fright_distrib]
        rw [h3, h2, ← fsum_add, ← fsum_zero 4]; apply fsum_congr; intro j
        rw [fneg_mul, ← KField.mul_assoc (qNorm q_pure), KField.add_left_neg]
      exact hwTilde_indep _ hdiff k
    -- Pick k0 with zk k0 != 0 (since B0 != 0 and B0 = sum_k zk k * wTilde k)!
    have hzk_nz : exists k0 : Fin 4, zk k0 ≠ KField.zero :=
      Classical.byContradiction fun h => by
        have hz : forall k, zk k = KField.zero := fun k => Classical.byContradiction fun hk => h ⟨k, hk⟩
        rcases hB0_nz with ⟨j1, hj1⟩
        have hB := hB_decomp B0 j1
        have hsum0 : fsum (fun k : Fin 4 => KField.mul (zk k) (wTilde k j1)) = KField.zero := by
          rw [← fsum_zero 4]; apply fsum_congr; intro k; rw [hz k, fzero_mul]
        rw [hsum0] at hB; exact hj1 hB
    rcases hzk_nz with ⟨k0, hk0⟩
    have hsq0 : KField.add (KField.mul (ck k0) (ck k0)) (qNorm q_pure) = KField.zero := by
      rcases fmul_eq_zero (hfinal k0) with h | h
      · exact h
      · exact absurd h hk0
    -- By 4-square positivity: ck k0^2 + q_pure_1^2 + q_pure_2^2 + q_pure_3^2 = 0 -> q_pure = 0!
    have hfour : KField.add (KField.add (KField.add (KField.mul (ck k0) (ck k0))
                                                    (KField.mul (q_pure ⟨1, by omega⟩) (q_pure ⟨1, by omega⟩)))
                                        (KField.mul (q_pure ⟨2, by omega⟩) (q_pure ⟨2, by omega⟩)))
                            (KField.mul (q_pure ⟨3, by omega⟩) (q_pure ⟨3, by omega⟩)) = KField.zero := by
      unfold qNorm at hsq0
      rw [hq_pure0, fmul_zero, KField.zero_add] at hsq0
      rw [KField.add_assoc (KField.mul (ck k0) (ck k0)),
          KField.add_assoc (KField.mul (ck k0) (ck k0))]
      exact hsq0
    rcases hfs (ck k0) (q_pure ⟨1, by omega⟩) (q_pure ⟨2, by omega⟩) (q_pure ⟨3, by omega⟩) hfour with ⟨_, h1, h2, h3⟩
    rcases hq_pure_nz with ⟨⟨iv, hiv⟩, hi⟩
    match iv, hiv with
    | 0, _ => exact hi hq_pure0
    | 1, _ => exact hi h1
    | 2, _ => exact hi h2
    | 3, _ => exact hi h3

/-- EXACT RANK THEOREM FOR HAMILTON QUATERNIONS `H_F` OVER EVERY 4-SQUARE-POSITIVE FIELD `F`:
    `R_F(H_F) = 8`! -/
theorem quat_exact_rank8_of_four_sq (hfs : FourSqPos F) :
    Nonempty (QuatScheme F 8) ∧ (forall R, QuatScheme F R -> 8 ≤ R) :=
  ⟨⟨quat_rank8_of_two_ne_zero (two_ne_zero_of_four_sq hfs)⟩, fun _ S => quat_rank_ge8_of_four_sq hfs S⟩

end FieldBasics

/-! ## Section 5: Concrete Prime Fields `F_3, F_5, F_7`, Exact Rational Field `QRat`, & Strict Field Splitting -/

/-- Prime field `F_p` for `p in {3, 5, 7}` via `Fin p`. -/
abbrev F3 := Fin 3
abbrev F5 := Fin 5
abbrev F7 := Fin 7

instance : KField F3 where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by omega)⟩
  inv a := a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  zero_ne_one := by decide

instance : KField F5 where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(5 - a.val) % 5, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by omega)⟩
  inv a := ⟨(a.val * a.val * a.val) % 5, Nat.mod_lt _ (by omega)⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  zero_ne_one := by decide

instance : KField F7 where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % 7, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(7 - a.val) % 7, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % 7, Nat.mod_lt _ (by omega)⟩
  inv a := ⟨(a.val * a.val * a.val * a.val * a.val) % 7, Nat.mod_lt _ (by omega)⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  zero_ne_one := by decide

theorem quat_F3_rank7 : Nonempty (QuatScheme F3 7) :=
  ⟨quat_rank7_of_split (⟨1, by omega⟩ : F3) (⟨1, by omega⟩ : F3) (by decide) (by decide)⟩

theorem quat_F5_rank7 : Nonempty (QuatScheme F5 7) :=
  ⟨quat_rank7_of_split (⟨2, by omega⟩ : F5) (⟨0, by omega⟩ : F5) (by decide) (by decide)⟩

theorem quat_F7_rank7 : Nonempty (QuatScheme F7 7) :=
  ⟨quat_rank7_of_split (⟨2, by omega⟩ : F7) (⟨3, by omega⟩ : F7) (by decide) (by decide)⟩

/-! ### Exact Rational Field `QRat` (Zero Mathlib, Built via `Quotient` of `(Int × {d : Int // 0 < d})`) -/

structure QPre where
  num : Int
  den : Int
  den_pos : 0 < den

def qRel (a b : QPre) : Prop := a.num * b.den = b.num * a.den

theorem qRel_refl (a : QPre) : qRel a a := rfl
theorem qRel_symm {a b : QPre} (h : qRel a b) : qRel b a := h.symm
theorem qRel_trans {a b c : QPre} (h1 : qRel a b) (h2 : qRel b c) : qRel a c := by
  unfold qRel at *
  have h : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
    _ = (b.num * a.den) * c.den := by rw [h1]
    _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
    _ = (c.num * b.den) * a.den := by rw [h2]
    _ = (c.num * a.den) * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  have hne : b.den ≠ 0 := by have := b.den_pos; omega
  exact Int.eq_of_mul_eq_mul_right hne h

instance qSetoid : Setoid QPre where
  r := qRel
  iseqv := ⟨qRel_refl, qRel_symm, qRel_trans⟩

def QRat := Quotient qSetoid

def qZero : QRat := Quotient.mk qSetoid ⟨0, 1, by omega⟩
def qOne : QRat := Quotient.mk qSetoid ⟨1, 1, by omega⟩

def qAddPre (a b : QPre) : QPre :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qNegPre (a : QPre) : QPre := ⟨-a.num, a.den, a.den_pos⟩

def qMulPre (a b : QPre) : QPre :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qInvPre (a : QPre) : QPre :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

theorem qAddPre_wd {a1 a2 b1 b2 : QPre} (ha : qRel a1 a2) (hb : qRel b1 b2) :
    qRel (qAddPre a1 b1) (qAddPre a2 b2) := by
  unfold qRel qAddPre at *; dsimp only
  have h1 : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
    calc (a1.num * b1.den) * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm b1.den a2.den, ← Int.mul_assoc]
    _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
    _ = (a2.num * b2.den) * (a1.den * b1.den) := by
          rw [Int.mul_assoc, Int.mul_comm b1.den b2.den, Int.mul_left_comm a1.den b2.den, ← Int.mul_assoc]
  have h2 : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
    calc (b1.num * a1.den) * (a2.den * b2.den)
        = (b1.num * b2.den) * (a1.den * a2.den) := by
          rw [Int.mul_assoc, Int.mul_comm a2.den b2.den, Int.mul_left_comm a1.den b2.den, ← Int.mul_assoc]
    _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
    _ = (b2.num * a2.den) * (a1.den * b1.den) := by
          rw [Int.mul_assoc, Int.mul_comm a1.den a2.den, Int.mul_left_comm b1.den a2.den,
              ← Int.mul_assoc, Int.mul_comm b1.den a1.den]
  rw [Int.add_mul, Int.add_mul, h1, h2]

theorem qNegPre_wd {a1 a2 : QPre} (ha : qRel a1 a2) : qRel (qNegPre a1) (qNegPre a2) := by
  unfold qRel qNegPre at *; dsimp only; rw [Int.neg_mul, Int.neg_mul, ha]

theorem qMulPre_wd {a1 a2 b1 b2 : QPre} (ha : qRel a1 a2) (hb : qRel b1 b2) :
    qRel (qMulPre a1 b1) (qMulPre a2 b2) := by
  unfold qRel qMulPre at *; dsimp only
  calc (a1.num * b1.num) * (a2.den * b2.den) = (a1.num * a2.den) * (b1.num * b2.den) := by
        rw [Int.mul_assoc, ← Int.mul_assoc b1.num, Int.mul_comm b1.num a2.den, Int.mul_assoc a2.den, ← Int.mul_assoc]
  _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
  _ = (a2.num * b2.num) * (a1.den * b1.den) := by
        rw [Int.mul_assoc, ← Int.mul_assoc a1.den, Int.mul_comm a1.den b2.num, Int.mul_assoc b2.num, ← Int.mul_assoc]

theorem qInvPre_wd {a1 a2 : QPre} (ha : qRel a1 a2) : qRel (qInvPre a1) (qInvPre a2) := by
  unfold qRel qInvPre at *
  have hd1 := a1.den_pos; have hd2 := a2.den_pos
  by_cases h1 : 0 < a1.num
  · have h2 : 0 < a2.num := by
      have hp : 0 < a1.num * a2.den := Int.mul_pos h1 hd2
      rw [ha] at hp
      exact Classical.byContradiction fun hn => by
        have hle : a2.num ≤ 0 := by omega
        have hmul : a2.num * a1.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
    simp only [h1, h2, dite_true]
    rw [Int.mul_comm a1.den a2.num, Int.mul_comm a2.den a1.num]; exact ha.symm
  · by_cases h1n : a1.num < 0
    · have h2n : a2.num < 0 := by
        have hp : 0 < (-a1.num) * a2.den := Int.mul_pos (by omega) hd2
        rw [Int.neg_mul, ha, ← Int.neg_mul] at hp
        exact Classical.byContradiction fun hn => by
          have hge : 0 ≤ a2.num := by omega
          have hmul : (-a2.num) * a1.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
      have h2p : ¬ (0 < a2.num) := by omega
      simp only [h1, h1n, h2p, h2n, dite_false, dite_true]
      rw [Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_neg,
          Int.mul_comm a1.den a2.num, Int.mul_comm a2.den a1.num]; exact ha.symm
    · have ha1z : a1.num = 0 := by omega
      have ha2z : a2.num = 0 := by
        rw [ha1z, Int.zero_mul] at ha
        exact Int.eq_of_mul_eq_mul_right (by omega : a1.den ≠ 0) (by rw [Int.zero_mul]; exact ha.symm)
      have h2p : ¬ (0 < a2.num) := by omega
      have h2n : ¬ (a2.num < 0) := by omega
      simp only [h1, h1n, h2p, h2n, dite_false]

instance : KField QRat where
  zero := qZero
  one := qOne
  add := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qAddPre a b))
    (fun _ _ _ _ ha hb => Quotient.sound (qAddPre_wd ha hb))
  neg := Quotient.lift (fun a => Quotient.mk qSetoid (qNegPre a))
    (fun _ _ ha => Quotient.sound (qNegPre_wd ha))
  mul := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qMulPre a b))
    (fun _ _ _ _ ha hb => Quotient.sound (qMulPre_wd ha hb))
  inv := Quotient.lift (fun a => Quotient.mk qSetoid (qInvPre a))
    (fun _ _ ha => Quotient.sound (qInvPre_wd ha))
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    show qRel (qAddPre (qAddPre x y) z) (qAddPre x (qAddPre y z))
    unfold qRel qAddPre; dsimp only
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    simp only [Int.add_assoc]
    congr 1
    · ac_rfl
    · congr 1
      · ac_rfl
      · ac_rfl)
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    show qRel (qAddPre x y) (qAddPre y x)
    unfold qRel qAddPre; dsimp only; rw [Int.add_comm (x.num * y.den), Int.mul_comm x.den y.den])
  zero_add := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    show qRel (qAddPre ⟨0, 1, by omega⟩ x) x
    unfold qRel qAddPre; dsimp only; simp only [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul])
  add_left_neg := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    show qRel (qAddPre (qNegPre x) x) ⟨0, 1, by omega⟩
    unfold qRel qAddPre qNegPre; dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul])
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    show qRel (qMulPre (qMulPre x y) z) (qMulPre x (qMulPre y z))
    unfold qRel qMulPre; dsimp only; simp only [Int.mul_assoc])
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    show qRel (qMulPre x y) (qMulPre y x)
    unfold qRel qMulPre; dsimp only; rw [Int.mul_comm x.num y.num, Int.mul_comm x.den y.den])
  one_mul := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    show qRel (qMulPre ⟨1, 1, by omega⟩ x) x
    unfold qRel qMulPre; dsimp only; simp only [Int.one_mul])
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    show qRel (qMulPre x (qAddPre y z)) (qAddPre (qMulPre x y) (qMulPre x z))
    unfold qRel qMulPre qAddPre; dsimp only
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1
    · ac_rfl
    · ac_rfl)
  mul_inv_cancel := fun a ha => Quotient.inductionOn a (fun x hx => Quotient.sound (by
    have hnz : x.num ≠ 0 := fun hz => hx (Quotient.sound (by
      show qRel x ⟨0, 1, by omega⟩
      unfold qRel; dsimp only; rw [hz, Int.zero_mul, Int.zero_mul]))
    show qRel (qMulPre x (qInvPre x)) ⟨1, 1, by omega⟩
    unfold qRel qMulPre qInvPre
    by_cases hp : 0 < x.num
    · simp only [hp, dite_true]; rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, dite_false, dite_true]
      rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm])) ha
  zero_ne_one := fun h => by
    have hrel : qRel ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩ := Quotient.exact h
    unfold qRel at hrel; dsimp only at hrel; omega

/-- `QRat` satisfies `FourSqPos` (`a^2 + b^2 + c^2 + d^2 = 0 -> a = b = c = d = 0`)! -/
theorem four_sq_QRat : FourSqPos QRat := by
  intro a b c d
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.inductionOn d fun w h => ?_
  -- Clear denominators: (x.num*y.den*z.den*w.den)^2 + ... = 0 in Int!
  have hrel : qRel (qAddPre (qAddPre (qAddPre (qMulPre x x) (qMulPre y y)) (qMulPre z z)) (qMulPre w w))
                   ⟨0, 1, by omega⟩ := Quotient.exact h
  unfold qRel qAddPre qMulPre at hrel; dsimp only at hrel
  rw [Int.mul_one, Int.zero_mul] at hrel
  have sq_nonneg : forall n : Int, 0 ≤ n * n := fun n => by
    by_cases h : 0 ≤ n
    · exact Int.mul_nonneg h h
    · have h2 : 0 ≤ -n := by omega
      have h3 := Int.mul_nonneg h2 h2
      rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
  have hx2 : 0 ≤ x.num * x.num := sq_nonneg x.num
  have hy2 : 0 ≤ y.num * y.num := sq_nonneg y.num
  have hz2 : 0 ≤ z.num * z.num := sq_nonneg z.num
  have hw2 : 0 ≤ w.num * w.num := sq_nonneg w.num
  have hdx2 : 0 < x.den * x.den := Int.mul_pos x.den_pos x.den_pos
  have hdy2 : 0 < y.den * y.den := Int.mul_pos y.den_pos y.den_pos
  have hdz2 : 0 < z.den * z.den := Int.mul_pos z.den_pos z.den_pos
  have hdw2 : 0 < w.den * w.den := Int.mul_pos w.den_pos w.den_pos
  have ht1 : 0 ≤ (x.num * x.num) * (y.den * y.den) := Int.mul_nonneg hx2 (by omega)
  have ht2 : 0 ≤ (y.num * y.num) * (x.den * x.den) := Int.mul_nonneg hy2 (by omega)
  have ht3 : 0 ≤ (z.num * z.num) * ((x.den * x.den) * (y.den * y.den)) :=
    Int.mul_nonneg hz2 (by have := Int.mul_pos hdx2 hdy2; omega)
  have ht4 : 0 ≤ (w.num * w.num) * (((x.den * x.den) * (y.den * y.den)) * (z.den * z.den)) :=
    Int.mul_nonneg hw2 (by have := Int.mul_pos (Int.mul_pos hdx2 hdy2) hdz2; omega)
  have hA : 0 ≤ ((x.num * x.num * (y.den * y.den) + y.num * y.num * (x.den * x.den)) * (z.den * z.den) +
                 z.num * z.num * (x.den * x.den * (y.den * y.den))) * (w.den * w.den) := by
    have h12 : 0 ≤ x.num * x.num * (y.den * y.den) + y.num * y.num * (x.den * x.den) := Int.add_nonneg ht1 ht2
    have h123 : 0 ≤ (x.num * x.num * (y.den * y.den) + y.num * y.num * (x.den * x.den)) * (z.den * z.den) +
                    z.num * z.num * (x.den * x.den * (y.den * y.den)) :=
      Int.add_nonneg (Int.mul_nonneg h12 (by omega)) ht3
    exact Int.mul_nonneg h123 (by omega)
  have hA0 : ((x.num * x.num * (y.den * y.den) + y.num * y.num * (x.den * x.den)) * (z.den * z.den) +
              z.num * z.num * (x.den * x.den * (y.den * y.den))) * (w.den * w.den) = 0 := by omega
  have hw0 : w.num * w.num * ((x.den * x.den * (y.den * y.den)) * (z.den * z.den)) = 0 := by omega
  have h123_0 : (x.num * x.num * (y.den * y.den) + y.num * y.num * (x.den * x.den)) * (z.den * z.den) +
                z.num * z.num * (x.den * x.den * (y.den * y.den)) = 0 :=
    Int.eq_of_mul_eq_mul_right (by omega : w.den * w.den ≠ 0) (by rw [Int.zero_mul]; exact hA0)
  have h12_z0 : (x.num * x.num * (y.den * y.den) + y.num * y.num * (x.den * x.den)) * (z.den * z.den) = 0 := by
    have h12 : 0 ≤ (x.num * x.num * (y.den * y.den) + y.num * y.num * (x.den * x.den)) * (z.den * z.den) :=
      Int.mul_nonneg (Int.add_nonneg ht1 ht2) (by omega)
    omega
  have hz0 : z.num * z.num * (x.den * x.den * (y.den * y.den)) = 0 := by omega
  have h12_0 : x.num * x.num * (y.den * y.den) + y.num * y.num * (x.den * x.den) = 0 :=
    Int.eq_of_mul_eq_mul_right (by omega : z.den * z.den ≠ 0) (by rw [Int.zero_mul]; exact h12_z0)
  have hx0 : x.num * x.num * (y.den * y.den) = 0 := by omega
  have hy0 : y.num * y.num * (x.den * x.den) = 0 := by omega
  have sq_zero : forall (m k : Int), 0 < k -> m * m * k = 0 -> m = 0 := fun m k hk hm => by
    have hm2 : m * m = 0 := Int.eq_of_mul_eq_mul_right (by omega : k ≠ 0) (by rw [Int.zero_mul]; exact hm)
    exact Classical.byContradiction fun hne => by
      by_cases hp : 0 < m
      · have := Int.mul_pos hp hp; omega
      · have hn : 0 < -m := by omega
        have := Int.mul_pos hn hn; rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this; omega
  have hxn : x.num = 0 := sq_zero x.num (y.den * y.den) hdy2 hx0
  have hyn : y.num = 0 := sq_zero y.num (x.den * x.den) hdx2 hy0
  have hzn : z.num = 0 := sq_zero z.num (x.den * x.den * (y.den * y.den)) (Int.mul_pos hdx2 hdy2) hz0
  have hwn : w.num = 0 := sq_zero w.num ((x.den * x.den * (y.den * y.den)) * (z.den * z.den))
    (Int.mul_pos (Int.mul_pos hdx2 hdy2) hdz2) hw0
  refine ⟨Quotient.sound (by show qRel x ⟨0, 1, by omega⟩; unfold qRel; dsimp only; rw [hxn, Int.zero_mul, Int.zero_mul]),
          Quotient.sound (by show qRel y ⟨0, 1, by omega⟩; unfold qRel; dsimp only; rw [hyn, Int.zero_mul, Int.zero_mul]),
          Quotient.sound (by show qRel z ⟨0, 1, by omega⟩; unfold qRel; dsimp only; rw [hzn, Int.zero_mul, Int.zero_mul]),
          Quotient.sound (by show qRel w ⟨0, 1, by omega⟩; unfold qRel; dsimp only; rw [hwn, Int.zero_mul, Int.zero_mul])⟩

/-- STRICT FIELD-SPLITTING DICHOTOMY FOR HAMILTON QUATERNIONS:
    `R_{F_3}(H_{F_3}) <= 7`, `R_{F_5}(H_{F_5}) <= 7`, `R_{F_7}(H_{F_7}) <= 7`,
    WHEREAS `R_Q(H_Q) = 8` EXACTLY! -/
theorem quat_strict_split_F3_vs_Q :
    Nonempty (QuatScheme F3 7) ∧ Nonempty (QuatScheme F5 7) ∧ Nonempty (QuatScheme F7 7) ∧
    Nonempty (QuatScheme QRat 8) ∧ (forall R, QuatScheme QRat R -> 8 ≤ R) :=
  ⟨quat_F3_rank7, quat_F5_rank7, quat_F7_rank7,
   (quat_exact_rank8_of_four_sq four_sq_QRat).1,
   (quat_exact_rank8_of_four_sq four_sq_QRat).2⟩

/-! ## Section 6: Five Literal Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: Hamilton quaternions over `Q` CANNOT have a rank-7 scheme (`7 < 8`). -/
theorem neg_ctrl_quat_Q_rank7_impossible : ¬ Nonempty (QuatScheme QRat 7) := by
  rintro ⟨S⟩; have h := quat_rank_ge8_of_four_sq four_sq_QRat S; omega

/-- Negative Control 2: Hamilton quaternions over ANY 4-square-positive field `F` CANNOT have rank 6. -/
theorem neg_ctrl_quat_four_sq_rank6_impossible {F : Type} [KField F] (hfs : FourSqPos F) :
    ¬ Nonempty (QuatScheme F 6) := by
  rintro ⟨S⟩; have h := quat_rank_ge8_of_four_sq hfs S; omega

/-- Negative Control 3: Dropping term `t0` (`r = 0`) from the 8-term Howell-Lafon scheme breaks the
    integer contraction identity at `(x = 2, y = 2, c = 0)` (`0 != -2`) (ZERO AXIOMS). -/
theorem neg_ctrl_quat_drop_t0_fails :
    ¬ (forall (x y c : Fin 4),
        isum (fun r : Fin 7 => q8U r.succ x * q8V r.succ y * q8W2 r.succ c) = 2 * qDelta x y c) := by
  decide

/-- Negative Control 4: `F_3` violates `FourSqPos` at `(1, 1, 1, 0)` (`1^2 + 1^2 + 1^2 + 0^2 = 0`),
    explaining why `H_{F_3}` splits as `M_2(F_3)` and collapses to rank 7! -/
theorem neg_ctrl_F3_not_four_sq : ¬ FourSqPos F3 := by
  intro hfs
  have h := hfs ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ (by decide)
  exact absurd h.1 (by decide)

/-- Negative Control 5: `F_5` violates `FourSqPos` at `(2, 1, 0, 0)` (`2^2 + 1^2 + 0^2 + 0^2 = 0`),
    explaining why `H_{F_5}` splits as `M_2(F_5)` and collapses to rank 7! -/
theorem neg_ctrl_F5_not_four_sq : ¬ FourSqPos F5 := by
  intro hfs
  have h := hfs ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ (by decide)
  exact absurd h.1 (by decide)

#print axioms quat_rank8_of_two_ne_zero
#print axioms quat_iso_mat2_of_sq_sum_neg_one
#print axioms quat_rank7_of_split
#print axioms quat_rank_ge8_of_four_sq
#print axioms quat_exact_rank8_of_four_sq
#print axioms four_sq_QRat
#print axioms quat_strict_split_F3_vs_Q
#print axioms neg_ctrl_quat_Q_rank7_impossible
#print axioms neg_ctrl_quat_four_sq_rank6_impossible
#print axioms neg_ctrl_quat_drop_t0_fails
#print axioms neg_ctrl_F3_not_four_sq
#print axioms neg_ctrl_F5_not_four_sq

end QuaternionRankDichotomyW25
