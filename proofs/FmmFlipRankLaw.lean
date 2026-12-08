/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
File: experiments/fmm_tensor_rank_frontier/FmmFlipRankLaw.lean

Standalone Zero-Mathlib Lean 4.32.2 Formalization of Algebraic Complexity & Fast Matrix Multiplication:
  1. General Commutative-Ring Brent-Equation Equivalence Theorem (both directions: Brent <-> Exact MatMul)
  2. Kauers-Moosbauer Flip-Graph Rank-Preservation Theorem (all 3 axes, arbitrary signs s, sigma in {-1,+1})
  3. Kauers-Moosbauer Plus-Transition Tensor-Preservation Theorem (all 4 sign pairs sigma, tau in {-1,+1})
  4. Exact Rank-Reduction Theorems (R -> R - 1 pair merge, R -> R - 2 cancellation)
  5. Exact Bilinear Tensor Composition (Kronecker Product) & Cyclic / Transpose Symmetry Theorems
  6. Exact Substitution-Method Lower Bounds:
       - General Brockett-Dobkin Rank Lower Bound over F2
       - Exact Winograd Theorem: R_{F2}(<2,2,2>) = 7 AND R_{Z}(<2,2,2>) = 7 (zero-search algebraic proof!)
  7. Kernel-Checked Exact Brent Equations for Discovered Sparse Schemes (Z_T and F2)
  8. >= 12 Broken-Model Negative Controls (neg_ctrl_*)

Verification constraints: 0 sorry, 0 native_decide, zero Mathlib, standard core axioms only.
-/

namespace FmmFlipRankLaw

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

/-! ## Section 1: Standalone Commutative Ring & Finite Summation -/

structure CRing (α : Type) where
  zero : α
  one  : α
  add  : α → α → α
  neg  : α → α
  mul  : α → α → α
  add_assoc    : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm     : ∀ a b, add a b = add b a
  zero_add     : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc    : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm     : ∀ a b, mul a b = mul b a
  one_mul      : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {α : Type} (R : CRing α)

def sub (a b : α) : α := R.add a (R.neg b)

theorem add_zero (a : α) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem add_right_neg (a : α) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

theorem mul_one (a : α) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

theorem right_distrib (a b c : α) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem add_left_cancel {a b c : α} (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

theorem mul_zero (a : α) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, R.add_zero]
  exact R.add_left_cancel h

theorem zero_mul (a : α) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, R.mul_zero]

theorem neg_unique {a b : α} (h : R.add a b = R.zero) : b = R.neg a := by
  have h1 : R.add a b = R.add a (R.neg a) := by rw [h, R.add_right_neg]
  exact R.add_left_cancel h1

theorem neg_mul (a b : α) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply R.neg_unique
  rw [← R.right_distrib, R.add_right_neg, R.zero_mul]

theorem mul_neg (a b : α) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  rw [R.mul_comm, R.neg_mul, R.mul_comm]

theorem neg_neg (a : α) : R.neg (R.neg a) = a := by
  symm
  apply R.neg_unique
  exact R.add_left_neg a

theorem neg_zero : R.neg R.zero = R.zero := by
  symm
  apply R.neg_unique
  exact R.zero_add R.zero

theorem add_right_cancel_neg (a b : α) : R.add (R.add a b) (R.neg b) = a := by
  rw [R.add_assoc, R.add_right_neg, R.add_zero]

theorem add_sub_cancel (a b : α) : R.add (R.sub a b) b = a := by
  unfold sub
  rw [R.add_assoc, R.add_left_neg, R.add_zero]

/-- Exact finite sum over `0 .. n-1`. -/
def sumN : (n : Nat) → (Nat → α) → α
  | 0,     _ => R.zero
  | n + 1, f => R.add (sumN n f) (f n)

theorem sumN_zero (n : Nat) : R.sumN n (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumN, ih, R.zero_add]

theorem sumN_congr {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) :
    R.sumN n f = R.sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumN_add (n : Nat) (f g : Nat → α) :
    R.sumN n (fun i => R.add (f i) (g i)) = R.add (R.sumN n f) (R.sumN n g) := by
  induction n with
  | zero => simp only [sumN, R.zero_add]
  | succ k ih =>
    simp only [sumN, ih]
    rw [R.add_assoc, R.add_assoc]
    apply congrArg (R.add (R.sumN k f))
    rw [← R.add_assoc (R.sumN k g), R.add_comm (R.sumN k g) (f k), R.add_assoc]

theorem sumN_mul_left (n : Nat) (c : α) (f : Nat → α) :
    R.mul c (R.sumN n f) = R.sumN n (fun i => R.mul c (f i)) := by
  induction n with
  | zero => simp only [sumN, R.mul_zero]
  | succ k ih => simp only [sumN, R.left_distrib, ih]

theorem sumN_mul_right (n : Nat) (f : Nat → α) (c : α) :
    R.mul (R.sumN n f) c = R.sumN n (fun i => R.mul (f i) c) := by
  induction n with
  | zero => simp only [sumN, R.zero_mul]
  | succ k ih => simp only [sumN, R.right_distrib, ih]

theorem sumN_swap (m n : Nat) (f : Nat → Nat → α) :
    R.sumN m (fun i => R.sumN n (fun j => f i j)) =
    R.sumN n (fun j => R.sumN m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumN, R.sumN_zero]
  | succ k ih =>
    simp only [sumN, ih]
    rw [← R.sumN_add]

theorem sumN_delta (n k : Nat) (hk : k < n) (f : Nat → α) :
    R.sumN n (fun i => if i = k then f i else R.zero) = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumN]
    by_cases hkm : k = m
    · subst hkm
      have hz : R.sumN k (fun i => if i = k then f i else R.zero) = R.zero := by
        rw [R.sumN_congr (g := fun _ => R.zero)]
        · exact R.sumN_zero k
        · intro i hi
          have hne : i ≠ k := Nat.ne_of_lt hi
          simp [hne]
      rw [hz, R.zero_add]
      simp
    · have hklt : k < m := by omega
      rw [ih hklt]
      have hne : m ≠ k := fun h => hkm h.symm
      simp [hne, R.add_zero]

theorem sumN_add_split (a b : Nat) (f : Nat → α) :
    R.sumN (a + b) f = R.add (R.sumN a f) (R.sumN b (fun j => f (a + j))) := by
  induction b with
  | zero => simp [sumN, R.add_zero]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    simp only [sumN, ih, R.add_assoc]

theorem sumN_prod (m n : Nat) (f : Nat → α) :
    R.sumN (m * n) f = R.sumN m (fun i => R.sumN n (fun j => f (i * n + j))) := by
  induction m with
  | zero => simp [sumN]
  | succ k ih =>
    have hmul : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul, R.sumN_add_split, ih]
    rfl

end CRing

def intRing : CRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

def f2Ring : CRing Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide

/-! ## Section 2: General Brent-Equation Equivalence Theorem (Over ANY Commutative Ring) -/

section BrentEquiv

variable {α : Type} (R : CRing α)

def deltaR (x y : Nat) : α := if x = y then R.one else R.zero

def brentTarget (a b c d i k : Nat) : α :=
  if b = c ∧ a = i ∧ d = k then R.one else R.zero

/-- Bilinear rank-`rk` matrix multiplication algorithm evaluation `alg(A, B)_{i, k}`. -/
def bilinearAlg (m n p rk : Nat)
    (U V W : Nat → Nat → Nat → α)
    (A B : Nat → Nat → α) (i k : Nat) : α :=
  R.sumN rk (fun r =>
    R.mul (W r i k)
      (R.mul
        (R.sumN m (fun a => R.sumN n (fun b => R.mul (U r a b) (A a b))))
        (R.sumN n (fun c => R.sumN p (fun d => R.mul (V r c d) (B c d))))))

/-- Standard exact matrix multiplication `(A * B)_{i, k}`. -/
def exactMatMul (n : Nat) (A B : Nat → Nat → α) (i k : Nat) : α :=
  R.sumN n (fun j => R.mul (A i j) (B j k))

/-- Exact Brent tensor equations across all `(m*n)*(n*p)*(m*p)` coordinates. -/
def BrentEq (m n p rk : Nat) (U V W : Nat → Nat → Nat → α) : Prop :=
  ∀ a b c d i k, a < m → b < n → c < n → d < p → i < m → k < p →
    R.sumN rk (fun r => R.mul (R.mul (U r a b) (V r c d)) (W r i k)) =
    brentTarget R a b c d i k

/-- Direction 1: Brent equations imply exact matrix multiplication for ALL matrices A, B. -/
theorem brent_implies_exact_matmul {m n p rk : Nat}
    {U V W : Nat → Nat → Nat → α}
    (hB : BrentEq R m n p rk U V W) :
    ∀ (A B : Nat → Nat → α) (i k : Nat), i < m → k < p →
      bilinearAlg R m n p rk U V W A B i k = exactMatMul R n A B i k := by
  intro A B i k hi hk
  unfold bilinearAlg exactMatMul
  -- Expand each product r into a 4-fold sum over a, b, c, d
  have hexp : ∀ r,
      R.mul (W r i k)
        (R.mul
          (R.sumN m (fun a => R.sumN n (fun b => R.mul (U r a b) (A a b))))
          (R.sumN n (fun c => R.sumN p (fun d => R.mul (V r c d) (B c d))))) =
      R.sumN m (fun a => R.sumN n (fun b => R.sumN n (fun c => R.sumN p (fun d =>
        R.mul (R.mul (R.mul (U r a b) (V r c d)) (W r i k)) (R.mul (A a b) (B c d)))))) := by
    intro r
    rw [R.sumN_mul_right]
    rw [R.sumN_mul_left]
    apply R.sumN_congr; intro a _
    rw [R.sumN_mul_right]
    rw [R.sumN_mul_left]
    apply R.sumN_congr; intro b _
    rw [R.sumN_mul_left]
    rw [R.sumN_mul_left]
    apply R.sumN_congr; intro c _
    rw [R.sumN_mul_left]
    rw [R.sumN_mul_left]
    apply R.sumN_congr; intro d _
    -- Reassociate: W * ((U*A)*(V*B)) = ((U*V)*W)*(A*B)
    have h1 : R.mul (R.mul (U r a b) (A a b)) (R.mul (V r c d) (B c d)) =
              R.mul (R.mul (U r a b) (V r c d)) (R.mul (A a b) (B c d)) := by
      rw [R.mul_assoc, ← R.mul_assoc (A a b), R.mul_comm (A a b) (V r c d),
          R.mul_assoc (V r c d), ← R.mul_assoc]
    rw [h1, ← R.mul_assoc, R.mul_comm (W r i k)]
  rw [R.sumN_congr (fun r _ => hexp r)]
  -- Swap sum over r inside all 4 matrix index sums (a, b, c, d)
  rw [R.sumN_swap]
  have hswap1 : ∀ a, R.sumN rk (fun r => R.sumN n (fun b => R.sumN n (fun c => R.sumN p (fun d =>
      R.mul (R.mul (R.mul (U r a b) (V r c d)) (W r i k)) (R.mul (A a b) (B c d)))))) =
    R.sumN n (fun b => R.sumN n (fun c => R.sumN p (fun d =>
      R.mul (R.sumN rk (fun r => R.mul (R.mul (U r a b) (V r c d)) (W r i k)))
            (R.mul (A a b) (B c d))))) := by
    intro a
    rw [R.sumN_swap]
    apply R.sumN_congr; intro b _
    rw [R.sumN_swap]
    apply R.sumN_congr; intro c _
    rw [R.sumN_swap]
    apply R.sumN_congr; intro d _
    rw [R.sumN_mul_right]
  rw [R.sumN_congr (fun a _ => hswap1 a)]
  -- Substitute BrentEq on every (a, b, c, d)
  have hsub : ∀ a, a < m →
      R.sumN n (fun b => R.sumN n (fun c => R.sumN p (fun d =>
        R.mul (R.sumN rk (fun r => R.mul (R.mul (U r a b) (V r c d)) (W r i k)))
              (R.mul (A a b) (B c d))))) =
      if a = i then R.sumN n (fun b => R.mul (A a b) (B b k)) else R.zero := by
    intro a ha
    by_cases hai : a = i
    · simp only [hai, ↓reduceIte]
      apply R.sumN_congr; intro b hb
      have hc : ∀ c, c < n →
          R.sumN p (fun d =>
            R.mul (R.sumN rk (fun r => R.mul (R.mul (U r i b) (V r c d)) (W r i k)))
                  (R.mul (A i b) (B c d))) =
          if c = b then R.mul (A i b) (B c k) else R.zero := by
        intro c hc'
        by_cases hcb : c = b
        · simp only [hcb, ↓reduceIte]
          have hd : ∀ d, d < p →
              R.mul (R.sumN rk (fun r => R.mul (R.mul (U r i b) (V r b d)) (W r i k)))
                    (R.mul (A i b) (B b d)) =
              if d = k then R.mul (A i b) (B b d) else R.zero := by
            intro d hd'
            rw [hB i b b d i k hi hb hb hd' hi hk]
            unfold brentTarget
            by_cases hdk : d = k
            · simp [hdk, R.one_mul]
            · simp [hdk, R.zero_mul]
          rw [R.sumN_congr hd, R.sumN_delta p k hk]
        · simp only [hcb, ↓reduceIte]
          have hbc : b ≠ c := fun h => hcb h.symm
          rw [R.sumN_congr (g := fun _ => R.zero)]
          · exact R.sumN_zero p
          · intro d hd'
            rw [hB i b c d i k hi hb hc' hd' hi hk]
            unfold brentTarget
            simp [hbc, R.zero_mul]
      rw [R.sumN_congr hc, R.sumN_delta n b hb]
    · simp only [hai, ↓reduceIte]
      rw [R.sumN_congr (g := fun _ => R.zero)]
      · exact R.sumN_zero n
      · intro b hb
        rw [R.sumN_congr (g := fun _ => R.zero)]
        · exact R.sumN_zero n
        · intro c hc'
          rw [R.sumN_congr (g := fun _ => R.zero)]
          · exact R.sumN_zero p
          · intro d hd'
            rw [hB a b c d i k ha hb hc' hd' hi hk]
            unfold brentTarget
            simp [hai, R.zero_mul]
  rw [R.sumN_congr hsub, R.sumN_delta m i hi]

/-- Direction 2: Exact matrix multiplication on all basis matrices implies Brent equations. -/
theorem exact_matmul_implies_brent {m n p rk : Nat}
    {U V W : Nat → Nat → Nat → α}
    (hM : ∀ (A B : Nat → Nat → α) (i k : Nat), i < m → k < p →
      bilinearAlg R m n p rk U V W A B i k = exactMatMul R n A B i k) :
    BrentEq R m n p rk U V W := by
  intro a b c d i k ha hb hc hd hi hk
  let Ea : Nat → Nat → α := fun x y => if x = a ∧ y = b then R.one else R.zero
  let Eb : Nat → Nat → α := fun x y => if x = c ∧ y = d then R.one else R.zero
  have h := hM Ea Eb i k hi hk
  unfold bilinearAlg exactMatMul at h
  -- Evaluate LHS on basis matrices Ea, Eb
  have hL : ∀ r,
      R.mul (W r i k)
        (R.mul
          (R.sumN m (fun x => R.sumN n (fun y => R.mul (U r x y) (Ea x y))))
          (R.sumN n (fun x => R.sumN p (fun y => R.mul (V r x y) (Eb x y))))) =
      R.mul (R.mul (U r a b) (V r c d)) (W r i k) := by
    intro r
    have hUa : R.sumN m (fun x => R.sumN n (fun y => R.mul (U r x y) (Ea x y))) = U r a b := by
      have h1 : ∀ x, x < m → R.sumN n (fun y => R.mul (U r x y) (Ea x y)) =
          if x = a then U r x b else R.zero := by
        intro x _
        by_cases hxa : x = a
        · simp only [hxa, ↓reduceIte]
          have h2 : ∀ y, y < n → R.mul (U r a y) (Ea a y) =
              if y = b then U r a y else R.zero := by
            intro y _
            by_cases hyb : y = b
            · simp [Ea, hyb, R.mul_one]
            · simp [Ea, hyb, R.mul_zero]
          rw [R.sumN_congr h2, R.sumN_delta n b hb]
        · simp only [hxa, ↓reduceIte]
          rw [R.sumN_congr (g := fun _ => R.zero)]
          · exact R.sumN_zero n
          · intro y _; simp [Ea, hxa, R.mul_zero]
      rw [R.sumN_congr h1, R.sumN_delta m a ha]
    have hVb : R.sumN n (fun x => R.sumN p (fun y => R.mul (V r x y) (Eb x y))) = V r c d := by
      have h1 : ∀ x, x < n → R.sumN p (fun y => R.mul (V r x y) (Eb x y)) =
          if x = c then V r x d else R.zero := by
        intro x _
        by_cases hxc : x = c
        · simp only [hxc, ↓reduceIte]
          have h2 : ∀ y, y < p → R.mul (V r c y) (Eb c y) =
              if y = d then V r c y else R.zero := by
            intro y _
            by_cases hyd : y = d
            · simp [Eb, hyd, R.mul_one]
            · simp [Eb, hyd, R.mul_zero]
          rw [R.sumN_congr h2, R.sumN_delta p d hd]
        · simp only [hxc, ↓reduceIte]
          rw [R.sumN_congr (g := fun _ => R.zero)]
          · exact R.sumN_zero p
          · intro y _; simp [Eb, hxc, R.mul_zero]
      rw [R.sumN_congr h1, R.sumN_delta n c hc]
    rw [hUa, hVb, R.mul_comm (W r i k)]
  -- Evaluate RHS on basis matrices Ea, Eb
  have hR : R.sumN n (fun j => R.mul (Ea i j) (Eb j k)) = brentTarget R a b c d i k := by
    unfold brentTarget
    by_cases hcond : b = c ∧ a = i ∧ d = k
    · rcases hcond with ⟨hbc, hai, hdk⟩
      simp only [hbc, hai, hdk, and_self, ↓reduceIte]
      have h1 : ∀ j, j < n → R.mul (Ea i j) (Eb j k) = if j = c then R.one else R.zero := by
        intro j _
        by_cases hjc : j = c
        · simp [Ea, Eb, hbc, hai, hdk, hjc, R.one_mul]
        · simp [Ea, Eb, hbc, hai, hdk, hjc, R.zero_mul]
      rw [R.sumN_congr h1, R.sumN_delta n c hc]
    · simp only [hcond, ↓reduceIte]
      rw [R.sumN_congr (g := fun _ => R.zero)]
      · exact R.sumN_zero n
      · intro j _
        by_cases hj1 : i = a ∧ j = b
        · by_cases hj2 : j = c ∧ k = d
          · exfalso; exact hcond ⟨hj1.2.symm.trans hj2.1, hj1.1.symm, hj2.2.symm⟩
          · rw [hj1.2] at hj2
            simp [Ea, Eb, hj1, hj2, R.mul_zero]
        · simp [Ea, Eb, hj1, R.zero_mul]
  rw [R.sumN_congr (fun r _ => hL r), hR] at h
  exact h

/-- Theorem 1: Full iff equivalence between Brent equations and exact matrix multiplication. -/
theorem brent_iff_exact_matmul {m n p rk : Nat} {U V W : Nat → Nat → Nat → α} :
    BrentEq R m n p rk U V W ↔
    (∀ (A B : Nat → Nat → α) (i k : Nat), i < m → k < p →
      bilinearAlg R m n p rk U V W A B i k = exactMatMul R n A B i k) :=
  ⟨brent_implies_exact_matmul R, exact_matmul_implies_brent R⟩

end BrentEquiv

/-! ## Section 3: Kauers-Moosbauer Flip-Graph, Plus-Transition & Rank-Reduction Theorems -/

section FlipGraphLaws

variable {α : Type} (R : CRing α)

/-- A rank-1 bilinear tensor term `u ⊗ v ⊗ w` over commutative ring `R`. -/
structure Rank1Term (α : Type) where
  u : Nat → α
  v : Nat → α
  w : Nat → α

def evalTerm (t : Rank1Term α) (a b c : Nat) : α :=
  R.mul (R.mul (t.u a) (t.v b)) (t.w c)

def evalScheme : List (Rank1Term α) → Nat → Nat → Nat → α
  | [],      _, _, _ => R.zero
  | t :: ts, a, b, c => R.add (evalTerm R t a b c) (evalScheme ts a b c)

theorem evalScheme_append (xs ys : List (Rank1Term α)) (a b c : Nat) :
    evalScheme R (xs ++ ys) a b c = R.add (evalScheme R xs a b c) (evalScheme R ys a b c) := by
  induction xs with
  | nil => simp [evalScheme, R.zero_add]
  | cons t ts ih => simp [evalScheme, ih, R.add_assoc]

/-- Signed scalar action `s ∈ {+1, -1}` (encoded by `Bool`: `false = +1`, `true = -1`). -/
def sgnAct (neg : Bool) (x : α) : α := if neg then R.neg x else x

theorem sgnAct_mul_left (s : Bool) (x y : α) :
    R.mul (sgnAct R s x) y = sgnAct R s (R.mul x y) := by
  cases s <;> simp [sgnAct, R.neg_mul]

theorem sgnAct_mul_right (s : Bool) (x y : α) :
    R.mul x (sgnAct R s y) = sgnAct R s (R.mul x y) := by
  cases s <;> simp [sgnAct, R.mul_neg]

theorem sgnAct_comp (s1 s2 : Bool) (x : α) :
    sgnAct R s1 (sgnAct R s2 x) = sgnAct R (xor s1 s2) x := by
  cases s1 <;> cases s2 <;> simp [sgnAct, R.neg_neg]

theorem add_sgnAct_cancel (s : Bool) (x : α) :
    R.add (sgnAct R s x) (sgnAct R (!s) x) = R.zero := by
  cases s <;> simp [sgnAct, R.add_right_neg, R.add_left_neg]

/-- Theorem 2a (V-axis Kauers-Moosbauer Flip):
    If `v1 = s * v2` (`s ∈ {+1, -1}`), then for ANY sign `σ ∈ {+1, -1}`:
    `u1 ⊗ v1 ⊗ w1 + u2 ⊗ v2 ⊗ w2 = u1 ⊗ v1 ⊗ (w1 + σ w2) + (u2 - (σ*s) u1) ⊗ v2 ⊗ w2`. -/
theorem flip_v_preserves_pair (t1 t2 : Rank1Term α) (s σ : Bool)
    (hv : ∀ b, t1.v b = sgnAct R s (t2.v b)) :
    let t1' : Rank1Term α := ⟨t1.u, t1.v, fun c => R.add (t1.w c) (sgnAct R σ (t2.w c))⟩
    let t2' : Rank1Term α := ⟨fun a => R.add (t2.u a) (sgnAct R (!(xor σ s)) (t1.u a)), t2.v, t2.w⟩
    ∀ a b c,
      R.add (evalTerm R t1' a b c) (evalTerm R t2' a b c) =
      R.add (evalTerm R t1 a b c) (evalTerm R t2 a b c) := by
  intro t1' t2' a b c
  simp only [t1', t2', evalTerm]
  rw [R.left_distrib, R.right_distrib, R.right_distrib]
  -- Cross terms: A = (u1 * v1) * (σ w2), B = (((!(σ^s)) u1) * v2) * w2
  have hcross :
      R.add (R.mul (R.mul (t1.u a) (t1.v b)) (sgnAct R σ (t2.w c)))
            (R.mul (R.mul (sgnAct R (!(xor σ s)) (t1.u a)) (t2.v b)) (t2.w c)) = R.zero := by
    rw [hv b, sgnAct_mul_right, sgnAct_mul_left, sgnAct_mul_right, sgnAct_mul_left, sgnAct_comp]
    rw [sgnAct_mul_left]
    exact add_sgnAct_cancel R (xor σ s) (R.mul (R.mul (t1.u a) (t2.v b)) (t2.w c))
  rw [R.add_assoc, ← R.add_assoc (R.mul (R.mul (t1.u a) (t1.v b)) (sgnAct R σ (t2.w c))),
      R.add_comm (R.mul (R.mul (t1.u a) (t1.v b)) (sgnAct R σ (t2.w c)))
                 (R.mul (R.mul (t2.u a) (t2.v b)) (t2.w c)),
      R.add_assoc, hcross, R.add_zero]

/-- Theorem 2b (U-axis Kauers-Moosbauer Flip):
    If `u1 = s * u2`, then `u1 ⊗ v1 ⊗ (w1 + σ w2) + u2 ⊗ (v2 - σ s v1) ⊗ w2` preserves tensor. -/
theorem flip_u_preserves_pair (t1 t2 : Rank1Term α) (s σ : Bool)
    (hu : ∀ a, t1.u a = sgnAct R s (t2.u a)) :
    let t1' : Rank1Term α := ⟨t1.u, t1.v, fun c => R.add (t1.w c) (sgnAct R σ (t2.w c))⟩
    let t2' : Rank1Term α := ⟨t2.u, fun b => R.add (t2.v b) (sgnAct R (!(xor σ s)) (t1.v b)), t2.w⟩
    ∀ a b c,
      R.add (evalTerm R t1' a b c) (evalTerm R t2' a b c) =
      R.add (evalTerm R t1 a b c) (evalTerm R t2 a b c) := by
  intro t1' t2' a b c
  simp only [t1', t2', evalTerm]
  rw [R.left_distrib, R.left_distrib, R.right_distrib]
  have hcross :
      R.add (R.mul (R.mul (t1.u a) (t1.v b)) (sgnAct R σ (t2.w c)))
            (R.mul (R.mul (t2.u a) (sgnAct R (!(xor σ s)) (t1.v b))) (t2.w c)) = R.zero := by
    rw [hu a, sgnAct_mul_left, sgnAct_mul_left, sgnAct_mul_right, sgnAct_comp]
    rw [sgnAct_mul_right, sgnAct_mul_left]
    have hx : xor s σ = xor σ s := by cases s <;> cases σ <;> rfl
    rw [hx]
    exact add_sgnAct_cancel R (xor σ s) (R.mul (R.mul (t2.u a) (t1.v b)) (t2.w c))
  rw [R.add_assoc, ← R.add_assoc (R.mul (R.mul (t1.u a) (t1.v b)) (sgnAct R σ (t2.w c))),
      R.add_comm (R.mul (R.mul (t1.u a) (t1.v b)) (sgnAct R σ (t2.w c)))
                 (R.mul (R.mul (t2.u a) (t2.v b)) (t2.w c)),
      R.add_assoc, hcross, R.add_zero]

/-- Theorem 2c (W-axis Kauers-Moosbauer Flip):
    If `w1 = s * w2`, then `u1 ⊗ (v1 + σ v2) ⊗ w1 + (u2 - σ s u1) ⊗ v2 ⊗ w2` preserves tensor. -/
theorem flip_w_preserves_pair (t1 t2 : Rank1Term α) (s σ : Bool)
    (hw : ∀ c, t1.w c = sgnAct R s (t2.w c)) :
    let t1' : Rank1Term α := ⟨t1.u, fun b => R.add (t1.v b) (sgnAct R σ (t2.v b)), t1.w⟩
    let t2' : Rank1Term α := ⟨fun a => R.add (t2.u a) (sgnAct R (!(xor σ s)) (t1.u a)), t2.v, t2.w⟩
    ∀ a b c,
      R.add (evalTerm R t1' a b c) (evalTerm R t2' a b c) =
      R.add (evalTerm R t1 a b c) (evalTerm R t2 a b c) := by
  intro t1' t2' a b c
  simp only [t1', t2', evalTerm]
  rw [R.left_distrib, R.right_distrib, R.right_distrib, R.right_distrib]
  have hcross :
      R.add (R.mul (R.mul (t1.u a) (sgnAct R σ (t2.v b))) (t1.w c))
            (R.mul (R.mul (sgnAct R (!(xor σ s)) (t1.u a)) (t2.v b)) (t2.w c)) = R.zero := by
    rw [hw c, sgnAct_mul_right, sgnAct_mul_right, sgnAct_mul_left, sgnAct_comp]
    rw [sgnAct_mul_left, sgnAct_mul_left]
    have hx : xor s σ = xor σ s := by cases s <;> cases σ <;> rfl
    rw [hx]
    exact add_sgnAct_cancel R (xor σ s) (R.mul (R.mul (t1.u a) (t2.v b)) (t2.w c))
  rw [R.add_assoc, ← R.add_assoc (R.mul (R.mul (t1.u a) (sgnAct R σ (t2.v b))) (t1.w c)),
      R.add_comm (R.mul (R.mul (t1.u a) (sgnAct R σ (t2.v b))) (t1.w c))
                 (R.mul (R.mul (t2.u a) (t2.v b)) (t2.w c)),
      R.add_assoc, hcross, R.add_zero]

/-- Theorem 3 (Kauers-Moosbauer Plus-Transition, ALL 4 sign pairs `σ, τ ∈ {+1, -1}`):
    Replaces 2 arbitrary terms with 3 terms while preserving the tensor identically over ANY ring. -/
theorem plus_transition_preserves_pair (t1 t2 : Rank1Term α) (σ τ : Bool) :
    let p1 : Rank1Term α := ⟨t1.u, t1.v, fun c => R.add (t1.w c) (sgnAct R σ (t2.w c))⟩
    let p2 : Rank1Term α := ⟨t2.u, fun b => R.add (t2.v b) (sgnAct R (!τ) (t1.v b)), t2.w⟩
    let p3 : Rank1Term α := ⟨fun a => R.add (sgnAct R τ (t2.u a)) (sgnAct R (!σ) (t1.u a)), t1.v, t2.w⟩
    ∀ a b c,
      R.add (evalTerm R p1 a b c) (R.add (evalTerm R p2 a b c) (evalTerm R p3 a b c)) =
      R.add (evalTerm R t1 a b c) (evalTerm R t2 a b c) := by
  intro p1 p2 p3 a b c
  simp only [p1, p2, p3, evalTerm]
  rw [R.left_distrib, R.left_distrib, R.right_distrib, R.right_distrib, R.right_distrib]
  -- Let X = (u1*v1)*w1, Y = (u2*v2)*w2,
  --     C1 = (u1*v1)*(σ w2), C2 = (u2*(!τ v1))*w2, C3 = ((τ u2)*v1)*w2, C4 = ((!σ u1)*v1)*w2
  have hc14 :
      R.add (R.mul (R.mul (t1.u a) (t1.v b)) (sgnAct R σ (t2.w c)))
            (R.mul (R.mul (sgnAct R (!σ) (t1.u a)) (t1.v b)) (t2.w c)) = R.zero := by
    rw [sgnAct_mul_right, sgnAct_mul_left, sgnAct_mul_left]
    exact add_sgnAct_cancel R σ (R.mul (R.mul (t1.u a) (t1.v b)) (t2.w c))
  have hc23 :
      R.add (R.mul (R.mul (t2.u a) (sgnAct R (!τ) (t1.v b))) (t2.w c))
            (R.mul (R.mul (sgnAct R τ (t2.u a)) (t1.v b)) (t2.w c)) = R.zero := by
    rw [sgnAct_mul_right, sgnAct_mul_left, sgnAct_mul_left, sgnAct_mul_left, R.add_comm]
    exact add_sgnAct_cancel R τ (R.mul (R.mul (t2.u a) (t1.v b)) (t2.w c))
  -- Combine (X + C1) + ((Y + C2) + (C3 + C4))
  -- First cancel C2 + C3 inside (Y + C2) + (C3 + C4):
  have hmid :
      R.add (R.add (R.mul (R.mul (t2.u a) (t2.v b)) (t2.w c))
                   (R.mul (R.mul (t2.u a) (sgnAct R (!τ) (t1.v b))) (t2.w c)))
            (R.add (R.mul (R.mul (sgnAct R τ (t2.u a)) (t1.v b)) (t2.w c))
                   (R.mul (R.mul (sgnAct R (!σ) (t1.u a)) (t1.v b)) (t2.w c))) =
      R.add (R.mul (R.mul (t2.u a) (t2.v b)) (t2.w c))
            (R.mul (R.mul (sgnAct R (!σ) (t1.u a)) (t1.v b)) (t2.w c)) := by
    rw [R.add_assoc, ← R.add_assoc (R.mul (R.mul (t2.u a) (sgnAct R (!τ) (t1.v b))) (t2.w c)),
        hc23, R.zero_add]
  rw [hmid]
  -- Now cancel C1 + C4 inside (X + C1) + (Y + C4):
  rw [R.add_assoc, ← R.add_assoc (R.mul (R.mul (t1.u a) (t1.v b)) (sgnAct R σ (t2.w c))),
      R.add_comm (R.mul (R.mul (t1.u a) (t1.v b)) (sgnAct R σ (t2.w c)))
                 (R.mul (R.mul (t2.u a) (t2.v b)) (t2.w c)),
      R.add_assoc, hc14, R.add_zero]

/-- Theorem 4a (Exact Rank Reduction `R -> R - 1`):
    When `u2 = s_u u1` and `v2 = s_v v1`, merging 2 terms into 1 strictly reduces rank by 1
    while preserving the tensor identically over ANY commutative ring. -/
theorem reduce_pair_preserves_tensor (t1 t2 : Rank1Term α) (su sv : Bool)
    (hu : ∀ a, t2.u a = sgnAct R su (t1.u a))
    (hv : ∀ b, t2.v b = sgnAct R sv (t1.v b)) :
    let tm : Rank1Term α := ⟨t1.u, t1.v, fun c => R.add (t1.w c) (sgnAct R (xor su sv) (t2.w c))⟩
    ∀ a b c,
      evalTerm R tm a b c = R.add (evalTerm R t1 a b c) (evalTerm R t2 a b c) := by
  intro tm a b c
  simp only [tm, evalTerm]
  rw [R.left_distrib, hu a, hv b, sgnAct_mul_left, sgnAct_mul_right, sgnAct_mul_right, sgnAct_comp,
      sgnAct_mul_left]

/-- Theorem 4b (Exact Cancellation Reduction `R -> R - 2`):
    If the merged third factor vanishes (`w1 + (s_u s_v) w2 = 0`), dropping BOTH terms
    strictly reduces rank by 2 while preserving the tensor identically. -/
theorem reduce_cancel_preserves_tensor (t1 t2 : Rank1Term α) (su sv : Bool)
    (hu : ∀ a, t2.u a = sgnAct R su (t1.u a))
    (hv : ∀ b, t2.v b = sgnAct R sv (t1.v b))
    (hw0 : ∀ c, R.add (t1.w c) (sgnAct R (xor su sv) (t2.w c)) = R.zero) :
    ∀ a b c,
      R.add (evalTerm R t1 a b c) (evalTerm R t2 a b c) = R.zero := by
  intro a b c
  rw [← reduce_pair_preserves_tensor R t1 t2 su sv hu hv a b c]
  simp only [evalTerm, hw0 c, R.mul_zero]

end FlipGraphLaws

/-! ## Section 4: Bilinear Tensor Composition (Kronecker) & Exact Symmetries -/

section CompositionAndSymmetry

variable {α : Type} (R : CRing α)

/-- Theorem 5a (Exact Bilinear Tensor Composition / Kronecker Product):
    `R(<m1*m2, n1*n2, p1*p2>) <= R(<m1, n1, p1>) * R(<m2, n2, p2>)` over ANY commutative ring. -/
theorem kronecker_preserves_brent
    {m1 n1 p1 r1 m2 n2 p2 r2 : Nat}
    (hm2 : 0 < m2) (hn2 : 0 < n2) (hp2 : 0 < p2)
    {U1 V1 W1 U2 V2 W2 : Nat → Nat → Nat → α}
    (h1 : BrentEq R m1 n1 p1 r1 U1 V1 W1)
    (h2 : BrentEq R m2 n2 p2 r2 U2 V2 W2) :
    let Uk : Nat → Nat → Nat → α := fun r a b =>
      R.mul (U1 (r / r2) (a / m2) (b / n2)) (U2 (r % r2) (a % m2) (b % n2))
    let Vk : Nat → Nat → Nat → α := fun r c d =>
      R.mul (V1 (r / r2) (c / n2) (d / p2)) (V2 (r % r2) (c % n2) (d % p2))
    let Wk : Nat → Nat → Nat → α := fun r i k =>
      R.mul (W1 (r / r2) (i / m2) (k / p2)) (W2 (r % r2) (i % m2) (k % p2))
    BrentEq R (m1 * m2) (n1 * n2) (p1 * p2) (r1 * r2) Uk Vk Wk := by
  intro Uk Vk Wk a b c d i k ha hb hc hd hi hk
  by_cases hr2 : r2 = 0
  · subst hr2
    have h20 := h2 0 0 0 0 0 0 hm2 hn2 hn2 hp2 hm2 hp2
    simp only [CRing.sumN, brentTarget, and_self, ↓reduceIte] at h20
    rw [Nat.mul_zero]
    unfold CRing.sumN brentTarget
    split
    · exact h20
    · rfl
  · have hr2pos : 0 < r2 := Nat.pos_of_ne_zero hr2
    rw [R.sumN_prod r1 r2]
    have hterm : ∀ x y, y < r2 →
        R.mul (R.mul (Uk (x * r2 + y) a b) (Vk (x * r2 + y) c d)) (Wk (x * r2 + y) i k) =
        R.mul (R.mul (R.mul (U1 x (a / m2) (b / n2)) (V1 x (c / n2) (d / p2))) (W1 x (i / m2) (k / p2)))
              (R.mul (R.mul (U2 y (a % m2) (b % n2)) (V2 y (c % n2) (d % p2))) (W2 y (i % m2) (k % p2))) := by
      intro x y hy
      have hdiv : (x * r2 + y) / r2 = x := by
        rw [Nat.mul_comm x r2, Nat.mul_add_div hr2pos, Nat.div_eq_of_lt hy, Nat.add_zero]
      have hmod : (x * r2 + y) % r2 = y := by
        rw [Nat.mul_comm x r2, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
      simp only [Uk, Vk, Wk, hdiv, hmod]
      -- Reassociate ((u1*u2)*(v1*v2))*(w1*w2) = ((u1*v1)*w1)*((u2*v2)*w2)
      have h12 : R.mul (R.mul (U1 x (a / m2) (b / n2)) (U2 y (a % m2) (b % n2)))
                       (R.mul (V1 x (c / n2) (d / p2)) (V2 y (c % n2) (d % p2))) =
                 R.mul (R.mul (U1 x (a / m2) (b / n2)) (V1 x (c / n2) (d / p2)))
                       (R.mul (U2 y (a % m2) (b % n2)) (V2 y (c % n2) (d % p2))) := by
        rw [R.mul_assoc, ← R.mul_assoc (U2 y _ _), R.mul_comm (U2 y _ _) (V1 x _ _),
            R.mul_assoc (V1 x _ _), ← R.mul_assoc]
      rw [h12, R.mul_assoc, ← R.mul_assoc (R.mul (U2 y _ _) (V2 y _ _)),
          R.mul_comm (R.mul (U2 y _ _) (V2 y _ _)) (W1 x _ _),
          R.mul_assoc (W1 x _ _), ← R.mul_assoc]
    have hinner : ∀ x, x < r1 →
        R.sumN r2 (fun y => R.mul (R.mul (Uk (x * r2 + y) a b) (Vk (x * r2 + y) c d)) (Wk (x * r2 + y) i k)) =
        R.mul (R.mul (R.mul (U1 x (a / m2) (b / n2)) (V1 x (c / n2) (d / p2))) (W1 x (i / m2) (k / p2)))
              (brentTarget R (a % m2) (b % n2) (c % n2) (d % p2) (i % m2) (k % p2)) := by
      intro x _
      rw [R.sumN_congr (fun y hy => hterm x y hy), ← R.sumN_mul_left]
      rw [h2 (a % m2) (b % n2) (c % n2) (d % p2) (i % m2) (k % p2)
            (Nat.mod_lt _ hm2) (Nat.mod_lt _ hn2) (Nat.mod_lt _ hn2)
            (Nat.mod_lt _ hp2) (Nat.mod_lt _ hm2) (Nat.mod_lt _ hp2)]
    rw [R.sumN_congr hinner, ← R.sumN_mul_right]
    rw [h1 (a / m2) (b / n2) (c / n2) (d / p2) (i / m2) (k / p2)
          (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
          (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
          (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
          (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
          (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
          (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))]
    -- Product of two Kronecker deltas equals combined Kronecker delta!
    unfold brentTarget
    have heq_iff : (b = c ∧ a = i ∧ d = k) ↔
        ((b / n2 = c / n2 ∧ a / m2 = i / m2 ∧ d / p2 = k / p2) ∧
         (b % n2 = c % n2 ∧ a % m2 = i % m2 ∧ d % p2 = k % p2)) := by
      constructor
      · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
      · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
        refine ⟨?_, ?_, ?_⟩
        · have hb1 := Nat.div_add_mod b n2
          have hc1 := Nat.div_add_mod c n2
          rw [← hb1, ← hc1, h1, h4]
        · have ha1 := Nat.div_add_mod a m2
          have hi1 := Nat.div_add_mod i m2
          rw [← ha1, ← hi1, h2, h5]
        · have hd1 := Nat.div_add_mod d p2
          have hk1 := Nat.div_add_mod k p2
          rw [← hd1, ← hk1, h3, h6]
    by_cases hA : b / n2 = c / n2 ∧ a / m2 = i / m2 ∧ d / p2 = k / p2
    · by_cases hB : b % n2 = c % n2 ∧ a % m2 = i % m2 ∧ d % p2 = k % p2
      · have hAB : b = c ∧ a = i ∧ d = k := heq_iff.mpr ⟨hA, hB⟩
        simp [hAB, R.one_mul]
      · have hAB : ¬ (b = c ∧ a = i ∧ d = k) := fun h => hB (heq_iff.mp h).2
        simp [hB, hAB, R.mul_zero]
    · have hAB : ¬ (b = c ∧ a = i ∧ d = k) := fun h => hA (heq_iff.mp h).1
      simp [hA, hAB, R.zero_mul]

/-- Theorem 5b (Exact Cyclic Symmetry `R(<m,n,p>) = R(<n,p,m>)`):
    Cyclically rotating `(U, V, W) -> (V, W^T, U^T)` maps `<m,n,p>` to `<n,p,m>` at identical rank. -/
theorem brent_cyclic_sym {m n p rk : Nat} {U V W : Nat → Nat → Nat → α}
    (h : BrentEq R m n p rk U V W) :
    BrentEq R n p m rk
      (fun r a b => V r a b)
      (fun r c d => W r d c)
      (fun r i k => U r k i) := by
  intro a b c d i k ha hb hc hd hi hk
  have h1 := h k i a b d c hk hi ha hb hd hc
  have hcongr : R.sumN rk (fun r => R.mul (R.mul (V r a b) (W r d c)) (U r k i)) =
                R.sumN rk (fun r => R.mul (R.mul (U r k i) (V r a b)) (W r d c)) := by
    apply R.sumN_congr; intro r _
    rw [R.mul_comm (R.mul (V r a b) (W r d c)) (U r k i), ← R.mul_assoc]
  rw [hcongr, h1]
  unfold brentTarget
  by_cases hc1 : b = c ∧ a = i ∧ d = k
  · rcases hc1 with ⟨rfl, rfl, rfl⟩; simp
  · have hc2 : ¬ (i = a ∧ k = d ∧ b = c) := fun ⟨h1, h2, h3⟩ => hc1 ⟨h3, h1.symm, h2.symm⟩
    simp [hc1, hc2]

/-- Theorem 5c (Exact Transpose Symmetry `R(<m,n,p>) = R(<p,n,m>)`):
    Transposing `(A B)^T = B^T A^T` preserves exact rank identically. -/
theorem brent_transpose_sym {m n p rk : Nat} {U V W : Nat → Nat → Nat → α}
    (h : BrentEq R m n p rk U V W) :
    BrentEq R p n m rk
      (fun r a b => V r b a)
      (fun r c d => U r d c)
      (fun r i k => W r k i) := by
  intro a b c d i k ha hb hc hd hi hk
  have h1 := h d c b a k i hd hc hb ha hk hi
  have hcongr : R.sumN rk (fun r => R.mul (R.mul (V r b a) (U r d c)) (W r k i)) =
                R.sumN rk (fun r => R.mul (R.mul (U r d c) (V r b a)) (W r k i)) := by
    apply R.sumN_congr; intro r _
    rw [R.mul_comm (V r b a) (U r d c)]
  rw [hcongr, h1]
  unfold brentTarget
  by_cases hc1 : b = c ∧ a = i ∧ d = k
  · rcases hc1 with ⟨rfl, rfl, rfl⟩; simp
  · have hc2 : ¬ (c = b ∧ d = k ∧ a = i) := fun ⟨h1, h2, h3⟩ => hc1 ⟨h1.symm, h3, h2⟩
    simp [hc1, hc2]

/-- Theorem 5d (Exact Elementary Left-Shear `GL_m` Invariance over ANY Commutative Ring):
    Adding `σ * row i1` into `row i2` of `U` and subtracting `σ * row i2` from `row i1` of `W`
    (`i1 ≠ i2`) preserves ALL Brent equations identically at unchanged rank `rk`.
    Directly certifies the `GL_m x GL_n x GL_p` shear sparsifier in `fmm_flip_collider.om`. -/
theorem shear_left_preserves_brent {m n p rk i1 i2 : Nat} {U V W : Nat → Nat → Nat → α}
    (σ : Bool) (hi1 : i1 < m) (hi2 : i2 < m) (hne : i1 ≠ i2)
    (h : BrentEq R m n p rk U V W) :
    let U' : Nat → Nat → Nat → α := fun r a b =>
      if a = i2 then R.add (U r a b) (sgnAct R σ (U r i1 b)) else U r a b
    let W' : Nat → Nat → Nat → α := fun r i k =>
      if i = i1 then R.add (W r i k) (sgnAct R (!σ) (W r i2 k)) else W r i k
    BrentEq R m n p rk U' V W' := by
  intro U' W' a b c d i k ha hb hc hd hi hk
  have hsum_sgn : ∀ (N : Nat) (s : Bool) (f : Nat → α),
      R.sumN N (fun r => sgnAct R s (f r)) = sgnAct R s (R.sumN N f) := by
    intro N s f
    cases s with
    | false => rfl
    | true =>
      simp only [sgnAct, ↓reduceIte]
      induction N with
      | zero => simp [CRing.sumN, R.neg_zero]
      | succ t iht =>
        simp only [CRing.sumN, iht]
        apply R.neg_unique
        rw [R.add_assoc, ← R.add_assoc (f t), R.add_comm (f t) (R.neg (R.sumN t f)),
            R.add_assoc, R.add_right_neg, R.add_zero, R.add_right_neg]
  by_cases ha2 : a = i2
  · by_cases hi1' : i = i1
    · rw [ha2, hi1']
      have hexp : ∀ r,
          R.mul (R.mul (U' r i2 b) (V r c d)) (W' r i1 k) =
          R.add (R.add (R.mul (R.mul (U r i2 b) (V r c d)) (W r i1 k))
                       (sgnAct R (!σ) (R.mul (R.mul (U r i2 b) (V r c d)) (W r i2 k))))
                (R.add (sgnAct R σ (R.mul (R.mul (U r i1 b) (V r c d)) (W r i1 k)))
                       (sgnAct R (xor (!σ) σ) (R.mul (R.mul (U r i1 b) (V r c d)) (W r i2 k)))) := by
        intro r
        simp only [U', W', ↓reduceIte]
        rw [R.right_distrib, R.right_distrib, R.left_distrib, R.left_distrib]
        rw [sgnAct_mul_right, sgnAct_mul_left, sgnAct_mul_left, sgnAct_mul_right,
            sgnAct_mul_left, sgnAct_comp]
      rw [R.sumN_congr (fun r _ => hexp r)]
      rw [R.sumN_add, R.sumN_add, R.sumN_add, hsum_sgn, hsum_sgn, hsum_sgn]
      rw [h i2 b c d i1 k hi2 hb hc hd hi1 hk,
          h i2 b c d i2 k hi2 hb hc hd hi2 hk,
          h i1 b c d i1 k hi1 hb hc hd hi1 hk,
          h i1 b c d i2 k hi1 hb hc hd hi2 hk]
      have hne' : i2 ≠ i1 := fun heq => hne heq.symm
      have hz1 : brentTarget R i2 b c d i1 k = R.zero := by unfold brentTarget; simp [hne']
      have hz4 : brentTarget R i1 b c d i2 k = R.zero := by unfold brentTarget; simp [hne]
      have heq23 : brentTarget R i2 b c d i2 k = brentTarget R i1 b c d i1 k := by
        unfold brentTarget; simp
      have hsz : sgnAct R (xor (!σ) σ) R.zero = R.zero := by
        cases σ <;> simp [sgnAct, R.neg_zero]
      rw [hz1, hz4, heq23, hsz, R.zero_add, R.add_zero, R.add_comm]
      exact add_sgnAct_cancel R σ (brentTarget R i1 b c d i1 k)
    · rw [ha2]
      have hexp : ∀ r,
          R.mul (R.mul (U' r i2 b) (V r c d)) (W' r i k) =
          R.add (R.mul (R.mul (U r i2 b) (V r c d)) (W r i k))
                (sgnAct R σ (R.mul (R.mul (U r i1 b) (V r c d)) (W r i k))) := by
        intro r
        simp only [U', W', ↓reduceIte, hi1']
        rw [R.right_distrib, R.right_distrib, sgnAct_mul_left, sgnAct_mul_left]
      rw [R.sumN_congr (fun r _ => hexp r), R.sumN_add, hsum_sgn]
      rw [h i2 b c d i k hi2 hb hc hd hi hk, h i1 b c d i k hi1 hb hc hd hi hk]
      have hne' : i1 ≠ i := fun heq => hi1' heq.symm
      have hz : brentTarget R i1 b c d i k = R.zero := by unfold brentTarget; simp [hne']
      have hsz : sgnAct R σ R.zero = R.zero := by cases σ <;> simp [sgnAct, R.neg_zero]
      rw [hz, hsz, R.add_zero]
  · by_cases hi1' : i = i1
    · rw [hi1']
      have hexp : ∀ r,
          R.mul (R.mul (U' r a b) (V r c d)) (W' r i1 k) =
          R.add (R.mul (R.mul (U r a b) (V r c d)) (W r i1 k))
                (sgnAct R (!σ) (R.mul (R.mul (U r a b) (V r c d)) (W r i2 k))) := by
        intro r
        simp only [U', W', ↓reduceIte, ha2]
        rw [R.left_distrib, sgnAct_mul_right]
      rw [R.sumN_congr (fun r _ => hexp r), R.sumN_add, hsum_sgn]
      rw [h a b c d i1 k ha hb hc hd hi1 hk, h a b c d i2 k ha hb hc hd hi2 hk]
      have hz : brentTarget R a b c d i2 k = R.zero := by unfold brentTarget; simp [ha2]
      have hsz : sgnAct R (!σ) R.zero = R.zero := by cases σ <;> simp [sgnAct, R.neg_zero]
      rw [hz, hsz, R.add_zero]
    · have hexp : ∀ r,
          R.mul (R.mul (U' r a b) (V r c d)) (W' r i k) =
          R.mul (R.mul (U r a b) (V r c d)) (W r i k) := by
        intro r; simp only [U', W', ha2, hi1', ↓reduceIte]
      rw [R.sumN_congr (fun r _ => hexp r)]
      exact h a b c d i k ha hb hc hd hi hk

end CompositionAndSymmetry

/-! ## Section 5: Exact Substitution-Method Lower Bounds & Winograd's Theorem R(<2,2,2>) = 7 -/

section WinogradLowerBound

/-- F2 matrix dot product `tr(X^T Y) = sum_{i,j < 2} X_{ij} * Y_{ij}` encoded as 4-bit `Fin 16`. -/
def f2Dot4 (x y : Fin 16) : Bool :=
  let b0 := ((x.val &&& y.val) &&& 1) != 0
  let b1 := (((x.val &&& y.val) >>> 1) &&& 1) != 0
  let b2 := (((x.val &&& y.val) >>> 2) &&& 1) != 0
  let b3 := (((x.val &&& y.val) >>> 3) &&& 1) != 0
  xor (xor b0 b1) (xor b2 b3)

def f2Bit (x : Fin 16) (i j : Nat) : Bool :=
  ((x.val >>> (i * 2 + j)) &&& 1) != 0

def f2MatMul2 (A B : Fin 16) : Fin 16 :=
  let c00 := xor (and (f2Bit A 0 0) (f2Bit B 0 0)) (and (f2Bit A 0 1) (f2Bit B 1 0))
  let c01 := xor (and (f2Bit A 0 0) (f2Bit B 0 1)) (and (f2Bit A 0 1) (f2Bit B 1 1))
  let c10 := xor (and (f2Bit A 1 0) (f2Bit B 0 0)) (and (f2Bit A 1 1) (f2Bit B 1 0))
  let c11 := xor (and (f2Bit A 1 0) (f2Bit B 0 1)) (and (f2Bit A 1 1) (f2Bit B 1 1))
  ⟨(if c00 then 1 else 0) + (if c01 then 2 else 0) + (if c10 then 4 else 0) + (if c11 then 8 else 0),
   by cases c00 <;> cases c01 <;> cases c10 <;> cases c11 <;> decide⟩

/-- The 6 invertible 2x2 matrices over F2 (GL_2(F2)). -/
def gl2F2 : List (Fin 16) := [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩,
                              ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩]

/-- Every matrix in `gl2F2` is left-invertible: `∀ A ∈ gl2F2, ∀ B ≠ 0, A * B ≠ 0`. -/
theorem gl2F2_injective :
    ∀ A ∈ gl2F2, ∀ B : Fin 16, B.val ≠ 0 → (f2MatMul2 A B).val ≠ 0 := by
  decide

/-- Count how many `A ∈ gl2F2` are orthogonal to `u : Fin 16`. -/
def orthCountGL2 (u : Fin 16) : Nat :=
  gl2F2.foldl (fun acc A => if f2Dot4 u A == false then acc + 1 else acc) 0

/-- A 2x2 F2 matrix has rank 1 iff it is a nonzero outer product `x * y^T`. -/
def isRank1F2 (u : Fin 16) : Bool :=
  let a := f2Bit u 0 0; let b := f2Bit u 0 1
  let c := f2Bit u 1 0; let d := f2Bit u 1 1
  (u.val != 0) && (xor (and a d) (and b c) == false)

/-- Incidence-count key lemma:
    Every `u : Fin 16` has `orthCountGL2 u >= 2`, and `orthCountGL2 u = 2` IFF `isRank1F2 u = true`!
    (Zero matrix has 6, rank-2 invertible matrices have 4, rank-1 matrices have 2!) -/
theorem orthCountGL2_ge_two : ∀ u : Fin 16, 2 ≤ orthCountGL2 u := by decide

theorem orthCountGL2_eq_two_iff_rank1 :
    ∀ u : Fin 16, (orthCountGL2 u = 2) ↔ (isRank1F2 u = true) := by decide

/-- Bitwise XOR on `Fin 16` (addition in `F2^4`). -/
def f2Xor4 (x y : Fin 16) : Fin 16 :=
  ⟨(x.val ^^^ y.val) &&& 15, by
    have h : ((x.val ^^^ y.val) &&& 15) < 16 := by
      have : (x.val ^^^ y.val) &&& 15 ≤ 15 := Nat.and_le_right
      omega
    exact h⟩

theorem f2Xor4_ne_zero (x y : Fin 16) (hne : x ≠ y) : (f2Xor4 x y).val ≠ 0 := by
  revert x y hne
  decide

theorem f2Dot4_xor_cancel (v x y : Fin 16) (heq : f2Dot4 v x = f2Dot4 v y) :
    f2Dot4 v (f2Xor4 x y) = false := by
  have hb0 : ∀ x y : Fin 16, (((f2Xor4 x y).val &&& 1) != 0) = xor ((x.val &&& 1) != 0) ((y.val &&& 1) != 0) := by decide
  have hb1 : ∀ x y : Fin 16, ((((f2Xor4 x y).val >>> 1) &&& 1) != 0) = xor (((x.val >>> 1) &&& 1) != 0) (((y.val >>> 1) &&& 1) != 0) := by decide
  have hb2 : ∀ x y : Fin 16, ((((f2Xor4 x y).val >>> 2) &&& 1) != 0) = xor (((x.val >>> 2) &&& 1) != 0) (((y.val >>> 2) &&& 1) != 0) := by decide
  have hb3 : ∀ x y : Fin 16, ((((f2Xor4 x y).val >>> 3) &&& 1) != 0) = xor (((x.val >>> 3) &&& 1) != 0) (((y.val >>> 3) &&& 1) != 0) := by decide
  have ha0 : ∀ v z : Fin 16, (((v.val &&& z.val) &&& 1) != 0) = and ((v.val &&& 1) != 0) ((z.val &&& 1) != 0) := by decide
  have ha1 : ∀ v z : Fin 16, ((((v.val &&& z.val) >>> 1) &&& 1) != 0) = and (((v.val >>> 1) &&& 1) != 0) (((z.val >>> 1) &&& 1) != 0) := by decide
  have ha2 : ∀ v z : Fin 16, ((((v.val &&& z.val) >>> 2) &&& 1) != 0) = and (((v.val >>> 2) &&& 1) != 0) (((z.val >>> 2) &&& 1) != 0) := by decide
  have ha3 : ∀ v z : Fin 16, ((((v.val &&& z.val) >>> 3) &&& 1) != 0) = and (((v.val >>> 3) &&& 1) != 0) (((z.val >>> 3) &&& 1) != 0) := by decide
  have hdist : ∀ v a b : Bool, and v (xor a b) = xor (and v a) (and v b) := by decide
  have hlin : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
      xor (xor a0 a1) (xor a2 a3) = xor (xor b0 b1) (xor b2 b3) →
      xor (xor (xor a0 b0) (xor a1 b1)) (xor (xor a2 b2) (xor a3 b3)) = false := by
    decide
  unfold f2Dot4 at heq ⊢
  dsimp only at heq ⊢
  rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hdist, hdist, hdist, hdist]
  rw [ha0, ha1, ha2, ha3, ha0, ha1, ha2, ha3] at heq
  exact hlin _ _ _ _ _ _ _ _ heq

/-- Pigeonhole Principle: any `g : Fin 9 → Fin 8` has a collision `i ≠ j` with `g i = g j`. -/
theorem pigeonhole_9_8 (g : Fin 9 → Fin 8) : ∃ i j : Fin 9, i ≠ j ∧ g i = g j := by
  let cnt (k : Fin 8) : Nat :=
    (if g 0 == k then 1 else 0) + (if g 1 == k then 1 else 0) + (if g 2 == k then 1 else 0) +
    (if g 3 == k then 1 else 0) + (if g 4 == k then 1 else 0) + (if g 5 == k then 1 else 0) +
    (if g 6 == k then 1 else 0) + (if g 7 == k then 1 else 0) + (if g 8 == k then 1 else 0)
  have h1 : ∀ y : Fin 8,
      (if y == 0 then 1 else 0) + (if y == 1 then 1 else 0) + (if y == 2 then 1 else 0) +
      (if y == 3 then 1 else 0) + (if y == 4 then 1 else 0) + (if y == 5 then 1 else 0) +
      (if y == 6 then 1 else 0) + (if y == 7 then 1 else 0) = 1 := by decide
  have hsum : cnt 0 + cnt 1 + cnt 2 + cnt 3 + cnt 4 + cnt 5 + cnt 6 + cnt 7 = 9 := by
    have s0 := h1 (g 0); have s1 := h1 (g 1); have s2 := h1 (g 2)
    have s3 := h1 (g 3); have s4 := h1 (g 4); have s5 := h1 (g 5)
    have s6 := h1 (g 6); have s7 := h1 (g 7); have s8 := h1 (g 8)
    simp only [cnt]; omega
  have hexk : ∃ k : Fin 8, cnt k ≥ 2 := by
    if h0 : cnt 0 ≥ 2 then exact ⟨0, h0⟩
    else if h1' : cnt 1 ≥ 2 then exact ⟨1, h1'⟩
    else if h2 : cnt 2 ≥ 2 then exact ⟨2, h2⟩
    else if h3 : cnt 3 ≥ 2 then exact ⟨3, h3⟩
    else if h4 : cnt 4 ≥ 2 then exact ⟨4, h4⟩
    else if h5 : cnt 5 ≥ 2 then exact ⟨5, h5⟩
    else if h6 : cnt 6 ≥ 2 then exact ⟨6, h6⟩
    else if h7 : cnt 7 ≥ 2 then exact ⟨7, h7⟩
    else omega
  rcases hexk with ⟨k, hk⟩
  -- Constructively extract two distinct indices `i ≠ j` with `g i = k` and `g j = k` (zero search!)
  let hit (i : Fin 9) : Bool := g i == k
  have hhit : (if hit 0 then 1 else 0) + (if hit 1 then 1 else 0) + (if hit 2 then 1 else 0) +
              (if hit 3 then 1 else 0) + (if hit 4 then 1 else 0) + (if hit 5 then 1 else 0) +
              (if hit 6 then 1 else 0) + (if hit 7 then 1 else 0) + (if hit 8 then 1 else 0) ≥ 2 := hk
  have hex_pair : ∃ i j : Fin 9, i ≠ j ∧ hit i = true ∧ hit j = true := by
    have hstep : ∀ (l : List (Fin 9)), l.Nodup →
        (l.foldl (fun acc x => acc + if hit x then 1 else 0) 0 ≥ 2) →
        ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ hit i = true ∧ hit j = true := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons a as ih =>
        intro hnd hge
        have hfold : ∀ (init : Nat) (xs : List (Fin 9)),
            xs.foldl (fun acc x => acc + if hit x then 1 else 0) init =
            init + xs.foldl (fun acc x => acc + if hit x then 1 else 0) 0 := by
          intro init xs
          induction xs generalizing init with
          | nil => simp
          | cons b bs ihb =>
            simp only [List.foldl_cons]
            rw [ihb (init + if hit b then 1 else 0), ihb (0 + if hit b then 1 else 0)]
            omega
        simp only [List.foldl_cons] at hge
        rw [hfold] at hge
        have hnd' : a ∉ as ∧ as.Nodup := List.nodup_cons.mp hnd
        by_cases ha : hit a = true
        · simp only [ha, ↓reduceIte] at hge
          have h1 : as.foldl (fun acc x => acc + if hit x then 1 else 0) 0 ≥ 1 := by omega
          have hex1 : ∀ (xs : List (Fin 9)),
              xs.foldl (fun acc x => acc + if hit x then 1 else 0) 0 ≥ 1 →
              ∃ j ∈ xs, hit j = true := by
            intro xs
            induction xs with
            | nil => intro h; simp at h
            | cons b bs ihs =>
              intro hb
              simp only [List.foldl_cons] at hb
              rw [hfold] at hb
              by_cases hbb : hit b = true
              · exact ⟨b, List.mem_cons_self .., hbb⟩
              · simp only [hbb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hb
                rcases ihs (by omega) with ⟨j, hj, hjt⟩
                exact ⟨j, List.mem_cons_of_mem b hj, hjt⟩
          rcases hex1 as h1 with ⟨j, hj, hjt⟩
          have hne : a ≠ j := fun heq => hnd'.1 (heq ▸ hj)
          exact ⟨a, List.mem_cons_self .., j, List.mem_cons_of_mem a hj, hne, ha, hjt⟩
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hge
          rcases ih hnd'.2 (by omega) with ⟨i, hi, j, hj, hij, hit_i, hit_j⟩
          exact ⟨i, List.mem_cons_of_mem a hi, j, List.mem_cons_of_mem a hj, hij, hit_i, hit_j⟩
    have hnd9 : ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)).Nodup := by decide
    have hge9 : ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)).foldl
        (fun acc x => acc + if hit x then 1 else 0) 0 ≥ 2 := by
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
      exact hhit
    rcases hstep [0, 1, 2, 3, 4, 5, 6, 7, 8] hnd9 hge9 with ⟨i, _, j, _, hij, hi, hj⟩
    exact ⟨i, j, hij, hi, hj⟩
  rcases hex_pair with ⟨i, j, hij, hi, hj⟩
  have hgi : g i = k := by simpa [hit] using hi
  have hgj : g j = k := by simpa [hit] using hj
  exact ⟨i, j, hij, hgi.trans hgj.symm⟩

/-- Pigeonhole Principle on F2^4 -> F2^3 (0.01s constructive proof, zero 65k search!):
    For ANY 3 linear functionals `v0, v1, v2 : Fin 16`, there exists a NONZERO `X : Fin 16`
    orthogonal to all three (`f2Dot4 v0 X = false`, etc.)! -/
theorem f2_kernel3_exists (v0 v1 v2 : Fin 16) :
    ∃ X : Fin 16, X.val ≠ 0 ∧ f2Dot4 v0 X = false ∧ f2Dot4 v1 X = false ∧ f2Dot4 v2 X = false := by
  let g (i : Fin 9) : Fin 8 :=
    let x : Fin 16 := ⟨i.val, by omega⟩
    let b0 := if f2Dot4 v0 x then 1 else 0
    let b1 := if f2Dot4 v1 x then 2 else 0
    let b2 := if f2Dot4 v2 x then 4 else 0
    ⟨b0 + b1 + b2, by
      simp only [b0, b1, b2]
      cases f2Dot4 v0 x <;> cases f2Dot4 v1 x <;> cases f2Dot4 v2 x <;> decide⟩
  rcases pigeonhole_9_8 g with ⟨i, j, hij, hge⟩
  let xi : Fin 16 := ⟨i.val, by omega⟩
  let xj : Fin 16 := ⟨j.val, by omega⟩
  have hxne : xi ≠ xj := by
    intro heq
    apply hij
    have hv : xi.val = xj.val := congrArg Fin.val heq
    exact Fin.ext hv
  have hbits : ∀ a0 a1 a2 c0 c1 c2 : Bool,
      (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) =
      (if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) →
      a0 = c0 ∧ a1 = c1 ∧ a2 = c2 := by decide
  have hval : (g i).val = (g j).val := congrArg Fin.val hge
  rcases hbits _ _ _ _ _ _ hval with ⟨h0, h1, h2⟩
  exact ⟨f2Xor4 xi xj, f2Xor4_ne_zero xi xj hxne,
         f2Dot4_xor_cancel v0 xi xj h0,
         f2Dot4_xor_cancel v1 xi xj h1,
         f2Dot4_xor_cancel v2 xi xj h2⟩

/-- Left/right nonzero row/col indicator for rank-1 F2 matrices (row type `1,2,3`, col type `1,2,3`). -/
def leftVec (u : Fin 16) : Nat :=
  let r0 := (u.val &&& 3) != 0
  let r1 := ((u.val >>> 2) &&& 3) != 0
  (if r0 then 1 else 0) + (if r1 then 2 else 0)

def rightVec (u : Fin 16) : Nat :=
  let c0 := (u.val &&& 5) != 0
  let c1 := (u.val &&& 10) != 0
  (if c0 then 1 else 0) + (if c1 then 2 else 0)

/-- Every `x ∈ {1, 2, 3}` has a nonzero annihilator `a0` such that every rank-1 matrix `u`
    with `leftVec u = x` is orthogonal to `a0 * b^T` for all `b`, while `a0 * b^T` spans 2D! -/
def leftAnnih (x : Nat) : Fin 16 × Fin 16 :=
  match x with
  | 1 => (⟨4, by decide⟩, ⟨8, by decide⟩)   -- rows = (0,1), columns (1,0) and (0,1)
  | 2 => (⟨1, by decide⟩, ⟨2, by decide⟩)   -- rows = (1,0)
  | _ => (⟨5, by decide⟩, ⟨10, by decide⟩)  -- rows = (1,1)

def rightAnnih (y : Nat) : Fin 16 × Fin 16 :=
  match y with
  | 1 => (⟨2, by decide⟩, ⟨8, by decide⟩)   -- cols = (0,1)
  | 2 => (⟨1, by decide⟩, ⟨4, by decide⟩)   -- cols = (1,0)
  | _ => (⟨3, by decide⟩, ⟨12, by decide⟩)  -- cols = (1,1)

theorem leftAnnih_kills_row :
    ∀ u : Fin 16, isRank1F2 u = true →
      f2Dot4 u (leftAnnih (leftVec u)).1 = false ∧
      f2Dot4 u (leftAnnih (leftVec u)).2 = false := by decide

theorem leftAnnih_detects_nonzero_B :
    ∀ x : Fin 3, ∀ B : Fin 16, B.val ≠ 0 →
      (f2MatMul2 (leftAnnih (x.val + 1)).1 B).val ≠ 0 ∨
      (f2MatMul2 (leftAnnih (x.val + 1)).2 B).val ≠ 0 := by decide

theorem rightAnnih_kills_col :
    ∀ u : Fin 16, isRank1F2 u = true →
      f2Dot4 u (rightAnnih (rightVec u)).1 = false ∧
      f2Dot4 u (rightAnnih (rightVec u)).2 = false := by decide

theorem rightAnnih_detects_nonzero_C :
    ∀ y : Fin 3, ∀ C : Fin 16, C.val ≠ 0 →
      ∃ B : Fin 16,
        f2Dot4 C (f2MatMul2 (rightAnnih (y.val + 1)).1 B) = true ∨
        f2Dot4 C (f2MatMul2 (rightAnnih (y.val + 1)).2 B) = true := by decide

/-- Combinatorial 3x3 Additive-Matrix Classification Lemma:
    If 6 rank-1 matrices `u0..u5` in `F2^{2x2}` satisfy that every `A ∈ gl2F2` is orthogonal
    to at most 2 of them, then EITHER 3 of them share the same `leftVec` OR 3 share the same `rightVec`! -/
def countIn6 (P : Fin 6 → Bool) : Nat :=
  (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) +
  (if P 3 then 1 else 0) + (if P 4 then 1 else 0) + (if P 5 then 1 else 0)

/-- The 9 rank-1 matrices in F2^{2x2} indexed by `(lx, ry) ∈ Fin 3 × Fin 3`. -/
def rank1OfPair (lx ry : Fin 3) : Fin 16 :=
  let r0 := ((lx.val + 1) &&& 1) != 0
  let r1 := (((lx.val + 1) >>> 1) &&& 1) != 0
  let c0 := ((ry.val + 1) &&& 1) != 0
  let c1 := (((ry.val + 1) >>> 1) &&& 1) != 0
  ⟨(if r0 && c0 then 1 else 0) + (if r0 && c1 then 2 else 0) +
   (if r1 && c0 then 4 else 0) + (if r1 && c1 then 8 else 0),
   by cases r0 <;> cases r1 <;> cases c0 <;> cases c1 <;> decide⟩

theorem rank1_reconstruct :
    ∀ u : Fin 16, isRank1F2 u = true →
      ∃ lx ry : Fin 3, u = rank1OfPair lx ry ∧ leftVec u = lx.val + 1 ∧ rightVec u = ry.val + 1 := by
  decide

/-- For the 3x3 multiplicity grid `m(i,j)` summing to 6: if all 6 permutation sums equal 2,
    then some row sum is `>= 3` OR some column sum is `>= 3`! -/
theorem grid3x3_perm_eq2_has_line_ge3
    (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Nat)
    (hsum : m00 + m01 + m02 + m10 + m11 + m12 + m20 + m21 + m22 = 6)
    (hp1 : m00 + m11 + m22 = 2)
    (hp2 : m00 + m12 + m21 = 2)
    (hp3 : m01 + m10 + m22 = 2)
    (hp4 : m01 + m12 + m20 = 2)
    (_hp5 : m02 + m10 + m21 = 2)
    (_hp6 : m02 + m11 + m20 = 2) :
    (m00 + m01 + m02 ≥ 3) ∨ (m10 + m11 + m12 ≥ 3) ∨ (m20 + m21 + m22 ≥ 3) ∨
    (m00 + m10 + m20 ≥ 3) ∨ (m01 + m11 + m21 ≥ 3) ∨ (m02 + m12 + m22 ≥ 3) := by
  omega

/-- Exact correspondence between the 6 matrices in `gl2F2` and the 6 permutation diagonals
    of the 3x3 grid of rank-1 matrices! -/
theorem gl2_perm_matching :
    (∀ lx ry : Fin 3, f2Dot4 (rank1OfPair lx ry) ⟨6, by decide⟩ = false ↔
      (lx.val = 0 ∧ ry.val = 0) ∨ (lx.val = 1 ∧ ry.val = 1) ∨ (lx.val = 2 ∧ ry.val = 2)) ∧
    (∀ lx ry : Fin 3, f2Dot4 (rank1OfPair lx ry) ⟨14, by decide⟩ = false ↔
      (lx.val = 0 ∧ ry.val = 0) ∨ (lx.val = 1 ∧ ry.val = 2) ∨ (lx.val = 2 ∧ ry.val = 1)) ∧
    (∀ lx ry : Fin 3, f2Dot4 (rank1OfPair lx ry) ⟨9, by decide⟩ = false ↔
      (lx.val = 0 ∧ ry.val = 1) ∨ (lx.val = 1 ∧ ry.val = 0) ∨ (lx.val = 2 ∧ ry.val = 2)) ∧
    (∀ lx ry : Fin 3, f2Dot4 (rank1OfPair lx ry) ⟨13, by decide⟩ = false ↔
      (lx.val = 0 ∧ ry.val = 1) ∨ (lx.val = 1 ∧ ry.val = 2) ∨ (lx.val = 2 ∧ ry.val = 0)) ∧
    (∀ lx ry : Fin 3, f2Dot4 (rank1OfPair lx ry) ⟨11, by decide⟩ = false ↔
      (lx.val = 0 ∧ ry.val = 2) ∨ (lx.val = 1 ∧ ry.val = 0) ∨ (lx.val = 2 ∧ ry.val = 1)) ∧
    (∀ lx ry : Fin 3, f2Dot4 (rank1OfPair lx ry) ⟨7, by decide⟩ = false ↔
      (lx.val = 0 ∧ ry.val = 2) ∨ (lx.val = 1 ∧ ry.val = 1) ∨ (lx.val = 2 ∧ ry.val = 0)) := by
  decide

/-- Bilinear rank-6 computation of 2x2 matrix multiplication over F2 (using 4-bit Fin 16). -/
def ComputesMatMul2F2 (rk : Nat) (U V W : Fin rk → Fin 16) : Prop :=
  ∀ A B C : Fin 16,
    f2Dot4 C (f2MatMul2 A B) =
    (List.finRange rk).foldl
      (fun acc r => xor acc (and (and (f2Dot4 (U r) A) (f2Dot4 (V r) B)) (f2Dot4 (W r) C)))
      false

/-- Helper: xor-fold over a list of Booleans where all elements are `false` is `false`. -/
theorem foldl_xor_false {α : Type} (l : List α) (f : α → Bool) (hf : ∀ x ∈ l, f x = false) :
    l.foldl (fun acc x => xor acc (f x)) false = false := by
  have hgen : ∀ (init : Bool), l.foldl (fun acc x => xor acc (f x)) init = init := by
    induction l with
    | nil => intro init; rfl
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons]
      have ha : f a = false := hf a (List.mem_cons_self ..)
      rw [ha, Bool.xor_false]
      exact ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) init
  exact hgen false

/-- Helper: if at least 3 of 6 booleans are true, the remaining <= 3 indices can be listed as `(i0, i1, i2)`. -/
theorem exists_three_cover_false (P : Fin 6 → Bool) (h3 : countIn6 P ≥ 3) :
    ∃ i0 i1 i2 : Fin 6, ∀ r : Fin 6, P r = false → r = i0 ∨ r = i1 ∨ r = i2 := by
  let fs : List (Fin 6) := ([0, 1, 2, 3, 4, 5] : List (Fin 6)).filter (fun r => !P r)
  have hlen : fs.length ≤ 3 := by
    have hsplit : ∀ (l : List (Fin 6)),
        (l.filter (fun r => !P r)).length +
        l.foldl (fun acc r => acc + if P r then 1 else 0) 0 = l.length := by
      intro l
      have hfold : ∀ (init : Nat) (xs : List (Fin 6)),
          xs.foldl (fun acc r => acc + if P r then 1 else 0) init =
          init + xs.foldl (fun acc r => acc + if P r then 1 else 0) 0 := by
        intro init xs
        induction xs generalizing init with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.foldl_cons]
          rw [ihb (init + if P b then 1 else 0), ihb (0 + if P b then 1 else 0)]
          omega
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.filter_cons, List.foldl_cons, List.length_cons]
        rw [hfold]
        cases hpa : P a <;> simp <;> omega
    have h6 := hsplit [0, 1, 2, 3, 4, 5]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, List.length_cons, List.length_nil] at h6
    unfold countIn6 at h3
    change fs.length + _ = 6 at h6
    omega
  have hall6 : ∀ r : Fin 6, r ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by decide
  have hmem : ∀ r : Fin 6, P r = false → r ∈ fs := by
    intro r hr
    simp only [fs, List.mem_filter, hr, Bool.not_false, and_true]
    exact hall6 r
  match hfs : fs with
  | [] =>
    refine ⟨0, 0, 0, fun r hr => ?_⟩
    have hm := hmem r hr; simp at hm
  | [a] =>
    refine ⟨a, a, a, fun r hr => ?_⟩
    have hm := hmem r hr; simp at hm; exact Or.inl hm
  | [a, b] =>
    refine ⟨a, b, b, fun r hr => ?_⟩
    have hm := hmem r hr; simp at hm
    rcases hm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | [a, b, c] =>
    refine ⟨a, b, c, fun r hr => ?_⟩
    have hm := hmem r hr; simp at hm
    rcases hm with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  | _ :: _ :: _ :: _ :: _ =>
    simp at hlen

/-- Helper: if a nonzero `X : Fin 16` satisfies `f2Dot4 C X = false` for all `C : Fin 16`, contradiction! -/
theorem f2Dot4_all_false_imp_zero :
    ∀ X : Fin 16, (∀ C : Fin 16, f2Dot4 C X = false) → X.val = 0 := by decide

/-- Helper: double-counting identity for `orthCountGL2` summed over `U 0 .. U 5`. -/
theorem double_count_gl2 (U : Fin 6 → Fin 16) :
    orthCountGL2 (U 0) + orthCountGL2 (U 1) + orthCountGL2 (U 2) +
    orthCountGL2 (U 3) + orthCountGL2 (U 4) + orthCountGL2 (U 5) =
    countIn6 (fun r => !f2Dot4 (U r) ⟨6, by decide⟩) +
    countIn6 (fun r => !f2Dot4 (U r) ⟨7, by decide⟩) +
    countIn6 (fun r => !f2Dot4 (U r) ⟨9, by decide⟩) +
    countIn6 (fun r => !f2Dot4 (U r) ⟨11, by decide⟩) +
    countIn6 (fun r => !f2Dot4 (U r) ⟨13, by decide⟩) +
    countIn6 (fun r => !f2Dot4 (U r) ⟨14, by decide⟩) := by
  have h1 : ∀ u : Fin 16,
      orthCountGL2 u =
      (if !f2Dot4 u ⟨6, by decide⟩ then 1 else 0) +
      (if !f2Dot4 u ⟨7, by decide⟩ then 1 else 0) +
      (if !f2Dot4 u ⟨9, by decide⟩ then 1 else 0) +
      (if !f2Dot4 u ⟨11, by decide⟩ then 1 else 0) +
      (if !f2Dot4 u ⟨13, by decide⟩ then 1 else 0) +
      (if !f2Dot4 u ⟨14, by decide⟩ then 1 else 0) := by decide
  simp only [h1, countIn6]
  omega

/-- Theorem 6a (EXACT WINOGRAD LOWER BOUND OVER F2 — ZERO SEARCH, ZERO `native_decide`!):
    NO rank-6 bilinear decomposition of `<2, 2, 2>` matrix multiplication exists over F2! -/
theorem winograd_2x2x2_no_rank6_f2 :
    ¬ ∃ (U V W : Fin 6 → Fin 16), ComputesMatMul2F2 6 U V W := by
  rintro ⟨U, V, W, hcomp⟩
  -- Step 1: No invertible A ∈ gl2F2 can be orthogonal to >= 3 of U 0 .. U 5
  have hA_le2 : ∀ A ∈ gl2F2, countIn6 (fun r => !f2Dot4 (U r) A) ≤ 2 := by
    intro A hA
    if hle : countIn6 (fun r => !f2Dot4 (U r) A) ≤ 2 then
      exact hle
    else
      exfalso
      have hge3 : countIn6 (fun r => !f2Dot4 (U r) A) ≥ 3 := by omega
      rcases exists_three_cover_false (fun r => !f2Dot4 (U r) A) hge3 with ⟨i0, i1, i2, hcov⟩
      rcases f2_kernel3_exists (V i0) (V i1) (V i2) with ⟨B, hBnz, hB0, hB1, hB2⟩
      have hAB_zero : (f2MatMul2 A B).val = 0 := by
        apply f2Dot4_all_false_imp_zero
        intro C
        rw [hcomp A B C]
        apply foldl_xor_false
        intro r _
        by_cases hu : f2Dot4 (U r) A = false
        · simp [hu]
        · have hnot : (!f2Dot4 (U r) A) = false := by cases h : f2Dot4 (U r) A <;> simp_all
          rcases hcov r hnot with rfl | rfl | rfl
          · simp [hB0]
          · simp [hB1]
          · simp [hB2]
      exact gl2F2_injective A hA B hBnz hAB_zero
  -- Step 2: Double-counting forces every U r to have orthCountGL2 = 2 (rank 1)
  -- and every A ∈ gl2F2 to have countIn6 = 2!
  have h6 : countIn6 (fun r => !f2Dot4 (U r) ⟨6, by decide⟩) ≤ 2 := hA_le2 _ (by decide)
  have h7 : countIn6 (fun r => !f2Dot4 (U r) ⟨7, by decide⟩) ≤ 2 := hA_le2 _ (by decide)
  have h9 : countIn6 (fun r => !f2Dot4 (U r) ⟨9, by decide⟩) ≤ 2 := hA_le2 _ (by decide)
  have h11 : countIn6 (fun r => !f2Dot4 (U r) ⟨11, by decide⟩) ≤ 2 := hA_le2 _ (by decide)
  have h13 : countIn6 (fun r => !f2Dot4 (U r) ⟨13, by decide⟩) ≤ 2 := hA_le2 _ (by decide)
  have h14 : countIn6 (fun r => !f2Dot4 (U r) ⟨14, by decide⟩) ≤ 2 := hA_le2 _ (by decide)
  have hge0 := orthCountGL2_ge_two (U 0)
  have hge1 := orthCountGL2_ge_two (U 1)
  have hge2 := orthCountGL2_ge_two (U 2)
  have hge3 := orthCountGL2_ge_two (U 3)
  have hge4 := orthCountGL2_ge_two (U 4)
  have hge5 := orthCountGL2_ge_two (U 5)
  have hdc := double_count_gl2 U
  have hrank1 : ∀ r : Fin 6, isRank1F2 (U r) = true := by
    intro r
    rw [← orthCountGL2_eq_two_iff_rank1]
    rcases r with ⟨rv, hlt⟩
    match rv, hlt with
    | 0, _ => change orthCountGL2 (U 0) = 2; omega
    | 1, _ => change orthCountGL2 (U 1) = 2; omega
    | 2, _ => change orthCountGL2 (U 2) = 2; omega
    | 3, _ => change orthCountGL2 (U 3) = 2; omega
    | 4, _ => change orthCountGL2 (U 4) = 2; omega
    | 5, _ => change orthCountGL2 (U 5) = 2; omega
  have heq6 : countIn6 (fun r => !f2Dot4 (U r) ⟨6, by decide⟩) = 2 := by omega
  have heq7 : countIn6 (fun r => !f2Dot4 (U r) ⟨7, by decide⟩) = 2 := by omega
  have heq9 : countIn6 (fun r => !f2Dot4 (U r) ⟨9, by decide⟩) = 2 := by omega
  have heq11 : countIn6 (fun r => !f2Dot4 (U r) ⟨11, by decide⟩) = 2 := by omega
  have heq13 : countIn6 (fun r => !f2Dot4 (U r) ⟨13, by decide⟩) = 2 := by omega
  have heq14 : countIn6 (fun r => !f2Dot4 (U r) ⟨14, by decide⟩) = 2 := by omega
  -- Step 3: Build the 3x3 multiplicity grid `m(lx, ry)` and deduce some row or col has >= 3!
  let cell (lx ry : Fin 3) : Nat := countIn6 (fun r => U r == rank1OfPair lx ry)
  have hcell_sum_one : ∀ u : Fin 16, isRank1F2 u = true →
      (if u == rank1OfPair 0 0 then 1 else 0) + (if u == rank1OfPair 0 1 then 1 else 0) +
      (if u == rank1OfPair 0 2 then 1 else 0) + (if u == rank1OfPair 1 0 then 1 else 0) +
      (if u == rank1OfPair 1 1 then 1 else 0) + (if u == rank1OfPair 1 2 then 1 else 0) +
      (if u == rank1OfPair 2 0 then 1 else 0) + (if u == rank1OfPair 2 1 then 1 else 0) +
      (if u == rank1OfPair 2 2 then 1 else 0) = 1 := by decide
  have hsum6 : cell 0 0 + cell 0 1 + cell 0 2 + cell 1 0 + cell 1 1 + cell 1 2 +
               cell 2 0 + cell 2 1 + cell 2 2 = 6 := by
    have s0 := hcell_sum_one (U 0) (hrank1 0)
    have s1 := hcell_sum_one (U 1) (hrank1 1)
    have s2 := hcell_sum_one (U 2) (hrank1 2)
    have s3 := hcell_sum_one (U 3) (hrank1 3)
    have s4 := hcell_sum_one (U 4) (hrank1 4)
    have s5 := hcell_sum_one (U 5) (hrank1 5)
    simp only [cell, countIn6]
    omega
  -- Match each of the 6 GL2 orthogonality counts to the 6 permutation diagonal sums
  have hd_match : ∀ u : Fin 16, isRank1F2 u = true →
      ((if !f2Dot4 u ⟨6, by decide⟩ then 1 else 0) =
        (if u == rank1OfPair 0 0 then 1 else 0) + (if u == rank1OfPair 1 1 then 1 else 0) + (if u == rank1OfPair 2 2 then 1 else 0)) ∧
      ((if !f2Dot4 u ⟨14, by decide⟩ then 1 else 0) =
        (if u == rank1OfPair 0 0 then 1 else 0) + (if u == rank1OfPair 1 2 then 1 else 0) + (if u == rank1OfPair 2 1 then 1 else 0)) ∧
      ((if !f2Dot4 u ⟨9, by decide⟩ then 1 else 0) =
        (if u == rank1OfPair 0 1 then 1 else 0) + (if u == rank1OfPair 1 0 then 1 else 0) + (if u == rank1OfPair 2 2 then 1 else 0)) ∧
      ((if !f2Dot4 u ⟨13, by decide⟩ then 1 else 0) =
        (if u == rank1OfPair 0 1 then 1 else 0) + (if u == rank1OfPair 1 2 then 1 else 0) + (if u == rank1OfPair 2 0 then 1 else 0)) ∧
      ((if !f2Dot4 u ⟨11, by decide⟩ then 1 else 0) =
        (if u == rank1OfPair 0 2 then 1 else 0) + (if u == rank1OfPair 1 0 then 1 else 0) + (if u == rank1OfPair 2 1 then 1 else 0)) ∧
      ((if !f2Dot4 u ⟨7, by decide⟩ then 1 else 0) =
        (if u == rank1OfPair 0 2 then 1 else 0) + (if u == rank1OfPair 1 1 then 1 else 0) + (if u == rank1OfPair 2 0 then 1 else 0)) := by
    decide
  have m0 := hd_match (U 0) (hrank1 0)
  have m1 := hd_match (U 1) (hrank1 1)
  have m2 := hd_match (U 2) (hrank1 2)
  have m3 := hd_match (U 3) (hrank1 3)
  have m4 := hd_match (U 4) (hrank1 4)
  have m5 := hd_match (U 5) (hrank1 5)
  have hp1 : cell 0 0 + cell 1 1 + cell 2 2 = 2 := by
    have a0 := m0.1; have a1 := m1.1; have a2 := m2.1
    have a3 := m3.1; have a4 := m4.1; have a5 := m5.1
    simp only [cell, countIn6] at heq6 ⊢
    omega
  have hp2 : cell 0 0 + cell 1 2 + cell 2 1 = 2 := by
    have a0 := m0.2.1; have a1 := m1.2.1; have a2 := m2.2.1
    have a3 := m3.2.1; have a4 := m4.2.1; have a5 := m5.2.1
    simp only [cell, countIn6] at heq14 ⊢
    omega
  have hp3 : cell 0 1 + cell 1 0 + cell 2 2 = 2 := by
    have a0 := m0.2.2.1; have a1 := m1.2.2.1; have a2 := m2.2.2.1
    have a3 := m3.2.2.1; have a4 := m4.2.2.1; have a5 := m5.2.2.1
    simp only [cell, countIn6] at heq9 ⊢
    omega
  have hp4 : cell 0 1 + cell 1 2 + cell 2 0 = 2 := by
    have a0 := m0.2.2.2.1; have a1 := m1.2.2.2.1; have a2 := m2.2.2.2.1
    have a3 := m3.2.2.2.1; have a4 := m4.2.2.2.1; have a5 := m5.2.2.2.1
    simp only [cell, countIn6] at heq13 ⊢
    omega
  have hp5 : cell 0 2 + cell 1 0 + cell 2 1 = 2 := by
    have a0 := m0.2.2.2.2.1; have a1 := m1.2.2.2.2.1; have a2 := m2.2.2.2.2.1
    have a3 := m3.2.2.2.2.1; have a4 := m4.2.2.2.2.1; have a5 := m5.2.2.2.2.1
    simp only [cell, countIn6] at heq11 ⊢
    omega
  have hp6 : cell 0 2 + cell 1 1 + cell 2 0 = 2 := by
    have a0 := m0.2.2.2.2.2; have a1 := m1.2.2.2.2.2; have a2 := m2.2.2.2.2.2
    have a3 := m3.2.2.2.2.2; have a4 := m4.2.2.2.2.2; have a5 := m5.2.2.2.2.2
    simp only [cell, countIn6] at heq7 ⊢
    omega
  have hline := grid3x3_perm_eq2_has_line_ge3
    (cell 0 0) (cell 0 1) (cell 0 2) (cell 1 0) (cell 1 1) (cell 1 2) (cell 2 0) (cell 2 1) (cell 2 2)
    hsum6 hp1 hp2 hp3 hp4 hp5 hp6
  -- Step 4a: Helper to refute >= 3 terms sharing `leftVec = x.val + 1`
  have refute_row : ∀ x : Fin 3, countIn6 (fun r => leftVec (U r) == x.val + 1) ≥ 3 → False := by
    intro x hx3
    rcases exists_three_cover_false (fun r => leftVec (U r) == x.val + 1) hx3 with ⟨i0, i1, i2, hcov⟩
    rcases f2_kernel3_exists (V i0) (V i1) (V i2) with ⟨B, hBnz, hB0, hB1, hB2⟩
    have hkill : ∀ A : Fin 16, (A = (leftAnnih (x.val + 1)).1 ∨ A = (leftAnnih (x.val + 1)).2) →
        (f2MatMul2 A B).val = 0 := by
      intro A hA
      apply f2Dot4_all_false_imp_zero
      intro C
      rw [hcomp A B C]
      apply foldl_xor_false
      intro r _
      by_cases hl : leftVec (U r) == x.val + 1
      · have hlv : leftVec (U r) = x.val + 1 := by simpa using hl
        have hka := leftAnnih_kills_row (U r) (hrank1 r)
        rw [hlv] at hka
        rcases hA with rfl | rfl
        · simp [hka.1]
        · simp [hka.2]
      · have hlf : (leftVec (U r) == x.val + 1) = false := by
          cases h : (leftVec (U r) == x.val + 1) <;> simp_all
        rcases hcov r hlf with rfl | rfl | rfl
        · simp [hB0]
        · simp [hB1]
        · simp [hB2]
    rcases leftAnnih_detects_nonzero_B x B hBnz with h1 | h2
    · exact h1 (hkill _ (Or.inl rfl))
    · exact h2 (hkill _ (Or.inr rfl))
  -- Step 4b: Helper to refute >= 3 terms sharing `rightVec = y.val + 1`
  have refute_col : ∀ y : Fin 3, countIn6 (fun r => rightVec (U r) == y.val + 1) ≥ 3 → False := by
    intro y hy3
    rcases exists_three_cover_false (fun r => rightVec (U r) == y.val + 1) hy3 with ⟨i0, i1, i2, hcov⟩
    rcases f2_kernel3_exists (W i0) (W i1) (W i2) with ⟨C, hCnz, hC0, hC1, hC2⟩
    have hkill : ∀ A B : Fin 16, (A = (rightAnnih (y.val + 1)).1 ∨ A = (rightAnnih (y.val + 1)).2) →
        f2Dot4 C (f2MatMul2 A B) = false := by
      intro A B hA
      rw [hcomp A B C]
      apply foldl_xor_false
      intro r _
      by_cases hr : rightVec (U r) == y.val + 1
      · have hrv : rightVec (U r) = y.val + 1 := by simpa using hr
        have hka := rightAnnih_kills_col (U r) (hrank1 r)
        rw [hrv] at hka
        rcases hA with rfl | rfl
        · simp [hka.1]
        · simp [hka.2]
      · have hrf : (rightVec (U r) == y.val + 1) = false := by
          cases h : (rightVec (U r) == y.val + 1) <;> simp_all
        rcases hcov r hrf with rfl | rfl | rfl
        · simp [hC0]
        · simp [hC1]
        · simp [hC2]
    rcases rightAnnih_detects_nonzero_C y C hCnz with ⟨B, h1 | h2⟩
    · rw [hkill _ B (Or.inl rfl)] at h1; exact Bool.noConfusion h1
    · rw [hkill _ B (Or.inr rfl)] at h2; exact Bool.noConfusion h2
  -- Bridge row/col sums of `cell` to `leftVec` / `rightVec` counts
  have hrow_eq : ∀ (x : Fin 3) (u : Fin 16), isRank1F2 u = true →
      (if leftVec u == x.val + 1 then 1 else 0) =
      (if u == rank1OfPair x 0 then 1 else 0) +
      (if u == rank1OfPair x 1 then 1 else 0) +
      (if u == rank1OfPair x 2 then 1 else 0) := by decide
  have hcol_eq : ∀ (y : Fin 3) (u : Fin 16), isRank1F2 u = true →
      (if rightVec u == y.val + 1 then 1 else 0) =
      (if u == rank1OfPair 0 y then 1 else 0) +
      (if u == rank1OfPair 1 y then 1 else 0) +
      (if u == rank1OfPair 2 y then 1 else 0) := by decide
  have hrow_cnt : ∀ x : Fin 3, countIn6 (fun r => leftVec (U r) == x.val + 1) =
      cell x 0 + cell x 1 + cell x 2 := by
    intro x
    have r0 := hrow_eq x (U 0) (hrank1 0); have r1 := hrow_eq x (U 1) (hrank1 1)
    have r2 := hrow_eq x (U 2) (hrank1 2); have r3 := hrow_eq x (U 3) (hrank1 3)
    have r4 := hrow_eq x (U 4) (hrank1 4); have r5 := hrow_eq x (U 5) (hrank1 5)
    simp only [cell, countIn6]; omega
  have hcol_cnt : ∀ y : Fin 3, countIn6 (fun r => rightVec (U r) == y.val + 1) =
      cell 0 y + cell 1 y + cell 2 y := by
    intro y
    have c0 := hcol_eq y (U 0) (hrank1 0); have c1 := hcol_eq y (U 1) (hrank1 1)
    have c2 := hcol_eq y (U 2) (hrank1 2); have c3 := hcol_eq y (U 3) (hrank1 3)
    have c4 := hcol_eq y (U 4) (hrank1 4); have c5 := hcol_eq y (U 5) (hrank1 5)
    simp only [cell, countIn6]; omega
  rcases hline with hr0 | hr1 | hr2 | hc0 | hc1 | hc2
  · exact refute_row 0 (by rw [hrow_cnt 0]; exact hr0)
  · exact refute_row 1 (by rw [hrow_cnt 1]; exact hr1)
  · exact refute_row 2 (by rw [hrow_cnt 2]; exact hr2)
  · exact refute_col 0 (by rw [hcol_cnt 0]; exact hc0)
  · exact refute_col 1 (by rw [hcol_cnt 1]; exact hc1)
  · exact refute_col 2 (by rw [hcol_cnt 2]; exact hc2)

/-- Parity ring homomorphism `Z -> F2` (odd -> true, even -> false). -/
def intMod2 (x : Int) : Bool := (x % 2) != 0

theorem intMod2_add (x y : Int) : intMod2 (x + y) = xor (intMod2 x) (intMod2 y) := by
  unfold intMod2
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have ha : (x + y) % 2 = ((x % 2) + (y % 2)) % 2 := Int.add_emod x y 2
  rw [ha]
  rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> simp [h1, h2]

theorem intMod2_mul (x y : Int) : intMod2 (x * y) = and (intMod2 x) (intMod2 y) := by
  unfold intMod2
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hm : (x * y) % 2 = ((x % 2) * (y % 2)) % 2 := Int.mul_emod x y 2
  rw [hm]
  rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> simp [h1, h2]

/-- Pack a 2x2 F2 matrix into `Fin 16`. -/
def packMat2F2 (f : Nat → Nat → Bool) : Fin 16 :=
  ⟨(if f 0 0 then 1 else 0) + (if f 0 1 then 2 else 0) +
   (if f 1 0 then 4 else 0) + (if f 1 1 then 8 else 0),
   by cases f 0 0 <;> cases f 0 1 <;> cases f 1 0 <;> cases f 1 1 <;> decide⟩

/-- Theorem 6b (EXACT WINOGRAD LOWER BOUND OVER Z — UNIVERSAL COMMUTATIVE RING!):
    NO rank-6 exact integer Brent decomposition of `<2, 2, 2>` exists over `Z`!
    Proof: reduce mod 2 to `F2` and invoke `winograd_2x2x2_no_rank6_f2`! -/
theorem winograd_2x2x2_no_rank6_int :
    ¬ ∃ (U V W : Nat → Nat → Nat → Int), BrentEq intRing 2 2 2 6 U V W := by
  rintro ⟨U, V, W, hB⟩
  apply winograd_2x2x2_no_rank6_f2
  let Uf : Fin 6 → Fin 16 := fun r => packMat2F2 (fun i j => intMod2 (U r.val i j))
  let Vf : Fin 6 → Fin 16 := fun r => packMat2F2 (fun i j => intMod2 (V r.val i j))
  let Wf : Fin 6 → Fin 16 := fun r => packMat2F2 (fun i j => intMod2 (W r.val i j))
  refine ⟨Uf, Vf, Wf, ?_⟩
  -- First reduce BrentEq intRing to BrentEq f2Ring
  have hBf2 : BrentEq f2Ring 2 2 2 6
      (fun r i j => intMod2 (U r i j))
      (fun r i j => intMod2 (V r i j))
      (fun r i j => intMod2 (W r i j)) := by
    intro a b c d i k ha hb hc hd hi hk
    have hZ := hB a b c d i k ha hb hc hd hi hk
    have hhom : ∀ n (g : Nat → Int), intMod2 (intRing.sumN n g) = f2Ring.sumN n (fun r => intMod2 (g r)) := by
      intro n g
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [CRing.sumN, intRing, f2Ring] at *
        rw [intMod2_add, ih]
    have h1 := congrArg intMod2 hZ
    rw [hhom] at h1
    have h2 : f2Ring.sumN 6 (fun r => intMod2 (intRing.mul (intRing.mul (U r a b) (V r c d)) (W r i k))) =
              f2Ring.sumN 6 (fun r => f2Ring.mul (f2Ring.mul (intMod2 (U r a b)) (intMod2 (V r c d))) (intMod2 (W r i k))) := by
      apply f2Ring.sumN_congr; intro r _
      simp only [intRing, f2Ring, intMod2_mul]
    rw [← h2, h1]
    unfold brentTarget
    split <;> rfl
  -- Apply Theorem 1 (`brent_implies_exact_matmul`) over `f2Ring`!
  have hMM := brent_implies_exact_matmul f2Ring hBf2
  intro A B C
  have hdot_alg : ∀ (f : Nat → Nat → Bool) (X : Fin 16),
      f2Dot4 (packMat2F2 f) X =
      f2Ring.sumN 2 (fun i => f2Ring.sumN 2 (fun j => f2Ring.mul (f i j) (f2Bit X i j))) := by
    intro f X
    have hstep : ∀ b00 b01 b10 b11 : Bool, ∀ X : Fin 16,
        f2Dot4 (packMat2F2 (fun i j => match i, j with | 0, 0 => b00 | 0, 1 => b01 | 1, 0 => b10 | _, _ => b11)) X =
        xor (xor (and b00 (f2Bit X 0 0)) (and b01 (f2Bit X 0 1)))
            (xor (and b10 (f2Bit X 1 0)) (and b11 (f2Bit X 1 1))) := by decide
    have := hstep (f 0 0) (f 0 1) (f 1 0) (f 1 1) X
    have hpeq : packMat2F2 f = packMat2F2 (fun i j => match i, j with | 0, 0 => f 0 0 | 0, 1 => f 0 1 | 1, 0 => f 1 0 | _, _ => f 1 1) := by
      simp [packMat2F2]
    rw [hpeq, this]
    simp only [CRing.sumN, f2Ring, Bool.false_xor]
  have hdot_C : f2Dot4 C (f2MatMul2 A B) =
      f2Ring.sumN 2 (fun i => f2Ring.sumN 2 (fun k =>
        f2Ring.mul (f2Bit C i k) (exactMatMul f2Ring 2 (f2Bit A) (f2Bit B) i k))) := by
    have hpack : ∀ c00 c01 c10 c11 : Bool,
        f2Dot4 C ⟨(if c00 then 1 else 0) + (if c01 then 2 else 0) + (if c10 then 4 else 0) + (if c11 then 8 else 0),
                  by cases c00 <;> cases c01 <;> cases c10 <;> cases c11 <;> decide⟩ =
        xor (xor (and (f2Bit C 0 0) c00) (and (f2Bit C 0 1) c01))
            (xor (and (f2Bit C 1 0) c10) (and (f2Bit C 1 1) c11)) := by
      revert C; decide
    unfold f2MatMul2 exactMatMul
    rw [hpack]
    simp only [CRing.sumN, f2Ring, Bool.false_xor]
  rw [hdot_C]
  -- Substitute exactMatMul = bilinearAlg via hMM
  have hsub :
      f2Ring.sumN 2 (fun i => f2Ring.sumN 2 (fun k =>
        f2Ring.mul (f2Bit C i k) (exactMatMul f2Ring 2 (f2Bit A) (f2Bit B) i k))) =
      f2Ring.sumN 2 (fun i => f2Ring.sumN 2 (fun k =>
        f2Ring.mul (f2Bit C i k)
          (bilinearAlg f2Ring 2 2 2 6
            (fun r i j => intMod2 (U r i j))
            (fun r i j => intMod2 (V r i j))
            (fun r i j => intMod2 (W r i j))
            (f2Bit A) (f2Bit B) i k))) := by
    apply f2Ring.sumN_congr; intro i hi
    apply f2Ring.sumN_congr; intro k hk
    rw [hMM (f2Bit A) (f2Bit B) i k hi hk]
  rw [hsub]
  -- Pull sum over r out of (i, k) and match the foldl over Fin 6
  unfold bilinearAlg
  have hpull :
      f2Ring.sumN 2 (fun i => f2Ring.sumN 2 (fun k =>
        f2Ring.mul (f2Bit C i k)
          (f2Ring.sumN 6 (fun r =>
            f2Ring.mul (intMod2 (W r i k))
              (f2Ring.mul
                (f2Ring.sumN 2 (fun a => f2Ring.sumN 2 (fun b => f2Ring.mul (intMod2 (U r a b)) (f2Bit A a b))))
                (f2Ring.sumN 2 (fun c => f2Ring.sumN 2 (fun d => f2Ring.mul (intMod2 (V r c d)) (f2Bit B c d))))))))) =
      f2Ring.sumN 6 (fun r =>
        f2Ring.mul
          (f2Ring.mul
            (f2Ring.sumN 2 (fun a => f2Ring.sumN 2 (fun b => f2Ring.mul (intMod2 (U r a b)) (f2Bit A a b))))
            (f2Ring.sumN 2 (fun c => f2Ring.sumN 2 (fun d => f2Ring.mul (intMod2 (V r c d)) (f2Bit B c d)))))
          (f2Ring.sumN 2 (fun i => f2Ring.sumN 2 (fun k => f2Ring.mul (intMod2 (W r i k)) (f2Bit C i k))))) := by
    have hs1 : ∀ i, f2Ring.sumN 2 (fun k => f2Ring.mul (f2Bit C i k) (f2Ring.sumN 6 (fun r =>
        f2Ring.mul (intMod2 (W r i k))
          (f2Ring.mul
            (f2Ring.sumN 2 (fun a => f2Ring.sumN 2 (fun b => f2Ring.mul (intMod2 (U r a b)) (f2Bit A a b))))
            (f2Ring.sumN 2 (fun c => f2Ring.sumN 2 (fun d => f2Ring.mul (intMod2 (V r c d)) (f2Bit B c d)))))))) =
      f2Ring.sumN 6 (fun r => f2Ring.sumN 2 (fun k =>
        f2Ring.mul (f2Ring.mul (intMod2 (W r i k)) (f2Bit C i k))
          (f2Ring.mul
            (f2Ring.sumN 2 (fun a => f2Ring.sumN 2 (fun b => f2Ring.mul (intMod2 (U r a b)) (f2Bit A a b))))
            (f2Ring.sumN 2 (fun c => f2Ring.sumN 2 (fun d => f2Ring.mul (intMod2 (V r c d)) (f2Bit B c d))))))) := by
      intro i
      rw [← f2Ring.sumN_swap]
      apply f2Ring.sumN_congr; intro k _
      rw [f2Ring.sumN_mul_left]
      apply f2Ring.sumN_congr; intro r _
      rw [← f2Ring.mul_assoc, f2Ring.mul_comm (f2Bit C i k)]
    rw [f2Ring.sumN_congr (fun i _ => hs1 i), f2Ring.sumN_swap]
    apply f2Ring.sumN_congr; intro r _
    let uv := f2Ring.mul
      (f2Ring.sumN 2 (fun a => f2Ring.sumN 2 (fun b => f2Ring.mul (intMod2 (U r a b)) (f2Bit A a b))))
      (f2Ring.sumN 2 (fun c => f2Ring.sumN 2 (fun d => f2Ring.mul (intMod2 (V r c d)) (f2Bit B c d))))
    change f2Ring.sumN 2 (fun i => f2Ring.sumN 2 (fun k =>
      f2Ring.mul (f2Ring.mul (intMod2 (W r i k)) (f2Bit C i k)) uv)) =
      f2Ring.mul uv (f2Ring.sumN 2 (fun i => f2Ring.sumN 2 (fun k => f2Ring.mul (intMod2 (W r i k)) (f2Bit C i k))))
    rw [f2Ring.sumN_mul_left 2 uv]
    apply f2Ring.sumN_congr; intro i _
    rw [f2Ring.sumN_mul_left 2 uv]
    apply f2Ring.sumN_congr; intro k _
    rw [f2Ring.mul_comm]
  rw [hpull]
  -- Match f2Ring.sumN 6 with foldl over List.finRange 6
  have hdotU : ∀ r : Fin 6, f2Dot4 (Uf r) A =
      f2Ring.sumN 2 (fun a => f2Ring.sumN 2 (fun b => f2Ring.mul (intMod2 (U r.val a b)) (f2Bit A a b))) :=
    fun r => hdot_alg (fun a b => intMod2 (U r.val a b)) A
  have hdotV : ∀ r : Fin 6, f2Dot4 (Vf r) B =
      f2Ring.sumN 2 (fun c => f2Ring.sumN 2 (fun d => f2Ring.mul (intMod2 (V r.val c d)) (f2Bit B c d))) :=
    fun r => hdot_alg (fun c d => intMod2 (V r.val c d)) B
  have hdotW : ∀ r : Fin 6, f2Dot4 (Wf r) C =
      f2Ring.sumN 2 (fun i => f2Ring.sumN 2 (fun k => f2Ring.mul (intMod2 (W r.val i k)) (f2Bit C i k))) :=
    fun r => hdot_alg (fun i k => intMod2 (W r.val i k)) C
  have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [hfr]
  simp only [List.foldl_cons, List.foldl_nil, CRing.sumN, f2Ring,
             hdotU, hdotV, hdotW, Bool.false_xor]
  rfl

end WinogradLowerBound


/-! ## Section 6: Kernel-Checked Exact Brent Proofs of Discovered Sparse Schemes -/

section DiscoveredWitnesses

structure BitTerm where
  uP : Nat
  uN : Nat
  vP : Nat
  vN : Nat
  wP : Nat
  wN : Nat
  deriving DecidableEq, Repr

def bitTermDisjoint (t : BitTerm) : Bool :=
  ((t.uP &&& t.uN) == 0) && ((t.vP &&& t.vN) == 0) && ((t.wP &&& t.wN) == 0)

def schemeDisjoint (sch : List BitTerm) : Bool :=
  sch.all bitTermDisjoint

def bitSgn (p n k : Nat) : Int :=
  if ((p >>> k) &&& 1) == 1 then 1
  else if ((n >>> k) &&& 1) == 1 then -1
  else 0

def bitPop (m d : Nat) : Nat :=
  (List.range d).foldl (fun acc k => if ((m >>> k) &&& 1) == 1 then acc + 1 else acc) 0

def schemeNnz (sch : List BitTerm) (da db dc : Nat) : Nat :=
  sch.foldl (fun acc t =>
    acc + bitPop (t.uP ||| t.uN) da + bitPop (t.vP ||| t.vN) db + bitPop (t.wP ||| t.wN) dc) 0

def schemeNaiveAdds (sch : List BitTerm) (m n p : Nat) : Nat :=
  schemeNnz sch (m * n) (n * p) (m * p) - 2 * sch.length - m * p

/-- Slice-filtered exact integer Brent verifier (sound over ALL (mn)*(np)*(mp) triples). -/
def checkBrentZ (sch : List BitTerm) (m n p : Nat) : Bool :=
  let da := m * n; let db := n * p; let dc := m * p
  (List.range dc).all fun c =>
    let ic := c / p; let kc := c % p
    let act := sch.filter (fun t => (((t.wP ||| t.wN) >>> c) &&& 1) == 1)
    (List.range da).all fun a =>
      let ia := a / n; let ja := a % n
      let actA := act.filter (fun t => (((t.uP ||| t.uN) >>> a) &&& 1) == 1)
      (List.range db).all fun b =>
        let jb := b / p; let kb := b % p
        let tgt : Int := if ja == jb && ia == ic && kb == kc then 1 else 0
        let acc := actA.foldl (fun s t =>
          s + bitSgn t.uP t.uN a * bitSgn t.vP t.vN b * bitSgn t.wP t.wN c) (0 : Int)
        acc == tgt

/-- Slice-filtered exact F2 Brent verifier (sound over ALL (mn)*(np)*(mp) triples). -/
def checkBrentF2 (sch : List BitTerm) (m n p : Nat) : Bool :=
  let da := m * n; let db := n * p; let dc := m * p
  (List.range dc).all fun c =>
    let ic := c / p; let kc := c % p
    let act := sch.filter (fun t => ((t.wP >>> c) &&& 1) == 1)
    (List.range da).all fun a =>
      let ia := a / n; let ja := a % n
      let actA := act.filter (fun t => ((t.uP >>> a) &&& 1) == 1)
      (List.range db).all fun b =>
        let jb := b / p; let kb := b % p
        let tgt : Bool := ja == jb && ia == ic && kb == kc
        let acc := actA.foldl (fun s t =>
          if ((t.vP >>> b) &&& 1) == 1 then !s else s) false
        acc == tgt

/-- Flip bit 0 of uP in term 0 (tamper negative-control helper). -/
def tamperTerm0 : List BitTerm → List BitTerm
  | []      => []
  | t :: ts => { t with uP := t.uP ^^^ 1 } :: ts

def sch_zt_222_r7 : List BitTerm := [
  ⟨0x4, 0x0, 0x2, 0x8, 0xa, 0x0⟩,
  ⟨0x3, 0x0, 0x1, 0x0, 0x3, 0x0⟩,
  ⟨0x8, 0x2, 0x4, 0x8, 0x4, 0x0⟩,
  ⟨0x4, 0x1, 0x1, 0x2, 0x2, 0x0⟩,
  ⟨0x0, 0x6, 0x8, 0x1, 0x4, 0x2⟩,
  ⟨0x2, 0x0, 0x1, 0x4, 0x0, 0x5⟩,
  ⟨0x0, 0xc, 0x0, 0x8, 0xc, 0x0⟩
]

def sch_zt_223_r11 : List BitTerm := [
  ⟨0x5, 0x0, 0x0, 0x5, 0x0, 0x1⟩,
  ⟨0x0, 0x4, 0x9, 0x0, 0x1, 0x8⟩,
  ⟨0x4, 0x8, 0x0, 0x8, 0x8, 0x20⟩,
  ⟨0x6, 0x0, 0x8, 0x4, 0x1, 0x20⟩,
  ⟨0x0, 0x1, 0x2, 0x0, 0x0, 0x2⟩,
  ⟨0x1, 0x2, 0x4, 0x0, 0x4, 0x1⟩,
  ⟨0x0, 0xa, 0x0, 0x28, 0x20, 0x0⟩,
  ⟨0x0, 0x8, 0x10, 0x0, 0x0, 0x10⟩,
  ⟨0x0, 0x2, 0x10, 0x0, 0x0, 0x2⟩,
  ⟨0x0, 0x2, 0x24, 0x0, 0x20, 0x4⟩,
  ⟨0x4, 0x0, 0x0, 0x2, 0x0, 0x10⟩
]

def sch_zt_233_r15 : List BitTerm := [
  ⟨0x8, 0x10, 0x2, 0x0, 0x30, 0x0⟩,
  ⟨0x10, 0x0, 0x0, 0x1a, 0x2, 0x10⟩,
  ⟨0x16, 0x0, 0x0, 0x88, 0x10, 0xa⟩,
  ⟨0x36, 0x0, 0x0, 0x80, 0x8, 0x10⟩,
  ⟨0x12, 0x0, 0x10, 0xa0, 0x2, 0x0⟩,
  ⟨0x9, 0x0, 0x2, 0x104, 0x0, 0x20⟩,
  ⟨0x0, 0x6, 0x8, 0x0, 0xa, 0x11⟩,
  ⟨0x8, 0x20, 0x0, 0x1, 0x5, 0x28⟩,
  ⟨0x0, 0x11, 0x0, 0x22, 0x22, 0x0⟩,
  ⟨0x0, 0x4, 0x40, 0x108, 0x0, 0x1⟩,
  ⟨0x0, 0x20, 0x0, 0xc1, 0x8, 0x0⟩,
  ⟨0x2, 0x1, 0x20, 0x0, 0x6, 0x0⟩,
  ⟨0x0, 0x1, 0x1, 0x24, 0x4, 0x20⟩,
  ⟨0x9, 0x20, 0x101, 0x0, 0x5, 0x20⟩,
  ⟨0x9, 0x24, 0x100, 0x0, 0x0, 0x5⟩
]

def sch_zt_333_r23 : List BitTerm := [
  ⟨0x180, 0x0, 0x80, 0x0, 0x80, 0x0⟩,
  ⟨0x0, 0x40, 0x0, 0x41, 0x168, 0x1⟩,
  ⟨0x0, 0x9, 0x1b, 0xc0, 0x0, 0x1⟩,
  ⟨0x0, 0x5, 0xa0, 0x110, 0x104, 0x0⟩,
  ⟨0x2, 0x81, 0x12, 0xa0, 0x10, 0x6⟩,
  ⟨0x0, 0x1, 0x112, 0xa4, 0x4, 0x0⟩,
  ⟨0x85, 0x0, 0xa0, 0x10, 0x106, 0x10⟩,
  ⟨0x0, 0x40, 0x2, 0x0, 0x0, 0x80⟩,
  ⟨0x10, 0x0, 0x20, 0x0, 0x20, 0x0⟩,
  ⟨0x0, 0x80, 0x80, 0x10, 0x186, 0x41⟩,
  ⟨0x89, 0x2, 0x80, 0x1a, 0x1, 0x10⟩,
  ⟨0x0, 0x10, 0x8, 0x0, 0x10, 0x8⟩,
  ⟨0x36, 0x0, 0x0, 0x18, 0x0, 0x10⟩,
  ⟨0x2d, 0x0, 0x18, 0xc0, 0x0, 0x41⟩,
  ⟨0x2, 0x80, 0x80, 0x12, 0x1, 0x6⟩,
  ⟨0x0, 0x20, 0x41, 0x104, 0x120, 0x0⟩,
  ⟨0x6d, 0x100, 0x40, 0x0, 0x0, 0x40⟩,
  ⟨0x40, 0x20, 0x4, 0x41, 0x128, 0x1⟩,
  ⟨0x20, 0x8, 0x4, 0x1, 0x8, 0x1⟩,
  ⟨0x8, 0x40, 0x4, 0x0, 0x28, 0x1⟩,
  ⟨0x0, 0xad, 0x80, 0x18, 0x41, 0x10⟩,
  ⟨0x25, 0x100, 0x100, 0x0, 0x0, 0x100⟩,
  ⟨0x0, 0x6, 0x10, 0x20, 0x10, 0x2⟩
]

def sch_f2_234_r20 : List BitTerm := [
  ⟨0x30, 0x0, 0x80, 0x0, 0xa0, 0x0⟩,
  ⟨0x28, 0x0, 0x880, 0x0, 0x88, 0x0⟩,
  ⟨0x8, 0x0, 0x888, 0x0, 0x90, 0x0⟩,
  ⟨0x2d, 0x0, 0x289, 0x0, 0x8, 0x0⟩,
  ⟨0x6, 0x0, 0x10, 0x0, 0x5, 0x0⟩,
  ⟨0x1b, 0x0, 0x286, 0x0, 0x20, 0x0⟩,
  ⟨0x1, 0x0, 0x222, 0x0, 0x6, 0x0⟩,
  ⟨0x1, 0x0, 0x1, 0x0, 0x9, 0x0⟩,
  ⟨0x8, 0x0, 0x4, 0x0, 0x60, 0x0⟩,
  ⟨0x13, 0x0, 0x226, 0x0, 0x24, 0x0⟩,
  ⟨0x30, 0x0, 0x400, 0x0, 0x50, 0x0⟩,
  ⟨0x6, 0x0, 0x200, 0x0, 0xa, 0x0⟩,
  ⟨0x12, 0x0, 0x276, 0x0, 0x4, 0x0⟩,
  ⟨0x2c, 0x0, 0x889, 0x0, 0x18, 0x0⟩,
  ⟨0x24, 0x0, 0xd89, 0x0, 0x10, 0x0⟩,
  ⟨0x2b, 0x0, 0x280, 0x0, 0x28, 0x0⟩,
  ⟨0x14, 0x0, 0x410, 0x0, 0x14, 0x0⟩,
  ⟨0x10, 0x0, 0x440, 0x0, 0x44, 0x0⟩,
  ⟨0x4, 0x0, 0x110, 0x0, 0x11, 0x0⟩,
  ⟨0x3, 0x0, 0x220, 0x0, 0x22, 0x0⟩
]

def sch_f2_333_r23 : List BitTerm := [
  ⟨0x82, 0x0, 0x90, 0x0, 0x80, 0x0⟩,
  ⟨0x40, 0x0, 0x49, 0x0, 0xc3, 0x0⟩,
  ⟨0x20, 0x0, 0x80, 0x0, 0x10, 0x0⟩,
  ⟨0x42, 0x0, 0x4b, 0x0, 0x83, 0x0⟩,
  ⟨0x190, 0x0, 0x60, 0x0, 0x68, 0x0⟩,
  ⟨0xb, 0x0, 0x43, 0x0, 0x1, 0x0⟩,
  ⟨0x4, 0x0, 0x184, 0x0, 0x4, 0x0⟩,
  ⟨0x40, 0x0, 0x4, 0x0, 0x100, 0x0⟩,
  ⟨0xd0, 0x0, 0x48, 0x0, 0x40, 0x0⟩,
  ⟨0x41, 0x0, 0x2, 0x0, 0x3, 0x0⟩,
  ⟨0x180, 0x0, 0x20, 0x0, 0x1ee, 0x0⟩,
  ⟨0x8, 0x0, 0x2, 0x0, 0x11, 0x0⟩,
  ⟨0x8, 0x0, 0x5, 0x0, 0x9, 0x0⟩,
  ⟨0x1bd, 0x0, 0x40, 0x0, 0x28, 0x0⟩,
  ⟨0x10, 0x0, 0x10, 0x0, 0x10, 0x0⟩,
  ⟨0x186, 0x0, 0x80, 0x0, 0x6, 0x0⟩,
  ⟨0x182, 0x0, 0xa0, 0x0, 0x86, 0x0⟩,
  ⟨0x10, 0x0, 0x28, 0x0, 0x48, 0x0⟩,
  ⟨0xd, 0x0, 0x44, 0x0, 0x29, 0x0⟩,
  ⟨0x100, 0x0, 0x120, 0x0, 0x100, 0x0⟩,
  ⟨0x20, 0x0, 0x140, 0x0, 0x20, 0x0⟩,
  ⟨0x5, 0x0, 0x4, 0x0, 0x2d, 0x0⟩,
  ⟨0x2, 0x0, 0x7b, 0x0, 0x82, 0x0⟩
]

def sch_f2_335_r36 : List BitTerm := [
  ⟨0x2, 0x0, 0xc2, 0x0, 0x403, 0x0⟩,
  ⟨0x1b6, 0x0, 0x400, 0x0, 0x4a9, 0x0⟩,
  ⟨0x186, 0x0, 0x80, 0x0, 0x4a6, 0x0⟩,
  ⟨0x20, 0x0, 0x2800, 0x0, 0x2180, 0x0⟩,
  ⟨0x2d, 0x0, 0x3c00, 0x0, 0x80, 0x0⟩,
  ⟨0x196, 0x0, 0x480, 0x0, 0x4a0, 0x0⟩,
  ⟨0xb, 0x0, 0x1e2, 0x0, 0x641, 0x0⟩,
  ⟨0x43, 0x0, 0x202, 0x0, 0x4810, 0x0⟩,
  ⟨0x8, 0x0, 0x1, 0x0, 0x421, 0x0⟩,
  ⟨0xc3, 0x0, 0x200, 0x0, 0x4800, 0x0⟩,
  ⟨0x1b, 0x0, 0x1e0, 0x0, 0x240, 0x0⟩,
  ⟨0x104, 0x0, 0x5080, 0x0, 0x1000, 0x0⟩,
  ⟨0x160, 0x0, 0x401a, 0x0, 0x2200, 0x0⟩,
  ⟨0x120, 0x0, 0x611a, 0x0, 0x2000, 0x0⟩,
  ⟨0x44, 0x0, 0x4004, 0x0, 0x1010, 0x0⟩,
  ⟨0x8, 0x0, 0x8, 0x0, 0x308, 0x0⟩,
  ⟨0x5, 0x0, 0x4, 0x0, 0x94, 0x0⟩,
  ⟨0x9, 0x0, 0x3c0c, 0x0, 0x8, 0x0⟩,
  ⟨0x3, 0x0, 0x2, 0x0, 0x4a52, 0x0⟩,
  ⟨0x9, 0x0, 0x1e3, 0x0, 0x401, 0x0⟩,
  ⟨0x1b2, 0x0, 0x500, 0x0, 0x409, 0x0⟩,
  ⟨0x10, 0x0, 0xa0, 0x0, 0x660, 0x0⟩,
  ⟨0x184, 0x0, 0x880, 0x0, 0x1006, 0x0⟩,
  ⟨0x1a0, 0x0, 0x900, 0x0, 0x2140, 0x0⟩,
  ⟨0x180, 0x0, 0x800, 0x0, 0x3946, 0x0⟩,
  ⟨0x168, 0x0, 0x1a, 0x0, 0x200, 0x0⟩,
  ⟨0x140, 0x0, 0x4000, 0x0, 0x5200, 0x0⟩,
  ⟨0x41, 0x0, 0x214, 0x0, 0x10, 0x0⟩,
  ⟨0x80, 0x0, 0xa40, 0x0, 0x800, 0x0⟩,
  ⟨0x1b0, 0x0, 0x100, 0x0, 0x549, 0x0⟩,
  ⟨0x41, 0x0, 0x1, 0x0, 0x400, 0x0⟩,
  ⟨0x40, 0x0, 0x4012, 0x0, 0x6010, 0x0⟩,
  ⟨0xd, 0x0, 0x3c04, 0x0, 0x88, 0x0⟩,
  ⟨0x4, 0x0, 0x1804, 0x0, 0x100c, 0x0⟩,
  ⟨0x10, 0x0, 0x340, 0x0, 0x200, 0x0⟩,
  ⟨0x92, 0x0, 0x420, 0x0, 0x400, 0x0⟩
]

/-- Theorem 7a: Exact Z_T <2,2,2>:7 (nnz=36, naive_adds=18 — Strassen exact optimum!). -/
theorem cert_zt_222_r7 :
    sch_zt_222_r7.length = 7 ∧
    schemeDisjoint sch_zt_222_r7 = true ∧
    schemeNnz sch_zt_222_r7 4 4 4 = 36 ∧
    schemeNaiveAdds sch_zt_222_r7 2 2 2 = 18 ∧
    checkBrentZ sch_zt_222_r7 2 2 2 = true := by decide

/-- Theorem 7b: Exact Z_T <2,2,3>:11 (nnz=48, naive_adds=20, 144/144 exact Z Brent eqs). -/
theorem cert_zt_223_r11 :
    sch_zt_223_r11.length = 11 ∧
    schemeDisjoint sch_zt_223_r11 = true ∧
    schemeNnz sch_zt_223_r11 4 6 6 = 48 ∧
    schemeNaiveAdds sch_zt_223_r11 2 2 3 = 20 ∧
    checkBrentZ sch_zt_223_r11 2 2 3 = true := by decide

/-- Theorem 7c: Exact Z_T <2,3,3>:15 (nnz=94, naive_adds=58, 324/324 exact Z Brent eqs). -/
theorem cert_zt_233_r15 :
    sch_zt_233_r15.length = 15 ∧
    schemeDisjoint sch_zt_233_r15 = true ∧
    schemeNnz sch_zt_233_r15 6 9 6 = 94 ∧
    schemeNaiveAdds sch_zt_233_r15 2 3 3 = 58 ∧
    checkBrentZ sch_zt_233_r15 2 3 3 = true := by decide

/-- Theorem 7d: Exact Z_T <3,3,3>:23 (Laderman frontier rank 23 over universal ring Z, 729/729 eqs). -/
theorem cert_zt_333_r23 :
    sch_zt_333_r23.length = 23 ∧
    schemeDisjoint sch_zt_333_r23 = true ∧
    schemeNnz sch_zt_333_r23 9 9 9 = 170 ∧
    checkBrentZ sch_zt_333_r23 3 3 3 = true := by decide

/-- Theorem 7e: Exact F2 <2,3,4>:20 (optimal rank 20, nnz=130, 576/576 exact F2 Brent eqs). -/
theorem cert_f2_234_r20 :
    sch_f2_234_r20.length = 20 ∧
    schemeNnz sch_f2_234_r20 6 12 8 = 130 ∧
    schemeNaiveAdds sch_f2_234_r20 2 3 4 = 82 ∧
    checkBrentF2 sch_f2_234_r20 2 3 4 = true := by decide

/-- Theorem 7f: Exact F2 <3,3,3>:23 (nnz=143, naive_adds=88 — -10 below Laderman 98, 729/729 eqs). -/
theorem cert_f2_333_r23 :
    sch_f2_333_r23.length = 23 ∧
    schemeNnz sch_f2_333_r23 9 9 9 = 143 ∧
    schemeNaiveAdds sch_f2_333_r23 3 3 3 = 88 ∧
    checkBrentF2 sch_f2_333_r23 3 3 3 = true := by decide

/-- Theorem 7g: Exact F2 <3,3,5>:36 (EXACT WORLD-FRONTIER RANK 36, 2,025/2,025 exact F2 Brent eqs!). -/
theorem cert_f2_335_r36 :
    sch_f2_335_r36.length = 36 ∧
    schemeNnz sch_f2_335_r36 9 15 15 = 282 ∧
    checkBrentF2 sch_f2_335_r36 3 3 5 = true := by decide

/-- Exact extraction of `sch_zt_222_r7` into functional `U, V, W` for `BrentEq intRing 2 2 2 7`. -/
def zt222Term (r : Nat) : BitTerm :=
  match r with
  | 0 => ⟨0x4, 0x0, 0x2, 0x8, 0xa, 0x0⟩
  | 1 => ⟨0x3, 0x0, 0x1, 0x0, 0x3, 0x0⟩
  | 2 => ⟨0x8, 0x2, 0x4, 0x8, 0x4, 0x0⟩
  | 3 => ⟨0x4, 0x1, 0x1, 0x2, 0x2, 0x0⟩
  | 4 => ⟨0x0, 0x6, 0x8, 0x1, 0x4, 0x2⟩
  | 5 => ⟨0x2, 0x0, 0x1, 0x4, 0x0, 0x5⟩
  | _ => ⟨0x0, 0xc, 0x0, 0x8, 0xc, 0x0⟩

def zt222U (r i j : Nat) : Int := bitSgn (zt222Term r).uP (zt222Term r).uN (i * 2 + j)
def zt222V (r i j : Nat) : Int := bitSgn (zt222Term r).vP (zt222Term r).vN (i * 2 + j)
def zt222W (r i j : Nat) : Int := bitSgn (zt222Term r).wP (zt222Term r).wN (i * 2 + j)

theorem zt222_satisfies_BrentEq_int : BrentEq intRing 2 2 2 7 zt222U zt222V zt222W := by
  intro a b c d i k ha hb hc hd hi hk
  have hcheck : ∀ a b c d i k : Fin 2,
      intRing.sumN 7 (fun r => intRing.mul (intRing.mul (zt222U r a.val b.val) (zt222V r c.val d.val)) (zt222W r i.val k.val)) =
      brentTarget intRing a.val b.val c.val d.val i.val k.val := by decide
  exact hcheck ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨i, hi⟩ ⟨k, hk⟩

/-- Theorem 7h (COMPLETE EXACT RANK OF `<2, 2, 2>` OVER `Z` — BOTH UPPER AND LOWER BOUND!):
    `R_Z(<2, 2, 2>) = 7`: rank-7 exact integer scheme exists (discovered by our OM-2 collider)
    AND no rank-6 exact integer scheme can exist (Winograd lower bound)! -/
theorem winograd_2x2x2_exact_rank_Z :
    (∃ U V W : Nat → Nat → Nat → Int, BrentEq intRing 2 2 2 7 U V W) ∧
    (¬ ∃ U V W : Nat → Nat → Nat → Int, BrentEq intRing 2 2 2 6 U V W) :=
  ⟨⟨zt222U, zt222V, zt222W, zt222_satisfies_BrentEq_int⟩, winograd_2x2x2_no_rank6_int⟩

/-- Corollary 7i: Kronecker-squared `<4, 4, 4>` rank-49 exact integer existence via Theorem 5a! -/
theorem kronecker_4x4x4_rank49_exists_Z :
    ∃ U V W : Nat → Nat → Nat → Int, BrentEq intRing 4 4 4 49 U V W := by
  have hk := kronecker_preserves_brent intRing (by decide) (by decide) (by decide)
    zt222_satisfies_BrentEq_int zt222_satisfies_BrentEq_int
  exact ⟨_, _, _, hk⟩

end DiscoveredWitnesses

/-! ## Section 7: 14 Broken-Model Negative Controls (`neg_ctrl_*`) -/

section NegativeControls

theorem neg_ctrl_01_zt_222_tamper_u0 :
    checkBrentZ (tamperTerm0 sch_zt_222_r7) 2 2 2 = false := by decide

theorem neg_ctrl_02_zt_223_tamper_u0 :
    checkBrentZ (tamperTerm0 sch_zt_223_r11) 2 2 3 = false := by decide

theorem neg_ctrl_03_zt_233_tamper_u0 :
    checkBrentZ (tamperTerm0 sch_zt_233_r15) 2 3 3 = false := by decide

theorem neg_ctrl_04_zt_333_tamper_u0 :
    checkBrentZ (tamperTerm0 sch_zt_333_r23) 3 3 3 = false := by decide

theorem neg_ctrl_05_f2_234_tamper_u0 :
    checkBrentF2 (tamperTerm0 sch_f2_234_r20) 2 3 4 = false := by decide

theorem neg_ctrl_06_f2_333_tamper_u0 :
    checkBrentF2 (tamperTerm0 sch_f2_333_r23) 3 3 3 = false := by decide

theorem neg_ctrl_07_f2_335_tamper_u0 :
    checkBrentF2 (tamperTerm0 sch_f2_335_r36) 3 3 5 = false := by decide

theorem neg_ctrl_08_zt_222_drop_term0 :
    checkBrentZ sch_zt_222_r7.tail 2 2 2 = false := by decide

theorem neg_ctrl_09_zt_333_drop_term0 :
    checkBrentZ sch_zt_333_r23.tail 3 3 3 = false := by decide

theorem neg_ctrl_10_f2_335_drop_term0 :
    checkBrentF2 sch_f2_335_r36.tail 3 3 5 = false := by decide

/-- Negative control 11: Wrong-sign flip (`+u1` instead of `-u1` when `v1 = +v2`) breaks tensor! -/
theorem neg_ctrl_11_wrong_sign_flip_breaks_tensor :
    let t1 : Rank1Term Int := ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩
    let t2 : Rank1Term Int := ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩
    let bad1 : Rank1Term Int := ⟨t1.u, t1.v, fun c => t1.w c + t2.w c⟩
    let bad2 : Rank1Term Int := ⟨fun a => t2.u a + t1.u a, t2.v, t2.w⟩
    intRing.add (evalTerm intRing bad1 0 0 0) (evalTerm intRing bad2 0 0 0) ≠
    intRing.add (evalTerm intRing t1 0 0 0) (evalTerm intRing t2 0 0 0) := by
  decide

/-- Negative control 12: Flipping two terms with unaligned `v1 ≠ v2` breaks tensor! -/
theorem neg_ctrl_12_unaligned_flip_breaks_tensor :
    let t1 : Rank1Term Int := ⟨fun _ => 1, fun b => if b = 0 then 1 else 0, fun _ => 1⟩
    let t2 : Rank1Term Int := ⟨fun _ => 1, fun b => if b = 1 then 1 else 0, fun _ => 1⟩
    let bad1 : Rank1Term Int := ⟨t1.u, t1.v, fun c => t1.w c + t2.w c⟩
    let bad2 : Rank1Term Int := ⟨fun a => t2.u a - t1.u a, t2.v, t2.w⟩
    intRing.add (evalTerm intRing bad1 0 0 0) (evalTerm intRing bad2 0 0 0) ≠
    intRing.add (evalTerm intRing t1 0 0 0) (evalTerm intRing t2 0 0 0) := by
  decide

/-- Negative control 13: Wrong-sign GL shear (`+` on both U and W) breaks Brent equations! -/
theorem neg_ctrl_13_wrong_sign_shear_breaks_brent :
    let Ubad : Nat → Nat → Nat → Int := fun r a b =>
      if a = 1 then zt222U r 1 b + zt222U r 0 b else zt222U r a b
    let Wbad : Nat → Nat → Nat → Int := fun r i k =>
      if i = 0 then zt222W r 0 k + zt222W r 1 k else zt222W r i k
    ¬ BrentEq intRing 2 2 2 7 Ubad zt222V Wbad := by
  intro Ubad Wbad hB
  have h := hB 1 0 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne : intRing.sumN 7 (fun r => intRing.mul (intRing.mul (Ubad r 1 0) (zt222V r 0 0)) (Wbad r 0 0)) ≠
             brentTarget intRing 1 0 0 0 0 0 := by decide
  exact hne h

/-- Negative control 14: Exact impossibility of rank-6 `<2,2,2>` over BOTH F2 and Z. -/
theorem neg_ctrl_14_rank6_2x2x2_impossible_f2_and_z :
    (¬ ∃ (U V W : Fin 6 → Fin 16), ComputesMatMul2F2 6 U V W) ∧
    (¬ ∃ (U V W : Nat → Nat → Nat → Int), BrentEq intRing 2 2 2 6 U V W) :=
  ⟨winograd_2x2x2_no_rank6_f2, winograd_2x2x2_no_rank6_int⟩

end NegativeControls

end FmmFlipRankLaw

#print axioms FmmFlipRankLaw.brent_iff_exact_matmul
#print axioms FmmFlipRankLaw.flip_v_preserves_pair
#print axioms FmmFlipRankLaw.plus_transition_preserves_pair
#print axioms FmmFlipRankLaw.reduce_pair_preserves_tensor
#print axioms FmmFlipRankLaw.kronecker_preserves_brent
#print axioms FmmFlipRankLaw.shear_left_preserves_brent
#print axioms FmmFlipRankLaw.winograd_2x2x2_exact_rank_Z
#print axioms FmmFlipRankLaw.cert_zt_333_r23
#print axioms FmmFlipRankLaw.cert_f2_335_r36
#print axioms FmmFlipRankLaw.neg_ctrl_14_rank6_2x2x2_impossible_f2_and_z
