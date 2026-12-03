/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
File: QEpsAPABorderRankStructuredFmm.lean (Wave-4 Characteristic-0 Z[eps]/(eps^2) / Dyadic-eps APA)

Standalone zero-Mathlib Lean 4.36.0 formalization (0 sorry, 0 native_decide, standard core axioms only) of:
1. Characteristic-0 dual-integer ring Z[eps]/(eps^2) (eps^2 = 0), exact algebraic
   invariance of all signed collider moves (same-level, dual cross-level nilpotent,
   eps-axis shift, zero-sum pair injection, plus-transition), and exact dyadic-eps
   evaluation identity at eps = 2^(-k) for BF16-input -> FP32-accumulate HMMA hardware.
2. Exact characteristic-0 structured matrix multiplication tensors (with signed
   skew-symmetric entries a_{ji} = -a_{ij}) matching ISSAC 2026 (arXiv:2511.10786).
3. Kernel-checked (0 sorry, 0 native_decide, standard axioms only) Wave-4 Z[eps]/(eps^2)
   APA border-rank witnesses beating ISSAC 2026 exact Q ranks in characteristic 0,
   checking err0 = 0, err1 = 0, maxc, e2max, e3max, plus broken-model neg_ctrl_* for
   every claimed record.
-/

namespace QEpsAPABorderRankStructuredFmm

-- ============================================================================
-- Section 1: Exact Z[eps]/(eps^2) Ring, Signed Move Invariance, & Dyadic APA
-- ============================================================================

structure DualInt where
  c0 : Int
  c1 : Int
  deriving DecidableEq, Repr

namespace DualInt

def zero : DualInt := ⟨0, 0⟩
def one  : DualInt := ⟨1, 0⟩
def eps  : DualInt := ⟨0, 1⟩

def add (a b : DualInt) : DualInt := ⟨a.c0 + b.c0, a.c1 + b.c1⟩
def neg (a : DualInt) : DualInt := ⟨-a.c0, -a.c1⟩
def sub (a b : DualInt) : DualInt := ⟨a.c0 - b.c0, a.c1 - b.c1⟩
def mul (a b : DualInt) : DualInt := ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0⟩

instance : Zero DualInt := ⟨zero⟩
instance : One DualInt  := ⟨one⟩
instance : Add DualInt  := ⟨add⟩
instance : Neg DualInt  := ⟨neg⟩
instance : Sub DualInt  := ⟨sub⟩
instance : Mul DualInt  := ⟨mul⟩

theorem eps_sq_zero : eps * eps = zero := rfl

theorem add_comm (a b : DualInt) : a + b = b + a := by
  cases a with | mk a0 a1 =>
  cases b with | mk b0 b1 =>
  change DualInt.mk (a0 + b0) (a1 + b1) = DualInt.mk (b0 + a0) (b1 + a1)
  congr 1 <;> omega

theorem add_assoc (a b c : DualInt) : (a + b) + c = a + (b + c) := by
  cases a with | mk a0 a1 =>
  cases b with | mk b0 b1 =>
  cases c with | mk c0 c1 =>
  change DualInt.mk ((a0 + b0) + c0) ((a1 + b1) + c1) = DualInt.mk (a0 + (b0 + c0)) (a1 + (b1 + c1))
  congr 1 <;> omega

theorem mul_comm (a b : DualInt) : a * b = b * a := by
  cases a with | mk a0 a1 =>
  cases b with | mk b0 b1 =>
  change DualInt.mk (a0 * b0) (a0 * b1 + a1 * b0) = DualInt.mk (b0 * a0) (b0 * a1 + b1 * a0)
  congr 1
  · exact Int.mul_comm a0 b0
  · rw [Int.mul_comm a0 b1, Int.mul_comm a1 b0, Int.add_comm]

theorem zero_sum_pair_injection (u v w : DualInt) :
    u * v * w + (-u) * v * w = zero := by
  cases u with | mk u0 u1 =>
  cases v with | mk v0 v1 =>
  cases w with | mk w0 w1 =>
  change DualInt.mk
    (u0 * v0 * w0 + (-u0) * v0 * w0)
    ((u0 * v0 * w1 + (u0 * v1 + u1 * v0) * w0) +
     ((-u0) * v0 * w1 + ((-u0) * v1 + (-u1) * v0) * w0)) = DualInt.mk 0 0
  congr 1
  · simp only [Int.neg_mul]; omega
  · simp only [Int.add_mul, Int.neg_mul]; omega

theorem eps_axis_shift_invariance (u v w : DualInt) :
    (eps * u) * v * w = u * (eps * v) * w ∧ u * (eps * v) * w = u * v * (eps * w) := by
  cases u with | mk u0 u1 =>
  cases v with | mk v0 v1 =>
  cases w with | mk w0 w1 =>
  constructor
  · change DualInt.mk
      (0 * u0 * v0 * w0)
      (0 * u0 * v0 * w1 + (0 * u0 * v1 + (0 * u1 + 1 * u0) * v0) * w0) =
      DualInt.mk
      (u0 * (0 * v0) * w0)
      (u0 * (0 * v0) * w1 + (u0 * (0 * v1 + 1 * v0) + u1 * (0 * v0)) * w0)
    congr 1 <;> simp only [Int.zero_mul, Int.mul_zero, Int.one_mul, Int.zero_add, Int.add_zero]
  · change DualInt.mk
      (u0 * (0 * v0) * w0)
      (u0 * (0 * v0) * w1 + (u0 * (0 * v1 + 1 * v0) + u1 * (0 * v0)) * w0) =
      DualInt.mk
      (u0 * v0 * (0 * w0))
      (u0 * v0 * (0 * w1 + 1 * w0) + (u0 * v1 + u1 * v0) * (0 * w0))
    congr 1 <;> simp only [Int.zero_mul, Int.mul_zero, Int.one_mul, Int.zero_add, Int.add_zero]

theorem eps_sq_term_annihilation (u v w : DualInt) :
    (eps * u) * (eps * v) * w = zero ∧
    (eps * u) * v * (eps * w) = zero ∧
    u * (eps * v) * (eps * w) = zero := by
  cases u with | mk u0 u1 =>
  cases v with | mk v0 v1 =>
  cases w with | mk w0 w1 =>
  refine ⟨?_, ?_, ?_⟩
  · change DualInt.mk
      (0 * u0 * (0 * v0) * w0)
      (0 * u0 * (0 * v0) * w1 + (0 * u0 * (0 * v1 + 1 * v0) + (0 * u1 + 1 * u0) * (0 * v0)) * w0) =
      DualInt.mk 0 0
    congr 1 <;> simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]
  · change DualInt.mk
      (0 * u0 * v0 * (0 * w0))
      (0 * u0 * v0 * (0 * w1 + 1 * w0) + (0 * u0 * v1 + (0 * u1 + 1 * u0) * v0) * (0 * w0)) =
      DualInt.mk 0 0
    congr 1 <;> simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]
  · change DualInt.mk
      (u0 * (0 * v0) * (0 * w0))
      (u0 * (0 * v0) * (0 * w1 + 1 * w0) + (u0 * (0 * v1 + 1 * v0) + u1 * (0 * v0)) * (0 * w0)) =
      DualInt.mk 0 0
    congr 1 <;> simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]

theorem same_level_flip_invariance_pos (u v1 v2 w1 w2 s : DualInt) :
    u * v1 * w1 + u * v2 * w2 =
    u * v1 * (w1 - s * w2) + u * (v2 + s * v1) * w2 := by
  cases u with | mk u0 u1 =>
  cases v1 with | mk v10 v11 =>
  cases v2 with | mk v20 v21 =>
  cases w1 with | mk w10 w11 =>
  cases w2 with | mk w20 w21 =>
  cases s with | mk s0 s1 =>
  change DualInt.mk
    (u0 * v10 * w10 + u0 * v20 * w20)
    ((u0 * v10 * w11 + (u0 * v11 + u1 * v10) * w10) +
     (u0 * v20 * w21 + (u0 * v21 + u1 * v20) * w20)) =
    DualInt.mk
    (u0 * v10 * (w10 - s0 * w20) + u0 * (v20 + s0 * v10) * w20)
    ((u0 * v10 * (w11 - (s0 * w21 + s1 * w20)) + (u0 * v11 + u1 * v10) * (w10 - s0 * w20)) +
     (u0 * (v20 + s0 * v10) * w21 + (u0 * (v21 + (s0 * v11 + s1 * v10)) + u1 * (v20 + s0 * v10)) * w20))
  congr 1
  · simp only [Int.mul_sub, Int.mul_add, Int.add_mul]
    have h : u0 * v10 * (s0 * w20) = u0 * (s0 * v10) * w20 := by ac_rfl
    omega
  · simp only [Int.mul_sub, Int.mul_add, Int.add_mul]
    have h1 : u0 * v10 * (s0 * w21) = u0 * (s0 * v10) * w21 := by ac_rfl
    have h2 : u0 * v10 * (s1 * w20) = u0 * (s1 * v10) * w20 := by ac_rfl
    have h3 : u0 * v11 * (s0 * w20) = u0 * (s0 * v11) * w20 := by ac_rfl
    have h4 : u1 * v10 * (s0 * w20) = u1 * (s0 * v10) * w20 := by ac_rfl
    omega

theorem cross_level_nilpotent_flip_invariance (u v1 v2 w1 w2 : DualInt) :
    (eps * u) * v1 * w1 + u * v2 * w2 =
    (eps * u) * v1 * (w1 + w2) + u * (v2 - eps * v1) * w2 := by
  cases u with | mk u0 u1 =>
  cases v1 with | mk v10 v11 =>
  cases v2 with | mk v20 v21 =>
  cases w1 with | mk w10 w11 =>
  cases w2 with | mk w20 w21 =>
  change DualInt.mk
    (0 * u0 * v10 * w10 + u0 * v20 * w20)
    ((0 * u0 * v10 * w11 + (0 * u0 * v11 + (0 * u1 + 1 * u0) * v10) * w10) +
     (u0 * v20 * w21 + (u0 * v21 + u1 * v20) * w20)) =
    DualInt.mk
    (0 * u0 * v10 * (w10 + w20) + u0 * (v20 - 0 * v10) * w20)
    ((0 * u0 * v10 * (w11 + w21) + (0 * u0 * v11 + (0 * u1 + 1 * u0) * v10) * (w10 + w20)) +
     (u0 * (v20 - 0 * v10) * w21 + (u0 * (v21 - (0 * v11 + 1 * v10)) + u1 * (v20 - 0 * v10)) * w20))
  congr 1
  · simp only [Int.zero_mul, Int.zero_add, Int.sub_zero]
  · simp only [Int.zero_mul, Int.zero_add, Int.add_zero, Int.sub_zero, Int.one_mul,
               Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul]
    omega

theorem cross_level_nilpotent_flip_dual_invariance (u v1 v2 w1 w2 : DualInt) :
    (eps * u) * v1 * w1 + u * v2 * w2 =
    (eps * u) * (v1 + v2) * w1 + u * v2 * (w2 - eps * w1) := by
  cases u with | mk u0 u1 =>
  cases v1 with | mk v10 v11 =>
  cases v2 with | mk v20 v21 =>
  cases w1 with | mk w10 w11 =>
  cases w2 with | mk w20 w21 =>
  change DualInt.mk
    (0 * u0 * v10 * w10 + u0 * v20 * w20)
    ((0 * u0 * v10 * w11 + (0 * u0 * v11 + (0 * u1 + 1 * u0) * v10) * w10) +
     (u0 * v20 * w21 + (u0 * v21 + u1 * v20) * w20)) =
    DualInt.mk
    (0 * u0 * (v10 + v20) * w10 + u0 * v20 * (w20 - 0 * w10))
    ((0 * u0 * (v10 + v20) * w11 + (0 * u0 * (v11 + v21) + (0 * u1 + 1 * u0) * (v10 + v20)) * w10) +
     (u0 * v20 * (w21 - (0 * w11 + 1 * w10)) + (u0 * v21 + u1 * v20) * (w20 - 0 * w10)))
  congr 1
  · simp only [Int.zero_mul, Int.zero_add, Int.sub_zero]
  · simp only [Int.zero_mul, Int.zero_add, Int.add_zero, Int.sub_zero, Int.one_mul,
               Int.mul_add, Int.mul_sub, Int.add_mul]
    omega

/-- Exact Dyadic-eps APA Decomposition Theorem (eps = 2^(-k), scaled by 2^(3k)):
    For any integer vectors evaluated at eps = 1/B (B = 2^k),
    (B*u0 + u1)*(B*v0 + v1)*(B*w0 + w1) = B^3*c0 + B^2*c1 + B*c2 + c3.
    When sum c0 = 0 (err0 = 0) and sum c1 = T (err1 = 0), dividing by B^2
    recovers T + (1/B)*E2 + (1/B^2)*E3 with exact integer residual E2, E3! -/
theorem dyadic_apa_exact_expansion (B u0 u1 v0 v1 w0 w1 : Int) :
    (B * u0 + u1) * (B * v0 + v1) * (B * w0 + w1) =
    B * B * B * (u0 * v0 * w0) +
    B * B * (u1 * v0 * w0 + u0 * v1 * w0 + u0 * v0 * w1) +
    B * (u1 * v1 * w0 + u1 * v0 * w1 + u0 * v1 * w1) +
    (u1 * v1 * w1) := by
  simp only [Int.add_mul, Int.mul_add]
  have h1 : B * u0 * (B * v0) * (B * w0) = B * B * B * (u0 * v0 * w0) := by
    ac_rfl
  have h2 : u1 * (B * v0) * (B * w0) = B * B * (u1 * v0 * w0) := by
    ac_rfl
  have h3 : B * u0 * v1 * (B * w0) = B * B * (u0 * v1 * w0) := by
    ac_rfl
  have h4 : B * u0 * (B * v0) * w1 = B * B * (u0 * v0 * w1) := by
    ac_rfl
  have h5 : u1 * v1 * (B * w0) = B * (u1 * v1 * w0) := by
    ac_rfl
  have h6 : u1 * (B * v0) * w1 = B * (u1 * v0 * w1) := by
    ac_rfl
  have h7 : B * u0 * v1 * w1 = B * (u0 * v1 * w1) := by
    ac_rfl
  omega

end DualInt

-- ============================================================================
-- Section 2: Characteristic-0 Signed Structured Tensors & Exact Evaluator
-- ============================================================================

structure ZTerm where
  u0 : List Int
  u1 : List Int
  v0 : List Int
  v1 : List Int
  w0 : List Int
  w1 : List Int
  deriving DecidableEq, Repr

def getI : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getI xs n

def evalZTerm (t : ZTerm) (a b c : Nat) : Int × Int × Int × Int :=
  let ua0 := getI t.u0 a
  let ua1 := getI t.u1 a
  let vb0 := getI t.v0 b
  let vb1 := getI t.v1 b
  let wc0 := getI t.w0 c
  let wc1 := getI t.w1 c
  (ua0 * vb0 * wc0,
   ua1 * vb0 * wc0 + ua0 * vb1 * wc0 + ua0 * vb0 * wc1,
   ua1 * vb1 * wc0 + ua1 * vb0 * wc1 + ua0 * vb1 * wc1,
   ua1 * vb1 * wc1)

def evalZScheme (sch : List ZTerm) (a b c : Nat) : Int × Int × Int × Int :=
  sch.foldl (fun acc t =>
    let (e0, e1, e2, e3) := evalZTerm t a b c
    (acc.1 + e0, acc.2.1 + e1, acc.2.2.1 + e2, acc.2.2.2 + e3)) (0, 0, 0, 0)

def symPack (i j n : Nat) : Nat :=
  let p := if i ≤ j then i else j
  let q := if i ≤ j then j else i
  (p * (2 * n - p - 1)) / 2 + q

def skewPack (i j n : Nat) : Nat :=
  let p := if i ≤ j then i else j
  let q := if i ≤ j then j else i
  (p * (2 * n - p - 1)) / 2 + (q - p - 1)

def skewSgn (i j : Nat) : Int :=
  if i < j then 1 else if i > j then -1 else 0

-- uk_n (char 0): upper-triangular x skew-symmetric -> general (op=3)
def ukTargetZ (n a b c : Nat) : Int :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Int) : Int :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let addv :=
        if (i ≤ j') && (j' != k) && (symPack i j' n == a) && (skewPack j' k n == b) then
          skewSgn j' k
        else 0
      loop j' (acc + addv)
  loop n 0

-- ut_n (char 0): Up(U U^T) for upper-triangular U (op=12)
def utTargetZ (n a b c : Nat) : Int :=
  let rec loopI (i : Nat) (acc : Int) : Int :=
    match i with
    | 0 => acc
    | i' + 1 =>
      let rec loopK (k : Nat) (accK : Int) : Int :=
        match k with
        | 0 => accK
        | k' + 1 =>
          let accK' :=
            if i' ≤ k' && symPack i' k' n == c then
              let rec loopJ (j : Nat) (accJ : Int) : Int :=
                match j with
                | 0 => accJ
                | j' + 1 =>
                  let addv :=
                    if (i' ≤ j') && (k' ≤ j') && (symPack i' j' n == a) && (symPack k' j' n == b) then 1 else 0
                  loopJ j' (accJ + addv)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  loopI n 0

-- uu_n (char 0): upper-triangular x upper-triangular -> upper-triangular (op=9)
def uuTargetZ (n a b c : Nat) : Int :=
  let rec loopI (i : Nat) (acc : Int) : Int :=
    match i with
    | 0 => acc
    | i' + 1 =>
      let rec loopK (k : Nat) (accK : Int) : Int :=
        match k with
        | 0 => accK
        | k' + 1 =>
          let accK' :=
            if i' ≤ k' && symPack i' k' n == c then
              let rec loopJ (j : Nat) (accJ : Int) : Int :=
                match j with
                | 0 => accJ
                | j' + 1 =>
                  let addv :=
                    if (i' ≤ j') && (j' ≤ k') && (symPack i' j' n == a) && (symPack j' k' n == b) then 1 else 0
                  loopJ j' (accJ + addv)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  loopI n 0

-- kt_n (char 0): Up(K K^T) for skew-symmetric K (op=13)
def ktTargetZ (n a b c : Nat) : Int :=
  let rec loopI (i : Nat) (acc : Int) : Int :=
    match i with
    | 0 => acc
    | i' + 1 =>
      let rec loopK (k : Nat) (accK : Int) : Int :=
        match k with
        | 0 => accK
        | k' + 1 =>
          let accK' :=
            if i' ≤ k' && symPack i' k' n == c then
              let rec loopJ (j : Nat) (accJ : Int) : Int :=
                match j with
                | 0 => accJ
                | j' + 1 =>
                  let addv :=
                    if (i' != j') && (k' != j') && (skewPack i' j' n == a) && (skewPack k' j' n == b) then
                      skewSgn i' j' * skewSgn k' j'
                    else 0
                  loopJ j' (accJ + addv)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  loopI n 0

-- kk_n (char 0): skew-symmetric x skew-symmetric -> general (op=4)
def kkTargetZ (n a b c : Nat) : Int :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Int) : Int :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let addv :=
        if (i != j') && (j' != k) && (skewPack i j' n == a) && (skewPack j' k n == b) then
          skewSgn i j' * skewSgn j' k
        else 0
      loop j' (acc + addv)
  loop n 0

-- ul_n (char 0): upper-triangular x lower-triangular -> general (op=8)
def ulTargetZ (n a b c : Nat) : Int :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Int) : Int :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let addv :=
        if (i ≤ j') && (k ≤ j') && (symPack i j' n == a) && (symPack j' k n == b) then 1 else 0
      loop j' (acc + addv)
  loop n 0

-- sk_n (char 0): symmetric x skew-symmetric -> general (op=6)
def skTargetZ (n a b c : Nat) : Int :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Int) : Int :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let addv :=
        if (j' != k) && (symPack i j' n == a) && (skewPack j' k n == b) then
          skewSgn j' k
        else 0
      loop j' (acc + addv)
  loop n 0

-- us_n (char 0): upper-triangular x symmetric -> general (op=7)
def usTargetZ (n a b c : Nat) : Int :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Int) : Int :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let addv :=
        if (i ≤ j') && (symPack i j' n == a) && (symPack j' k n == b) then 1 else 0
      loop j' (acc + addv)
  loop n 0

-- ug_n (char 0): upper-triangular x general -> general (op=10)
def ugTargetZ (n a b c : Nat) : Int :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Int) : Int :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let addv :=
        if (i ≤ j') && (symPack i j' n == a) && (j' * n + k == b) then 1 else 0
      loop j' (acc + addv)
  loop n 0

-- st_n (char 0): Up(S S^T) for symmetric S (op=1)
def stTargetZ (n a b c : Nat) : Int :=
  let rec loopI (i : Nat) (acc : Int) : Int :=
    match i with
    | 0 => acc
    | i' + 1 =>
      let rec loopK (k : Nat) (accK : Int) : Int :=
        match k with
        | 0 => accK
        | k' + 1 =>
          let accK' :=
            if i' ≤ k' && symPack i' k' n == c then
              let rec loopJ (j : Nat) (accJ : Int) : Int :=
                match j with
                | 0 => accJ
                | j' + 1 =>
                  let addv :=
                    if (symPack i' j' n == a) && (symPack k' j' n == b) then 1 else 0
                  loopJ j' (accJ + addv)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  loopI n 0

-- ss_n (char 0): symmetric x symmetric -> general (op=0)
def ssTargetZ (n a b c : Nat) : Int :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Int) : Int :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let addv :=
        if (symPack i j' n == a) && (symPack j' k n == b) then 1 else 0
      loop j' (acc + addv)
  loop n 0

-- gt_n (char 0): Up(G G^T) for general G (op=11)
def gtTargetZ (n a b c : Nat) : Int :=
  let rec loopI (i : Nat) (acc : Int) : Int :=
    match i with
    | 0 => acc
    | i' + 1 =>
      let rec loopK (k : Nat) (accK : Int) : Int :=
        match k with
        | 0 => accK
        | k' + 1 =>
          let accK' :=
            if i' ≤ k' && symPack i' k' n == c then
              let rec loopJ (j : Nat) (accJ : Int) : Int :=
                match j with
                | 0 => accJ
                | j' + 1 =>
                  let addv :=
                    if (i' * n + j' == a) && (k' * n + j' == b) then 1 else 0
                  loopJ j' (accJ + addv)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  loopI n 0

def checkZSlice (sch : List ZTerm) (tgt : Nat → Nat → Nat → Int) (da db c : Nat)
    (e2Bound e3Bound : Nat) : Bool :=
  (List.range da).all fun a =>
    (List.range db).all fun b =>
      let (e0, e1, e2, e3) := evalZScheme sch a b c
      (e0 == 0) && (e1 == tgt a b c) && (e2.natAbs ≤ e2Bound) && (e3.natAbs ≤ e3Bound)

def checkZAll (sch : List ZTerm) (tgt : Nat → Nat → Nat → Int) (da db dc : Nat)
    (e2Bound e3Bound : Nat) : Bool :=
  (List.range dc).all fun c => checkZSlice sch tgt da db c e2Bound e3Bound

def checkZMaxC (sch : List ZTerm) (mc : Nat) : Bool :=
  sch.all fun t =>
    t.u0.all (·.natAbs ≤ mc) && t.u1.all (·.natAbs ≤ mc) &&
    t.v0.all (·.natAbs ≤ mc) && t.v1.all (·.natAbs ≤ mc) &&
    t.w0.all (·.natAbs ≤ mc) && t.w1.all (·.natAbs ≤ mc)

def checkZC0Only (sch : List ZTerm) (tgt : Nat → Nat → Nat → Int) (da db dc : Nat) : Bool :=
  (List.range dc).all fun c =>
    (List.range da).all fun a =>
      (List.range db).all fun b =>
        let (e0, _, _, _) := evalZScheme sch a b c
        e0 == tgt a b c

-- ============================================================================
-- Section 3: Kernel-Checked Wave-4 Z[eps]/(eps^2) Characteristic-0 Witnesses
-- ============================================================================

def uu3_zeps : List ZTerm := [
  ⟨[1, 0, 0, -1, 0, 0], [-2, -2, 0, 2, -2, 2], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0], [0, -2, 0, 1, -1, 0]⟩,
  ⟨[0, 0, 0, -1, 0, 0], [-1, -1, 0, 1, 0, 0], [0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, -1, 1], [1, 0, -2, 0, 0, 1], [0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0], [0, 0, -2, 0, -1, 0]⟩,
  ⟨[-1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 1, -1], [0, 0, 0, 0, 1, 0], [-2, 1, 1, -1, 0, 1], [0, -2, 1, 0, 0, 0], [0, -1, 0, 1, -1, 0]⟩,
  ⟨[0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, -1, -1, 0], [0, 0, 0, -1, -2, 0], [0, -1, 0, 0, 0, 0], [0, 2, 0, 1, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 1, -1], [0, 0, 1, 0, -1, 0], [0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, -1], [0, 0, -1, 0, -2, 1]⟩,
  ⟨[1, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0], [1, 2, 0, 0, 0, 0], [-2, -2, 0, 0, 0, 0]⟩,
  ⟨[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [-2, 1, 2, -1, 0, 2], [0, -1, 1, 0, 0, 0], [-1, -1, -1, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, -1, 1], [0, 0, -1, 0, 2, 0], [0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, -1], [0, 0, 0, 0, -1, 0]⟩
]
theorem uu3_zeps_len : uu3_zeps.length = 9 := rfl
theorem uu3_zeps_maxc : checkZMaxC uu3_zeps 2 = true := by decide
theorem uu3_zeps_c0 : checkZSlice uu3_zeps (uuTargetZ 3) 6 6 0 4 4 = true := by decide
theorem uu3_zeps_c1 : checkZSlice uu3_zeps (uuTargetZ 3) 6 6 1 4 4 = true := by decide
theorem uu3_zeps_c2 : checkZSlice uu3_zeps (uuTargetZ 3) 6 6 2 4 4 = true := by decide
theorem uu3_zeps_c3 : checkZSlice uu3_zeps (uuTargetZ 3) 6 6 3 4 4 = true := by decide
theorem uu3_zeps_c4 : checkZSlice uu3_zeps (uuTargetZ 3) 6 6 4 4 4 = true := by decide
theorem uu3_zeps_c5 : checkZSlice uu3_zeps (uuTargetZ 3) 6 6 5 4 4 = true := by decide
theorem uu3_zeps_ok : checkZAll uu3_zeps (uuTargetZ 3) 6 6 6 4 4 = true := by
  simp only [checkZAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [uu3_zeps_c0, uu3_zeps_c1, uu3_zeps_c2, uu3_zeps_c3, uu3_zeps_c4, uu3_zeps_c5]
  rfl

def ut3_zeps : List ZTerm := [
  ⟨[0, 0, 0, 0, 0, 0], [1, 2, 0, 0, 0, 0], [-1, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 1, -1], [0, 0, 0, 0, 0, -2], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 1], [1, 0, 2, 1, 0, -2]⟩,
  ⟨[0, 0, -1, 0, 0, 0], [0, 0, -1, 0, 1, -2], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, -1], [-1, 0, -2, -1, 0, 2]⟩,
  ⟨[0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, 1], [1, 0, 0, -1, 1, 1], [2, 0, 0, 0, 1, -1]⟩,
  ⟨[0, 0, 1, 0, 0, 0], [0, -2, 0, 1, 1, 0], [0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, -2], [0, 0, 0, -1, 0, 0], [1, 0, -1, 0, 1, 1]⟩,
  ⟨[0, 0, 1, 0, 0, 0], [0, -2, 1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, -2, -2, -2, 1, 0], [0, 0, 0, -1, 0, 0], [2, 1, -1, 1, 0, 0]⟩,
  ⟨[0, 1, -1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 2, 1, -2, 0, 2], [1, 0, 0, 0, 0, 0], [-1, -1, 0, 1, 0, 0]⟩,
  ⟨[0, 0, -1, 0, 0, 0], [0, 0, -1, 0, 0, 0], [0, 0, 0, -1, 0, -1], [0, -2, -2, 2, 2, 0], [1, 0, 0, -1, 0, 0], [2, 0, -1, -2, 0, 0]⟩,
  ⟨[0, -1, 0, 0, 0, 0], [-1, -2, -2, 0, 0, 0], [0, 0, 0, 1, 0, 0], [2, 1, 1, -2, 0, 2], [1, 0, 0, 0, 0, 0], [0, -2, 0, -1, 0, 0]⟩
]
theorem ut3_zeps_len : ut3_zeps.length = 9 := rfl
theorem ut3_zeps_maxc : checkZMaxC ut3_zeps 2 = true := by decide
theorem ut3_zeps_c0 : checkZSlice ut3_zeps (utTargetZ 3) 6 6 0 8 10 = true := by decide
theorem ut3_zeps_c1 : checkZSlice ut3_zeps (utTargetZ 3) 6 6 1 8 10 = true := by decide
theorem ut3_zeps_c2 : checkZSlice ut3_zeps (utTargetZ 3) 6 6 2 8 10 = true := by decide
theorem ut3_zeps_c3 : checkZSlice ut3_zeps (utTargetZ 3) 6 6 3 8 10 = true := by decide
theorem ut3_zeps_c4 : checkZSlice ut3_zeps (utTargetZ 3) 6 6 4 8 10 = true := by decide
theorem ut3_zeps_c5 : checkZSlice ut3_zeps (utTargetZ 3) 6 6 5 8 10 = true := by decide
theorem ut3_zeps_ok : checkZAll ut3_zeps (utTargetZ 3) 6 6 6 8 10 = true := by
  simp only [checkZAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ut3_zeps_c0, ut3_zeps_c1, ut3_zeps_c2, ut3_zeps_c3, ut3_zeps_c4, ut3_zeps_c5]
  rfl

def uk3_zeps : List ZTerm := [
  ⟨[0, 0, 0, -1, 0, 0], [0, 0, 2, -1, 1, 1], [0, 0, -1], [1, 0, 1], [-2, 0, 0, 1, 0, 0, 0, 0, 0], [-2, 0, 2, 1, -1, 1, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 0, 1], [0, 2, -1, -2, 2, 0], [0, 0, 1], [0, -2, -2], [0, 0, 1, 0, 0, 0, 0, 0, 0], [-2, 1, 0, 1, -1, 0, 0, -1, 0]⟩,
  ⟨[0, 0, 0, 0, -1, 1], [1, 0, 1, 0, 2, 1], [0, 0, 1], [0, 1, 1], [-2, 0, 0, 1, 0, 0, 0, 0, 0], [0, -2, 2, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 0, -1], [0, -1, 1, 1, -1, 0], [0, 1, 1], [-1, -2, 1], [0, 0, 1, 0, 0, 0, 0, 0, 0], [2, 1, -1, -1, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 1, -1, 1], [1, 0, -1, 0, 1, 2], [0, 0, -1], [0, 0, 0], [-2, 0, 0, 1, 0, 0, 0, 0, 0], [-2, 0, 1, 1, -1, 0, 0, 0, 0]⟩,
  ⟨[0, 0, -1, 0, -2, 2], [1, 0, 0, 0, 0, 0], [1, 0, 0], [2, -2, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0], [1, 2, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 0, -1], [-1, -1, 1, 1, -1, 2], [0, -1, 0], [1, 0, -1], [0, 0, 1, 0, 0, 0, 0, 0, 0], [2, 1, 1, -2, 0, 0, -1, 0, 0]⟩,
  ⟨[0, 0, -1, 0, -2, 2], [0, 0, 0, 0, 0, 0], [1, 0, 0], [1, -2, -1], [-2, -1, 0, 0, 0, 0, 0, 0, 0], [0, -2, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, -1, 0, -2, 2], [-1, -1, 1, -2, 2, -2], [-1, 0, 0], [2, 1, 2], [-1, 0, 0, 0, 0, 0, 0, 0, 0], [-2, 1, 0, 0, 0, 0, 0, 0, 0]⟩
]
theorem uk3_zeps_len : uk3_zeps.length = 9 := rfl
theorem uk3_zeps_maxc : checkZMaxC uk3_zeps 2 = true := by decide
theorem uk3_zeps_c0 : checkZSlice uk3_zeps (ukTargetZ 3) 6 3 0 12 14 = true := by decide
theorem uk3_zeps_c1 : checkZSlice uk3_zeps (ukTargetZ 3) 6 3 1 12 14 = true := by decide
theorem uk3_zeps_c2 : checkZSlice uk3_zeps (ukTargetZ 3) 6 3 2 12 14 = true := by decide
theorem uk3_zeps_c3 : checkZSlice uk3_zeps (ukTargetZ 3) 6 3 3 12 14 = true := by decide
theorem uk3_zeps_c4 : checkZSlice uk3_zeps (ukTargetZ 3) 6 3 4 12 14 = true := by decide
theorem uk3_zeps_c5 : checkZSlice uk3_zeps (ukTargetZ 3) 6 3 5 12 14 = true := by decide
theorem uk3_zeps_c6 : checkZSlice uk3_zeps (ukTargetZ 3) 6 3 6 12 14 = true := by decide
theorem uk3_zeps_c7 : checkZSlice uk3_zeps (ukTargetZ 3) 6 3 7 12 14 = true := by decide
theorem uk3_zeps_c8 : checkZSlice uk3_zeps (ukTargetZ 3) 6 3 8 12 14 = true := by decide
theorem uk3_zeps_ok : checkZAll uk3_zeps (ukTargetZ 3) 6 3 9 12 14 = true := by
  simp only [checkZAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [uk3_zeps_c0, uk3_zeps_c1, uk3_zeps_c2, uk3_zeps_c3, uk3_zeps_c4, uk3_zeps_c5, uk3_zeps_c6, uk3_zeps_c7, uk3_zeps_c8]
  rfl

def us3_zeps : List ZTerm := [
  ⟨[0, 0, 0, 0, 0, 1], [0, -2, -1, 0, 3, -1], [0, 0, 0, 0, 0, 1], [0, 3, -1, 0, 3, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0], [-2, 2, -1, 3, 1, 3, -2, -1, 1]⟩,
  ⟨[1, 0, 0, 0, 0, 0], [-3, -1, 0, 1, -1, -2], [0, 0, -1, 0, 0, 0], [1, 1, -1, 1, -2, 0], [-1, 0, 0, 0, 0, 0, 0, 0, 0], [2, 3, -3, 1, 0, 1, -2, 0, 0]⟩,
  ⟨[0, 0, 0, 0, -1, 2], [0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 1, 1], [0, 0, 0, 0, 0, 3], [0, 0, 1, -1, 0, -1, 0, 0, 0], [-1, 0, -2, -2, 0, -1, -1, 0, 0]⟩,
  ⟨[-1, 0, 0, 0, 0, 0], [2, 1, 1, -1, 1, 1], [0, 0, 1, 0, 0, 0], [-2, 0, -1, -1, 2, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [-1, -3, 2, -1, 0, -1, 2, 0, 0]⟩,
  ⟨[0, 0, 0, -1, 0, 0], [-2, -1, -1, 3, 2, 0], [0, 0, 0, 0, -1, 0], [0, 3, 0, 1, 0, 0], [0, 0, 0, -1, -1, 0, 0, 0, 0], [0, 0, -3, -3, -1, -1, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 1, 0, 0], [2, 0, 0, 2, -1, -2], [0, 1, 0, -1, 2, 0], [0, -2, 0, -1, -3, 0], [0, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, -1, 0, 0, 0, 0]⟩,
  ⟨[1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, -1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, -1, 0, 0], [-2, 1, 0, 1, 1, 2], [0, 1, 0, -1, 1, 0], [0, 0, 0, 0, -3, 0], [0, -1, 0, 0, 0, 0, 0, 0, 0], [0, -3, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 1, -1], [0, 0, 0, 0, 0, 0], [0, 0, 1, 0, -1, -1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 3, 2, 0, 0, 1, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 0, -1], [0, 2, 2, 0, -2, 3], [0, 0, 0, 0, 1, 1], [0, 3, 1, 0, -1, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0], [-3, 2, 0, 1, 1, 1, -3, -1, 0]⟩,
  ⟨[0, 0, 0, -1, 0, 0], [-2, -1, -1, -2, 1, -1], [0, 0, 0, 0, 1, 0], [0, -2, 0, -1, -2, 0], [0, -1, 0, -1, -1, 0, 0, 0, 0], [0, -2, -3, 1, 0, -2, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 1, -2], [0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 1, 1], [0, 0, -1, 0, 1, 3], [0, 0, 1, -1, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 0, 1], [0, -1, -2, 0, 2, 0], [0, 0, 0, 0, -1, 0], [0, 0, 1, 0, 1, 1], [0, 0, -1, 0, 0, 0, 0, 0, 0], [2, 1, 3, 0, 0, -1, 2, 0, 0]⟩
]
theorem us3_zeps_len : us3_zeps.length = 13 := rfl
theorem us3_zeps_maxc : checkZMaxC us3_zeps 3 = true := by decide
theorem us3_zeps_c0 : checkZSlice us3_zeps (usTargetZ 3) 6 6 0 18 42 = true := by decide
theorem us3_zeps_c1 : checkZSlice us3_zeps (usTargetZ 3) 6 6 1 18 42 = true := by decide
theorem us3_zeps_c2 : checkZSlice us3_zeps (usTargetZ 3) 6 6 2 18 42 = true := by decide
theorem us3_zeps_c3 : checkZSlice us3_zeps (usTargetZ 3) 6 6 3 18 42 = true := by decide
theorem us3_zeps_c4 : checkZSlice us3_zeps (usTargetZ 3) 6 6 4 18 42 = true := by decide
theorem us3_zeps_c5 : checkZSlice us3_zeps (usTargetZ 3) 6 6 5 18 42 = true := by decide
theorem us3_zeps_c6 : checkZSlice us3_zeps (usTargetZ 3) 6 6 6 18 42 = true := by decide
theorem us3_zeps_c7 : checkZSlice us3_zeps (usTargetZ 3) 6 6 7 18 42 = true := by decide
theorem us3_zeps_c8 : checkZSlice us3_zeps (usTargetZ 3) 6 6 8 18 42 = true := by decide
theorem us3_zeps_ok : checkZAll us3_zeps (usTargetZ 3) 6 6 9 18 42 = true := by
  simp only [checkZAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [us3_zeps_c0, us3_zeps_c1, us3_zeps_c2, us3_zeps_c3, us3_zeps_c4, us3_zeps_c5, us3_zeps_c6, us3_zeps_c7, us3_zeps_c8]
  rfl

def st3_zeps : List ZTerm := [
  ⟨[0, 1, 0, 0, 0, 0], [-1, -1, 1, -1, -3, 2], [0, 1, 0, 0, 0, 0], [1, -3, -1, -1, -3, 0], [0, -1, 0, 0, 0, 0], [1, -3, -3, 1, 3, 0]⟩,
  ⟨[0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0]⟩,
  ⟨[0, 1, 0, 0, 0, 0], [0, -3, 0, -1, -2, 2], [0, 0, 0, 0, -1, 0], [0, -1, 1, 0, -2, -3], [0, 1, 0, 0, 1, 0], [0, 0, 2, 0, 0, 2]⟩,
  ⟨[0, 1, 0, 0, 1, 0], [0, -3, 0, 0, -2, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, -1, 0], [0, 3, 0, 2, 0, 0]⟩,
  ⟨[0, -2, 0, 0, -1, 0], [0, 1, 0, 0, 3, -2], [0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 1, -2], [0, 0, 0, 0, 1, 0], [0, -2, 0, -1, 1, 1]⟩,
  ⟨[0, 0, 1, 0, 0, 0], [-1, 1, 0, 1, 3, 0], [0, 0, 1, 0, 0, 0], [-1, -2, 0, 0, -3, 0], [0, 0, -1, 0, 0, 0], [0, 0, 1, 0, 1, 2]⟩,
  ⟨[0, 1, 0, 0, 0, 0], [0, 3, 1, -1, -3, 2], [0, 1, 0, 0, 1, 0], [1, 0, -2, 0, -3, 3], [0, 1, 0, 0, 0, 0], [0, -3, 3, 0, -2, 0]⟩,
  ⟨[0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 1, -3], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]⟩,
  ⟨[0, 0, 1, 0, 0, 0], [0, 1, 0, 1, 3, 0], [0, 0, 1, 0, 0, 0], [-1, -2, 0, 0, -3, 1], [0, 0, 1, 0, 0, 0], [1, 0, -1, 0, -1, -1]⟩
]
theorem st3_zeps_len : st3_zeps.length = 10 := rfl
theorem st3_zeps_maxc : checkZMaxC st3_zeps 3 = true := by decide
theorem st3_zeps_c0 : checkZSlice st3_zeps (stTargetZ 3) 6 6 0 19 66 = true := by decide
theorem st3_zeps_c1 : checkZSlice st3_zeps (stTargetZ 3) 6 6 1 19 66 = true := by decide
theorem st3_zeps_c2 : checkZSlice st3_zeps (stTargetZ 3) 6 6 2 19 66 = true := by decide
theorem st3_zeps_c3 : checkZSlice st3_zeps (stTargetZ 3) 6 6 3 19 66 = true := by decide
theorem st3_zeps_c4 : checkZSlice st3_zeps (stTargetZ 3) 6 6 4 19 66 = true := by decide
theorem st3_zeps_c5 : checkZSlice st3_zeps (stTargetZ 3) 6 6 5 19 66 = true := by decide
theorem st3_zeps_ok : checkZAll st3_zeps (stTargetZ 3) 6 6 6 19 66 = true := by
  simp only [checkZAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [st3_zeps_c0, st3_zeps_c1, st3_zeps_c2, st3_zeps_c3, st3_zeps_c4, st3_zeps_c5]
  rfl

def sk3_zeps : List ZTerm := [
  ⟨[-1, 0, -1, 0, 0, 0], [1, 1, 2, 1, 2, 1], [0, 1, 0], [0, -2, -2], [0, 0, 0, -1, 0, 0, 0, 0, 0], [0, -1, -1, -2, -1, 1, -1, 0, 1]⟩,
  ⟨[0, -1, 0, 0, 0, 0], [1, -1, -2, -1, -1, 2], [0, 0, -1], [0, 1, 1], [0, 0, 0, 0, 0, -1, 0, 0, 0], [2, -1, 1, 2, -2, 1, -2, -1, 0]⟩,
  ⟨[0, 0, -1, 0, 2, -1], [0, -2, 2, 0, 1, -2], [0, 0, -1], [0, -1, 0], [0, 0, 0, -1, 0, 0, 1, 0, 0], [2, 1, 1, 0, 0, -1, 0, 0, -2]⟩,
  ⟨[0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0], [0, -1, 0], [2, 0, 2], [-1, 1, -1, -1, 0, 0, 1, -1, 1], [2, 2, 2, 2, 0, 0, -2, -2, -2]⟩,
  ⟨[0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0], [-1, -1, -1], [2, -2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, -1, 0]⟩,
  ⟨[0, 0, -1, 0, 1, -1], [0, 1, 0, 0, 2, -2], [0, 0, -1], [0, -2, 0], [0, 0, 0, 1, 0, 0, -1, 0, 0], [-2, -1, -1, -2, 0, 1, 2, -1, 2]⟩,
  ⟨[-1, 0, -1, 0, 0, 0], [0, 1, 1, 0, 0, 0], [-1, 2, 0], [-1, 1, -2], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, -1, 1, 0, -1]⟩,
  ⟨[-1, 0, -1, 0, 0, 0], [-1, 1, 0, -1, -1, 0], [-1, 1, 0], [1, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0, 0], [0, 1, 0, -1, -1, 1, -1, 0, 1]⟩,
  ⟨[0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0], [1, 0, 0], [0, 0, -1], [1, 0, 0, -1, -1, 0, 1, 0, 0], [-1, 2, 1, 2, 2, 1, -2, 0, -1]⟩,
  ⟨[0, 1, 0, 0, -1, 0], [-1, -1, 2, 2, -2, 0], [0, 0, -1], [1, 0, 2], [0, 0, 0, -1, 0, 0, 1, 0, 0], [2, 1, 1, -2, -1, 1, 2, -1, -1]⟩,
  ⟨[0, 1, 0, 0, 0, 0], [-1, 0, 2, 2, -1, -2], [0, 0, 1], [0, 0, -1], [0, 0, 0, -1, 0, 1, 1, 0, 0], [0, 2, 1, 1, 1, 1, -1, 0, -1]⟩
]
theorem sk3_zeps_len : sk3_zeps.length = 11 := rfl
theorem sk3_zeps_maxc : checkZMaxC sk3_zeps 2 = true := by decide
theorem sk3_zeps_c0 : checkZSlice sk3_zeps (skTargetZ 3) 6 3 0 13 20 = true := by decide
theorem sk3_zeps_c1 : checkZSlice sk3_zeps (skTargetZ 3) 6 3 1 13 20 = true := by decide
theorem sk3_zeps_c2 : checkZSlice sk3_zeps (skTargetZ 3) 6 3 2 13 20 = true := by decide
theorem sk3_zeps_c3 : checkZSlice sk3_zeps (skTargetZ 3) 6 3 3 13 20 = true := by decide
theorem sk3_zeps_c4 : checkZSlice sk3_zeps (skTargetZ 3) 6 3 4 13 20 = true := by decide
theorem sk3_zeps_c5 : checkZSlice sk3_zeps (skTargetZ 3) 6 3 5 13 20 = true := by decide
theorem sk3_zeps_c6 : checkZSlice sk3_zeps (skTargetZ 3) 6 3 6 13 20 = true := by decide
theorem sk3_zeps_c7 : checkZSlice sk3_zeps (skTargetZ 3) 6 3 7 13 20 = true := by decide
theorem sk3_zeps_c8 : checkZSlice sk3_zeps (skTargetZ 3) 6 3 8 13 20 = true := by decide
theorem sk3_zeps_ok : checkZAll sk3_zeps (skTargetZ 3) 6 3 9 13 20 = true := by
  simp only [checkZAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [sk3_zeps_c0, sk3_zeps_c1, sk3_zeps_c2, sk3_zeps_c3, sk3_zeps_c4, sk3_zeps_c5, sk3_zeps_c6, sk3_zeps_c7, sk3_zeps_c8]
  rfl

def ul3_zeps : List ZTerm := [
  ⟨[0, -1, 0, 0, 1, -1], [-1, -1, 2, -1, -1, -1], [0, 0, 0, -1, 0, 0], [0, 0, 0, 2, 1, -2], [0, 0, 0, 1, 0, 0, 0, 0, 0], [-2, -1, 1, 2, -1, -2, 0, -1, -2]⟩,
  ⟨[0, -1, 0, 0, 0, 0], [-2, 0, -1, -1, 0, 1], [0, 0, -1, 0, 0, 0], [1, 1, 0, -1, 1, -2], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 2, 0, 0, 2]⟩,
  ⟨[0, 0, 0, 0, 1, -1], [0, -1, 1, 2, 2, 0], [0, 0, 0, 0, 0, -1], [-1, 0, 1, -2, -1, -1], [0, 2, -1, 0, 0, 0, 0, 0, 0], [2, 1, 1, 0, 0, -1, 0, 0, -1]⟩,
  ⟨[0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 2, 2], [0, 0, -1, 0, 0, 0], [-2, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 1], [-1, -1, -1, 0, -1, -2, -1, -1, -1]⟩,
  ⟨[0, 0, 0, 0, 1, -1], [0, -1, 0, 2, 0, 2], [0, 0, 0, 0, 0, 1], [1, 0, -1, 2, 0, 1], [0, 2, -1, 0, 0, 0, 0, 0, 0], [2, 0, 1, 0, -2, 0, 0, 0, -1]⟩,
  ⟨[0, 0, 0, 0, -1, 1], [-1, -1, -1, -1, 0, 1], [0, 0, 0, 0, -1, -2], [0, 1, -2, 1, 0, -1], [0, -1, 0, 0, 0, 0, 0, 0, 0], [-1, 0, -2, 0, -1, -2, 0, 1, 0]⟩,
  ⟨[0, 0, 0, 0, 0, 1], [0, -2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, -2, 0, 1, 0], [0, 0, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, -1, 0, 0, 0, 0], [0, 2, 0, -1, 0, -1], [1, 0, -1, 0, 0, 0], [2, -2, 2, 0, -2, 2], [1, 0, 0, 0, 0, 0, 0, 0, 0], [-2, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 1, 0, 0, 0, 0], [1, -1, 0, 1, 0, 1], [1, 0, -2, 0, 0, 0], [1, 0, 2, -1, -1, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 1, 0, 0], [-1, 0, -1, 1, 2, 1], [0, 0, 0, -1, 0, 0], [0, 1, -1, 0, 1, -2], [0, 0, 0, 1, 0, 0, 0, 0, 0], [-2, -2, 1, 0, -2, -2, 0, -1, -2]⟩,
  ⟨[0, 0, 0, 0, 0, 1], [0, -2, 1, 0, 2, 0], [0, 0, -1, 0, 0, 0], [-2, 0, 1, 0, 1, -1], [0, 0, 0, 0, 0, -1, 0, 0, -1], [-1, 1, 1, -1, -1, -1, 0, -1, -2]⟩,
  ⟨[0, -1, 0, 1, 1, -1], [-2, 0, 1, -1, 0, 1], [0, 0, 0, -1, 0, 0], [0, 0, -1, -1, 1, -2], [0, 0, 0, -1, 0, 0, 0, 0, 0], [2, 2, -1, 0, 1, 2, 0, 1, 2]⟩,
  ⟨[0, 0, 0, 0, 1, -1], [1, 1, 2, 1, 1, -2], [0, 0, 0, 0, 1, 2], [0, -1, 2, 0, 0, 2], [0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 2, 2, 0, -1, 0]⟩
]
theorem ul3_zeps_len : ul3_zeps.length = 13 := rfl
theorem ul3_zeps_maxc : checkZMaxC ul3_zeps 2 = true := by decide
theorem ul3_zeps_c0 : checkZSlice ul3_zeps (ulTargetZ 3) 6 6 0 12 14 = true := by decide
theorem ul3_zeps_c1 : checkZSlice ul3_zeps (ulTargetZ 3) 6 6 1 12 14 = true := by decide
theorem ul3_zeps_c2 : checkZSlice ul3_zeps (ulTargetZ 3) 6 6 2 12 14 = true := by decide
theorem ul3_zeps_c3 : checkZSlice ul3_zeps (ulTargetZ 3) 6 6 3 12 14 = true := by decide
theorem ul3_zeps_c4 : checkZSlice ul3_zeps (ulTargetZ 3) 6 6 4 12 14 = true := by decide
theorem ul3_zeps_c5 : checkZSlice ul3_zeps (ulTargetZ 3) 6 6 5 12 14 = true := by decide
theorem ul3_zeps_c6 : checkZSlice ul3_zeps (ulTargetZ 3) 6 6 6 12 14 = true := by decide
theorem ul3_zeps_c7 : checkZSlice ul3_zeps (ulTargetZ 3) 6 6 7 12 14 = true := by decide
theorem ul3_zeps_c8 : checkZSlice ul3_zeps (ulTargetZ 3) 6 6 8 12 14 = true := by decide
theorem ul3_zeps_ok : checkZAll ul3_zeps (ulTargetZ 3) 6 6 9 12 14 = true := by
  simp only [checkZAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ul3_zeps_c0, ul3_zeps_c1, ul3_zeps_c2, ul3_zeps_c3, ul3_zeps_c4, ul3_zeps_c5, ul3_zeps_c6, ul3_zeps_c7, ul3_zeps_c8]
  rfl

-- ============================================================================
-- Section 4: Broken-Model Negative Controls (One per Claimed Record + C0-Only)
-- ============================================================================

theorem neg_ctrl_uu3_drop0 : checkZAll uu3_zeps.tail (uuTargetZ 3) 6 6 6 4 4 = false := by decide
theorem neg_ctrl_ut3_drop0 : checkZAll ut3_zeps.tail (utTargetZ 3) 6 6 6 8 10 = false := by decide
theorem neg_ctrl_uk3_drop0 : checkZAll uk3_zeps.tail (ukTargetZ 3) 6 3 9 12 14 = false := by decide
theorem neg_ctrl_us3_drop0 : checkZAll us3_zeps.tail (usTargetZ 3) 6 6 9 18 42 = false := by decide
theorem neg_ctrl_st3_drop0 : checkZAll st3_zeps.tail (stTargetZ 3) 6 6 6 19 66 = false := by decide
theorem neg_ctrl_sk3_drop0 : checkZAll sk3_zeps.tail (skTargetZ 3) 6 3 9 13 20 = false := by decide
theorem neg_ctrl_ul3_drop0 : checkZAll ul3_zeps.tail (ulTargetZ 3) 6 6 9 12 14 = false := by decide

theorem neg_ctrl_uu3_c0_only_fails : checkZC0Only uu3_zeps (uuTargetZ 3) 6 6 6 = false := by decide
theorem neg_ctrl_uk3_c0_only_fails : checkZC0Only uk3_zeps (ukTargetZ 3) 6 3 9 = false := by decide

-- ============================================================================
-- Section 5: Axiom Hygiene Audit (#print axioms)
-- ============================================================================

#print axioms DualInt.eps_sq_zero
#print axioms DualInt.zero_sum_pair_injection
#print axioms DualInt.eps_axis_shift_invariance
#print axioms DualInt.eps_sq_term_annihilation
#print axioms DualInt.same_level_flip_invariance_pos
#print axioms DualInt.cross_level_nilpotent_flip_invariance
#print axioms DualInt.cross_level_nilpotent_flip_dual_invariance
#print axioms DualInt.dyadic_apa_exact_expansion
#print axioms uu3_zeps_ok
#print axioms uu3_zeps_maxc
#print axioms ut3_zeps_ok
#print axioms ut3_zeps_maxc
#print axioms uk3_zeps_ok
#print axioms uk3_zeps_maxc
#print axioms us3_zeps_ok
#print axioms us3_zeps_maxc
#print axioms st3_zeps_ok
#print axioms st3_zeps_maxc
#print axioms sk3_zeps_ok
#print axioms sk3_zeps_maxc
#print axioms ul3_zeps_ok
#print axioms ul3_zeps_maxc
#print axioms neg_ctrl_uu3_drop0
#print axioms neg_ctrl_ut3_drop0
#print axioms neg_ctrl_uk3_drop0
#print axioms neg_ctrl_us3_drop0
#print axioms neg_ctrl_st3_drop0
#print axioms neg_ctrl_sk3_drop0
#print axioms neg_ctrl_ul3_drop0
#print axioms neg_ctrl_uu3_c0_only_fails
#print axioms neg_ctrl_uk3_c0_only_fails

end QEpsAPABorderRankStructuredFmm
