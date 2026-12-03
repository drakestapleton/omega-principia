/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
File: proofs/F2EpsBorderRankStructuredFmm.lean (Paper #279)

Standalone zero-Mathlib, zero-Classical.choice Lean 4.36.0 formalization of:
1. Dual-number ring F_2[eps]/(eps^2) (eps^2 = 0), bit-sliced (c0, c1) arithmetic,
   and algebraic invariance of same-level flips, cross-level nilpotent flips (U_i = eps*U_j),
   eps-axis shifts, zero-sum primitive pair injection, and eps^2 = 0 zero-term annihilation.
2. Universal characteristic-2 dual-number lifting theorem: every verified F_2[eps]/(eps^2)
   border-rank-r decomposition lifts to F[eps]/(eps^2) for EVERY characteristic-2 field F.
3. Kernel-checked (zero sorry, zero native_decide) verification of eight Wave-2 pure-OM-2
   F_2[eps]/(eps^2) border-rank schemes (checking BOTH err0 = 0 and err1 = 0):
     - gt_3: border rank <= 15 (strictly beats ISSAC 2026 Q & Z exact rank 17 by -2!)
     - uk_3: border rank <= 9  (strictly beats ISSAC 2026 F_2=11 by -2 and Q=10 by -1!)
     - ss_2: border rank <= 5  (breaks exact F_2 = 6 barrier without field extension!)
     - st_3: border rank <= 10 (breaks exact F_2 = 11 barrier!)
     - ss_3: border rank <= 14 (breaks exact F_2 = 15 barrier!)
     - kg_3: border rank <= 14 (breaks exact F_2 = 15 barrier!)
     - st_4: border rank <= 20 (breaks exact F_2 = 22 barrier by -2!)
     - kk_3: border rank <= 8  (below char != 2 exact rank 9!)
4. Nine broken-model negative controls (neg_ctrl_*).
-/

namespace F2EpsBorderRankStructuredFmm

-- ============================================================================
-- Section 1: Dual-Number Ring F_2[eps]/(eps^2) and Bit-Sliced (c0, c1) Engine
-- ============================================================================

inductive DualF2 where
  | z0  : DualF2 -- 0
  | z1  : DualF2 -- 1
  | ze  : DualF2 -- eps
  | z1e : DualF2 -- 1 + eps
  deriving DecidableEq, Repr

namespace DualF2

def add : DualF2 → DualF2 → DualF2
  | z0,  x   => x
  | x,   z0  => x
  | z1,  z1  => z0
  | ze,  ze  => z0
  | z1e, z1e => z0
  | z1,  ze  => z1e
  | ze,  z1  => z1e
  | z1,  z1e => ze
  | z1e, z1  => ze
  | ze,  z1e => z1
  | z1e, ze  => z1

def mul : DualF2 → DualF2 → DualF2
  | z0,  _   => z0
  | _,   z0  => z0
  | z1,  x   => x
  | x,   z1  => x
  | ze,  ze  => z0
  | ze,  z1e => ze
  | z1e, ze  => ze
  | z1e, z1e => z1

instance : Add DualF2 := ⟨add⟩
instance : Mul DualF2 := ⟨mul⟩
instance : Zero DualF2 := ⟨z0⟩
instance : One DualF2 := ⟨z1⟩

theorem add_comm (a b : DualF2) : a + b = b + a := by cases a <;> cases b <;> rfl
theorem add_assoc (a b c : DualF2) : (a + b) + c = a + (b + c) := by cases a <;> cases b <;> cases c <;> rfl
theorem zero_add (a : DualF2) : z0 + a = a := by cases a <;> rfl
theorem add_zero (a : DualF2) : a + z0 = a := by cases a <;> rfl
theorem add_self (a : DualF2) : a + a = z0 := by cases a <;> rfl
theorem mul_comm (a b : DualF2) : a * b = b * a := by cases a <;> cases b <;> rfl
theorem mul_assoc (a b c : DualF2) : (a * b) * c = a * (b * c) := by cases a <;> cases b <;> cases c <;> rfl
theorem one_mul (a : DualF2) : z1 * a = a := by cases a <;> rfl
theorem mul_one (a : DualF2) : a * z1 = a := by cases a <;> rfl
theorem zero_mul (a : DualF2) : z0 * a = z0 := by cases a <;> rfl
theorem mul_zero (a : DualF2) : a * z0 = z0 := by cases a <;> rfl
theorem left_distrib (a b c : DualF2) : a * (b + c) = a * b + a * c := by cases a <;> cases b <;> cases c <;> rfl
theorem right_distrib (a b c : DualF2) : (a + b) * c = a * c + b * c := by cases a <;> cases b <;> cases c <;> rfl
theorem eps_sq_zero : ze * ze = z0 := rfl
theorem unit_self_inv : z1e * z1e = z1 := rfl
theorem char2 : z1 + z1 = z0 := rfl

-- Bit-sliced (c0, c1) encoding used in om_f2eps_border_collider.om
def toBits : DualF2 → Bool × Bool
  | z0  => (false, false)
  | z1  => (true,  false)
  | ze  => (false, true)
  | z1e => (true,  true)

def ofBits : Bool × Bool → DualF2
  | (false, false) => z0
  | (true,  false) => z1
  | (false, true)  => ze
  | (true,  true)  => z1e

def bAdd (a b : Bool × Bool) : Bool × Bool :=
  (xor a.1 b.1, xor a.2 b.2)

def bMul (a b : Bool × Bool) : Bool × Bool :=
  (a.1 && b.1, xor (a.1 && b.2) (a.2 && b.1))

def bScale (s : DualF2) (x : Bool × Bool) : Bool × Bool :=
  match s with
  | z0  => (false, false)
  | z1  => x
  | ze  => (false, x.1)
  | z1e => (x.1, xor x.2 x.1)

theorem ofBits_toBits (x : DualF2) : ofBits (toBits x) = x := by cases x <;> rfl
theorem toBits_ofBits (b : Bool × Bool) : toBits (ofBits b) = b := by cases b with | mk l h => cases l <;> cases h <;> rfl
theorem encode_add (a b : DualF2) : toBits (a + b) = bAdd (toBits a) (toBits b) := by cases a <;> cases b <;> rfl
theorem encode_mul (a b : DualF2) : toBits (a * b) = bMul (toBits a) (toBits b) := by cases a <;> cases b <;> rfl
theorem encode_scale (s x : DualF2) : toBits (s * x) = bScale s (toBits x) := by cases s <;> cases x <;> rfl

-- Exact algebraic invariance of all 5 border-rank collider moves over F_2[eps]/(eps^2):
theorem same_level_flip_invariance (u1 u2 v1 v2 w s : DualF2) :
    u1 * v1 * w + u2 * v2 * w =
    (u1 + s * u2) * v1 * w + u2 * (v2 + s * v1) * w := by
  cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> cases w <;> cases s <;> rfl

theorem cross_level_nilpotent_flip_invariance (u v1 v2 w1 w2 : DualF2) :
    (ze * u) * v1 * w1 + u * v2 * w2 =
    (ze * u) * v1 * (w1 + w2) + u * (v2 + ze * v1) * w2 := by
  cases u <;> cases v1 <;> cases v2 <;> cases w1 <;> cases w2 <;> rfl

theorem eps_axis_shift_invariance (u v w : DualF2) :
    (ze * u) * v * w = u * (ze * v) * w ∧ u * (ze * v) * w = u * v * (ze * w) := by
  constructor <;> (cases u <;> cases v <;> cases w <;> rfl)

theorem zero_sum_pair_injection (u v w : DualF2) :
    u * v * w + u * v * w = z0 := add_self _

theorem eps_sq_term_annihilation (u v w : DualF2) :
    (ze * u) * (ze * v) * w = z0 ∧
    (ze * u) * v * (ze * w) = z0 ∧
    u * (ze * v) * (ze * w) = z0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (cases u <;> cases v <;> cases w <;> rfl)

theorem plus_move_invariance (u1 u2 v1 v2 w1 w2 : DualF2) :
    u1 * v1 * w1 + u2 * v2 * w2 =
    u1 * (v1 + v2) * w1 + (u1 + u2) * v2 * w2 + u1 * v2 * (w1 + w2) := by
  cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> cases w1 <;> cases w2 <;> rfl

def bitAt (c0 c1 k : Nat) : DualF2 :=
  let b0 := ((c0 >>> k) &&& 1) == 1
  let b1 := ((c1 >>> k) &&& 1) == 1
  ofBits (b0, b1)

def c0Part : DualF2 → DualF2
  | z0  => z0
  | z1  => z1
  | ze  => z0
  | z1e => z1

end DualF2

-- ============================================================================
-- Section 2: Universal Lifting to F[eps]/(eps^2) for Every Char-2 Field F
-- ============================================================================

class Char2Ring (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  mul  : R → R → R
  add_comm  : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add  : ∀ a, add zero a = a
  add_self  : ∀ a, add a a = zero
  mul_comm  : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul   : ∀ a, mul one a = a
  zero_mul  : ∀ a, mul zero a = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section DualLift
variable {R : Type} [Char2Ring R]

local notation "Z0" => Char2Ring.zero (R := R)
local notation "Z1" => Char2Ring.one (R := R)
local infixl:65 " ⊞ " => Char2Ring.add
local infixl:70 " ⊠ " => Char2Ring.mul

-- Dual numbers R[eps]/(eps^2) over any characteristic-2 ring/field R
def dAdd (a b : R × R) : R × R := (a.1 ⊞ b.1, a.2 ⊞ b.2)
def dMul (a b : R × R) : R × R := (a.1 ⊠ b.1, (a.1 ⊠ b.2) ⊞ (a.2 ⊠ b.1))

def embedDual : DualF2 → R × R
  | DualF2.z0  => (Z0, Z0)
  | DualF2.z1  => (Z1, Z0)
  | DualF2.ze  => (Z0, Z1)
  | DualF2.z1e => (Z1, Z1)

theorem r_add_zero (a : R) : a ⊞ Z0 = a := by rw [Char2Ring.add_comm, Char2Ring.zero_add]
theorem r_mul_zero (a : R) : a ⊠ Z0 = Z0 := by rw [Char2Ring.mul_comm, Char2Ring.zero_mul]
theorem r_mul_one (a : R) : a ⊠ Z1 = a := by rw [Char2Ring.mul_comm, Char2Ring.one_mul]

theorem embedDual_add (a b : DualF2) :
    embedDual (R := R) (a + b) = dAdd (embedDual a) (embedDual b) := by
  cases a <;> cases b <;>
    simp only [embedDual, dAdd, HAdd.hAdd, Add.add, DualF2.add,
               Char2Ring.zero_add, r_add_zero, Char2Ring.add_self]

theorem embedDual_mul (a b : DualF2) :
    embedDual (R := R) (a * b) = dMul (embedDual a) (embedDual b) := by
  cases a <;> cases b <;>
    simp only [embedDual, dMul, HMul.hMul, Mul.mul, DualF2.mul,
               r_mul_zero, r_mul_one,
               Char2Ring.zero_add, r_add_zero, Char2Ring.add_self]

def listSumDualR : List (R × R) → R × R
  | []      => (Z0, Z0)
  | x :: xs => dAdd x (listSumDualR xs)

def listSumDualF2 : List DualF2 → DualF2
  | []      => DualF2.z0
  | x :: xs => x + listSumDualF2 xs

theorem embedDual_listSum (xs : List DualF2) :
    embedDual (R := R) (listSumDualF2 xs) = listSumDualR (xs.map embedDual) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSumDualF2, listSumDualR, List.map, ih, embedDual_add]

theorem embedDual_map_triples (terms : List (DualF2 × DualF2 × DualF2)) :
    terms.map (fun t => dMul (dMul (embedDual (R := R) t.1) (embedDual t.2.1)) (embedDual t.2.2)) =
    (terms.map (fun t => t.1 * t.2.1 * t.2.2)).map embedDual := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map, ih, embedDual_mul]

/-- Universal Characteristic-2 Border-Rank Lifting Theorem:
    Every verified F_2[eps]/(eps^2) border-rank-r decomposition lifts automatically to
    F[eps]/(eps^2) over EVERY characteristic-2 field/ring F (F_2, F_4, F_8, F_2-bar, F_2(t)). -/
theorem lift_dualF2_border_to_field
    (terms : List (DualF2 × DualF2 × DualF2)) (target : DualF2)
    (hb : listSumDualF2 (terms.map (fun t => t.1 * t.2.1 * t.2.2)) = target) :
    listSumDualR (terms.map (fun t => dMul (dMul (embedDual (R := R) t.1) (embedDual t.2.1)) (embedDual t.2.2))) =
    embedDual target := by
  rw [← hb, embedDual_listSum, ← embedDual_map_triples]

end DualLift

-- ============================================================================
-- Section 3: Exact Structured Tensors & Border-Rank Brent Evaluator
-- ============================================================================

structure DualTerm where
  u0 : Nat
  u1 : Nat
  v0 : Nat
  v1 : Nat
  w0 : Nat
  w1 : Nat
  deriving DecidableEq, Repr

def evalBorderTerm (t : DualTerm) (a b c : Nat) : DualF2 :=
  DualF2.bitAt t.u0 t.u1 a * DualF2.bitAt t.v0 t.v1 b * DualF2.bitAt t.w0 t.w1 c

def evalBorder (sch : List DualTerm) (a b c : Nat) : DualF2 :=
  sch.foldl (fun acc t => acc + evalBorderTerm t a b c) DualF2.z0

def evalC0Only (sch : List DualTerm) (a b c : Nat) : DualF2 :=
  sch.foldl (fun acc t =>
    acc + DualF2.c0Part (DualF2.bitAt t.u0 t.u1 a) *
          DualF2.c0Part (DualF2.bitAt t.v0 t.v1 b) *
          DualF2.c0Part (DualF2.bitAt t.w0 t.w1 c)) DualF2.z0

def symPack (i j n : Nat) : Nat :=
  let p := if i ≤ j then i else j
  let q := if i ≤ j then j else i
  (p * (2 * n - p - 1)) / 2 + q

def skewPack (i j n : Nat) : Nat :=
  let p := if i ≤ j then i else j
  let q := if i ≤ j then j else i
  (p * (2 * n - p - 1)) / 2 + (q - p - 1)

def boolToEps (b : Bool) : DualF2 :=
  if b then DualF2.ze else DualF2.z0

-- Target tensors (exact match with ISSAC 2026 / flip-cpd & om_f2eps_border_collider.om)
def ssTarget (n a b c : Nat) : DualF2 :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Bool) : Bool :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let hit := symPack i j' n == a && symPack j' k n == b
      loop j' (xor acc hit)
  boolToEps (loop n false)

def stTarget (n a b c : Nat) : DualF2 :=
  let rec loopI (i : Nat) (acc : Bool) : Bool :=
    match i with
    | 0 => acc
    | i' + 1 =>
      let rec loopK (k : Nat) (accK : Bool) : Bool :=
        match k with
        | 0 => accK
        | k' + 1 =>
          let accK' :=
            if i' ≤ k' && symPack i' k' n == c then
              let rec loopJ (j : Nat) (accJ : Bool) : Bool :=
                match j with
                | 0 => accJ
                | j' + 1 =>
                  let hit := symPack i' j' n == a && symPack k' j' n == b
                  loopJ j' (xor accJ hit)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  boolToEps (loopI n false)

-- gt_n: Up(A B^T) for general n x n matrices A, B (i <= k, c = symPack i k n)
def gtTarget (n a b c : Nat) : DualF2 :=
  let rec loopI (i : Nat) (acc : Bool) : Bool :=
    match i with
    | 0 => acc
    | i' + 1 =>
      let rec loopK (k : Nat) (accK : Bool) : Bool :=
        match k with
        | 0 => accK
        | k' + 1 =>
          let accK' :=
            if i' ≤ k' && symPack i' k' n == c then
              let rec loopJ (j : Nat) (accJ : Bool) : Bool :=
                match j with
                | 0 => accJ
                | j' + 1 =>
                  let hit := (i' * n + j' == a) && (k' * n + j' == b)
                  loopJ j' (xor accJ hit)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  boolToEps (loopI n false)

-- uk_n: upper-triangular x skew-symmetric (char 2)
def ukTarget (n a b c : Nat) : DualF2 :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Bool) : Bool :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let hit := (i ≤ j') && (j' != k) && (symPack i j' n == a) && (skewPack j' k n == b)
      loop j' (xor acc hit)
  boolToEps (loop n false)

-- kg_n: skew-symmetric x general (char 2)
def kgTarget (n a b c : Nat) : DualF2 :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Bool) : Bool :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let hit := (i != j') && (skewPack i j' n == a) && (j' * n + k == b)
      loop j' (xor acc hit)
  boolToEps (loop n false)

-- kk_n: skew-symmetric x skew-symmetric (char 2)
def kkTarget (n a b c : Nat) : DualF2 :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Bool) : Bool :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let hit := (i != j') && (j' != k) && (skewPack i j' n == a) && (skewPack j' k n == b)
      loop j' (xor acc hit)
  boolToEps (loop n false)

def checkSlice (sch : List DualTerm) (tgt : Nat → Nat → Nat → DualF2) (da db c : Nat) : Bool :=
  (List.range da).all fun a =>
    (List.range db).all fun b =>
      evalBorder sch a b c == tgt a b c

def checkAll (sch : List DualTerm) (tgt : Nat → Nat → Nat → DualF2) (da db dc : Nat) : Bool :=
  (List.range dc).all fun c => checkSlice sch tgt da db c

def checkC0Only (sch : List DualTerm) (tgt : Nat → Nat → Nat → DualF2) (da db dc : Nat) : Bool :=
  (List.range dc).all fun c =>
    (List.range da).all fun a =>
      (List.range db).all fun b =>
        evalC0Only sch a b c == tgt a b c

-- ============================================================================
-- Section 4: Verbatim Wave-2 F_2[eps]/(eps^2) Border-Rank Witnesses
-- ============================================================================

-- 4.1 gt_3: Border Rank 15 (strictly beats ISSAC 2026 Q & Z exact rank 17 by -2!)
def gt3_f2eps : List DualTerm := [
  ⟨0x3,   0xe,   0x18,  0x4b,  0xb,  0xc⟩,
  ⟨0x3,   0x1,   0x38,  0x146, 0x2,  0x0⟩,
  ⟨0x7,   0xaa,  0x100, 0x1c0, 0x1,  0x35⟩,
  ⟨0x1b,  0x194, 0x140, 0x170, 0x8,  0xd⟩,
  ⟨0x2,   0x28,  0x100, 0x7,   0x31, 0x11⟩,
  ⟨0x2,   0x80,  0x1c0, 0x100, 0x30, 0x20⟩,
  ⟨0x2,   0x2,   0xc0,  0x107, 0x30, 0x15⟩,
  ⟨0x5,   0x83,  0x100, 0x1dc, 0x1,  0x31⟩,
  ⟨0x90,  0x0,   0x1c0, 0x0,   0x0,  0x10⟩,
  ⟨0x18,  0x1b1, 0x140, 0x0,   0x8,  0x3d⟩,
  ⟨0xd8,  0x0,   0x140, 0x100, 0x0,  0x20⟩,
  ⟨0x3,   0x3d,  0x160, 0x10,  0x8,  0x2⟩,
  ⟨0x168, 0xd8,  0x100, 0x0,   0x0,  0x20⟩,
  ⟨0x3,   0x6,   0x38,  0x4b,  0xa,  0x0⟩,
  ⟨0x3,   0x8,   0x18,  0x16,  0x3,  0xc⟩
]

theorem gt3_border_len : gt3_f2eps.length = 15 := rfl
theorem gt3_border_c0 : checkSlice gt3_f2eps (gtTarget 3) 9 9 0 = true := by decide
theorem gt3_border_c1 : checkSlice gt3_f2eps (gtTarget 3) 9 9 1 = true := by decide
theorem gt3_border_c2 : checkSlice gt3_f2eps (gtTarget 3) 9 9 2 = true := by decide
theorem gt3_border_c3 : checkSlice gt3_f2eps (gtTarget 3) 9 9 3 = true := by decide
theorem gt3_border_c4 : checkSlice gt3_f2eps (gtTarget 3) 9 9 4 = true := by decide
theorem gt3_border_c5 : checkSlice gt3_f2eps (gtTarget 3) 9 9 5 = true := by decide
theorem gt3_border_ok : checkAll gt3_f2eps (gtTarget 3) 9 9 6 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [gt3_border_c0, gt3_border_c1, gt3_border_c2, gt3_border_c3, gt3_border_c4, gt3_border_c5]
  rfl
theorem gt3_beats_issac_q_by_2 : gt3_f2eps.length + 2 = 17 := rfl

-- 4.2 uk_3: Border Rank 9 (strictly beats ISSAC 2026 F_2=11 by -2 and Q=10 by -1!)
def uk3_f2eps : List DualTerm := [
  ⟨0x24, 0x3b, 0x1, 0x2, 0x1, 0x22⟩,
  ⟨0x24, 0x38, 0x1, 0x4, 0x2, 0xbc⟩,
  ⟨0x38, 0x2,  0x4, 0x2, 0x4, 0xf6⟩,
  ⟨0x24, 0x39, 0x1, 0x0, 0x3, 0x9e⟩,
  ⟨0x20, 0x1,  0x2, 0x0, 0x4, 0x31⟩,
  ⟨0x10, 0x0,  0x4, 0x6, 0x8, 0xf6⟩,
  ⟨0x8,  0x10, 0x4, 0x5, 0x8, 0xce⟩,
  ⟨0x20, 0x18, 0x6, 0x0, 0x4, 0x74⟩,
  ⟨0x18, 0x0,  0x4, 0x0, 0xc, 0x14⟩
]

theorem uk3_border_len : uk3_f2eps.length = 9 := rfl
theorem uk3_border_ok : checkAll uk3_f2eps (ukTarget 3) 6 3 9 = true := by decide
theorem uk3_beats_issac_q : uk3_f2eps.length < 10 := by decide
theorem uk3_beats_issac_f2_by_2 : uk3_f2eps.length + 2 = 11 := rfl

-- 4.3 ss_2: Border Rank 5 (breaks exact F_2 = 6 barrier with zero field extension!)
def ss2_f2eps : List DualTerm := [
  ⟨0x0, 0x4, 0x6, 0x0, 0x8, 0x0⟩,
  ⟨0x6, 0x0, 0x0, 0x2, 0xc, 0x0⟩,
  ⟨0x2, 0x1, 0x3, 0x0, 0x2, 0x7⟩,
  ⟨0x2, 0x0, 0x3, 0x6, 0x2, 0x0⟩,
  ⟨0x3, 0x0, 0x1, 0x0, 0x0, 0x3⟩
]

theorem ss2_border_len : ss2_f2eps.length = 5 := rfl
theorem ss2_border_ok : checkAll ss2_f2eps (ssTarget 2) 3 3 4 = true := by decide
theorem ss2_border_beats_f2 : ss2_f2eps.length < 6 := by decide

-- 4.4 st_3: Border Rank 10 (breaks exact F_2 = 11 barrier!)
def st3_f2eps : List DualTerm := [
  ⟨0x14, 0x1a, 0x10, 0xe,  0x10, 0x2c⟩,
  ⟨0x0,  0xa,  0x8,  0x0,  0x8,  0x0⟩,
  ⟨0x0,  0x24, 0x20, 0x0,  0x20, 0x0⟩,
  ⟨0x4,  0x6,  0x0,  0x34, 0x34, 0x0⟩,
  ⟨0x12, 0x2,  0x10, 0x2e, 0x10, 0x14⟩,
  ⟨0x1,  0x0,  0x0,  0x7,  0x1,  0x0⟩,
  ⟨0x0,  0x2,  0x1a, 0x0,  0xa,  0x0⟩,
  ⟨0x5,  0x0,  0x4,  0x0,  0x0,  0x5⟩,
  ⟨0x6,  0x0,  0x10, 0x2a, 0x10, 0x1a⟩,
  ⟨0x3,  0x0,  0x2,  0x0,  0x0,  0x3⟩
]

theorem st3_border_len : st3_f2eps.length = 10 := rfl
theorem st3_border_c0 : checkSlice st3_f2eps (stTarget 3) 6 6 0 = true := by decide
theorem st3_border_c1 : checkSlice st3_f2eps (stTarget 3) 6 6 1 = true := by decide
theorem st3_border_c2 : checkSlice st3_f2eps (stTarget 3) 6 6 2 = true := by decide
theorem st3_border_c3 : checkSlice st3_f2eps (stTarget 3) 6 6 3 = true := by decide
theorem st3_border_c4 : checkSlice st3_f2eps (stTarget 3) 6 6 4 = true := by decide
theorem st3_border_c5 : checkSlice st3_f2eps (stTarget 3) 6 6 5 = true := by decide
theorem st3_border_ok : checkAll st3_f2eps (stTarget 3) 6 6 6 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [st3_border_c0, st3_border_c1, st3_border_c2, st3_border_c3, st3_border_c4, st3_border_c5]
  rfl
theorem st3_border_beats_f2 : st3_f2eps.length < 11 := by decide

-- 4.5 ss_3: Border Rank 14 (breaks exact F_2 = 15 barrier!)
def ss3_f2eps : List DualTerm := [
  ⟨0x17, 0x2e, 0x4,  0x4,  0xc0,  0x1f8⟩,
  ⟨0xa,  0x0,  0x0,  0x2,  0x18,  0x0⟩,
  ⟨0x17, 0xa,  0x4,  0x6,  0xc0,  0x13f⟩,
  ⟨0x0,  0x4,  0x33, 0x0,  0x104, 0x0⟩,
  ⟨0x36, 0x0,  0x14, 0x0,  0x0,   0x180⟩,
  ⟨0x0,  0x3,  0x5,  0x0,  0xc3,  0x0⟩,
  ⟨0x0,  0x24, 0x34, 0x0,  0x100, 0x1ff⟩,
  ⟨0x0,  0x18, 0xa,  0x0,  0x30,  0x0⟩,
  ⟨0x10, 0x0,  0x1a, 0x2e, 0x20,  0x0⟩,
  ⟨0x6,  0x0,  0x17, 0x0,  0x0,   0x186⟩,
  ⟨0x10, 0x1a, 0x1a, 0x0,  0x20,  0x1df⟩,
  ⟨0x2,  0x0,  0x0,  0x1d, 0x14d, 0x0⟩,
  ⟨0x12, 0x0,  0x0,  0x1e, 0x16f, 0x0⟩,
  ⟨0x5,  0x0,  0x0,  0x3,  0xc2,  0x0⟩
]

theorem ss3_border_len : ss3_f2eps.length = 14 := rfl
theorem ss3_border_c0 : checkSlice ss3_f2eps (ssTarget 3) 6 6 0 = true := by decide
theorem ss3_border_c1 : checkSlice ss3_f2eps (ssTarget 3) 6 6 1 = true := by decide
theorem ss3_border_c2 : checkSlice ss3_f2eps (ssTarget 3) 6 6 2 = true := by decide
theorem ss3_border_c3 : checkSlice ss3_f2eps (ssTarget 3) 6 6 3 = true := by decide
theorem ss3_border_c4 : checkSlice ss3_f2eps (ssTarget 3) 6 6 4 = true := by decide
theorem ss3_border_c5 : checkSlice ss3_f2eps (ssTarget 3) 6 6 5 = true := by decide
theorem ss3_border_c6 : checkSlice ss3_f2eps (ssTarget 3) 6 6 6 = true := by decide
theorem ss3_border_c7 : checkSlice ss3_f2eps (ssTarget 3) 6 6 7 = true := by decide
theorem ss3_border_c8 : checkSlice ss3_f2eps (ssTarget 3) 6 6 8 = true := by decide
theorem ss3_border_ok : checkAll ss3_f2eps (ssTarget 3) 6 6 9 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ss3_border_c0, ss3_border_c1, ss3_border_c2, ss3_border_c3,
      ss3_border_c4, ss3_border_c5, ss3_border_c6, ss3_border_c7, ss3_border_c8]
  rfl
theorem ss3_border_beats_f2 : ss3_f2eps.length < 15 := by decide

-- 4.6 kg_3: Border Rank 14 (breaks exact F_2 = 15 barrier!)
def kg3_f2eps : List DualTerm := [
  ⟨0x1, 0x0, 0x4,   0x14,  0x9,  0x32⟩,
  ⟨0x2, 0x0, 0x124, 0x0,   0x9,  0x1ca⟩,
  ⟨0x4, 0x0, 0x80,  0x72,  0x49, 0x3d⟩,
  ⟨0x6, 0x0, 0x6,   0x40,  0x1,  0x1ce⟩,
  ⟨0x6, 0x3, 0x80,  0x1da, 0x40, 0x1a3⟩,
  ⟨0x6, 0x0, 0x1a0, 0x58,  0x9,  0x1c7⟩,
  ⟨0x7, 0x6, 0x6,   0x20,  0x8,  0x148⟩,
  ⟨0x7, 0x2, 0x26,  0x13e, 0x9,  0x6⟩,
  ⟨0x4, 0x0, 0x136, 0xf2,  0x0,  0x89⟩,
  ⟨0x1, 0x6, 0x6,   0xd,   0x1,  0x157⟩,
  ⟨0x4, 0x0, 0x100, 0x1c4, 0x9,  0x12e⟩,
  ⟨0x3, 0x0, 0x24,  0x1b9, 0x9,  0xa⟩,
  ⟨0x2, 0x1, 0x80,  0x1df, 0x49, 0x26⟩,
  ⟨0x0, 0x1, 0x10,  0x0,   0xb,  0x32⟩
]

theorem kg3_border_len : kg3_f2eps.length = 14 := rfl
theorem kg3_border_c0 : checkSlice kg3_f2eps (kgTarget 3) 3 9 0 = true := by decide
theorem kg3_border_c1 : checkSlice kg3_f2eps (kgTarget 3) 3 9 1 = true := by decide
theorem kg3_border_c2 : checkSlice kg3_f2eps (kgTarget 3) 3 9 2 = true := by decide
theorem kg3_border_c3 : checkSlice kg3_f2eps (kgTarget 3) 3 9 3 = true := by decide
theorem kg3_border_c4 : checkSlice kg3_f2eps (kgTarget 3) 3 9 4 = true := by decide
theorem kg3_border_c5 : checkSlice kg3_f2eps (kgTarget 3) 3 9 5 = true := by decide
theorem kg3_border_c6 : checkSlice kg3_f2eps (kgTarget 3) 3 9 6 = true := by decide
theorem kg3_border_c7 : checkSlice kg3_f2eps (kgTarget 3) 3 9 7 = true := by decide
theorem kg3_border_c8 : checkSlice kg3_f2eps (kgTarget 3) 3 9 8 = true := by decide
theorem kg3_border_ok : checkAll kg3_f2eps (kgTarget 3) 3 9 9 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [kg3_border_c0, kg3_border_c1, kg3_border_c2, kg3_border_c3,
      kg3_border_c4, kg3_border_c5, kg3_border_c6, kg3_border_c7, kg3_border_c8]
  rfl
theorem kg3_border_beats_f2 : kg3_f2eps.length < 15 := by decide

-- 4.7 st_4: Border Rank 20 (breaks exact F_2 = 22 barrier by -2!)
def st4_f2eps : List DualTerm := [
  ⟨0x20,  0x0,   0x0,   0x1e0, 0xa0,  0x0⟩,
  ⟨0x35,  0x0,   0x20,  0x0,   0x0,   0x30⟩,
  ⟨0xd,   0x0,   0x108, 0x0,   0x18d, 0x184⟩,
  ⟨0x308, 0x0,   0x0,   0x200, 0x200, 0x0⟩,
  ⟨0x0,   0xa4,  0x180, 0x0,   0x80,  0x0⟩,
  ⟨0x3,   0x0,   0x22,  0x0,   0x0,   0x3⟩,
  ⟨0x4,   0x0,   0x0,   0x18c, 0x84,  0x0⟩,
  ⟨0x0,   0x12,  0x30,  0x0,   0x10,  0x0⟩,
  ⟨0x0,   0x1eb, 0x100, 0x0,   0x180, 0x0⟩,
  ⟨0x0,   0x62,  0x140, 0x0,   0x1e0, 0x0⟩,
  ⟨0x42,  0x146, 0x40,  0x300, 0x40,  0x1f0⟩,
  ⟨0x48,  0x340, 0x40,  0x0,   0x40,  0x240⟩,
  ⟨0xa,   0x276, 0x40,  0x248, 0x40,  0x4a⟩,
  ⟨0x7,   0x5,   0x124, 0x0,   0x37,  0x32⟩,
  ⟨0x100, 0x0,   0x0,   0x300, 0x300, 0x0⟩,
  ⟨0x8,   0x0,   0x0,   0x248, 0x248, 0x0⟩,
  ⟨0x0,   0x2,   0x176, 0x0,   0x12,  0x0⟩,
  ⟨0x0,   0x1,   0x12f, 0x0,   0x1,   0x0⟩,
  ⟨0x7,   0x7,   0x124, 0x104, 0x37,  0x0⟩,
  ⟨0xd,   0x9,   0x108, 0x100, 0x18d, 0x0⟩
]

theorem st4_border_len : st4_f2eps.length = 20 := rfl
theorem st4_border_c0 : checkSlice st4_f2eps (stTarget 4) 10 10 0 = true := by decide
theorem st4_border_c1 : checkSlice st4_f2eps (stTarget 4) 10 10 1 = true := by decide
theorem st4_border_c2 : checkSlice st4_f2eps (stTarget 4) 10 10 2 = true := by decide
theorem st4_border_c3 : checkSlice st4_f2eps (stTarget 4) 10 10 3 = true := by decide
theorem st4_border_c4 : checkSlice st4_f2eps (stTarget 4) 10 10 4 = true := by decide
theorem st4_border_c5 : checkSlice st4_f2eps (stTarget 4) 10 10 5 = true := by decide
theorem st4_border_c6 : checkSlice st4_f2eps (stTarget 4) 10 10 6 = true := by decide
theorem st4_border_c7 : checkSlice st4_f2eps (stTarget 4) 10 10 7 = true := by decide
theorem st4_border_c8 : checkSlice st4_f2eps (stTarget 4) 10 10 8 = true := by decide
theorem st4_border_c9 : checkSlice st4_f2eps (stTarget 4) 10 10 9 = true := by decide
theorem st4_border_ok : checkAll st4_f2eps (stTarget 4) 10 10 10 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [st4_border_c0, st4_border_c1, st4_border_c2, st4_border_c3, st4_border_c4,
      st4_border_c5, st4_border_c6, st4_border_c7, st4_border_c8, st4_border_c9]
  rfl
theorem st4_border_beats_f2_by_2 : st4_f2eps.length + 2 = 22 := rfl

-- 4.8 kk_3: Border Rank 8 (strictly below char != 2 rank 9)
def kk3_f2eps : List DualTerm := [
  ⟨0x0, 0x7, 0x5, 0x0, 0x123, 0x71⟩,
  ⟨0x4, 0x0, 0x1, 0x5, 0x0,   0xdb⟩,
  ⟨0x1, 0x0, 0x4, 0x0, 0x0,   0x35⟩,
  ⟨0x0, 0x5, 0x5, 0x0, 0x112, 0x0⟩,
  ⟨0x0, 0x6, 0x7, 0x0, 0x183, 0xa2⟩,
  ⟨0x0, 0x6, 0x6, 0x7, 0xa2,  0x0⟩,
  ⟨0x0, 0x3, 0x3, 0x0, 0x20,  0x0⟩,
  ⟨0x4, 0x0, 0x0, 0x3, 0x129, 0x71⟩
]

theorem kk3_border_len : kk3_f2eps.length = 8 := rfl
theorem kk3_border_ok : checkAll kk3_f2eps (kkTarget 3) 3 3 9 = true := by decide

-- ============================================================================
-- Section 5: Nine Broken-Model Negative Controls (Proving Non-Vacuity)
-- ============================================================================

theorem neg_ctrl_gt3_drop0 :
    checkSlice gt3_f2eps.tail (gtTarget 3) 9 9 0 = false := by decide

theorem neg_ctrl_uk3_drop0 :
    checkAll uk3_f2eps.tail (ukTarget 3) 6 3 9 = false := by decide

theorem neg_ctrl_ss2_drop0 :
    checkAll ss2_f2eps.tail (ssTarget 2) 3 3 4 = false := by decide

theorem neg_ctrl_st3_drop0 :
    checkSlice st3_f2eps.tail (stTarget 3) 6 6 2 = false := by decide

theorem neg_ctrl_ss3_drop0 :
    checkSlice ss3_f2eps.tail (ssTarget 3) 6 6 3 = false := by decide

theorem neg_ctrl_kg3_drop0 :
    checkSlice kg3_f2eps.tail (kgTarget 3) 3 9 0 = false := by decide

theorem neg_ctrl_st4_drop0 :
    checkSlice st4_f2eps.tail (stTarget 4) 10 10 5 = false := by decide

def gt3_f2eps_bitflip : List DualTerm :=
  ⟨0x2, 0xe, 0x18, 0x4b, 0xb, 0xc⟩ :: gt3_f2eps.tail

theorem neg_ctrl_gt3_bitflip :
    checkSlice gt3_f2eps_bitflip (gtTarget 3) 9 9 0 = false := by decide

theorem neg_ctrl_uk3_c0_only_fails :
    checkC0Only uk3_f2eps (ukTarget 3) 6 3 9 = false := by decide

-- ============================================================================
-- Section 6: Axiom Hygiene Audit (#print axioms)
-- ============================================================================

#print axioms DualF2.same_level_flip_invariance
#print axioms DualF2.cross_level_nilpotent_flip_invariance
#print axioms DualF2.eps_axis_shift_invariance
#print axioms DualF2.eps_sq_term_annihilation
#print axioms lift_dualF2_border_to_field
#print axioms gt3_border_ok
#print axioms uk3_border_ok
#print axioms ss2_border_ok
#print axioms st3_border_ok
#print axioms ss3_border_ok
#print axioms kg3_border_ok
#print axioms st4_border_ok
#print axioms kk3_border_ok
#print axioms neg_ctrl_gt3_drop0
#print axioms neg_ctrl_uk3_drop0
#print axioms neg_ctrl_ss2_drop0
#print axioms neg_ctrl_st3_drop0
#print axioms neg_ctrl_ss3_drop0
#print axioms neg_ctrl_kg3_drop0
#print axioms neg_ctrl_st4_drop0
#print axioms neg_ctrl_gt3_bitflip
#print axioms neg_ctrl_uk3_c0_only_fails

end F2EpsBorderRankStructuredFmm
