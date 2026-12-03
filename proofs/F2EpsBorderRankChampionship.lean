/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
File: F2EpsBorderRankChampionship.lean (Wave-3 Championship F_2[eps]/(eps^2) Border-Rank Push)

Standalone zero-Mathlib, zero-Classical.choice Lean 4.36.0 formalization of:
1. Dual-number ring F_2[eps]/(eps^2) (eps^2 = 0), bit-sliced (c0, c1) arithmetic,
   and exact algebraic invariance of all v2 collider moves:
   - same-level flips,
   - both dual orientations of cross-level nilpotent flips (U_i = eps*U_j),
   - zero-cost eps-axis shifts,
   - primitive zero-sum pair injection,
   - eps^2 = 0 zero-term annihilation,
   - all three axis orientations of the plus-transition move.
2. Universal characteristic-2 dual-number lifting theorem: every verified F_2[eps]/(eps^2)
   border-rank-r decomposition lifts to F[eps]/(eps^2) for EVERY characteristic-2 ring/field F.
3. Kernel-checked (0 sorry, 0 native_decide, standard axioms only) Wave-3 Championship
   degree-1 border-rank witnesses (checking BOTH err0 = 0 and err1 = 0) across n=3, n=4, and n=5,
   plus broken-model negative controls (neg_ctrl_*) for EVERY claimed record.
-/

namespace F2EpsBorderRankChampionship

-- ============================================================================
-- Section 1: Dual-Number Ring F_2[eps]/(eps^2) and V2 Collider Move Invariance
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

theorem ofBits_toBits (x : DualF2) : ofBits (toBits x) = x := by cases x <;> rfl
theorem toBits_ofBits (b : Bool × Bool) : toBits (ofBits b) = b := by cases b with | mk l h => cases l <;> cases h <;> rfl
theorem encode_add (a b : DualF2) : toBits (a + b) = bAdd (toBits a) (toBits b) := by cases a <;> cases b <;> rfl
theorem encode_mul (a b : DualF2) : toBits (a * b) = bMul (toBits a) (toBits b) := by cases a <;> cases b <;> rfl

-- Exact algebraic invariance of all v2 collider moves over F_2[eps]/(eps^2):
theorem same_level_flip_invariance (u1 u2 v1 v2 w s : DualF2) :
    u1 * v1 * w + u2 * v2 * w =
    (u1 + s * u2) * v1 * w + u2 * (v2 + s * v1) * w := by
  cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> cases w <;> cases s <;> rfl

theorem cross_level_nilpotent_flip_invariance (u v1 v2 w1 w2 : DualF2) :
    (ze * u) * v1 * w1 + u * v2 * w2 =
    (ze * u) * v1 * (w1 + w2) + u * (v2 + ze * v1) * w2 := by
  cases u <;> cases v1 <;> cases v2 <;> cases w1 <;> cases w2 <;> rfl

theorem cross_level_nilpotent_flip_dual_invariance (u v1 v2 w1 w2 : DualF2) :
    (ze * u) * v1 * w1 + u * v2 * w2 =
    (ze * u) * (v1 + v2) * w1 + u * v2 * (w2 + ze * w1) := by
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

theorem plus_move_axis0_invariance (u1 u2 v1 v2 w1 w2 : DualF2) :
    u1 * v1 * w1 + u2 * v2 * w2 =
    u1 * (v1 + v2) * w1 + (u1 + u2) * v2 * w2 + u1 * v2 * (w1 + w2) := by
  cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> cases w1 <;> cases w2 <;> rfl

theorem plus_move_axis1_invariance (u1 u2 v1 v2 w1 w2 : DualF2) :
    u1 * v1 * w1 + u2 * v2 * w2 =
    u1 * v1 * (w1 + w2) + u2 * (v1 + v2) * w2 + (u1 + u2) * v1 * w2 := by
  cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> cases w1 <;> cases w2 <;> rfl

theorem plus_move_axis2_invariance (u1 u2 v1 v2 w1 w2 : DualF2) :
    u1 * v1 * w1 + u2 * v2 * w2 =
    (u1 + u2) * v1 * w1 + u2 * v2 * (w1 + w2) + u2 * (v1 + v2) * w1 := by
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

-- ug_n: upper-triangular x general -> general (op=10)
def ugTarget (n a b c : Nat) : DualF2 :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Bool) : Bool :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let hit := (i ≤ j') && (symPack i j' n == a) && (j' * n + k == b)
      loop j' (xor acc hit)
  boolToEps (loop n false)

-- us_n: upper-triangular x symmetric -> general (op=7)
def usTarget (n a b c : Nat) : DualF2 :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Bool) : Bool :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let hit := (i ≤ j') && (symPack i j' n == a) && (symPack j' k n == b)
      loop j' (xor acc hit)
  boolToEps (loop n false)

-- ul_n: upper-triangular x lower-triangular -> general (op=8)
def ulTarget (n a b c : Nat) : DualF2 :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Bool) : Bool :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let hit := (i ≤ j') && (k ≤ j') && (symPack i j' n == a) && (symPack j' k n == b)
      loop j' (xor acc hit)
  boolToEps (loop n false)

-- ut_n: Up(U U^T) for upper-triangular U (op=12)
def utTarget (n a b c : Nat) : DualF2 :=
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
                  let hit := (i' ≤ j') && (k' ≤ j') && (symPack i' j' n == a) && (symPack k' j' n == b)
                  loopJ j' (xor accJ hit)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  boolToEps (loopI n false)

-- uu_n: upper-triangular x upper-triangular -> upper-triangular (op=9)
def uuTarget (n a b c : Nat) : DualF2 :=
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
                  let hit := (i' ≤ j') && (j' ≤ k') && (symPack i' j' n == a) && (symPack j' k' n == b)
                  loopJ j' (xor accJ hit)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  boolToEps (loopI n false)

-- sg_n: symmetric x general -> general (op=5)
def sgTarget (n a b c : Nat) : DualF2 :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Bool) : Bool :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let hit := (symPack i j' n == a) && (j' * n + k == b)
      loop j' (xor acc hit)
  boolToEps (loop n false)

-- sk_n: symmetric x skew-symmetric -> general (op=6)
def skTarget (n a b c : Nat) : DualF2 :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Bool) : Bool :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let hit := (j' != k) && (symPack i j' n == a) && (skewPack j' k n == b)
      loop j' (xor acc hit)
  boolToEps (loop n false)

-- kt_n: Up(K K^T) for skew-symmetric K (op=13)
def ktTarget (n a b c : Nat) : DualF2 :=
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
                  let hit := (i' != j') && (k' != j') && (skewPack i' j' n == a) && (skewPack k' j' n == b)
                  loopJ j' (xor accJ hit)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  boolToEps (loopI n false)

-- ss_n (= ww_n = sw_n in char 2): symmetric x symmetric -> general (op=0, 14, 15)
def ssTarget (n a b c : Nat) : DualF2 :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : Bool) : Bool :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let hit := (symPack i j' n == a) && (symPack j' k n == b)
      loop j' (xor acc hit)
  boolToEps (loop n false)

-- st_n (= wt_n in char 2): Up(S S^T) for symmetric S (op=1, 19)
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
                  let hit := (symPack i' j' n == a) && (symPack k' j' n == b)
                  loopJ j' (xor accJ hit)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  boolToEps (loopI n false)

-- uk_n: upper-triangular x skew-symmetric -> general (op=3)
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

-- kk_n: skew-symmetric x skew-symmetric -> general (op=4)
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
-- Section 4: Verbatim Wave-3 Championship F_2[eps]/(eps^2) Border-Rank Witnesses
-- ============================================================================

def ug3_f2eps : List DualTerm := [
  ⟨0x20, 0x0, 0x0, 0x40, 0x4b, 0x2⟩,
  ⟨0x1, 0x7, 0x100, 0x190, 0x6, 0x4b⟩,
  ⟨0x2, 0x0, 0x30, 0x194, 0x0, 0x5⟩,
  ⟨0x21, 0x20, 0x100, 0x112, 0x2, 0x121⟩,
  ⟨0x20, 0x25, 0x180, 0x112, 0x2, 0x0⟩,
  ⟨0x39, 0x2b, 0x100, 0x95, 0x1, 0x168⟩,
  ⟨0x30, 0x0, 0x0, 0x1f8, 0x10, 0x0⟩,
  ⟨0x8, 0x0, 0x168, 0x0, 0x0, 0x18⟩,
  ⟨0x1, 0x1, 0x100, 0x194, 0x5, 0x3⟩,
  ⟨0x38, 0x8, 0x78, 0x69, 0x1, 0x148⟩,
  ⟨0x2, 0x0, 0x0, 0x110, 0x6, 0x0⟩,
  ⟨0x0, 0x8, 0x120, 0x168, 0x28, 0x28⟩,
  ⟨0x38, 0x2c, 0x40, 0x1c1, 0x1, 0x150⟩,
  ⟨0x20, 0x0, 0x80, 0x40, 0x2, 0x92⟩,
  ⟨0x38, 0x32, 0x138, 0x13d, 0x1, 0x159⟩
]
theorem ug3_border_len : ug3_f2eps.length = 15 := rfl
theorem ug3_border_c0 : checkSlice ug3_f2eps (ugTarget 3) 6 9 0 = true := by decide
theorem ug3_border_c1 : checkSlice ug3_f2eps (ugTarget 3) 6 9 1 = true := by decide
theorem ug3_border_c2 : checkSlice ug3_f2eps (ugTarget 3) 6 9 2 = true := by decide
theorem ug3_border_c3 : checkSlice ug3_f2eps (ugTarget 3) 6 9 3 = true := by decide
theorem ug3_border_c4 : checkSlice ug3_f2eps (ugTarget 3) 6 9 4 = true := by decide
theorem ug3_border_c5 : checkSlice ug3_f2eps (ugTarget 3) 6 9 5 = true := by decide
theorem ug3_border_c6 : checkSlice ug3_f2eps (ugTarget 3) 6 9 6 = true := by decide
theorem ug3_border_c7 : checkSlice ug3_f2eps (ugTarget 3) 6 9 7 = true := by decide
theorem ug3_border_c8 : checkSlice ug3_f2eps (ugTarget 3) 6 9 8 = true := by decide
theorem ug3_border_ok : checkAll ug3_f2eps (ugTarget 3) 6 9 9 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ug3_border_c0, ug3_border_c1, ug3_border_c2, ug3_border_c3, ug3_border_c4, ug3_border_c5, ug3_border_c6, ug3_border_c7, ug3_border_c8]
  rfl

def ul3_f2eps : List DualTerm := [
  ⟨0x8, 0x28, 0x4, 0x8, 0x18, 0x8⟩,
  ⟨0x2, 0x0, 0x0, 0x18, 0x2, 0x0⟩,
  ⟨0x6, 0xb, 0x10, 0x37, 0x1, 0xfa⟩,
  ⟨0x0, 0x1, 0x11, 0x0, 0x1, 0x0⟩,
  ⟨0x20, 0xa, 0x30, 0x16, 0x11, 0x48⟩,
  ⟨0x28, 0x3a, 0x4, 0x0, 0x10, 0x68⟩,
  ⟨0x20, 0x3a, 0x34, 0x6, 0x10, 0x30⟩,
  ⟨0x4, 0x14, 0x20, 0x15, 0x1, 0x15d⟩,
  ⟨0x0, 0x30, 0x20, 0x6, 0x30, 0x28⟩,
  ⟨0x8, 0x10, 0x4, 0xa, 0x8, 0x78⟩,
  ⟨0x26, 0x20, 0x10, 0x35, 0x1, 0xf8⟩,
  ⟨0x24, 0x1e, 0x20, 0x13, 0x1, 0x159⟩
]
theorem ul3_border_len : ul3_f2eps.length = 12 := rfl
theorem ul3_border_c0 : checkSlice ul3_f2eps (ulTarget 3) 6 6 0 = true := by decide
theorem ul3_border_c1 : checkSlice ul3_f2eps (ulTarget 3) 6 6 1 = true := by decide
theorem ul3_border_c2 : checkSlice ul3_f2eps (ulTarget 3) 6 6 2 = true := by decide
theorem ul3_border_c3 : checkSlice ul3_f2eps (ulTarget 3) 6 6 3 = true := by decide
theorem ul3_border_c4 : checkSlice ul3_f2eps (ulTarget 3) 6 6 4 = true := by decide
theorem ul3_border_c5 : checkSlice ul3_f2eps (ulTarget 3) 6 6 5 = true := by decide
theorem ul3_border_c6 : checkSlice ul3_f2eps (ulTarget 3) 6 6 6 = true := by decide
theorem ul3_border_c7 : checkSlice ul3_f2eps (ulTarget 3) 6 6 7 = true := by decide
theorem ul3_border_c8 : checkSlice ul3_f2eps (ulTarget 3) 6 6 8 = true := by decide
theorem ul3_border_ok : checkAll ul3_f2eps (ulTarget 3) 6 6 9 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ul3_border_c0, ul3_border_c1, ul3_border_c2, ul3_border_c3, ul3_border_c4, ul3_border_c5, ul3_border_c6, ul3_border_c7, ul3_border_c8]
  rfl

def us3_f2eps : List DualTerm := [
  ⟨0x20, 0x1e, 0x10, 0x14, 0x5, 0xd8⟩,
  ⟨0x8, 0x36, 0xa, 0x34, 0x3, 0x10⟩,
  ⟨0x20, 0x15, 0x4, 0x20, 0x5, 0x0⟩,
  ⟨0x8, 0x0, 0x12, 0x1d, 0x3, 0x1a⟩,
  ⟨0x0, 0x1, 0x1d, 0x0, 0x1, 0x0⟩,
  ⟨0x20, 0x20, 0x20, 0x34, 0x5, 0x16d⟩,
  ⟨0x34, 0x1, 0x2e, 0x0, 0x0, 0x1⟩,
  ⟨0x30, 0x0, 0x0, 0x30, 0x24, 0x0⟩,
  ⟨0x3f, 0x0, 0x0, 0x1a, 0x2, 0x0⟩,
  ⟨0x20, 0x14, 0x34, 0x20, 0x5, 0x48⟩,
  ⟨0x8, 0x3, 0x18, 0x29, 0x3, 0x2⟩,
  ⟨0x0, 0x30, 0x14, 0x0, 0x9, 0x24⟩,
  ⟨0x0, 0x38, 0x10, 0x0, 0x3f, 0x0⟩
]
theorem us3_border_len : us3_f2eps.length = 13 := rfl
theorem us3_border_c0 : checkSlice us3_f2eps (usTarget 3) 6 6 0 = true := by decide
theorem us3_border_c1 : checkSlice us3_f2eps (usTarget 3) 6 6 1 = true := by decide
theorem us3_border_c2 : checkSlice us3_f2eps (usTarget 3) 6 6 2 = true := by decide
theorem us3_border_c3 : checkSlice us3_f2eps (usTarget 3) 6 6 3 = true := by decide
theorem us3_border_c4 : checkSlice us3_f2eps (usTarget 3) 6 6 4 = true := by decide
theorem us3_border_c5 : checkSlice us3_f2eps (usTarget 3) 6 6 5 = true := by decide
theorem us3_border_c6 : checkSlice us3_f2eps (usTarget 3) 6 6 6 = true := by decide
theorem us3_border_c7 : checkSlice us3_f2eps (usTarget 3) 6 6 7 = true := by decide
theorem us3_border_c8 : checkSlice us3_f2eps (usTarget 3) 6 6 8 = true := by decide
theorem us3_border_ok : checkAll us3_f2eps (usTarget 3) 6 6 9 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [us3_border_c0, us3_border_c1, us3_border_c2, us3_border_c3, us3_border_c4, us3_border_c5, us3_border_c6, us3_border_c7, us3_border_c8]
  rfl

def ut3_f2eps : List DualTerm := [
  ⟨0x10, 0x0, 0x10, 0x10, 0x1, 0x3f⟩,
  ⟨0x5, 0x7, 0x20, 0x3e, 0x1, 0x0⟩,
  ⟨0x6, 0x0, 0x30, 0xa, 0x1, 0x35⟩,
  ⟨0x8, 0xe, 0x8, 0x18, 0x0, 0x8⟩,
  ⟨0x16, 0x0, 0x30, 0x0, 0x1, 0x36⟩,
  ⟨0x14, 0x30, 0x20, 0x0, 0x20, 0x35⟩,
  ⟨0x1, 0x6, 0x20, 0x1f, 0x1, 0x0⟩,
  ⟨0x0, 0x2, 0x38, 0x0, 0x3, 0x20⟩,
  ⟨0x14, 0x0, 0x20, 0x0, 0x21, 0x33⟩
]
theorem ut3_border_len : ut3_f2eps.length = 9 := rfl
theorem ut3_border_c0 : checkSlice ut3_f2eps (utTarget 3) 6 6 0 = true := by decide
theorem ut3_border_c1 : checkSlice ut3_f2eps (utTarget 3) 6 6 1 = true := by decide
theorem ut3_border_c2 : checkSlice ut3_f2eps (utTarget 3) 6 6 2 = true := by decide
theorem ut3_border_c3 : checkSlice ut3_f2eps (utTarget 3) 6 6 3 = true := by decide
theorem ut3_border_c4 : checkSlice ut3_f2eps (utTarget 3) 6 6 4 = true := by decide
theorem ut3_border_c5 : checkSlice ut3_f2eps (utTarget 3) 6 6 5 = true := by decide
theorem ut3_border_ok : checkAll ut3_f2eps (utTarget 3) 6 6 6 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ut3_border_c0, ut3_border_c1, ut3_border_c2, ut3_border_c3, ut3_border_c4, ut3_border_c5]
  rfl

def uu3_f2eps : List DualTerm := [
  ⟨0x34, 0x14, 0x20, 0x1f, 0x0, 0x4⟩,
  ⟨0x20, 0x4, 0x0, 0x20, 0x24, 0x0⟩,
  ⟨0x8, 0x0, 0x8, 0x0, 0x2, 0x1a⟩,
  ⟨0x1, 0x0, 0x10, 0x1b, 0x6, 0x7⟩,
  ⟨0x10, 0x0, 0x20, 0x0, 0x0, 0x14⟩,
  ⟨0x8, 0x3, 0x18, 0x0, 0x2, 0x12⟩,
  ⟨0x0, 0x1, 0x11, 0x0, 0x3, 0x5⟩,
  ⟨0x1, 0x3, 0x10, 0x1f, 0x4, 0x2⟩,
  ⟨0x9, 0x2, 0x10, 0x0, 0x2, 0x2⟩
]
theorem uu3_border_len : uu3_f2eps.length = 9 := rfl
theorem uu3_border_c0 : checkSlice uu3_f2eps (uuTarget 3) 6 6 0 = true := by decide
theorem uu3_border_c1 : checkSlice uu3_f2eps (uuTarget 3) 6 6 1 = true := by decide
theorem uu3_border_c2 : checkSlice uu3_f2eps (uuTarget 3) 6 6 2 = true := by decide
theorem uu3_border_c3 : checkSlice uu3_f2eps (uuTarget 3) 6 6 3 = true := by decide
theorem uu3_border_c4 : checkSlice uu3_f2eps (uuTarget 3) 6 6 4 = true := by decide
theorem uu3_border_c5 : checkSlice uu3_f2eps (uuTarget 3) 6 6 5 = true := by decide
theorem uu3_border_ok : checkAll uu3_f2eps (uuTarget 3) 6 6 6 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [uu3_border_c0, uu3_border_c1, uu3_border_c2, uu3_border_c3, uu3_border_c4, uu3_border_c5]
  rfl

def kt3_f2eps : List DualTerm := [
  ⟨0x1, 0x4, 0x4, 0x0, 0x28, 0x1f⟩,
  ⟨0x2, 0x0, 0x4, 0x2, 0x21, 0x0⟩,
  ⟨0x1, 0x0, 0x6, 0x4, 0x0, 0x10⟩,
  ⟨0x1, 0x0, 0x4, 0x5, 0x9, 0x0⟩,
  ⟨0x3, 0x0, 0x4, 0x0, 0x21, 0x2⟩
]
theorem kt3_border_len : kt3_f2eps.length = 5 := rfl
theorem kt3_border_c0 : checkSlice kt3_f2eps (ktTarget 3) 3 3 0 = true := by decide
theorem kt3_border_c1 : checkSlice kt3_f2eps (ktTarget 3) 3 3 1 = true := by decide
theorem kt3_border_c2 : checkSlice kt3_f2eps (ktTarget 3) 3 3 2 = true := by decide
theorem kt3_border_c3 : checkSlice kt3_f2eps (ktTarget 3) 3 3 3 = true := by decide
theorem kt3_border_c4 : checkSlice kt3_f2eps (ktTarget 3) 3 3 4 = true := by decide
theorem kt3_border_c5 : checkSlice kt3_f2eps (ktTarget 3) 3 3 5 = true := by decide
theorem kt3_border_ok : checkAll kt3_f2eps (ktTarget 3) 3 3 6 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [kt3_border_c0, kt3_border_c1, kt3_border_c2, kt3_border_c3, kt3_border_c4, kt3_border_c5]
  rfl

def sk3_f2eps : List DualTerm := [
  ⟨0xb, 0x1f, 0x1, 0x5, 0x80, 0xa⟩,
  ⟨0x12, 0x5, 0x2, 0x0, 0x44, 0xd7⟩,
  ⟨0x14, 0x0, 0x4, 0x0, 0x0, 0x82⟩,
  ⟨0x8, 0x14, 0x4, 0x1, 0x80, 0x22⟩,
  ⟨0x2, 0x33, 0x2, 0x2, 0xd3, 0x1b6⟩,
  ⟨0x3, 0x2a, 0x1, 0x5, 0x80, 0x88⟩,
  ⟨0x2, 0x25, 0x2, 0x1, 0x93, 0x4⟩,
  ⟨0x12, 0x0, 0x2, 0x4, 0x4, 0x145⟩,
  ⟨0x10, 0x0, 0x2, 0x5, 0x196, 0x1b6⟩,
  ⟨0x8, 0x38, 0x5, 0x1, 0x80, 0x2⟩,
  ⟨0x10, 0x4, 0x2, 0x3, 0x1d6, 0x129⟩
]
theorem sk3_border_len : sk3_f2eps.length = 11 := rfl
theorem sk3_border_c0 : checkSlice sk3_f2eps (skTarget 3) 6 3 0 = true := by decide
theorem sk3_border_c1 : checkSlice sk3_f2eps (skTarget 3) 6 3 1 = true := by decide
theorem sk3_border_c2 : checkSlice sk3_f2eps (skTarget 3) 6 3 2 = true := by decide
theorem sk3_border_c3 : checkSlice sk3_f2eps (skTarget 3) 6 3 3 = true := by decide
theorem sk3_border_c4 : checkSlice sk3_f2eps (skTarget 3) 6 3 4 = true := by decide
theorem sk3_border_c5 : checkSlice sk3_f2eps (skTarget 3) 6 3 5 = true := by decide
theorem sk3_border_c6 : checkSlice sk3_f2eps (skTarget 3) 6 3 6 = true := by decide
theorem sk3_border_c7 : checkSlice sk3_f2eps (skTarget 3) 6 3 7 = true := by decide
theorem sk3_border_c8 : checkSlice sk3_f2eps (skTarget 3) 6 3 8 = true := by decide
theorem sk3_border_ok : checkAll sk3_f2eps (skTarget 3) 6 3 9 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [sk3_border_c0, sk3_border_c1, sk3_border_c2, sk3_border_c3, sk3_border_c4, sk3_border_c5, sk3_border_c6, sk3_border_c7, sk3_border_c8]
  rfl

def wt3_f2eps : List DualTerm := [
  ⟨0xa, 0x0, 0x0, 0x18, 0x8, 0x0⟩,
  ⟨0x7, 0x2, 0x20, 0x14, 0x20, 0x28⟩,
  ⟨0x7, 0x36, 0x20, 0x30, 0x20, 0x2f⟩,
  ⟨0x3, 0x7, 0x30, 0x1e, 0x33, 0x2d⟩,
  ⟨0x3, 0x14, 0x30, 0x3a, 0x30, 0xa⟩,
  ⟨0x0, 0x1a, 0x10, 0x0, 0x18, 0x0⟩,
  ⟨0x3, 0x3, 0x30, 0xc, 0x3, 0x0⟩,
  ⟨0x2, 0x0, 0xa, 0x0, 0x0, 0xa⟩,
  ⟨0x1, 0x0, 0x14, 0x18, 0x1, 0x14⟩,
  ⟨0x1, 0x5, 0x14, 0xf, 0x1, 0x0⟩
]
theorem wt3_border_len : wt3_f2eps.length = 10 := rfl
theorem wt3_border_c0 : checkSlice wt3_f2eps (stTarget 3) 6 6 0 = true := by decide
theorem wt3_border_c1 : checkSlice wt3_f2eps (stTarget 3) 6 6 1 = true := by decide
theorem wt3_border_c2 : checkSlice wt3_f2eps (stTarget 3) 6 6 2 = true := by decide
theorem wt3_border_c3 : checkSlice wt3_f2eps (stTarget 3) 6 6 3 = true := by decide
theorem wt3_border_c4 : checkSlice wt3_f2eps (stTarget 3) 6 6 4 = true := by decide
theorem wt3_border_c5 : checkSlice wt3_f2eps (stTarget 3) 6 6 5 = true := by decide
theorem wt3_border_ok : checkAll wt3_f2eps (stTarget 3) 6 6 6 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [wt3_border_c0, wt3_border_c1, wt3_border_c2, wt3_border_c3, wt3_border_c4, wt3_border_c5]
  rfl

def ww3_f2eps : List DualTerm := [
  ⟨0x4, 0x0, 0x34, 0x0, 0x0, 0x124⟩,
  ⟨0x5, 0x23, 0x6, 0x38, 0x48, 0x1a8⟩,
  ⟨0x36, 0x0, 0x0, 0x14, 0x26, 0x60⟩,
  ⟨0x12, 0x0, 0x18, 0x0, 0x0, 0x90⟩,
  ⟨0x5, 0x34, 0x6, 0x3d, 0x48, 0x1a3⟩,
  ⟨0x6, 0x1d, 0x2, 0x0, 0x8, 0xd3⟩,
  ⟨0x24, 0x0, 0x30, 0x0, 0x0, 0x120⟩,
  ⟨0x2, 0x0, 0x1a, 0x0, 0x0, 0x92⟩,
  ⟨0x33, 0x0, 0x4, 0x2, 0x0, 0x46⟩,
  ⟨0x30, 0x2c, 0x10, 0x22, 0x20, 0xc8⟩,
  ⟨0x0, 0x18, 0x8, 0x0, 0x10, 0x0⟩,
  ⟨0x6, 0x6, 0x2, 0x5, 0x8, 0x10⟩,
  ⟨0x30, 0x2, 0x10, 0x6, 0x20, 0x16e⟩,
  ⟨0x0, 0x1, 0x7, 0x0, 0x49, 0x0⟩
]
theorem ww3_border_len : ww3_f2eps.length = 14 := rfl
theorem ww3_border_c0 : checkSlice ww3_f2eps (ssTarget 3) 6 6 0 = true := by decide
theorem ww3_border_c1 : checkSlice ww3_f2eps (ssTarget 3) 6 6 1 = true := by decide
theorem ww3_border_c2 : checkSlice ww3_f2eps (ssTarget 3) 6 6 2 = true := by decide
theorem ww3_border_c3 : checkSlice ww3_f2eps (ssTarget 3) 6 6 3 = true := by decide
theorem ww3_border_c4 : checkSlice ww3_f2eps (ssTarget 3) 6 6 4 = true := by decide
theorem ww3_border_c5 : checkSlice ww3_f2eps (ssTarget 3) 6 6 5 = true := by decide
theorem ww3_border_c6 : checkSlice ww3_f2eps (ssTarget 3) 6 6 6 = true := by decide
theorem ww3_border_c7 : checkSlice ww3_f2eps (ssTarget 3) 6 6 7 = true := by decide
theorem ww3_border_c8 : checkSlice ww3_f2eps (ssTarget 3) 6 6 8 = true := by decide
theorem ww3_border_ok : checkAll ww3_f2eps (ssTarget 3) 6 6 9 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ww3_border_c0, ww3_border_c1, ww3_border_c2, ww3_border_c3, ww3_border_c4, ww3_border_c5, ww3_border_c6, ww3_border_c7, ww3_border_c8]
  rfl

def sw3_f2eps : List DualTerm := [
  ⟨0x30, 0x0, 0x0, 0x24, 0x187, 0x0⟩,
  ⟨0x10, 0x0, 0x0, 0x2e, 0x90, 0x0⟩,
  ⟨0x3, 0x0, 0x17, 0x0, 0x1b, 0x1a⟩,
  ⟨0x0, 0x1d, 0x12, 0x0, 0x18, 0x1b⟩,
  ⟨0x24, 0x0, 0x0, 0x30, 0x168, 0x0⟩,
  ⟨0x14, 0x0, 0x0, 0x36, 0xd8, 0x0⟩,
  ⟨0x34, 0x0, 0x0, 0x34, 0x1ef, 0x0⟩,
  ⟨0x33, 0x33, 0x10, 0x4, 0x28, 0x2f⟩,
  ⟨0x0, 0x2, 0x1d, 0x0, 0x12, 0x0⟩,
  ⟨0x5, 0x0, 0x0, 0x14, 0x2d, 0x0⟩,
  ⟨0x33, 0x2e, 0x10, 0x10, 0x28, 0x0⟩,
  ⟨0x1a, 0x0, 0x1a, 0x0, 0x0, 0x10⟩,
  ⟨0x3, 0x5, 0x17, 0x12, 0x1b, 0x0⟩,
  ⟨0x4, 0x0, 0x0, 0x33, 0x5b, 0x0⟩
]
theorem sw3_border_len : sw3_f2eps.length = 14 := rfl
theorem sw3_border_c0 : checkSlice sw3_f2eps (ssTarget 3) 6 6 0 = true := by decide
theorem sw3_border_c1 : checkSlice sw3_f2eps (ssTarget 3) 6 6 1 = true := by decide
theorem sw3_border_c2 : checkSlice sw3_f2eps (ssTarget 3) 6 6 2 = true := by decide
theorem sw3_border_c3 : checkSlice sw3_f2eps (ssTarget 3) 6 6 3 = true := by decide
theorem sw3_border_c4 : checkSlice sw3_f2eps (ssTarget 3) 6 6 4 = true := by decide
theorem sw3_border_c5 : checkSlice sw3_f2eps (ssTarget 3) 6 6 5 = true := by decide
theorem sw3_border_c6 : checkSlice sw3_f2eps (ssTarget 3) 6 6 6 = true := by decide
theorem sw3_border_c7 : checkSlice sw3_f2eps (ssTarget 3) 6 6 7 = true := by decide
theorem sw3_border_c8 : checkSlice sw3_f2eps (ssTarget 3) 6 6 8 = true := by decide
theorem sw3_border_ok : checkAll sw3_f2eps (ssTarget 3) 6 6 9 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [sw3_border_c0, sw3_border_c1, sw3_border_c2, sw3_border_c3, sw3_border_c4, sw3_border_c5, sw3_border_c6, sw3_border_c7, sw3_border_c8]
  rfl

def sg3_f2eps : List DualTerm := [
  ⟨0x1, 0x0, 0x4, 0x0, 0x0, 0x4⟩,
  ⟨0x4, 0x10, 0x100, 0x186, 0x100, 0x0⟩,
  ⟨0x2, 0x0, 0x32, 0x0, 0x20, 0x2c⟩,
  ⟨0x2, 0x3f, 0x8, 0x1a0, 0x8, 0x1d4⟩,
  ⟨0x2, 0x25, 0x8, 0x1c1, 0x8, 0x195⟩,
  ⟨0x4, 0x0, 0x182, 0x0, 0x0, 0x82⟩,
  ⟨0x0, 0x36, 0x40, 0x8, 0x40, 0x0⟩,
  ⟨0x4, 0x0, 0x0, 0x41, 0x41, 0x0⟩,
  ⟨0x4, 0x24, 0x100, 0x182, 0x100, 0x186⟩,
  ⟨0x7, 0x0, 0x2, 0x0, 0x0, 0x2⟩,
  ⟨0x1a, 0x0, 0x0, 0x10, 0x10, 0x0⟩,
  ⟨0x5, 0x0, 0x0, 0x1, 0x1, 0x0⟩,
  ⟨0x34, 0x0, 0x0, 0x80, 0x80, 0x0⟩,
  ⟨0x2, 0x0, 0x12, 0x3, 0x20, 0x3e⟩,
  ⟨0x10, 0x0, 0x120, 0x1b8, 0x0, 0x1b0⟩,
  ⟨0x12, 0x0, 0x48, 0x0, 0x0, 0x48⟩,
  ⟨0x0, 0x10, 0x1b0, 0x0, 0x90, 0x1b0⟩,
  ⟨0x2, 0x18, 0x20, 0x27, 0x20, 0x0⟩
]
theorem sg3_border_len : sg3_f2eps.length = 18 := rfl
theorem sg3_border_c0 : checkSlice sg3_f2eps (sgTarget 3) 6 9 0 = true := by decide
theorem sg3_border_c1 : checkSlice sg3_f2eps (sgTarget 3) 6 9 1 = true := by decide
theorem sg3_border_c2 : checkSlice sg3_f2eps (sgTarget 3) 6 9 2 = true := by decide
theorem sg3_border_c3 : checkSlice sg3_f2eps (sgTarget 3) 6 9 3 = true := by decide
theorem sg3_border_c4 : checkSlice sg3_f2eps (sgTarget 3) 6 9 4 = true := by decide
theorem sg3_border_c5 : checkSlice sg3_f2eps (sgTarget 3) 6 9 5 = true := by decide
theorem sg3_border_c6 : checkSlice sg3_f2eps (sgTarget 3) 6 9 6 = true := by decide
theorem sg3_border_c7 : checkSlice sg3_f2eps (sgTarget 3) 6 9 7 = true := by decide
theorem sg3_border_c8 : checkSlice sg3_f2eps (sgTarget 3) 6 9 8 = true := by decide
theorem sg3_border_ok : checkAll sg3_f2eps (sgTarget 3) 6 9 9 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [sg3_border_c0, sg3_border_c1, sg3_border_c2, sg3_border_c3, sg3_border_c4, sg3_border_c5, sg3_border_c6, sg3_border_c7, sg3_border_c8]
  rfl

def ss4_f2eps : List DualTerm := [
  ⟨0x22, 0x133, 0x2, 0x32, 0x250, 0xdeb1⟩,
  ⟨0x10, 0x0, 0x0, 0x30, 0x20, 0x0⟩,
  ⟨0x8, 0x0, 0x8, 0x145, 0x8, 0x7b4c⟩,
  ⟨0x100, 0xa6, 0x100, 0x20, 0x800, 0x32af⟩,
  ⟨0x20, 0xf0, 0x2, 0x1e6, 0x40, 0x4fe0⟩,
  ⟨0x4, 0x46, 0x4, 0x1ac, 0x4, 0x1571⟩,
  ⟨0x30, 0x140, 0x20, 0x0, 0x6000, 0x60⟩,
  ⟨0x4, 0x1c7, 0x4, 0x1, 0x100, 0x104⟩,
  ⟨0x80, 0xa0, 0xa2, 0x1a6, 0x0, 0x400⟩,
  ⟨0x0, 0x6, 0x20, 0x0, 0x6, 0x0⟩,
  ⟨0x20, 0x15d, 0x2, 0x2, 0x242, 0x7664⟩,
  ⟨0x22, 0xbe, 0x2, 0x0, 0x52, 0xe077⟩,
  ⟨0x100, 0x34a, 0x100, 0x280, 0x4000, 0xc84b⟩,
  ⟨0x30, 0x0, 0x20, 0x0, 0x6000, 0x0⟩,
  ⟨0x4, 0x4b, 0x4, 0x0, 0x104, 0x1978⟩,
  ⟨0x8, 0x5, 0x8, 0x20b, 0x1008, 0x42c9⟩,
  ⟨0x2, 0x3d, 0x2, 0x7f, 0x10, 0x2204⟩,
  ⟨0x40, 0x2f0, 0x40, 0x21, 0x2000, 0x6048⟩,
  ⟨0x4a, 0x0, 0xa, 0x0, 0x0, 0x1090⟩,
  ⟨0x40, 0x80, 0x40, 0x35b, 0x80, 0xc0⟩,
  ⟨0x0, 0x22, 0x36, 0x0, 0x50, 0x0⟩,
  ⟨0x40, 0xba, 0x40, 0x51, 0x2080, 0xe868⟩,
  ⟨0x2, 0x1e8, 0x2, 0x70, 0x212, 0x2eeb⟩,
  ⟨0x0, 0x108, 0x42, 0x0, 0x208a, 0x642⟩,
  ⟨0x1, 0x0, 0x1, 0x0, 0x0, 0x1⟩,
  ⟨0x100, 0x4a, 0x100, 0x32c, 0x4800, 0x76e4⟩,
  ⟨0xc, 0x0, 0x0, 0x10c, 0x80c, 0x0⟩,
  ⟨0x8, 0x347, 0x8, 0x204, 0x1000, 0xe810⟩,
  ⟨0xa0, 0x0, 0x0, 0x22, 0x600, 0x400⟩,
  ⟨0x0, 0x102, 0x42, 0x0, 0x228a, 0x228a⟩,
  ⟨0x200, 0x0, 0x0, 0x200, 0x8000, 0x0⟩,
  ⟨0x60, 0x0, 0x140, 0x0, 0x0, 0x8c0⟩,
  ⟨0x0, 0x108, 0xc, 0x0, 0x5900, 0x0⟩
]
theorem ss4_border_len : ss4_f2eps.length = 33 := rfl
theorem ss4_border_c0 : checkSlice ss4_f2eps (ssTarget 4) 10 10 0 = true := by decide
theorem ss4_border_c1 : checkSlice ss4_f2eps (ssTarget 4) 10 10 1 = true := by decide
theorem ss4_border_c2 : checkSlice ss4_f2eps (ssTarget 4) 10 10 2 = true := by decide
theorem ss4_border_c3 : checkSlice ss4_f2eps (ssTarget 4) 10 10 3 = true := by decide
theorem ss4_border_c4 : checkSlice ss4_f2eps (ssTarget 4) 10 10 4 = true := by decide
theorem ss4_border_c5 : checkSlice ss4_f2eps (ssTarget 4) 10 10 5 = true := by decide
theorem ss4_border_c6 : checkSlice ss4_f2eps (ssTarget 4) 10 10 6 = true := by decide
theorem ss4_border_c7 : checkSlice ss4_f2eps (ssTarget 4) 10 10 7 = true := by decide
theorem ss4_border_c8 : checkSlice ss4_f2eps (ssTarget 4) 10 10 8 = true := by decide
theorem ss4_border_c9 : checkSlice ss4_f2eps (ssTarget 4) 10 10 9 = true := by decide
theorem ss4_border_c10 : checkSlice ss4_f2eps (ssTarget 4) 10 10 10 = true := by decide
theorem ss4_border_c11 : checkSlice ss4_f2eps (ssTarget 4) 10 10 11 = true := by decide
theorem ss4_border_c12 : checkSlice ss4_f2eps (ssTarget 4) 10 10 12 = true := by decide
theorem ss4_border_c13 : checkSlice ss4_f2eps (ssTarget 4) 10 10 13 = true := by decide
theorem ss4_border_c14 : checkSlice ss4_f2eps (ssTarget 4) 10 10 14 = true := by decide
theorem ss4_border_c15 : checkSlice ss4_f2eps (ssTarget 4) 10 10 15 = true := by decide
theorem ss4_border_ok : checkAll ss4_f2eps (ssTarget 4) 10 10 16 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ss4_border_c0, ss4_border_c1, ss4_border_c2, ss4_border_c3, ss4_border_c4, ss4_border_c5, ss4_border_c6, ss4_border_c7, ss4_border_c8, ss4_border_c9, ss4_border_c10, ss4_border_c11, ss4_border_c12, ss4_border_c13, ss4_border_c14, ss4_border_c15]
  rfl

def kk4_f2eps : List DualTerm := [
  ⟨0x29, 0x29, 0x10, 0x28, 0x8421, 0xdda3⟩,
  ⟨0x0, 0x11, 0x17, 0x0, 0x1441, 0x0⟩,
  ⟨0x0, 0x10, 0x37, 0x0, 0xc471, 0x0⟩,
  ⟨0x0, 0x7, 0xd, 0x18, 0x2424, 0x2424⟩,
  ⟨0x6, 0x0, 0x2d, 0x11, 0x0, 0xc005⟩,
  ⟨0x31, 0x0, 0x0, 0x16, 0xd020, 0x0⟩,
  ⟨0x8, 0x13, 0x31, 0x36, 0x8421, 0xf61e⟩,
  ⟨0x18, 0x0, 0x0, 0x33, 0x411, 0x0⟩,
  ⟨0x23, 0x7, 0x4, 0x30, 0x8421, 0xba81⟩,
  ⟨0x25, 0x22, 0x0, 0x1c, 0xc003, 0x7a82⟩,
  ⟨0x9, 0x0, 0x11, 0x11, 0x0, 0x638c⟩,
  ⟨0x2, 0x2f, 0x25, 0x3, 0x8421, 0x76a2⟩,
  ⟨0x0, 0x2c, 0x38, 0x0, 0x4420, 0x0⟩,
  ⟨0x21, 0xe, 0x14, 0x26, 0x8421, 0x8ba0⟩,
  ⟨0x0, 0xb, 0x1, 0x0, 0x222d, 0x0⟩,
  ⟨0xa, 0x2b, 0x21, 0x3f, 0x8421, 0x768f⟩,
  ⟨0x0, 0x3a, 0x22, 0x0, 0x4401, 0x0⟩,
  ⟨0x1, 0x0, 0x0, 0x15, 0xb5c4, 0x0⟩,
  ⟨0x1f, 0x0, 0x0, 0xb, 0x4000, 0x0⟩,
  ⟨0x0, 0x27, 0xc, 0x0, 0x2002, 0x0⟩
]
theorem kk4_border_len : kk4_f2eps.length = 20 := rfl
theorem kk4_border_c0 : checkSlice kk4_f2eps (kkTarget 4) 6 6 0 = true := by decide
theorem kk4_border_c1 : checkSlice kk4_f2eps (kkTarget 4) 6 6 1 = true := by decide
theorem kk4_border_c2 : checkSlice kk4_f2eps (kkTarget 4) 6 6 2 = true := by decide
theorem kk4_border_c3 : checkSlice kk4_f2eps (kkTarget 4) 6 6 3 = true := by decide
theorem kk4_border_c4 : checkSlice kk4_f2eps (kkTarget 4) 6 6 4 = true := by decide
theorem kk4_border_c5 : checkSlice kk4_f2eps (kkTarget 4) 6 6 5 = true := by decide
theorem kk4_border_c6 : checkSlice kk4_f2eps (kkTarget 4) 6 6 6 = true := by decide
theorem kk4_border_c7 : checkSlice kk4_f2eps (kkTarget 4) 6 6 7 = true := by decide
theorem kk4_border_c8 : checkSlice kk4_f2eps (kkTarget 4) 6 6 8 = true := by decide
theorem kk4_border_c9 : checkSlice kk4_f2eps (kkTarget 4) 6 6 9 = true := by decide
theorem kk4_border_c10 : checkSlice kk4_f2eps (kkTarget 4) 6 6 10 = true := by decide
theorem kk4_border_c11 : checkSlice kk4_f2eps (kkTarget 4) 6 6 11 = true := by decide
theorem kk4_border_c12 : checkSlice kk4_f2eps (kkTarget 4) 6 6 12 = true := by decide
theorem kk4_border_c13 : checkSlice kk4_f2eps (kkTarget 4) 6 6 13 = true := by decide
theorem kk4_border_c14 : checkSlice kk4_f2eps (kkTarget 4) 6 6 14 = true := by decide
theorem kk4_border_c15 : checkSlice kk4_f2eps (kkTarget 4) 6 6 15 = true := by decide
theorem kk4_border_ok : checkAll kk4_f2eps (kkTarget 4) 6 6 16 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [kk4_border_c0, kk4_border_c1, kk4_border_c2, kk4_border_c3, kk4_border_c4, kk4_border_c5, kk4_border_c6, kk4_border_c7, kk4_border_c8, kk4_border_c9, kk4_border_c10, kk4_border_c11, kk4_border_c12, kk4_border_c13, kk4_border_c14, kk4_border_c15]
  rfl

def uk4_f2eps : List DualTerm := [
  ⟨0x260, 0x2e0, 0x20, 0x0, 0x110, 0x6424⟩,
  ⟨0x240, 0x2c8, 0x20, 0x34, 0x118, 0x341f⟩,
  ⟨0x340, 0x1a, 0x30, 0x4, 0x330, 0x435e⟩,
  ⟨0xa0, 0x35d, 0x2, 0xc, 0x1, 0x4f1d⟩,
  ⟨0x10, 0xb3, 0x11, 0x1, 0x2, 0x1131⟩,
  ⟨0x140, 0x58, 0x34, 0x29, 0x8, 0x5150⟩,
  ⟨0xb0, 0x5, 0x8, 0x29, 0x2, 0x1164⟩,
  ⟨0x200, 0x183, 0x4, 0x9, 0x8, 0x4278⟩,
  ⟨0x80, 0x120, 0x20, 0xa, 0x220, 0x6f9c⟩,
  ⟨0x340, 0x39a, 0x24, 0x3d, 0x8, 0x5051⟩,
  ⟨0x140, 0x35a, 0x30, 0x4, 0x338, 0x133c⟩,
  ⟨0x280, 0x140, 0x20, 0x22, 0x330, 0x338⟩,
  ⟨0xa0, 0xa1, 0xa, 0x3, 0x5, 0x133⟩,
  ⟨0x10, 0x358, 0x9, 0x1e, 0x1, 0x116c⟩,
  ⟨0x1a0, 0x3fc, 0x20, 0x0, 0x8, 0x5657⟩,
  ⟨0xa0, 0x0, 0x22, 0x3, 0x4, 0x4e3c⟩,
  ⟨0x3e8, 0x0, 0x0, 0xf, 0x1, 0x0⟩,
  ⟨0x200, 0x250, 0x10, 0x2, 0x330, 0x6246⟩,
  ⟨0xa0, 0x308, 0x20, 0x0, 0x11c, 0x7ff5⟩,
  ⟨0xa0, 0xb3, 0x8, 0xa, 0x7, 0x1070⟩,
  ⟨0x10, 0x1eb, 0x10, 0x34, 0x2, 0x1280⟩,
  ⟨0x10, 0x2, 0x9, 0xc, 0x3, 0x4e⟩
]
theorem uk4_border_len : uk4_f2eps.length = 22 := rfl
theorem uk4_border_c0 : checkSlice uk4_f2eps (ukTarget 4) 10 6 0 = true := by decide
theorem uk4_border_c1 : checkSlice uk4_f2eps (ukTarget 4) 10 6 1 = true := by decide
theorem uk4_border_c2 : checkSlice uk4_f2eps (ukTarget 4) 10 6 2 = true := by decide
theorem uk4_border_c3 : checkSlice uk4_f2eps (ukTarget 4) 10 6 3 = true := by decide
theorem uk4_border_c4 : checkSlice uk4_f2eps (ukTarget 4) 10 6 4 = true := by decide
theorem uk4_border_c5 : checkSlice uk4_f2eps (ukTarget 4) 10 6 5 = true := by decide
theorem uk4_border_c6 : checkSlice uk4_f2eps (ukTarget 4) 10 6 6 = true := by decide
theorem uk4_border_c7 : checkSlice uk4_f2eps (ukTarget 4) 10 6 7 = true := by decide
theorem uk4_border_c8 : checkSlice uk4_f2eps (ukTarget 4) 10 6 8 = true := by decide
theorem uk4_border_c9 : checkSlice uk4_f2eps (ukTarget 4) 10 6 9 = true := by decide
theorem uk4_border_c10 : checkSlice uk4_f2eps (ukTarget 4) 10 6 10 = true := by decide
theorem uk4_border_c11 : checkSlice uk4_f2eps (ukTarget 4) 10 6 11 = true := by decide
theorem uk4_border_c12 : checkSlice uk4_f2eps (ukTarget 4) 10 6 12 = true := by decide
theorem uk4_border_c13 : checkSlice uk4_f2eps (ukTarget 4) 10 6 13 = true := by decide
theorem uk4_border_c14 : checkSlice uk4_f2eps (ukTarget 4) 10 6 14 = true := by decide
theorem uk4_border_c15 : checkSlice uk4_f2eps (ukTarget 4) 10 6 15 = true := by decide
theorem uk4_border_ok : checkAll uk4_f2eps (ukTarget 4) 10 6 16 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [uk4_border_c0, uk4_border_c1, uk4_border_c2, uk4_border_c3, uk4_border_c4, uk4_border_c5, uk4_border_c6, uk4_border_c7, uk4_border_c8, uk4_border_c9, uk4_border_c10, uk4_border_c11, uk4_border_c12, uk4_border_c13, uk4_border_c14, uk4_border_c15]
  rfl

def uu4_f2eps : List DualTerm := [
  ⟨0xa0, 0xb0, 0x280, 0x100, 0x140, 0x180⟩,
  ⟨0x20, 0x3a0, 0x80, 0x300, 0x140, 0xe0⟩,
  ⟨0x7, 0x183, 0x10, 0x1aa, 0x8, 0x54⟩,
  ⟨0x1, 0x0, 0x0, 0x1, 0x3, 0x0⟩,
  ⟨0x10, 0x345, 0x230, 0xf9, 0x8, 0x8⟩,
  ⟨0x2, 0x183, 0x10, 0x66, 0x8, 0x5e⟩,
  ⟨0x6, 0x354, 0x20, 0x3b3, 0x8, 0x2c⟩,
  ⟨0xb0, 0x30d, 0x200, 0x100, 0x40, 0x180⟩,
  ⟨0xa0, 0x310, 0x200, 0x200, 0x100, 0x148⟩,
  ⟨0x0, 0x5, 0x14, 0x0, 0xc, 0x0⟩,
  ⟨0x1, 0x4, 0x3, 0xb0, 0x0, 0x2⟩,
  ⟨0x0, 0x200, 0x200, 0x0, 0x348, 0x248⟩,
  ⟨0x16, 0x6, 0x20, 0x21f, 0x8, 0x28⟩,
  ⟨0x10, 0x1ed, 0x200, 0x350, 0x48, 0x188⟩,
  ⟨0x80, 0x330, 0x80, 0x200, 0x140, 0x100⟩,
  ⟨0x15, 0x357, 0x10, 0x196, 0x8, 0x50⟩,
  ⟨0x0, 0x4, 0xa4, 0xa4, 0xc, 0x2⟩
]
theorem uu4_border_len : uu4_f2eps.length = 17 := rfl
theorem uu4_border_c0 : checkSlice uu4_f2eps (uuTarget 4) 10 10 0 = true := by decide
theorem uu4_border_c1 : checkSlice uu4_f2eps (uuTarget 4) 10 10 1 = true := by decide
theorem uu4_border_c2 : checkSlice uu4_f2eps (uuTarget 4) 10 10 2 = true := by decide
theorem uu4_border_c3 : checkSlice uu4_f2eps (uuTarget 4) 10 10 3 = true := by decide
theorem uu4_border_c4 : checkSlice uu4_f2eps (uuTarget 4) 10 10 4 = true := by decide
theorem uu4_border_c5 : checkSlice uu4_f2eps (uuTarget 4) 10 10 5 = true := by decide
theorem uu4_border_c6 : checkSlice uu4_f2eps (uuTarget 4) 10 10 6 = true := by decide
theorem uu4_border_c7 : checkSlice uu4_f2eps (uuTarget 4) 10 10 7 = true := by decide
theorem uu4_border_c8 : checkSlice uu4_f2eps (uuTarget 4) 10 10 8 = true := by decide
theorem uu4_border_c9 : checkSlice uu4_f2eps (uuTarget 4) 10 10 9 = true := by decide
theorem uu4_border_ok : checkAll uu4_f2eps (uuTarget 4) 10 10 10 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [uu4_border_c0, uu4_border_c1, uu4_border_c2, uu4_border_c3, uu4_border_c4, uu4_border_c5, uu4_border_c6, uu4_border_c7, uu4_border_c8, uu4_border_c9]
  rfl

def ut4_f2eps : List DualTerm := [
  ⟨0x4, 0x40, 0x10, 0x123, 0x2, 0x97⟩,
  ⟨0x4, 0x4e, 0x10, 0x103, 0x12, 0x10⟩,
  ⟨0x4, 0x56, 0x90, 0x277, 0x10, 0x95⟩,
  ⟨0x140, 0x48, 0x200, 0x0, 0x0, 0x101⟩,
  ⟨0x68, 0x9e, 0x80, 0x3c0, 0x10, 0x30⟩,
  ⟨0x40, 0x184, 0x300, 0x30d, 0x80, 0x0⟩,
  ⟨0x48, 0x48, 0x180, 0x200, 0x80, 0x1d7⟩,
  ⟨0x8, 0x240, 0x200, 0x7, 0x1, 0xe⟩,
  ⟨0x8, 0x140, 0x200, 0x35d, 0x81, 0x3d4⟩,
  ⟨0x0, 0xa, 0x2, 0x200, 0x1, 0x0⟩,
  ⟨0x8, 0x8, 0x0, 0x350, 0x93, 0x83⟩,
  ⟨0x1, 0x0, 0x1, 0x7, 0x0, 0x1⟩,
  ⟨0x48, 0xcc, 0x380, 0x38d, 0x80, 0x151⟩,
  ⟨0x24, 0xc8, 0x80, 0x360, 0x10, 0x0⟩,
  ⟨0x40, 0x40, 0x100, 0x300, 0x80, 0xb6⟩,
  ⟨0x208, 0x300, 0x0, 0x200, 0x201, 0x2d4⟩,
  ⟨0x48, 0x0, 0x80, 0x0, 0x10, 0x26⟩,
  ⟨0x0, 0x4, 0x84, 0x257, 0x11, 0x2⟩
]
theorem ut4_border_len : ut4_f2eps.length = 18 := rfl
theorem ut4_border_c0 : checkSlice ut4_f2eps (utTarget 4) 10 10 0 = true := by decide
theorem ut4_border_c1 : checkSlice ut4_f2eps (utTarget 4) 10 10 1 = true := by decide
theorem ut4_border_c2 : checkSlice ut4_f2eps (utTarget 4) 10 10 2 = true := by decide
theorem ut4_border_c3 : checkSlice ut4_f2eps (utTarget 4) 10 10 3 = true := by decide
theorem ut4_border_c4 : checkSlice ut4_f2eps (utTarget 4) 10 10 4 = true := by decide
theorem ut4_border_c5 : checkSlice ut4_f2eps (utTarget 4) 10 10 5 = true := by decide
theorem ut4_border_c6 : checkSlice ut4_f2eps (utTarget 4) 10 10 6 = true := by decide
theorem ut4_border_c7 : checkSlice ut4_f2eps (utTarget 4) 10 10 7 = true := by decide
theorem ut4_border_c8 : checkSlice ut4_f2eps (utTarget 4) 10 10 8 = true := by decide
theorem ut4_border_c9 : checkSlice ut4_f2eps (utTarget 4) 10 10 9 = true := by decide
theorem ut4_border_ok : checkAll ut4_f2eps (utTarget 4) 10 10 10 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ut4_border_c0, ut4_border_c1, ut4_border_c2, ut4_border_c3, ut4_border_c4, ut4_border_c5, ut4_border_c6, ut4_border_c7, ut4_border_c8, ut4_border_c9]
  rfl

def st5_f2eps : List DualTerm := [
  ⟨0x2, 0x22, 0x0, 0x2186, 0x20, 0x20⟩,
  ⟨0x844, 0x6ee, 0x800, 0x98, 0x800, 0x2⟩,
  ⟨0x144, 0x4a6, 0x800, 0x198, 0x800, 0xb42⟩,
  ⟨0x80, 0x0, 0x0, 0x3580, 0x1080, 0x0⟩,
  ⟨0x40, 0x0, 0x0, 0xe40, 0x640, 0x0⟩,
  ⟨0x2, 0x6160, 0x88, 0x3368, 0x2, 0x545c⟩,
  ⟨0xc, 0x48f, 0x0, 0x408, 0x40c, 0x6c4⟩,
  ⟨0x4, 0x3, 0x4, 0x6330, 0x4, 0x135f⟩,
  ⟨0x0, 0x3522, 0x2000, 0x0, 0x3000, 0x0⟩,
  ⟨0x400, 0x0, 0x800, 0x0, 0x0, 0x2404⟩,
  ⟨0x400, 0x8de, 0x2000, 0x7f63, 0x400, 0x73a⟩,
  ⟨0x0, 0x480, 0x400, 0x400, 0x10c0, 0x1604⟩,
  ⟨0x8, 0x10, 0x6010, 0x500a, 0x8, 0x6010⟩,
  ⟨0x4, 0x0, 0x804, 0x2cf0, 0x4, 0x193c⟩,
  ⟨0x2008, 0x0, 0x0, 0x6000, 0x6000, 0x0⟩,
  ⟨0x8, 0x7, 0x8, 0x6018, 0x8, 0x1407⟩,
  ⟨0x440, 0x44c, 0x400, 0x0, 0x400, 0x1608⟩,
  ⟨0x20, 0x22, 0x21e0, 0x66, 0x0, 0x20⟩,
  ⟨0x6, 0x0, 0x0, 0x44, 0x66, 0x0⟩,
  ⟨0x8, 0x8, 0x6018, 0x412, 0x8, 0x0⟩,
  ⟨0x904, 0x418, 0x800, 0x4098, 0x800, 0x4a06⟩,
  ⟨0x0, 0x13, 0x10, 0x0, 0x13, 0x0⟩,
  ⟨0x1a2, 0x35a0, 0x2100, 0x2100, 0x31a0, 0x5080⟩,
  ⟨0x18, 0x0, 0x4010, 0x0, 0x0, 0x4018⟩,
  ⟨0x4, 0xd14, 0x800, 0x418c, 0x804, 0x506a⟩,
  ⟨0x400, 0xde, 0x2000, 0x69a3, 0x400, 0x3f3a⟩,
  ⟨0x2, 0x6178, 0x110, 0x3f36, 0x2, 0x55c4⟩,
  ⟨0x3, 0x0, 0x12, 0x0, 0x0, 0x3⟩,
  ⟨0x440, 0x200, 0x400, 0xec0, 0x400, 0x10c8⟩,
  ⟨0x0, 0x240, 0x200, 0x0, 0x200, 0x0⟩,
  ⟨0x1, 0x0, 0x0, 0x3, 0x1, 0x0⟩,
  ⟨0xa2, 0x0, 0x2080, 0x0, 0x0, 0xa0⟩,
  ⟨0x1080, 0x0, 0x3000, 0x0, 0x0, 0x1000⟩,
  ⟨0x2, 0x616a, 0x198, 0xda0, 0x2, 0x54d4⟩,
  ⟨0x66, 0x0, 0x40, 0x0, 0x0, 0x60⟩,
  ⟨0x0, 0x6118, 0x4000, 0x0, 0x4000, 0x0⟩,
  ⟨0x100, 0x0, 0x4900, 0x0, 0x0, 0x4900⟩,
  ⟨0x1a2, 0x3520, 0x2100, 0x100, 0x31a0, 0x51a0⟩
]
theorem st5_border_len : st5_f2eps.length = 38 := rfl
theorem st5_border_c0 : checkSlice st5_f2eps (stTarget 5) 15 15 0 = true := by decide
theorem st5_border_c1 : checkSlice st5_f2eps (stTarget 5) 15 15 1 = true := by decide
theorem st5_border_c2 : checkSlice st5_f2eps (stTarget 5) 15 15 2 = true := by decide
theorem st5_border_c3 : checkSlice st5_f2eps (stTarget 5) 15 15 3 = true := by decide
theorem st5_border_c4 : checkSlice st5_f2eps (stTarget 5) 15 15 4 = true := by decide
theorem st5_border_c5 : checkSlice st5_f2eps (stTarget 5) 15 15 5 = true := by decide
theorem st5_border_c6 : checkSlice st5_f2eps (stTarget 5) 15 15 6 = true := by decide
theorem st5_border_c7 : checkSlice st5_f2eps (stTarget 5) 15 15 7 = true := by decide
theorem st5_border_c8 : checkSlice st5_f2eps (stTarget 5) 15 15 8 = true := by decide
theorem st5_border_c9 : checkSlice st5_f2eps (stTarget 5) 15 15 9 = true := by decide
theorem st5_border_c10 : checkSlice st5_f2eps (stTarget 5) 15 15 10 = true := by decide
theorem st5_border_c11 : checkSlice st5_f2eps (stTarget 5) 15 15 11 = true := by decide
theorem st5_border_c12 : checkSlice st5_f2eps (stTarget 5) 15 15 12 = true := by decide
theorem st5_border_c13 : checkSlice st5_f2eps (stTarget 5) 15 15 13 = true := by decide
theorem st5_border_c14 : checkSlice st5_f2eps (stTarget 5) 15 15 14 = true := by decide
theorem st5_border_ok : checkAll st5_f2eps (stTarget 5) 15 15 15 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [st5_border_c0, st5_border_c1, st5_border_c2, st5_border_c3, st5_border_c4, st5_border_c5, st5_border_c6, st5_border_c7, st5_border_c8, st5_border_c9, st5_border_c10, st5_border_c11, st5_border_c12, st5_border_c13, st5_border_c14]
  rfl

def uu5_f2eps : List DualTerm := [
  ⟨0x3, 0x0, 0x60, 0x2000, 0x110, 0x154⟩,
  ⟨0x4f9c, 0x1663, 0x6a00, 0x3a99, 0x0, 0x10⟩,
  ⟨0x1000, 0x73ed, 0x1000, 0x3ff6, 0x8, 0x3002⟩,
  ⟨0x23, 0x0, 0x6020, 0x20, 0x110, 0x1f8⟩,
  ⟨0x1, 0x0, 0x1422, 0x4b54, 0x0, 0x1e⟩,
  ⟨0x201, 0x66, 0x1400, 0x539d, 0x14, 0xfd4⟩,
  ⟨0x23, 0x480, 0x6060, 0x6020, 0x110, 0x148⟩,
  ⟨0x4da3, 0x7d83, 0x4000, 0x4000, 0x0, 0x2810⟩,
  ⟨0x600, 0x440, 0x1c00, 0x47a0, 0x88, 0x88⟩,
  ⟨0x20, 0x280, 0x1ca0, 0xee0, 0x0, 0x198⟩,
  ⟨0x0, 0x1, 0x1401, 0x4bdd, 0x11, 0x251⟩,
  ⟨0x600, 0x20, 0xc00, 0x7880, 0x88, 0x998⟩,
  ⟨0x1a3, 0x341a, 0x4000, 0x0, 0x6800, 0x10⟩,
  ⟨0x600, 0x6e0, 0x1000, 0x2320, 0x88, 0xd10⟩,
  ⟨0x3da3, 0x83, 0x4000, 0x4000, 0x6800, 0x2910⟩,
  ⟨0x0, 0x400, 0x7c00, 0x4000, 0x910, 0x0⟩,
  ⟨0x1, 0x1023, 0x1400, 0x4751, 0x8, 0xd85⟩,
  ⟨0x240, 0x0, 0x200, 0xa00, 0x0, 0x1dc⟩,
  ⟨0x4dba, 0x1627, 0x4a00, 0x5554, 0x0, 0x10⟩,
  ⟨0x23, 0x1f27, 0x6000, 0x4fcd, 0x10, 0x1ba⟩,
  ⟨0x3c00, 0x753a, 0x4000, 0x0, 0x6800, 0x6110⟩,
  ⟨0x200, 0x200, 0x1600, 0x200, 0x14, 0x244⟩,
  ⟨0x200, 0x44, 0x200, 0x519d, 0x14, 0x14⟩,
  ⟨0x0, 0x1, 0x5f55, 0x14aa, 0xc, 0x1f⟩,
  ⟨0x0, 0x240, 0xa00, 0x0, 0x188, 0x0⟩,
  ⟨0x20, 0x480, 0x40, 0x3dc0, 0x110, 0x0⟩,
  ⟨0x23, 0x4010, 0x6000, 0x4ad, 0x18, 0x108⟩,
  ⟨0x1, 0x267, 0x1400, 0xcae, 0x1c, 0x252⟩,
  ⟨0x3, 0x4a3, 0x20, 0x0, 0x110, 0xee⟩,
  ⟨0x1023, 0x3331, 0x6000, 0x744d, 0x8, 0x12⟩,
  ⟨0x1000, 0x7302, 0x7000, 0x5fbb, 0x8, 0x2002⟩
]
theorem uu5_border_len : uu5_f2eps.length = 31 := rfl
theorem uu5_border_c0 : checkSlice uu5_f2eps (uuTarget 5) 15 15 0 = true := by decide
theorem uu5_border_c1 : checkSlice uu5_f2eps (uuTarget 5) 15 15 1 = true := by decide
theorem uu5_border_c2 : checkSlice uu5_f2eps (uuTarget 5) 15 15 2 = true := by decide
theorem uu5_border_c3 : checkSlice uu5_f2eps (uuTarget 5) 15 15 3 = true := by decide
theorem uu5_border_c4 : checkSlice uu5_f2eps (uuTarget 5) 15 15 4 = true := by decide
theorem uu5_border_c5 : checkSlice uu5_f2eps (uuTarget 5) 15 15 5 = true := by decide
theorem uu5_border_c6 : checkSlice uu5_f2eps (uuTarget 5) 15 15 6 = true := by decide
theorem uu5_border_c7 : checkSlice uu5_f2eps (uuTarget 5) 15 15 7 = true := by decide
theorem uu5_border_c8 : checkSlice uu5_f2eps (uuTarget 5) 15 15 8 = true := by decide
theorem uu5_border_c9 : checkSlice uu5_f2eps (uuTarget 5) 15 15 9 = true := by decide
theorem uu5_border_c10 : checkSlice uu5_f2eps (uuTarget 5) 15 15 10 = true := by decide
theorem uu5_border_c11 : checkSlice uu5_f2eps (uuTarget 5) 15 15 11 = true := by decide
theorem uu5_border_c12 : checkSlice uu5_f2eps (uuTarget 5) 15 15 12 = true := by decide
theorem uu5_border_c13 : checkSlice uu5_f2eps (uuTarget 5) 15 15 13 = true := by decide
theorem uu5_border_c14 : checkSlice uu5_f2eps (uuTarget 5) 15 15 14 = true := by decide
theorem uu5_border_ok : checkAll uu5_f2eps (uuTarget 5) 15 15 15 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [uu5_border_c0, uu5_border_c1, uu5_border_c2, uu5_border_c3, uu5_border_c4, uu5_border_c5, uu5_border_c6, uu5_border_c7, uu5_border_c8, uu5_border_c9, uu5_border_c10, uu5_border_c11, uu5_border_c12, uu5_border_c13, uu5_border_c14]
  rfl

def ut5_f2eps : List DualTerm := [
  ⟨0x0, 0x2910, 0x6000, 0x0, 0x1000, 0x4140⟩,
  ⟨0x800, 0x100, 0x0, 0x4000, 0x4e00, 0x414⟩,
  ⟨0x0, 0x2010, 0x4000, 0x0, 0x7000, 0x7a14⟩,
  ⟨0x810, 0x608, 0x400, 0x800, 0x200, 0x56bb⟩,
  ⟨0x100, 0x300, 0x2000, 0x5fe0, 0x245, 0x4385⟩,
  ⟨0x110, 0x204, 0x200, 0x4a00, 0x205, 0x45⟩,
  ⟨0x2, 0xc, 0x61, 0x5d99, 0x1, 0x1⟩,
  ⟨0x898, 0x10, 0x400, 0x3000, 0x1400, 0x265⟩,
  ⟨0x810, 0x200, 0x400, 0x4400, 0x1600, 0x42de⟩,
  ⟨0x6, 0x15c, 0x40, 0x440, 0x20, 0x22⟩,
  ⟨0x10, 0x0, 0x2000, 0x6200, 0x245, 0x408⟩,
  ⟨0x1c, 0x8, 0x60, 0x4e7c, 0x1, 0x0⟩,
  ⟨0x0, 0x6910, 0x4000, 0x0, 0x4000, 0x6d05⟩,
  ⟨0x2, 0xd, 0x1, 0x1182, 0x1, 0x0⟩,
  ⟨0x10, 0x2810, 0x4000, 0x4000, 0x0, 0x3414⟩,
  ⟨0x88, 0xe88, 0x1000, 0x1400, 0x1400, 0x120f⟩,
  ⟨0x1488, 0xe80, 0x0, 0x1000, 0x1000, 0x60e⟩,
  ⟨0x18, 0x14, 0x60, 0x4b74, 0x2, 0x1⟩,
  ⟨0x88, 0x210, 0x1400, 0x3400, 0x1400, 0x205⟩,
  ⟨0x0, 0x8, 0x11e0, 0x5df9, 0x267, 0x12cc⟩,
  ⟨0x6, 0x13c, 0x14a0, 0x1480, 0x20, 0x0⟩,
  ⟨0x314, 0x71c, 0x200, 0x0, 0x40, 0x200⟩,
  ⟨0x16, 0x19, 0x4c18, 0x5d9a, 0x0, 0x1⟩,
  ⟨0x0, 0x100, 0x6000, 0x4800, 0x5305, 0x6d45⟩,
  ⟨0x6, 0x2, 0x60, 0x60, 0x21, 0x20⟩,
  ⟨0x204, 0x44c, 0x200, 0x0, 0x40, 0x0⟩,
  ⟨0x6, 0xba, 0x1480, 0x460, 0x20, 0x0⟩,
  ⟨0x110, 0x310, 0x2200, 0x4000, 0x245, 0x0⟩,
  ⟨0x18, 0x6, 0x60, 0x4a74, 0x3, 0x23⟩,
  ⟨0x108, 0x0, 0x0, 0x15e0, 0x265, 0x0⟩,
  ⟨0x80, 0x1a88, 0x0, 0x1000, 0xaa, 0x12a4⟩
]
theorem ut5_border_len : ut5_f2eps.length = 31 := rfl
theorem ut5_border_c0 : checkSlice ut5_f2eps (utTarget 5) 15 15 0 = true := by decide
theorem ut5_border_c1 : checkSlice ut5_f2eps (utTarget 5) 15 15 1 = true := by decide
theorem ut5_border_c2 : checkSlice ut5_f2eps (utTarget 5) 15 15 2 = true := by decide
theorem ut5_border_c3 : checkSlice ut5_f2eps (utTarget 5) 15 15 3 = true := by decide
theorem ut5_border_c4 : checkSlice ut5_f2eps (utTarget 5) 15 15 4 = true := by decide
theorem ut5_border_c5 : checkSlice ut5_f2eps (utTarget 5) 15 15 5 = true := by decide
theorem ut5_border_c6 : checkSlice ut5_f2eps (utTarget 5) 15 15 6 = true := by decide
theorem ut5_border_c7 : checkSlice ut5_f2eps (utTarget 5) 15 15 7 = true := by decide
theorem ut5_border_c8 : checkSlice ut5_f2eps (utTarget 5) 15 15 8 = true := by decide
theorem ut5_border_c9 : checkSlice ut5_f2eps (utTarget 5) 15 15 9 = true := by decide
theorem ut5_border_c10 : checkSlice ut5_f2eps (utTarget 5) 15 15 10 = true := by decide
theorem ut5_border_c11 : checkSlice ut5_f2eps (utTarget 5) 15 15 11 = true := by decide
theorem ut5_border_c12 : checkSlice ut5_f2eps (utTarget 5) 15 15 12 = true := by decide
theorem ut5_border_c13 : checkSlice ut5_f2eps (utTarget 5) 15 15 13 = true := by decide
theorem ut5_border_c14 : checkSlice ut5_f2eps (utTarget 5) 15 15 14 = true := by decide
theorem ut5_border_ok : checkAll ut5_f2eps (utTarget 5) 15 15 15 = true := by
  simp only [checkAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ut5_border_c0, ut5_border_c1, ut5_border_c2, ut5_border_c3, ut5_border_c4, ut5_border_c5, ut5_border_c6, ut5_border_c7, ut5_border_c8, ut5_border_c9, ut5_border_c10, ut5_border_c11, ut5_border_c12, ut5_border_c13, ut5_border_c14]
  rfl

-- ============================================================================
-- Section 5: Broken-Model Negative Controls (One per Claimed Record + C0-Only)
-- ============================================================================
theorem neg_ctrl_ug3_drop0 : checkSlice ug3_f2eps.tail (ugTarget 3) 6 9 0 = false := by decide
theorem neg_ctrl_ul3_drop0 : checkSlice ul3_f2eps.tail (ulTarget 3) 6 6 3 = false := by decide
theorem neg_ctrl_us3_drop0 : checkSlice us3_f2eps.tail (usTarget 3) 6 6 0 = false := by decide
theorem neg_ctrl_ut3_drop0 : checkSlice ut3_f2eps.tail (utTarget 3) 6 6 0 = false := by decide
theorem neg_ctrl_uu3_drop0 : checkSlice uu3_f2eps.tail (uuTarget 3) 6 6 2 = false := by decide
theorem neg_ctrl_kt3_drop0 : checkSlice kt3_f2eps.tail (ktTarget 3) 3 3 0 = false := by decide
theorem neg_ctrl_sk3_drop0 : checkSlice sk3_f2eps.tail (skTarget 3) 6 3 1 = false := by decide
theorem neg_ctrl_wt3_drop0 : checkSlice wt3_f2eps.tail (stTarget 3) 6 6 3 = false := by decide
theorem neg_ctrl_ww3_drop0 : checkSlice ww3_f2eps.tail (ssTarget 3) 6 6 2 = false := by decide
theorem neg_ctrl_sw3_drop0 : checkSlice sw3_f2eps.tail (ssTarget 3) 6 6 0 = false := by decide
theorem neg_ctrl_sg3_drop0 : checkSlice sg3_f2eps.tail (sgTarget 3) 6 9 2 = false := by decide
theorem neg_ctrl_ss4_drop0 : checkSlice ss4_f2eps.tail (ssTarget 4) 10 10 0 = false := by decide
theorem neg_ctrl_kk4_drop0 : checkSlice kk4_f2eps.tail (kkTarget 4) 6 6 0 = false := by decide
theorem neg_ctrl_uk4_drop0 : checkSlice uk4_f2eps.tail (ukTarget 4) 10 6 2 = false := by decide
theorem neg_ctrl_uu4_drop0 : checkSlice uu4_f2eps.tail (uuTarget 4) 10 10 6 = false := by decide
theorem neg_ctrl_ut4_drop0 : checkSlice ut4_f2eps.tail (utTarget 4) 10 10 0 = false := by decide
theorem neg_ctrl_st5_drop0 : checkSlice st5_f2eps.tail (stTarget 5) 15 15 5 = false := by decide
theorem neg_ctrl_uu5_drop0 : checkSlice uu5_f2eps.tail (uuTarget 5) 15 15 2 = false := by decide
theorem neg_ctrl_ut5_drop0 : checkSlice ut5_f2eps.tail (utTarget 5) 15 15 12 = false := by decide

theorem neg_ctrl_ug3_c0_only_fails :
    checkC0Only ug3_f2eps (ugTarget 3) 6 9 9 = false := by decide

theorem neg_ctrl_ul3_c0_only_fails :
    checkC0Only ul3_f2eps (ulTarget 3) 6 6 9 = false := by decide

-- ============================================================================
-- Section 6: Axiom Hygiene Audit (#print axioms)
-- ============================================================================

#print axioms DualF2.same_level_flip_invariance
#print axioms DualF2.cross_level_nilpotent_flip_invariance
#print axioms DualF2.cross_level_nilpotent_flip_dual_invariance
#print axioms DualF2.eps_axis_shift_invariance
#print axioms DualF2.eps_sq_term_annihilation
#print axioms DualF2.plus_move_axis0_invariance
#print axioms DualF2.plus_move_axis1_invariance
#print axioms DualF2.plus_move_axis2_invariance
#print axioms lift_dualF2_border_to_field
#print axioms ug3_border_ok
#print axioms ul3_border_ok
#print axioms us3_border_ok
#print axioms ut3_border_ok
#print axioms uu3_border_ok
#print axioms kt3_border_ok
#print axioms sk3_border_ok
#print axioms wt3_border_ok
#print axioms ww3_border_ok
#print axioms sw3_border_ok
#print axioms sg3_border_ok
#print axioms ss4_border_ok
#print axioms kk4_border_ok
#print axioms uk4_border_ok
#print axioms uu4_border_ok
#print axioms ut4_border_ok
#print axioms st5_border_ok
#print axioms uu5_border_ok
#print axioms ut5_border_ok
#print axioms neg_ctrl_ug3_drop0
#print axioms neg_ctrl_ul3_drop0
#print axioms neg_ctrl_ss4_drop0
#print axioms neg_ctrl_kk4_drop0
#print axioms neg_ctrl_st5_drop0
#print axioms neg_ctrl_ug3_c0_only_fails

end F2EpsBorderRankChampionship
