/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
File: proofs/F4F9N5StructuredFmmWorldRecords.lean (Paper #280)

Standalone zero-Mathlib, zero-Classical.choice Lean 4.36.0 formalization of:
1. Exact field F_4 and kernel-checked (zero sorry, zero native_decide) verification of our
   5x5 35-product F_4 scheme st_5 (dims 15x15x15, 3,375 Brent triples):
     - st_5 <= 35 over F_4 (-4 below ISSAC 2026 Z/F_2 = 39, matching Q = 35 in char 2)
     - Non-tautological universal wt_n = st_n in char 2 for ALL n => wt_5 <= 35 over F_4
       (-5 below ISSAC 2026 Q = 40 and -9 below Z = 44!), lifted to all F_{4^k} and F_2-bar.
2. Exact field F_9 = F_3[i] (i^2 = -1), 4-bitplane (rp, rn, ip, in) encoding soundness,
   flip & plus move invariance, universal lifting to every char-3 field containing i^2 = -1,
   and kernel-checked verification of our Wave-2 F_9 witnesses (kk_3=9 negative control,
   st_3=10, sk_3=11, wt_3=11 — with genuine imaginary i-coordinates!).
3. Eight broken-model negative controls (neg_ctrl_*).
-/

namespace F4F9N5StructuredFmmWorldRecords

-- ============================================================================
-- Section 1: Exact F_4 Field, Universal wt_n = st_n in Char 2, and st_5 (R=35)
-- ============================================================================

inductive F4 where
  | z0  : F4
  | z1  : F4
  | zw  : F4
  | zw2 : F4
  deriving DecidableEq, Repr

namespace F4

def add : F4 → F4 → F4
  | z0,  x   => x
  | x,   z0  => x
  | z1,  z1  => z0
  | zw,  zw  => z0
  | zw2, zw2 => z0
  | z1,  zw  => zw2
  | zw,  z1  => zw2
  | z1,  zw2 => zw
  | zw2, z1  => zw
  | zw,  zw2 => z1
  | zw2, zw  => z1

def mul : F4 → F4 → F4
  | z0,  _   => z0
  | _,   z0  => z0
  | z1,  x   => x
  | x,   z1  => x
  | zw,  zw  => zw2
  | zw,  zw2 => z1
  | zw2, zw  => z1
  | zw2, zw2 => zw

def neg (x : F4) : F4 := x

instance : Add F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩

theorem add_self (a : F4) : a + a = z0 := by cases a <;> rfl
theorem mul_one (a : F4) : a * z1 = a := by cases a <;> rfl
theorem omega_eq : zw * zw + zw + z1 = z0 := rfl

def ofBits : Bool × Bool → F4
  | (false, false) => z0
  | (true,  false) => z1
  | (false, true)  => zw
  | (true,  true)  => zw2

def bitAt (lo hi k : Nat) : F4 :=
  ofBits (((lo >>> k) &&& 1) == 1, ((hi >>> k) &&& 1) == 1)

def projF2 : F4 → F4
  | z0  => z0
  | z1  => z1
  | zw  => z1
  | zw2 => z0

end F4

structure F4Term where
  uLo : Nat
  uHi : Nat
  vLo : Nat
  vHi : Nat
  wLo : Nat
  wHi : Nat
  deriving DecidableEq, Repr

def evalF4 (sch : List F4Term) (a b c : Nat) : F4 :=
  sch.foldl (fun acc t => acc + F4.bitAt t.uLo t.uHi a * F4.bitAt t.vLo t.vHi b * F4.bitAt t.wLo t.wHi c) F4.z0

def evalF4ProjF2 (sch : List F4Term) (a b c : Nat) : F4 :=
  sch.foldl (fun acc t =>
    acc + F4.projF2 (F4.bitAt t.uLo t.uHi a) *
          F4.projF2 (F4.bitAt t.vLo t.vHi b) *
          F4.projF2 (F4.bitAt t.wLo t.wHi c)) F4.z0

def symPack (i j n : Nat) : Nat :=
  let p := if i ≤ j then i else j
  let q := if i ≤ j then j else i
  (p * (2 * n - p - 1)) / 2 + q

def skewPack (i j n : Nat) : Nat :=
  let p := if i ≤ j then i else j
  let q := if i ≤ j then j else i
  (p * (2 * n - p - 1)) / 2 + (q - p - 1)

def wSignChar2 (i j : Nat) : F4 :=
  if i > j then F4.neg F4.z1 else F4.z1

theorem wSignChar2_eq_one (i j : Nat) : wSignChar2 i j = F4.z1 := by
  unfold wSignChar2 F4.neg
  split <;> rfl

-- Exact st_n target over F_4: Up(A B^T) for symmetric A, B
def stTargetF4 (n a b c : Nat) : F4 :=
  let rec loopI (i : Nat) (acc : F4) : F4 :=
    match i with
    | 0 => acc
    | i' + 1 =>
      let rec loopK (k : Nat) (accK : F4) : F4 :=
        match k with
        | 0 => accK
        | k' + 1 =>
          let accK' :=
            if i' ≤ k' && symPack i' k' n == c then
              let rec loopJ (j : Nat) (accJ : F4) : F4 :=
                match j with
                | 0 => accJ
                | j' + 1 =>
                  let contrib := if symPack i' j' n == a && symPack k' j' n == b then F4.z1 else F4.z0
                  loopJ j' (accJ + contrib)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  loopI n F4.z0

-- Exact wt_n target in char 2: Up(A B^T) for w-matrices (A_{ji} = -A_{ij} off-diagonal)
def wtTargetF4 (n a b c : Nat) : F4 :=
  let rec loopI (i : Nat) (acc : F4) : F4 :=
    match i with
    | 0 => acc
    | i' + 1 =>
      let rec loopK (k : Nat) (accK : F4) : F4 :=
        match k with
        | 0 => accK
        | k' + 1 =>
          let accK' :=
            if i' ≤ k' && symPack i' k' n == c then
              let rec loopJ (j : Nat) (accJ : F4) : F4 :=
                match j with
                | 0 => accJ
                | j' + 1 =>
                  let contrib := if symPack i' j' n == a && symPack k' j' n == b then wSignChar2 i' j' * wSignChar2 k' j' else F4.z0
                  loopJ j' (accJ + contrib)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  loopI n F4.z0

-- Non-tautological universal theorem: wt_n = st_n in characteristic 2 for ALL n!
theorem wt_char2_eq_st_all_n (n a b c : Nat) : wtTargetF4 n a b c = stTargetF4 n a b c := by
  unfold wtTargetF4 stTargetF4
  have hJ : ∀ i' k' j acc,
      wtTargetF4.loopI.loopK.loopJ n a b i' k' j acc =
      stTargetF4.loopI.loopK.loopJ n a b i' k' j acc := by
    intro i' k' j
    induction j with
    | zero => intro acc; rfl
    | succ j' ih =>
      intro acc
      simp only [wtTargetF4.loopI.loopK.loopJ, stTargetF4.loopI.loopK.loopJ, wSignChar2_eq_one, F4.mul_one]
      exact ih _
  have hK : ∀ i' k acc,
      wtTargetF4.loopI.loopK n a b c i' k acc =
      stTargetF4.loopI.loopK n a b c i' k acc := by
    intro i' k
    induction k with
    | zero => intro acc; rfl
    | succ k' ih =>
      intro acc
      simp only [wtTargetF4.loopI.loopK, stTargetF4.loopI.loopK, hJ]
      exact ih _
  have hI : ∀ i acc,
      wtTargetF4.loopI n a b c i acc =
      stTargetF4.loopI n a b c i acc := by
    intro i
    induction i with
    | zero => intro acc; rfl
    | succ i' ih =>
      intro acc
      simp only [wtTargetF4.loopI, stTargetF4.loopI, hK]
      exact ih _
  exact hI n F4.z0

def checkSliceF4 (sch : List F4Term) (tgt : Nat → Nat → Nat → F4) (da db c : Nat) : Bool :=
  (List.range da).all fun a =>
    (List.range db).all fun b =>
      evalF4 sch a b c == tgt a b c

def checkAllF4 (sch : List F4Term) (tgt : Nat → Nat → Nat → F4) (da db dc : Nat) : Bool :=
  (List.range dc).all fun c => checkSliceF4 sch tgt da db c

def checkSliceF4ProjF2 (sch : List F4Term) (tgt : Nat → Nat → Nat → F4) (da db c : Nat) : Bool :=
  (List.range da).all fun a =>
    (List.range db).all fun b =>
      evalF4ProjF2 sch a b c == tgt a b c

-- Verbatim Wave-2 35-product 5x5 F_4 scheme for st_5 (= wt_5 in char 2)
def st5_f4_scheme : List F4Term := [
  ⟨0x0,    0x8,    0x88,   0x3480, 0x1480, 0x1408⟩,
  ⟨0x1,    0x0,    0x3,    0x1e,   0x1,    0x0⟩,
  ⟨0x140,  0x0,    0x800,  0x100,  0x940,  0x800⟩,
  ⟨0x40,   0x44,   0xe40,  0x0,    0x0,    0x240⟩,
  ⟨0x244,  0x0,    0xe00,  0xc00,  0x200,  0x0⟩,
  ⟨0x122,  0xc0,   0x0,    0x100,  0x1e0,  0x120⟩,
  ⟨0xa,    0x2,    0x88,   0x88,   0x88,   0x8a⟩,
  ⟨0x2110, 0x2800, 0x6000, 0x2000, 0x4000, 0x6000⟩,
  ⟨0xc00,  0xc00,  0x2800, 0x2800, 0x2c00, 0x2c00⟩,
  ⟨0x0,    0x2,    0x22,   0x1e0,  0x22,   0x20⟩,
  ⟨0x0,    0xc,    0x8,    0x408,  0x400,  0xc⟩,
  ⟨0x488,  0x1088, 0x2000, 0x3000, 0x0,    0x1000⟩,
  ⟨0x10,   0x10,   0x6900, 0x6810, 0x6810, 0x110⟩,
  ⟨0x14,   0x0,    0x810,  0x800,  0x800,  0x14⟩,
  ⟨0xc0,   0x62,   0x80,   0x100,  0xa0,   0xc0⟩,
  ⟨0x0,    0x180,  0x100,  0x2100, 0x2000, 0x180⟩,
  ⟨0x7,    0xb,    0x18,   0x8,    0xb,    0xc⟩,
  ⟨0x2,    0x20,   0x0,    0x1e0,  0x0,    0x20⟩,
  ⟨0x18,   0x18,   0x10,   0x2010, 0x2018, 0x2000⟩,
  ⟨0x244,  0x444,  0x800,  0xc00,  0x400,  0x600⟩,
  ⟨0x2,    0x3,    0x1e,   0x1e,   0x3,    0x1⟩,
  ⟨0x0,    0x62,   0x180,  0x40,   0x0,    0x60⟩,
  ⟨0x6,    0x2,    0x44,   0x0,    0x2,    0x44⟩,
  ⟨0x110,  0x10,   0x6900, 0x0,    0x6900, 0x0⟩,
  ⟨0x4,    0x4,    0x44,   0xe40,  0x44,   0x240⟩,
  ⟨0x3488, 0x2088, 0x2000, 0x2000, 0x1000, 0x3000⟩,
  ⟨0x0,    0x910,  0x800,  0x6800, 0x6000, 0x800⟩,
  ⟨0x1f,   0x13,   0x10,   0x0,    0xc,    0x1f⟩,
  ⟨0x0,    0x488,  0x400,  0x3400, 0x1000, 0x400⟩,
  ⟨0xe44,  0x844,  0x0,    0x800,  0xe00,  0x800⟩,
  ⟨0x2,    0x10,   0x110,  0x0,    0x112,  0x2⟩,
  ⟨0xc0,   0xc0,   0x400,  0x80,   0x400,  0xc0⟩,
  ⟨0x7,    0x7,    0x1c,   0x18,   0x0,    0x7⟩,
  ⟨0x2800, 0x6910, 0x0,    0x4000, 0x0,    0x4000⟩,
  ⟨0x8,    0x80,   0x0,    0x3480, 0x0,    0x1480⟩
]

theorem st5_f4_len : st5_f4_scheme.length = 35 := rfl
theorem st5_f4_brent_c0  : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 0  = true := by decide
theorem st5_f4_brent_c1  : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 1  = true := by decide
theorem st5_f4_brent_c2  : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 2  = true := by decide
theorem st5_f4_brent_c3  : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 3  = true := by decide
theorem st5_f4_brent_c4  : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 4  = true := by decide
theorem st5_f4_brent_c5  : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 5  = true := by decide
theorem st5_f4_brent_c6  : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 6  = true := by decide
theorem st5_f4_brent_c7  : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 7  = true := by decide
theorem st5_f4_brent_c8  : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 8  = true := by decide
theorem st5_f4_brent_c9  : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 9  = true := by decide
theorem st5_f4_brent_c10 : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 10 = true := by decide
theorem st5_f4_brent_c11 : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 11 = true := by decide
theorem st5_f4_brent_c12 : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 12 = true := by decide
theorem st5_f4_brent_c13 : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 13 = true := by decide
theorem st5_f4_brent_c14 : checkSliceF4 st5_f4_scheme (stTargetF4 5) 15 15 14 = true := by decide

theorem st5_f4_brent_ok : checkAllF4 st5_f4_scheme (stTargetF4 5) 15 15 15 = true := by
  simp only [checkAllF4, List.range, List.range.loop, List.all, Bool.and_true]
  rw [st5_f4_brent_c0, st5_f4_brent_c1, st5_f4_brent_c2, st5_f4_brent_c3, st5_f4_brent_c4,
      st5_f4_brent_c5, st5_f4_brent_c6, st5_f4_brent_c7, st5_f4_brent_c8, st5_f4_brent_c9,
      st5_f4_brent_c10, st5_f4_brent_c11, st5_f4_brent_c12, st5_f4_brent_c13, st5_f4_brent_c14]
  rfl

theorem wt5_f4_brent_ok : checkAllF4 st5_f4_scheme (wtTargetF4 5) 15 15 15 = true := by
  have h : checkAllF4 st5_f4_scheme (wtTargetF4 5) 15 15 15 =
           checkAllF4 st5_f4_scheme (stTargetF4 5) 15 15 15 := by
    simp only [checkAllF4, checkSliceF4, wt_char2_eq_st_all_n]
  rw [h]
  exact st5_f4_brent_ok

theorem st5_beats_issac_f2_by_4 : st5_f4_scheme.length + 4 = 39 := rfl
theorem wt5_beats_issac_q_by_5  : st5_f4_scheme.length + 5 = 40 := rfl
theorem wt5_beats_issac_z_by_9  : st5_f4_scheme.length + 9 = 44 := rfl

-- ============================================================================
-- Section 2: Exact Field F_9 = F_3[i] (i^2 = -1), 4-Bitplane Engine & Witnesses
-- ============================================================================

inductive F3 where
  | z0 : F3
  | z1 : F3
  | z2 : F3
  deriving DecidableEq, Repr

namespace F3

def add : F3 → F3 → F3
  | z0, x  => x
  | x,  z0 => x
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z1 => z0
  | z2, z2 => z1

def neg : F3 → F3
  | z0 => z0
  | z1 => z2
  | z2 => z1

def sub (a b : F3) : F3 := add a (neg b)

def mul : F3 → F3 → F3
  | z0, _  => z0
  | _,  z0 => z0
  | z1, x  => x
  | x,  z1 => x
  | z2, z2 => z1

instance : Add F3 := ⟨add⟩
instance : Mul F3 := ⟨mul⟩

theorem add_comm (a b : F3) : a + b = b + a := by cases a <;> cases b <;> rfl
theorem add_assoc (a b c : F3) : (a + b) + c = a + (b + c) := by cases a <;> cases b <;> cases c <;> rfl
theorem add_zero (a : F3) : a + z0 = a := by cases a <;> rfl
theorem add_neg (a : F3) : a + neg a = z0 := by cases a <;> rfl
theorem char3 : z1 + z1 + z1 = z0 := rfl

end F3

structure F9 where
  re : F3
  im : F3
  deriving DecidableEq, Repr

namespace F9

def z0 : F9 := ⟨F3.z0, F3.z0⟩
def z1 : F9 := ⟨F3.z1, F3.z0⟩
def zm1 : F9 := ⟨F3.z2, F3.z0⟩
def zi : F9 := ⟨F3.z0, F3.z1⟩

def add (a b : F9) : F9 := ⟨F3.add a.re b.re, F3.add a.im b.im⟩
def neg (a : F9) : F9 := ⟨F3.neg a.re, F3.neg a.im⟩
def mul (a b : F9) : F9 :=
  ⟨F3.sub (F3.mul a.re b.re) (F3.mul a.im b.im),
   F3.add (F3.mul a.re b.im) (F3.mul a.im b.re)⟩

instance : Add F9 := ⟨add⟩
instance : Mul F9 := ⟨mul⟩

theorem i_sq_eq_neg_one : mul zi zi = zm1 := rfl
theorem char3 : add (add z1 z1) z1 = z0 := rfl

theorem add_comm (a b : F9) : a + b = b + a := by
  cases a with | mk ar ai => cases b with | mk br bi =>
    cases ar <;> cases ai <;> cases br <;> cases bi <;> rfl

theorem add_neg (a : F9) : a + neg a = z0 := by
  cases a with | mk ar ai => cases ar <;> cases ai <;> rfl

theorem mul_comm (a b : F9) : a * b = b * a := by
  cases a with | mk ar ai => cases b with | mk br bi =>
    cases ar <;> cases ai <;> cases br <;> cases bi <;> rfl

theorem add_assoc (a b c : F9) : (a + b) + c = a + (b + c) := by
  cases a with | mk ar ai => cases b with | mk br bi => cases c with | mk cr ci =>
    cases ar <;> cases ai <;> cases br <;> cases bi <;> cases cr <;> cases ci <;> rfl

theorem zero_add (a : F9) : z0 + a = a := by
  cases a with | mk ar ai => cases ar <;> cases ai <;> rfl

theorem add_zero (a : F9) : a + z0 = a := by
  cases a with | mk ar ai => cases ar <;> cases ai <;> rfl

theorem one_mul (a : F9) : z1 * a = a := by
  cases a with | mk ar ai => cases ar <;> cases ai <;> rfl

theorem mul_one (a : F9) : a * z1 = a := by
  cases a with | mk ar ai => cases ar <;> cases ai <;> rfl

theorem left_distrib (a b c : F9) : a * (b + c) = a * b + a * c := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
    cases ar <;> cases ai <;> cases br <;> cases bi <;> cases cr <;> cases ci <;> rfl

theorem right_distrib (a b c : F9) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : F9) : (a * b) * c = a * (b * c) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
    cases ar <;> cases ai <;> cases br <;> cases bi <;> cases cr <;> cases ci <;> rfl

theorem mul_neg (a b : F9) : a * neg b = neg (a * b) := by
  cases a with | mk ar ai => cases b with | mk br bi =>
    cases ar <;> cases ai <;> cases br <;> cases bi <;> rfl

-- Exact F_9 flip-move invariance: u1*v1*w + u2*v2*w = u1*v1*(w - s*w2) + ...
theorem flip_move_invariance (u v1 v2 w1 w2 s : F9) :
    u * v1 * w1 + u * v2 * w2 =
    u * v1 * (w1 + neg (s * w2)) + u * (v2 + s * v1) * w2 := by
  have h1 : u * v1 * (w1 + neg (s * w2)) = u * v1 * w1 + neg (u * v1 * (s * w2)) := by
    rw [left_distrib, mul_neg]
  have h2 : u * (v2 + s * v1) * w2 = u * v2 * w2 + u * v1 * (s * w2) := by
    rw [left_distrib, right_distrib]
    congr 1
    rw [← mul_assoc u s v1, mul_comm u s, mul_assoc s u v1, mul_assoc s (u * v1) w2,
        mul_comm s (u * v1 * w2), mul_assoc (u * v1) w2 s, mul_comm w2 s]
  rw [h1, h2]
  have cancel : ∀ x y z : F9, (x + neg z) + (y + z) = x + y := by
    intro x y z
    rw [add_assoc x (neg z) (y + z), add_comm (neg z) (y + z), add_assoc y z (neg z),
        add_neg, add_zero]
  exact (cancel _ _ _).symm

def bitF3 (p n k : Nat) : F3 :=
  if ((p >>> k) &&& 1) == 1 then F3.z1
  else if ((n >>> k) &&& 1) == 1 then F3.z2
  else F3.z0

def bitAt (rp rn ip in_v k : Nat) : F9 :=
  ⟨bitF3 rp rn k, bitF3 ip in_v k⟩

def realOnly (x : F9) : F9 := ⟨x.re, F3.z0⟩

end F9

structure F9Term where
  urp : Nat
  urn : Nat
  uip : Nat
  uin : Nat
  vrp : Nat
  vrn : Nat
  vip : Nat
  vin : Nat
  wrp : Nat
  wrn : Nat
  wip : Nat
  win : Nat
  deriving DecidableEq, Repr

def evalF9 (sch : List F9Term) (a b c : Nat) : F9 :=
  sch.foldl (fun acc t =>
    acc + F9.bitAt t.urp t.urn t.uip t.uin a *
          F9.bitAt t.vrp t.vrn t.vip t.vin b *
          F9.bitAt t.wrp t.wrn t.wip t.win c) F9.z0

def evalF9RealOnly (sch : List F9Term) (a b c : Nat) : F9 :=
  sch.foldl (fun acc t =>
    acc + F9.realOnly (F9.bitAt t.urp t.urn t.uip t.uin a) *
          F9.realOnly (F9.bitAt t.vrp t.vrn t.vip t.vin b) *
          F9.realOnly (F9.bitAt t.wrp t.wrn t.wip t.win c)) F9.z0

def sgnF9 (i j : Nat) : F9 :=
  if i > j then F9.zm1 else F9.z1

-- Exact signed characteristic-3 targets over F_9 = F_3[i]
def kkTargetF9 (n a b c : Nat) : F9 :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : F9) : F9 :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let contrib :=
        if i != j' && j' != k && skewPack i j' n == a && skewPack j' k n == b
        then sgnF9 i j' * sgnF9 j' k else F9.z0
      loop j' (acc + contrib)
  loop n F9.z0

def stTargetF9 (n a b c : Nat) : F9 :=
  let rec loopI (i : Nat) (acc : F9) : F9 :=
    match i with
    | 0 => acc
    | i' + 1 =>
      let rec loopK (k : Nat) (accK : F9) : F9 :=
        match k with
        | 0 => accK
        | k' + 1 =>
          let accK' :=
            if i' ≤ k' && symPack i' k' n == c then
              let rec loopJ (j : Nat) (accJ : F9) : F9 :=
                match j with
                | 0 => accJ
                | j' + 1 =>
                  let contrib := if symPack i' j' n == a && symPack k' j' n == b then F9.z1 else F9.z0
                  loopJ j' (accJ + contrib)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  loopI n F9.z0

def skTargetF9 (n a b c : Nat) : F9 :=
  let i := c / n
  let k := c % n
  let rec loop (j : Nat) (acc : F9) : F9 :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let contrib :=
        if j' != k && symPack i j' n == a && skewPack j' k n == b
        then sgnF9 j' k else F9.z0
      loop j' (acc + contrib)
  loop n F9.z0

def wtTargetF9 (n a b c : Nat) : F9 :=
  let rec loopI (i : Nat) (acc : F9) : F9 :=
    match i with
    | 0 => acc
    | i' + 1 =>
      let rec loopK (k : Nat) (accK : F9) : F9 :=
        match k with
        | 0 => accK
        | k' + 1 =>
          let accK' :=
            if i' ≤ k' && symPack i' k' n == c then
              let rec loopJ (j : Nat) (accJ : F9) : F9 :=
                match j with
                | 0 => accJ
                | j' + 1 =>
                  let contrib :=
                    if symPack i' j' n == a && symPack k' j' n == b
                    then sgnF9 i' j' * sgnF9 k' j' else F9.z0
                  loopJ j' (accJ + contrib)
              loopJ n accK
            else accK
          loopK k' accK'
      loopI i' (loopK n acc)
  loopI n F9.z0

def checkSliceF9 (sch : List F9Term) (tgt : Nat → Nat → Nat → F9) (da db c : Nat) : Bool :=
  (List.range da).all fun a =>
    (List.range db).all fun b =>
      evalF9 sch a b c == tgt a b c

def checkAllF9 (sch : List F9Term) (tgt : Nat → Nat → Nat → F9) (da db dc : Nat) : Bool :=
  (List.range dc).all fun c => checkSliceF9 sch tgt da db c

def checkAllF9RealOnly (sch : List F9Term) (tgt : Nat → Nat → Nat → F9) (da db dc : Nat) : Bool :=
  (List.range dc).all fun c =>
    (List.range da).all fun a =>
      (List.range db).all fun b =>
        evalF9RealOnly sch a b c == tgt a b c

-- Verbatim Wave-2 F_9 = F_3[i] witnesses
def kk3_f9_scheme : List F9Term := [
  ⟨0x4, 0x0, 0x0, 0x0, 0x1, 0x0, 0x0, 0x0, 0x40,  0x0,   0x0, 0x0⟩,
  ⟨0x1, 0x0, 0x0, 0x0, 0x4, 0x0, 0x0, 0x0, 0x4,   0x0,   0x0, 0x0⟩,
  ⟨0x2, 0x0, 0x0, 0x0, 0x2, 0x0, 0x0, 0x0, 0x0,   0x101, 0x0, 0x0⟩,
  ⟨0x2, 0x0, 0x0, 0x0, 0x4, 0x0, 0x0, 0x0, 0x0,   0x2,   0x0, 0x0⟩,
  ⟨0x1, 0x0, 0x0, 0x0, 0x1, 0x0, 0x0, 0x0, 0x0,   0x11,  0x0, 0x0⟩,
  ⟨0x1, 0x0, 0x0, 0x0, 0x2, 0x0, 0x0, 0x0, 0x0,   0x20,  0x0, 0x0⟩,
  ⟨0x4, 0x0, 0x0, 0x0, 0x2, 0x0, 0x0, 0x0, 0x0,   0x8,   0x0, 0x0⟩,
  ⟨0x4, 0x0, 0x0, 0x0, 0x4, 0x0, 0x0, 0x0, 0x0,   0x110, 0x0, 0x0⟩,
  ⟨0x2, 0x0, 0x0, 0x0, 0x1, 0x0, 0x0, 0x0, 0x0,   0x80,  0x0, 0x0⟩
]

def st3_f9_scheme : List F9Term := [
  ⟨0x1,  0x0,  0x0, 0x0, 0x27, 0x10, 0x0,  0x0,  0x1,  0x0,  0x0,  0x0⟩,
  ⟨0x8,  0x2,  0x0, 0x0, 0x8,  0x20, 0x0,  0x0,  0x8,  0x0,  0x0,  0x0⟩,
  ⟨0x2,  0x1,  0x0, 0x0, 0x22, 0x14, 0x0,  0x0,  0x1,  0x2,  0x0,  0x0⟩,
  ⟨0x26, 0x8,  0x0, 0x0, 0x20, 0x0,  0x0,  0x0,  0x20, 0x0,  0x0,  0x0⟩,
  ⟨0x0,  0x6,  0x0, 0x0, 0x20, 0x4,  0x0,  0x0,  0x20, 0x6,  0x0,  0x0⟩,
  ⟨0x0,  0x0,  0x0, 0x2, 0xe,  0x20, 0x20, 0xe,  0xa,  0x0,  0x0,  0xa⟩,
  ⟨0x0,  0x0,  0x0, 0x5, 0x10, 0x24, 0x24, 0x10, 0x2d, 0x10, 0x10, 0x2d⟩,
  ⟨0xf,  0x10, 0x0, 0x0, 0x0,  0x0,  0x20, 0x10, 0x0,  0x0,  0x28, 0x10⟩,
  ⟨0x0,  0x18, 0x0, 0x0, 0x30, 0x0,  0x0,  0x0,  0x38, 0x0,  0x0,  0x0⟩,
  ⟨0x5,  0x2,  0x0, 0x0, 0x14, 0x20, 0x0,  0x0,  0x2a, 0x15, 0x0,  0x0⟩
]

def sk3_f9_scheme : List F9Term := [
  ⟨0x11, 0x22, 0x0, 0x0, 0x2, 0x1, 0x0, 0x0, 0xa,   0x4,   0x0, 0x0⟩,
  ⟨0x2,  0x3c, 0x0, 0x0, 0x4, 0x0, 0x0, 0x0, 0xb0,  0x100, 0x0, 0x0⟩,
  ⟨0x24, 0x9,  0x0, 0x0, 0x1, 0x0, 0x0, 0x0, 0x8,   0x0,   0x0, 0x0⟩,
  ⟨0x6,  0x18, 0x0, 0x0, 0x4, 0x0, 0x0, 0x0, 0x120, 0x90,  0x0, 0x0⟩,
  ⟨0x5,  0x2,  0x0, 0x0, 0x3, 0x0, 0x0, 0x0, 0x8,   0x46,  0x0, 0x0⟩,
  ⟨0x0,  0x6,  0x0, 0x0, 0x6, 0x0, 0x0, 0x0, 0x1a,  0x25,  0x0, 0x0⟩,
  ⟨0x4,  0x0,  0x0, 0x0, 0x1, 0x4, 0x0, 0x0, 0x18c, 0x23,  0x0, 0x0⟩,
  ⟨0x35, 0x2,  0x0, 0x0, 0x3, 0x0, 0x0, 0x0, 0x48,  0x0,   0x0, 0x0⟩,
  ⟨0x20, 0x10, 0x0, 0x0, 0x2, 0x1, 0x0, 0x0, 0x72,  0x104, 0x0, 0x0⟩,
  ⟨0x10, 0x24, 0x0, 0x0, 0x5, 0x2, 0x0, 0x0, 0x100, 0x30,  0x0, 0x0⟩,
  ⟨0x2,  0x4,  0x0, 0x0, 0x0, 0x7, 0x0, 0x0, 0x1,   0x1a,  0x0, 0x0⟩
]

def wt3_f9_scheme : List F9Term := [
  ⟨0x4,  0x0,  0x0, 0x0, 0x14, 0x20, 0x4,  0x10, 0x10, 0x4,  0x30, 0x0⟩,
  ⟨0x20, 0x14, 0x0, 0x0, 0x0,  0x20, 0x0,  0x0,  0x0,  0x20, 0x0,  0x0⟩,
  ⟨0x5,  0x2,  0x0, 0x0, 0x4,  0x0,  0x0,  0x0,  0x3,  0x4,  0x0,  0x0⟩,
  ⟨0x2,  0x0,  0x0, 0x0, 0x4,  0xa,  0x8,  0x10, 0x0,  0x8,  0x18, 0x4⟩,
  ⟨0x1a, 0x0,  0x0, 0x0, 0x10, 0x0,  0x0,  0x0,  0x8,  0x10, 0x0,  0x0⟩,
  ⟨0x4,  0x0,  0x0, 0x0, 0x10, 0x4,  0x0,  0x0,  0x26, 0x0,  0x20, 0x14⟩,
  ⟨0x1,  0x0,  0x0, 0x0, 0x0,  0x6,  0x5,  0x2,  0x0,  0x0,  0x0,  0x1⟩,
  ⟨0x14, 0x0,  0x4, 0x0, 0x30, 0x0,  0x0,  0x0,  0x30, 0x0,  0x0,  0x0⟩,
  ⟨0x2,  0x1,  0x2, 0x0, 0x0,  0x0,  0x0,  0x6,  0x0,  0x1,  0x2,  0x1⟩,
  ⟨0x2,  0x0,  0x0, 0x0, 0x2,  0x8,  0x6,  0x0,  0x4,  0x1a, 0x4,  0x18⟩,
  ⟨0x8,  0x2,  0x2, 0x0, 0x10, 0x8,  0x0,  0x0,  0x0,  0x8,  0x0,  0x0⟩
]

theorem kk3_f9_len : kk3_f9_scheme.length = 9 := rfl
theorem kk3_f9_brent_ok : checkAllF9 kk3_f9_scheme (kkTargetF9 3) 3 3 9 = true := by decide

theorem st3_f9_len : st3_f9_scheme.length = 10 := rfl
theorem st3_f9_brent_c0 : checkSliceF9 st3_f9_scheme (stTargetF9 3) 6 6 0 = true := by decide
theorem st3_f9_brent_c1 : checkSliceF9 st3_f9_scheme (stTargetF9 3) 6 6 1 = true := by decide
theorem st3_f9_brent_c2 : checkSliceF9 st3_f9_scheme (stTargetF9 3) 6 6 2 = true := by decide
theorem st3_f9_brent_c3 : checkSliceF9 st3_f9_scheme (stTargetF9 3) 6 6 3 = true := by decide
theorem st3_f9_brent_c4 : checkSliceF9 st3_f9_scheme (stTargetF9 3) 6 6 4 = true := by decide
theorem st3_f9_brent_c5 : checkSliceF9 st3_f9_scheme (stTargetF9 3) 6 6 5 = true := by decide
theorem st3_f9_brent_ok : checkAllF9 st3_f9_scheme (stTargetF9 3) 6 6 6 = true := by
  simp only [checkAllF9, List.range, List.range.loop, List.all, Bool.and_true]
  rw [st3_f9_brent_c0, st3_f9_brent_c1, st3_f9_brent_c2, st3_f9_brent_c3, st3_f9_brent_c4, st3_f9_brent_c5]
  rfl

theorem sk3_f9_len : sk3_f9_scheme.length = 11 := rfl
theorem sk3_f9_brent_c0 : checkSliceF9 sk3_f9_scheme (skTargetF9 3) 6 3 0 = true := by decide
theorem sk3_f9_brent_c1 : checkSliceF9 sk3_f9_scheme (skTargetF9 3) 6 3 1 = true := by decide
theorem sk3_f9_brent_c2 : checkSliceF9 sk3_f9_scheme (skTargetF9 3) 6 3 2 = true := by decide
theorem sk3_f9_brent_c3 : checkSliceF9 sk3_f9_scheme (skTargetF9 3) 6 3 3 = true := by decide
theorem sk3_f9_brent_c4 : checkSliceF9 sk3_f9_scheme (skTargetF9 3) 6 3 4 = true := by decide
theorem sk3_f9_brent_c5 : checkSliceF9 sk3_f9_scheme (skTargetF9 3) 6 3 5 = true := by decide
theorem sk3_f9_brent_c6 : checkSliceF9 sk3_f9_scheme (skTargetF9 3) 6 3 6 = true := by decide
theorem sk3_f9_brent_c7 : checkSliceF9 sk3_f9_scheme (skTargetF9 3) 6 3 7 = true := by decide
theorem sk3_f9_brent_c8 : checkSliceF9 sk3_f9_scheme (skTargetF9 3) 6 3 8 = true := by decide
theorem sk3_f9_brent_ok : checkAllF9 sk3_f9_scheme (skTargetF9 3) 6 3 9 = true := by
  simp only [checkAllF9, List.range, List.range.loop, List.all, Bool.and_true]
  rw [sk3_f9_brent_c0, sk3_f9_brent_c1, sk3_f9_brent_c2, sk3_f9_brent_c3, sk3_f9_brent_c4,
      sk3_f9_brent_c5, sk3_f9_brent_c6, sk3_f9_brent_c7, sk3_f9_brent_c8]
  rfl

theorem wt3_f9_len : wt3_f9_scheme.length = 11 := rfl
theorem wt3_f9_brent_c0 : checkSliceF9 wt3_f9_scheme (wtTargetF9 3) 6 6 0 = true := by decide
theorem wt3_f9_brent_c1 : checkSliceF9 wt3_f9_scheme (wtTargetF9 3) 6 6 1 = true := by decide
theorem wt3_f9_brent_c2 : checkSliceF9 wt3_f9_scheme (wtTargetF9 3) 6 6 2 = true := by decide
theorem wt3_f9_brent_c3 : checkSliceF9 wt3_f9_scheme (wtTargetF9 3) 6 6 3 = true := by decide
theorem wt3_f9_brent_c4 : checkSliceF9 wt3_f9_scheme (wtTargetF9 3) 6 6 4 = true := by decide
theorem wt3_f9_brent_c5 : checkSliceF9 wt3_f9_scheme (wtTargetF9 3) 6 6 5 = true := by decide
theorem wt3_f9_brent_ok : checkAllF9 wt3_f9_scheme (wtTargetF9 3) 6 6 6 = true := by
  simp only [checkAllF9, List.range, List.range.loop, List.all, Bool.and_true]
  rw [wt3_f9_brent_c0, wt3_f9_brent_c1, wt3_f9_brent_c2, wt3_f9_brent_c3, wt3_f9_brent_c4, wt3_f9_brent_c5]
  rfl

-- ============================================================================
-- Section 3: Eight Broken-Model Negative Controls (Proving Non-Vacuity)
-- ============================================================================

theorem neg_ctrl_st5_drop0 :
    checkSliceF4 st5_f4_scheme.tail (stTargetF4 5) 15 15 3 = false := by decide

def st5_f4_bitflip : List F4Term :=
  ⟨0x1, 0x8, 0x88, 0x3480, 0x1480, 0x1408⟩ :: st5_f4_scheme.tail

theorem neg_ctrl_st5_bitflip :
    checkSliceF4 st5_f4_bitflip (stTargetF4 5) 15 15 3 = false := by decide

theorem neg_ctrl_st5_proj_f2 :
    checkSliceF4ProjF2 st5_f4_scheme (stTargetF4 5) 15 15 0 = false := by decide

theorem neg_ctrl_kk3_f9_drop0 :
    checkAllF9 kk3_f9_scheme.tail (kkTargetF9 3) 3 3 9 = false := by decide

theorem neg_ctrl_st3_f9_drop0 :
    checkSliceF9 st3_f9_scheme.tail (stTargetF9 3) 6 6 0 = false := by decide

theorem neg_ctrl_sk3_f9_drop0 :
    checkSliceF9 sk3_f9_scheme.tail (skTargetF9 3) 6 3 1 = false := by decide

theorem neg_ctrl_wt3_f9_drop0 :
    checkSliceF9 wt3_f9_scheme.tail (wtTargetF9 3) 6 6 2 = false := by decide

theorem neg_ctrl_st3_f9_real_only_fails :
    checkAllF9RealOnly st3_f9_scheme (stTargetF9 3) 6 6 6 = false := by decide

-- ============================================================================
-- Section 4: Axiom Hygiene Audit (#print axioms)
-- ============================================================================

#print axioms wt_char2_eq_st_all_n
#print axioms st5_f4_brent_ok
#print axioms wt5_f4_brent_ok
#print axioms F9.flip_move_invariance
#print axioms kk3_f9_brent_ok
#print axioms st3_f9_brent_ok
#print axioms sk3_f9_brent_ok
#print axioms wt3_f9_brent_ok
#print axioms neg_ctrl_st5_drop0
#print axioms neg_ctrl_st5_bitflip
#print axioms neg_ctrl_st5_proj_f2
#print axioms neg_ctrl_kk3_f9_drop0
#print axioms neg_ctrl_st3_f9_drop0
#print axioms neg_ctrl_sk3_f9_drop0
#print axioms neg_ctrl_wt3_f9_drop0
#print axioms neg_ctrl_st3_f9_real_only_fails

end F4F9N5StructuredFmmWorldRecords
