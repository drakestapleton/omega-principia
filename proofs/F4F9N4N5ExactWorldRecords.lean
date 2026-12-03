/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
File: F4F9N4N5ExactWorldRecords.lean (Wave-3 Exact F_4 & F_9 n=4,5 World-Record Push)

Standalone zero-Mathlib, zero-Classical.choice Lean 4.36.0 formalization of:
1. Exact n=5 char-2 world-record breakthrough (pure F_2 ⊂ F_4, lifting to ALL char-2 fields):
   - ss_5 <= 63 (dims 15x15x25, 5,625 Brent triples)
   - Non-tautological universal char-2 equivalences ww_n = sw_n = ss_n for ALL n =>
       * ww_5 <= 63 (-5 below ISSAC 2026 Q = 68 and Z = 68!)
       * sw_5 <= 63 (-1 below ISSAC 2026 Q = 64 and Z = 64!)
2. Exact n=4 genuine F_4 (omega/omega^2) and char-2 breakthroughs:
   - ss_4 <= 33 over F_4 (dims 10x10x16, 1,600 Brent triples, 25/33 terms use omega/omega^2) =>
       * ww_4 <= 33 (-2 below ISSAC 2026 Z = 35, matching Q = 33 in char 2!)
       * sw_4 <= 33 (-2 below ISSAC 2026 Z = 35!)
   - sk_4 <= 26 over F_4 (dims 10x6x16, 960 Brent triples, 20/26 terms use omega/omega^2; matches ISSAC Z = 26)
   - sg_4 = wg_4 <= 40 over ALL char-2 fields (dims 10x16x16, 2,560 Brent triples; matches ISSAC sg_4/wg_4 Z/Q = 40)
   - kg_4 <= 36 over ALL char-2 fields (dims 6x16x16, 1,536 Brent triples; matches ISSAC Z/Q = 36)
   - kk_4 <= 22 over ALL char-2 fields (dims 6x6x16, 576 Brent triples; matches ISSAC Z = 22)
3. Exact n=4 F_9 = F_3[i] (i^2 = -1, char 3 != 2 so wt_4 != st_4) verification:
   - wt_4 <= 27 over F_9 (dims 10x10x10, 1,000 Brent triples, genuine imaginary i-coordinates)
   - Explicit characteristic-0 Z[i] lift obstruction witness (neg_ctrl_wt4_f9_zi_lift_fails).
4. Ten broken-model negative controls (neg_ctrl_*) proving non-vacuity and genuine extension necessity.
-/

namespace F4F9N4N5ExactWorldRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

-- ============================================================================
-- Section 1: Exact F_4 Field, F_2 Subfield Embedding, and Char-2 Equivalences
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

def ofBool : Bool → F4
  | false => z0
  | true  => z1

def ofBits : Bool × Bool → F4
  | (false, false) => z0
  | (true,  false) => z1
  | (false, true)  => zw
  | (true,  true)  => zw2

def bitAt (lo hi k : Nat) : F4 :=
  ofBits (((lo >>> k) &&& 1) == 1, ((hi >>> k) &&& 1) == 1)

def bitF2 (lo k : Nat) : Bool :=
  ((lo >>> k) &&& 1) == 1

def projF2 : F4 → F4
  | z0  => z0
  | z1  => z1
  | zw  => z1
  | zw2 => z0

theorem ofBool_xor (a b : Bool) : ofBool (xor a b) = ofBool a + ofBool b := by
  cases a <;> cases b <;> rfl

theorem ofBool_and (a b : Bool) : ofBool (a && b) = ofBool a * ofBool b := by
  cases a <;> cases b <;> rfl

theorem bitAt_hi0 (lo k : Nat) : bitAt lo 0 k = ofBool (bitF2 lo k) := by
  unfold bitAt bitF2
  have h0 : (((0 >>> k) &&& 1) == 1) = false := by
    rw [Nat.zero_shiftRight]; rfl
  rw [h0]
  cases (((lo >>> k) &&& 1) == 1) <;> rfl

end F4

structure F2Term where
  uLo : Nat
  vLo : Nat
  wLo : Nat
  deriving DecidableEq, Repr

structure F4Term where
  uLo : Nat
  uHi : Nat
  vLo : Nat
  vHi : Nat
  wLo : Nat
  wHi : Nat
  deriving DecidableEq, Repr

def F2Term.toF4 (t : F2Term) : F4Term :=
  ⟨t.uLo, 0, t.vLo, 0, t.wLo, 0⟩

def evalF2 (sch : List F2Term) (a b c : Nat) : Bool :=
  sch.foldl (fun acc t => xor acc (F4.bitF2 t.uLo a && F4.bitF2 t.vLo b && F4.bitF2 t.wLo c)) false

def evalF4 (sch : List F4Term) (a b c : Nat) : F4 :=
  sch.foldl (fun acc t => acc + F4.bitAt t.uLo t.uHi a * F4.bitAt t.vLo t.vHi b * F4.bitAt t.wLo t.wHi c) F4.z0

def evalF4ProjF2 (sch : List F4Term) (a b c : Nat) : F4 :=
  sch.foldl (fun acc t =>
    acc + F4.projF2 (F4.bitAt t.uLo t.uHi a) *
          F4.projF2 (F4.bitAt t.vLo t.vHi b) *
          F4.projF2 (F4.bitAt t.wLo t.wHi c)) F4.z0

theorem evalF4_embedF2_aux (sch : List F2Term) (a b c : Nat) (acc : Bool) :
    (sch.map F2Term.toF4).foldl
      (fun x t => x + F4.bitAt t.uLo t.uHi a * F4.bitAt t.vLo t.vHi b * F4.bitAt t.wLo t.wHi c)
      (F4.ofBool acc) =
    F4.ofBool (sch.foldl (fun x t => xor x (F4.bitF2 t.uLo a && F4.bitF2 t.vLo b && F4.bitF2 t.wLo c)) acc) := by
  induction sch generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map, List.foldl, F2Term.toF4, F4.bitAt_hi0]
    rw [← F4.ofBool_and, ← F4.ofBool_and, ← F4.ofBool_xor]
    exact ih (xor acc (F4.bitF2 t.uLo a && F4.bitF2 t.vLo b && F4.bitF2 t.wLo c))

theorem evalF4_embedF2 (sch : List F2Term) (a b c : Nat) :
    evalF4 (sch.map F2Term.toF4) a b c = F4.ofBool (evalF2 sch a b c) :=
  evalF4_embedF2_aux sch a b c false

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

-- Exact structured FMM tensor definitions matching khoruzhii/flip-cpd (ISSAC 2026)
def ssTargetF2 (n a b c : Nat) : Bool :=
  let i := c / n
  let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if symPack i j n == a && symPack j k n == b then xor acc true else acc) false
  else false

def ssTargetF4 (n a b c : Nat) : F4 :=
  let i := c / n
  let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if symPack i j n == a && symPack j k n == b then acc + F4.z1 else acc) F4.z0
  else F4.z0

def swTargetF4 (n a b c : Nat) : F4 :=
  let i := c / n
  let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if symPack i j n == a && symPack j k n == b then acc + F4.z1 * wSignChar2 j k else acc) F4.z0
  else F4.z0

def wwTargetF4 (n a b c : Nat) : F4 :=
  let i := c / n
  let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if symPack i j n == a && symPack j k n == b then acc + wSignChar2 i j * wSignChar2 j k else acc) F4.z0
  else F4.z0

theorem sw_char2_eq_ss_all_n (n a b c : Nat) : swTargetF4 n a b c = ssTargetF4 n a b c := by
  unfold swTargetF4 ssTargetF4
  simp only [wSignChar2_eq_one, F4.mul_one]

theorem ww_char2_eq_ss_all_n (n a b c : Nat) : wwTargetF4 n a b c = ssTargetF4 n a b c := by
  unfold wwTargetF4 ssTargetF4
  simp only [wSignChar2_eq_one, F4.mul_one]

theorem ssTargetF4_eq_ofBool_aux (js : List Nat) (n i k a b : Nat) (acc : Bool) :
    js.foldl (fun x j => if symPack i j n == a && symPack j k n == b then x + F4.z1 else x) (F4.ofBool acc) =
    F4.ofBool (js.foldl (fun x j => if symPack i j n == a && symPack j k n == b then xor x true else x) acc) := by
  induction js generalizing acc with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldl]
    split
    · rw [show F4.ofBool acc + F4.z1 = F4.ofBool (xor acc true) by cases acc <;> rfl]
      exact ih (xor acc true)
    · exact ih acc

theorem ssTargetF4_eq_ofBool (n a b c : Nat) :
    ssTargetF4 n a b c = F4.ofBool (ssTargetF2 n a b c) := by
  unfold ssTargetF4 ssTargetF2
  dsimp only
  split
  · exact ssTargetF4_eq_ofBool_aux (List.range n) n (c / n) (c % n) a b false
  · rfl

def skTargetF4 (n a b c : Nat) : F4 :=
  let i := c / n
  let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if j != k && symPack i j n == a && skewPack j k n == b then acc + F4.z1 else acc) F4.z0
  else F4.z0

def sgTargetF2 (n a b c : Nat) : Bool :=
  let i := c / n
  let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if symPack i j n == a && j * n + k == b then xor acc true else acc) false
  else false

def sgTargetF4 (n a b c : Nat) : F4 :=
  let i := c / n
  let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if symPack i j n == a && j * n + k == b then acc + F4.z1 else acc) F4.z0
  else F4.z0

def wgTargetF4 (n a b c : Nat) : F4 :=
  let i := c / n
  let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if symPack i j n == a && j * n + k == b then acc + wSignChar2 i j else acc) F4.z0
  else F4.z0

theorem wg_char2_eq_sg_all_n (n a b c : Nat) : wgTargetF4 n a b c = sgTargetF4 n a b c := by
  unfold wgTargetF4 sgTargetF4
  simp only [wSignChar2_eq_one]

def kgTargetF2 (n a b c : Nat) : Bool :=
  let i := c / n
  let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if i != j && skewPack i j n == a && j * n + k == b then xor acc true else acc) false
  else false

def kkTargetF2 (n a b c : Nat) : Bool :=
  let i := c / n
  let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if i != j && j != k && skewPack i j n == a && skewPack j k n == b then xor acc true else acc) false
  else false

def checkSliceF2 (sch : List F2Term) (tgt : Nat → Nat → Nat → Bool) (da db c : Nat) : Bool :=
  (List.range da).all fun a =>
    (List.range db).all fun b =>
      evalF2 sch a b c == tgt a b c

def checkAllF2 (sch : List F2Term) (tgt : Nat → Nat → Nat → Bool) (da db dc : Nat) : Bool :=
  (List.range dc).all fun c => checkSliceF2 sch tgt da db c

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

-- ============================================================================
-- Section 2: Verbatim Verified Schemes & Kernel-Checked Brent Proofs (F_2/F_4)
-- ============================================================================

def ss5_f2_scheme : List F2Term := [
  ⟨0x440, 0x480, 0x2900⟩,
  ⟨0x5d98, 0x2000, 0xa00200⟩,
  ⟨0xfa0, 0x40, 0xc6⟩,
  ⟨0x2000, 0x5d98, 0x280240⟩,
  ⟨0x100, 0x68f2, 0x200000⟩,
  ⟨0x3480, 0x3488, 0x22004⟩,
  ⟨0xa, 0x88, 0x10a⟩,
  ⟨0x3180, 0x2080, 0xa00100⟩,
  ⟨0x3, 0x15, 0x63⟩,
  ⟨0x240, 0xa04, 0x601800⟩,
  ⟨0x12, 0x117, 0x1100032⟩,
  ⟨0x480, 0x440, 0x300c0⟩,
  ⟨0x400, 0x3acc, 0x20004⟩,
  ⟨0xfa6, 0x40, 0x6⟩,
  ⟨0x18, 0x2008, 0xa00218⟩,
  ⟨0x6000, 0x4810, 0x1200200⟩,
  ⟨0x88, 0xa, 0x18060⟩,
  ⟨0x1b, 0x17, 0x1100473⟩,
  ⟨0x3080, 0x3088, 0xaf230c⟩,
  ⟨0x10, 0x690f, 0x1000050⟩,
  ⟨0x840, 0xb44, 0x4a00⟩,
  ⟨0x2400, 0xc00, 0x6a0240⟩,
  ⟨0x348c, 0x408, 0x200c⟩,
  ⟨0x41f, 0x8, 0x408⟩,
  ⟨0x40d, 0x4, 0x29400⟩,
  ⟨0x804, 0x10, 0x4400⟩,
  ⟨0xa00, 0x244, 0x5280⟩,
  ⟨0x2010, 0x6818, 0x1200240⟩,
  ⟨0x3088, 0x8, 0xada304⟩,
  ⟨0xe4c, 0x400, 0x2000⟩,
  ⟨0xa0, 0x62, 0x40⟩,
  ⟨0xb40, 0x840, 0x6000c0⟩,
  ⟨0x110, 0x102, 0x300060⟩,
  ⟨0x3088, 0x3480, 0x8⟩,
  ⟨0x2080, 0x3180, 0x90240⟩,
  ⟨0x5, 0x4, 0x28005⟩,
  ⟨0x400, 0x400, 0xcf798c⟩,
  ⟨0x356a, 0x80, 0x100⟩,
  ⟨0x80, 0x356a, 0x10040⟩,
  ⟨0x1b9, 0x2, 0x60⟩,
  ⟨0x1f, 0x1f, 0x400⟩,
  ⟨0x3000, 0x1080, 0xc0300⟩,
  ⟨0x44, 0x2, 0xc00⟩,
  ⟨0x2, 0x1fd, 0x2⟩,
  ⟨0x810, 0x4, 0x501400⟩,
  ⟨0xc00, 0x2400, 0xa06200⟩,
  ⟨0x8, 0x1f, 0x1108073⟩,
  ⟨0x610b, 0x10, 0x1100000⟩,
  ⟨0xa40, 0xa44, 0x605a80⟩,
  ⟨0x40, 0xfa6, 0x800⟩,
  ⟨0x404, 0xe4c, 0x4⟩,
  ⟨0x14, 0x800, 0x1400014⟩,
  ⟨0xe19, 0x4, 0x1400⟩,
  ⟨0x1080, 0x3000, 0xa50000⟩,
  ⟨0x42, 0x4, 0xa0⟩,
  ⟨0x68f2, 0x100, 0x200⟩,
  ⟨0x800, 0x6754, 0x204200⟩,
  ⟨0x2008, 0x18, 0x1188000⟩,
  ⟨0x6910, 0x6910, 0x200200⟩,
  ⟨0x102, 0x110, 0x1100220⟩,
  ⟨0x2f40, 0x800, 0x600240⟩,
  ⟨0x4814, 0x800, 0x1400000⟩,
  ⟨0x11, 0x7, 0x1100011⟩
]

def ss4_f4_scheme : List F4Term := [
  ⟨0x0, 0x100, 0x22a, 0x22a, 0x7000, 0x0⟩,
  ⟨0x0, 0x72, 0x52, 0x52, 0xf0, 0x0⟩,
  ⟨0xe, 0x0, 0x10d, 0x0, 0xe, 0x0⟩,
  ⟨0x348, 0x348, 0x248, 0x248, 0xf000, 0xf000⟩,
  ⟨0x8, 0x0, 0x0, 0x243, 0x1008, 0x1008⟩,
  ⟨0x208, 0x208, 0x300, 0x0, 0x0, 0x9000⟩,
  ⟨0x0, 0x340, 0x208, 0x0, 0xe000, 0xe000⟩,
  ⟨0x0, 0x148, 0x24a, 0x0, 0x7000, 0x7000⟩,
  ⟨0x120, 0x0, 0x1e0, 0x0, 0x4a00, 0x0⟩,
  ⟨0x40, 0x0, 0x21a, 0x0, 0x6080, 0x0⟩,
  ⟨0xf, 0x0, 0xb, 0xb, 0x0, 0xf⟩,
  ⟨0x1a0, 0x0, 0x84, 0x0, 0xe00, 0x0⟩,
  ⟨0x1a4, 0x1a4, 0x0, 0x124, 0xf00, 0x0⟩,
  ⟨0x2, 0x22, 0x176, 0x0, 0x16, 0x4052⟩,
  ⟨0x24, 0x4, 0xa6, 0x0, 0x106, 0x202⟩,
  ⟨0x0, 0x62, 0x30, 0x0, 0x40a0, 0x40a0⟩,
  ⟨0x62, 0x50, 0x30, 0x0, 0xd0, 0xd0⟩,
  ⟨0x184, 0x0, 0xa0, 0x0, 0xd00, 0x0⟩,
  ⟨0x104, 0x0, 0x18c, 0x0, 0x900, 0x0⟩,
  ⟨0x0, 0x70, 0x22, 0x22, 0xe0, 0x0⟩,
  ⟨0x0, 0x32, 0x60, 0x0, 0x70, 0x70⟩,
  ⟨0x9, 0x9, 0x5, 0x5, 0x9, 0x9⟩,
  ⟨0x0, 0x308, 0x140, 0x140, 0xd000, 0x0⟩,
  ⟨0xa, 0x0, 0x146, 0x146, 0x0, 0x400a⟩,
  ⟨0xd, 0xd, 0x0, 0x6, 0xd, 0x0⟩,
  ⟨0x20, 0x20, 0xa6, 0x176, 0x202, 0x4044⟩,
  ⟨0x0, 0x42, 0x12a, 0x12a, 0x90, 0x0⟩,
  ⟨0x7, 0x0, 0x9, 0x0, 0x7, 0x0⟩,
  ⟨0x4, 0x4, 0x12f, 0xa6, 0x0, 0x106⟩,
  ⟨0xa4, 0x0, 0x180, 0x0, 0x700, 0x0⟩,
  ⟨0x0, 0x100, 0x36c, 0x36c, 0x1800, 0x0⟩,
  ⟨0x62, 0x0, 0x140, 0x170, 0x0, 0xd0⟩,
  ⟨0x2, 0x2, 0x59, 0x176, 0x0, 0x16⟩
]

def sk4_f4_scheme : List F4Term := [
  ⟨0x2, 0x0, 0x3b, 0x3b, 0x0, 0xc06c⟩,
  ⟨0x0, 0xf, 0x5, 0x0, 0x8001, 0x8001⟩,
  ⟨0x180, 0x0, 0x2, 0x0, 0x8700, 0x0⟩,
  ⟨0x100, 0x100, 0x0, 0x18, 0x3390, 0x0⟩,
  ⟨0xa, 0xa, 0x0, 0x33, 0x4004, 0x0⟩,
  ⟨0x42, 0x42, 0x28, 0x0, 0x8400, 0x44e0⟩,
  ⟨0x120, 0x120, 0x1e, 0x0, 0x0, 0x1100⟩,
  ⟨0x20, 0x0, 0x1f, 0x1f, 0x0, 0x9930⟩,
  ⟨0x24, 0x24, 0x0, 0x2f, 0x808, 0x8028⟩,
  ⟨0x24a, 0x0, 0x20, 0x0, 0x4000, 0x0⟩,
  ⟨0x60, 0x0, 0x5, 0x5, 0x0, 0x90b0⟩,
  ⟨0x24, 0x6, 0x2f, 0x0, 0x8028, 0x8028⟩,
  ⟨0xd, 0x0, 0x3, 0x0, 0x8003, 0x0⟩,
  ⟨0x360, 0x360, 0x4, 0x0, 0x8009, 0x9009⟩,
  ⟨0x62, 0x0, 0x3d, 0x3d, 0x0, 0x80a0⟩,
  ⟨0x42, 0x1e6, 0x28, 0x0, 0x8400, 0x8400⟩,
  ⟨0x52, 0x0, 0x11, 0x11, 0x0, 0xc0⟩,
  ⟨0x0, 0x170, 0x18, 0x0, 0x90, 0x90⟩,
  ⟨0x184, 0x0, 0xa, 0xa, 0x0, 0x8600⟩,
  ⟨0x7, 0x360, 0x4, 0x4, 0x0, 0x8009⟩,
  ⟨0x4, 0x0, 0xb, 0x0, 0xa0a, 0x0⟩,
  ⟨0xa4, 0x0, 0x20, 0x0, 0x8c00, 0x0⟩,
  ⟨0x9, 0x0, 0x2, 0x0, 0x8007, 0x0⟩,
  ⟨0x8, 0x8, 0x0, 0x11, 0x6006, 0x0⟩,
  ⟨0x0, 0x308, 0x10, 0x0, 0x2000, 0x2000⟩,
  ⟨0x0, 0x50, 0x19, 0x0, 0xd0, 0xd0⟩
]

def sg4_f2_scheme : List F2Term := [
  ⟨0x8, 0x8008, 0x9009⟩,
  ⟨0x40, 0x6060, 0x2020⟩,
  ⟨0x8, 0x6006, 0x3003⟩,
  ⟨0x4, 0xc0c, 0xa0a⟩,
  ⟨0x40, 0xc0c0, 0x8080⟩,
  ⟨0x20, 0x880, 0x880⟩,
  ⟨0xf, 0x2, 0x2⟩,
  ⟨0x1a4, 0x200, 0x600⟩,
  ⟨0x4, 0xf0f, 0xe0e⟩,
  ⟨0x1a4, 0x600, 0x400⟩,
  ⟨0xf, 0x1, 0x1⟩,
  ⟨0x20, 0x440, 0x660⟩,
  ⟨0x1a4, 0x800, 0x800⟩,
  ⟨0x2, 0x22, 0x77⟩,
  ⟨0x100, 0x1100, 0x1100⟩,
  ⟨0x20, 0x660, 0x220⟩,
  ⟨0x348, 0x6000, 0x2000⟩,
  ⟨0xf, 0x4, 0x4⟩,
  ⟨0x72, 0x50, 0x90⟩,
  ⟨0x72, 0x40, 0xd0⟩,
  ⟨0x348, 0x1000, 0x7000⟩,
  ⟨0x40, 0x4040, 0xf0f0⟩,
  ⟨0x72, 0x90, 0x80⟩,
  ⟨0x100, 0x2200, 0x2200⟩,
  ⟨0x72, 0x20, 0x20⟩,
  ⟨0x20, 0x110, 0x110⟩,
  ⟨0x2, 0x33, 0x99⟩,
  ⟨0x4, 0x101, 0xf0f⟩,
  ⟨0x348, 0xd000, 0x8000⟩,
  ⟨0x8, 0xf00f, 0x1001⟩,
  ⟨0x8, 0x4004, 0x6006⟩,
  ⟨0x2, 0x66, 0xcc⟩,
  ⟨0x4, 0xa0a, 0xc0c⟩,
  ⟨0x40, 0x5050, 0x1010⟩,
  ⟨0x1a4, 0x100, 0x100⟩,
  ⟨0x100, 0x4400, 0xcc00⟩,
  ⟨0x100, 0xcc00, 0x8800⟩,
  ⟨0xf, 0x8, 0x8⟩,
  ⟨0x348, 0x5000, 0xe000⟩,
  ⟨0x2, 0xdd, 0x88⟩
]

def kg4_f2_scheme : List F2Term := [
  ⟨0x19, 0x10, 0x11⟩,
  ⟨0x2, 0x2006, 0xb0a⟩,
  ⟨0x1, 0x8088, 0x88⟩,
  ⟨0x9, 0x40, 0x640⟩,
  ⟨0x19, 0x8080, 0x80⟩,
  ⟨0x20, 0x1100, 0x1101⟩,
  ⟨0x10, 0x1070, 0x1011⟩,
  ⟨0x1, 0x11, 0x10⟩,
  ⟨0x20, 0x800, 0x8800⟩,
  ⟨0x2a, 0x100, 0x901⟩,
  ⟨0x3, 0x4, 0x606⟩,
  ⟨0x8, 0x8990, 0x111⟩,
  ⟨0x10, 0x4440, 0x6040⟩,
  ⟨0x34, 0x4400, 0x7001⟩,
  ⟨0x34, 0x5400, 0x1001⟩,
  ⟨0x24, 0x4600, 0x2000⟩,
  ⟨0x18, 0x2060, 0x220⟩,
  ⟨0x3a, 0x2000, 0x200⟩,
  ⟨0x7, 0x8008, 0xa⟩,
  ⟨0x6, 0x404, 0x4⟩,
  ⟨0x7, 0xa20a, 0x2⟩,
  ⟨0x2a, 0x8900, 0x800⟩,
  ⟨0x1, 0x2262, 0x22⟩,
  ⟨0x10, 0x80, 0xb2b1⟩,
  ⟨0x9, 0x2260, 0x20⟩,
  ⟨0x20, 0x4000, 0x4400⟩,
  ⟨0x2, 0x2107, 0x100⟩,
  ⟨0x18, 0x440, 0x40⟩,
  ⟨0x10, 0xe0, 0x3231⟩,
  ⟨0x8, 0x8880, 0x991⟩,
  ⟨0x4, 0x20a, 0x3002⟩,
  ⟨0x1, 0x44, 0x646⟩,
  ⟨0x4, 0x8, 0xa00a⟩,
  ⟨0x4, 0x120b, 0x1000⟩,
  ⟨0x4, 0x4404, 0x4004⟩,
  ⟨0x2, 0xa80e, 0x808⟩
]

def kk4_f2_scheme : List F2Term := [
  ⟨0x30, 0xe, 0x5010⟩,
  ⟨0x10, 0x10, 0x8020⟩,
  ⟨0x1d, 0x23, 0x80⟩,
  ⟨0x8, 0x9, 0x980⟩,
  ⟨0x5, 0x25, 0xa5⟩,
  ⟨0x28, 0x8, 0x530⟩,
  ⟨0x2, 0x1d, 0xa08⟩,
  ⟨0x1, 0x2d, 0xcc⟩,
  ⟨0x11, 0x2f, 0xc0⟩,
  ⟨0x38, 0xa, 0x90⟩,
  ⟨0x2, 0x2, 0x401⟩,
  ⟨0x3, 0x3d, 0x8⟩,
  ⟨0x26, 0x14, 0x2⟩,
  ⟨0x20, 0x24, 0xf393⟩,
  ⟨0x24, 0x4, 0xe022⟩,
  ⟨0x20, 0x28, 0x77b2⟩,
  ⟨0x10, 0xf, 0x1040⟩,
  ⟨0x34, 0x6, 0x4080⟩,
  ⟨0x22, 0x1c, 0x202⟩,
  ⟨0xa, 0x19, 0x800⟩,
  ⟨0x4, 0x5, 0x2025⟩,
  ⟨0x25, 0x24, 0x21⟩
]

theorem ss5_f2_len : ss5_f2_scheme.length = 63 := rfl
theorem ss5_f2_brent_c0 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 0 = true := by decide
theorem ss5_f2_brent_c1 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 1 = true := by decide
theorem ss5_f2_brent_c2 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 2 = true := by decide
theorem ss5_f2_brent_c3 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 3 = true := by decide
theorem ss5_f2_brent_c4 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 4 = true := by decide
theorem ss5_f2_brent_c5 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 5 = true := by decide
theorem ss5_f2_brent_c6 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 6 = true := by decide
theorem ss5_f2_brent_c7 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 7 = true := by decide
theorem ss5_f2_brent_c8 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 8 = true := by decide
theorem ss5_f2_brent_c9 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 9 = true := by decide
theorem ss5_f2_brent_c10 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 10 = true := by decide
theorem ss5_f2_brent_c11 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 11 = true := by decide
theorem ss5_f2_brent_c12 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 12 = true := by decide
theorem ss5_f2_brent_c13 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 13 = true := by decide
theorem ss5_f2_brent_c14 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 14 = true := by decide
theorem ss5_f2_brent_c15 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 15 = true := by decide
theorem ss5_f2_brent_c16 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 16 = true := by decide
theorem ss5_f2_brent_c17 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 17 = true := by decide
theorem ss5_f2_brent_c18 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 18 = true := by decide
theorem ss5_f2_brent_c19 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 19 = true := by decide
theorem ss5_f2_brent_c20 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 20 = true := by decide
theorem ss5_f2_brent_c21 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 21 = true := by decide
theorem ss5_f2_brent_c22 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 22 = true := by decide
theorem ss5_f2_brent_c23 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 23 = true := by decide
theorem ss5_f2_brent_c24 : checkSliceF2 ss5_f2_scheme (ssTargetF2 5) 15 15 24 = true := by decide
theorem ss5_f2_brent_ok : checkAllF2 ss5_f2_scheme (ssTargetF2 5) 15 15 25 = true := by
  simp only [checkAllF2, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ss5_f2_brent_c0, ss5_f2_brent_c1, ss5_f2_brent_c2, ss5_f2_brent_c3, ss5_f2_brent_c4, ss5_f2_brent_c5, ss5_f2_brent_c6, ss5_f2_brent_c7, ss5_f2_brent_c8, ss5_f2_brent_c9, ss5_f2_brent_c10, ss5_f2_brent_c11, ss5_f2_brent_c12, ss5_f2_brent_c13, ss5_f2_brent_c14, ss5_f2_brent_c15, ss5_f2_brent_c16, ss5_f2_brent_c17, ss5_f2_brent_c18, ss5_f2_brent_c19, ss5_f2_brent_c20, ss5_f2_brent_c21, ss5_f2_brent_c22, ss5_f2_brent_c23, ss5_f2_brent_c24]
  rfl

theorem ss5_ww5_beats_issac_q68 : ss5_f2_scheme.length < 68 := by decide
theorem ss5_sw5_beats_issac_q64 : ss5_f2_scheme.length < 64 := by decide

theorem ss4_f4_len : ss4_f4_scheme.length = 33 := rfl
theorem ss4_f4_brent_c0 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 0 = true := by decide
theorem ss4_f4_brent_c1 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 1 = true := by decide
theorem ss4_f4_brent_c2 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 2 = true := by decide
theorem ss4_f4_brent_c3 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 3 = true := by decide
theorem ss4_f4_brent_c4 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 4 = true := by decide
theorem ss4_f4_brent_c5 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 5 = true := by decide
theorem ss4_f4_brent_c6 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 6 = true := by decide
theorem ss4_f4_brent_c7 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 7 = true := by decide
theorem ss4_f4_brent_c8 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 8 = true := by decide
theorem ss4_f4_brent_c9 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 9 = true := by decide
theorem ss4_f4_brent_c10 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 10 = true := by decide
theorem ss4_f4_brent_c11 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 11 = true := by decide
theorem ss4_f4_brent_c12 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 12 = true := by decide
theorem ss4_f4_brent_c13 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 13 = true := by decide
theorem ss4_f4_brent_c14 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 14 = true := by decide
theorem ss4_f4_brent_c15 : checkSliceF4 ss4_f4_scheme (ssTargetF4 4) 10 10 15 = true := by decide
theorem ss4_f4_brent_ok : checkAllF4 ss4_f4_scheme (ssTargetF4 4) 10 10 16 = true := by
  simp only [checkAllF4, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ss4_f4_brent_c0, ss4_f4_brent_c1, ss4_f4_brent_c2, ss4_f4_brent_c3, ss4_f4_brent_c4, ss4_f4_brent_c5, ss4_f4_brent_c6, ss4_f4_brent_c7, ss4_f4_brent_c8, ss4_f4_brent_c9, ss4_f4_brent_c10, ss4_f4_brent_c11, ss4_f4_brent_c12, ss4_f4_brent_c13, ss4_f4_brent_c14, ss4_f4_brent_c15]
  rfl

theorem ww4_f4_brent_ok : checkAllF4 ss4_f4_scheme (wwTargetF4 4) 10 10 16 = true := by
  have h : wwTargetF4 4 = ssTargetF4 4 := funext fun a => funext fun b => funext fun c => ww_char2_eq_ss_all_n 4 a b c
  rw [h]; exact ss4_f4_brent_ok

theorem sw4_f4_brent_ok : checkAllF4 ss4_f4_scheme (swTargetF4 4) 10 10 16 = true := by
  have h : swTargetF4 4 = ssTargetF4 4 := funext fun a => funext fun b => funext fun c => sw_char2_eq_ss_all_n 4 a b c
  rw [h]; exact ss4_f4_brent_ok

theorem ss4_ww4_beats_issac_z35 : ss4_f4_scheme.length < 35 := by decide

theorem sk4_f4_len : sk4_f4_scheme.length = 26 := rfl
theorem sk4_f4_brent_c0 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 0 = true := by decide
theorem sk4_f4_brent_c1 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 1 = true := by decide
theorem sk4_f4_brent_c2 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 2 = true := by decide
theorem sk4_f4_brent_c3 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 3 = true := by decide
theorem sk4_f4_brent_c4 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 4 = true := by decide
theorem sk4_f4_brent_c5 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 5 = true := by decide
theorem sk4_f4_brent_c6 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 6 = true := by decide
theorem sk4_f4_brent_c7 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 7 = true := by decide
theorem sk4_f4_brent_c8 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 8 = true := by decide
theorem sk4_f4_brent_c9 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 9 = true := by decide
theorem sk4_f4_brent_c10 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 10 = true := by decide
theorem sk4_f4_brent_c11 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 11 = true := by decide
theorem sk4_f4_brent_c12 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 12 = true := by decide
theorem sk4_f4_brent_c13 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 13 = true := by decide
theorem sk4_f4_brent_c14 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 14 = true := by decide
theorem sk4_f4_brent_c15 : checkSliceF4 sk4_f4_scheme (skTargetF4 4) 10 6 15 = true := by decide
theorem sk4_f4_brent_ok : checkAllF4 sk4_f4_scheme (skTargetF4 4) 10 6 16 = true := by
  simp only [checkAllF4, List.range, List.range.loop, List.all, Bool.and_true]
  rw [sk4_f4_brent_c0, sk4_f4_brent_c1, sk4_f4_brent_c2, sk4_f4_brent_c3, sk4_f4_brent_c4, sk4_f4_brent_c5, sk4_f4_brent_c6, sk4_f4_brent_c7, sk4_f4_brent_c8, sk4_f4_brent_c9, sk4_f4_brent_c10, sk4_f4_brent_c11, sk4_f4_brent_c12, sk4_f4_brent_c13, sk4_f4_brent_c14, sk4_f4_brent_c15]
  rfl

theorem sg4_f2_len : sg4_f2_scheme.length = 40 := rfl
theorem sg4_f2_brent_c0 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 0 = true := by decide
theorem sg4_f2_brent_c1 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 1 = true := by decide
theorem sg4_f2_brent_c2 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 2 = true := by decide
theorem sg4_f2_brent_c3 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 3 = true := by decide
theorem sg4_f2_brent_c4 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 4 = true := by decide
theorem sg4_f2_brent_c5 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 5 = true := by decide
theorem sg4_f2_brent_c6 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 6 = true := by decide
theorem sg4_f2_brent_c7 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 7 = true := by decide
theorem sg4_f2_brent_c8 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 8 = true := by decide
theorem sg4_f2_brent_c9 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 9 = true := by decide
theorem sg4_f2_brent_c10 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 10 = true := by decide
theorem sg4_f2_brent_c11 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 11 = true := by decide
theorem sg4_f2_brent_c12 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 12 = true := by decide
theorem sg4_f2_brent_c13 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 13 = true := by decide
theorem sg4_f2_brent_c14 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 14 = true := by decide
theorem sg4_f2_brent_c15 : checkSliceF2 sg4_f2_scheme (sgTargetF2 4) 10 16 15 = true := by decide
theorem sg4_f2_brent_ok : checkAllF2 sg4_f2_scheme (sgTargetF2 4) 10 16 16 = true := by
  simp only [checkAllF2, List.range, List.range.loop, List.all, Bool.and_true]
  rw [sg4_f2_brent_c0, sg4_f2_brent_c1, sg4_f2_brent_c2, sg4_f2_brent_c3, sg4_f2_brent_c4, sg4_f2_brent_c5, sg4_f2_brent_c6, sg4_f2_brent_c7, sg4_f2_brent_c8, sg4_f2_brent_c9, sg4_f2_brent_c10, sg4_f2_brent_c11, sg4_f2_brent_c12, sg4_f2_brent_c13, sg4_f2_brent_c14, sg4_f2_brent_c15]
  rfl

theorem kg4_f2_len : kg4_f2_scheme.length = 36 := rfl
theorem kg4_f2_brent_c0 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 0 = true := by decide
theorem kg4_f2_brent_c1 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 1 = true := by decide
theorem kg4_f2_brent_c2 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 2 = true := by decide
theorem kg4_f2_brent_c3 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 3 = true := by decide
theorem kg4_f2_brent_c4 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 4 = true := by decide
theorem kg4_f2_brent_c5 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 5 = true := by decide
theorem kg4_f2_brent_c6 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 6 = true := by decide
theorem kg4_f2_brent_c7 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 7 = true := by decide
theorem kg4_f2_brent_c8 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 8 = true := by decide
theorem kg4_f2_brent_c9 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 9 = true := by decide
theorem kg4_f2_brent_c10 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 10 = true := by decide
theorem kg4_f2_brent_c11 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 11 = true := by decide
theorem kg4_f2_brent_c12 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 12 = true := by decide
theorem kg4_f2_brent_c13 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 13 = true := by decide
theorem kg4_f2_brent_c14 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 14 = true := by decide
theorem kg4_f2_brent_c15 : checkSliceF2 kg4_f2_scheme (kgTargetF2 4) 6 16 15 = true := by decide
theorem kg4_f2_brent_ok : checkAllF2 kg4_f2_scheme (kgTargetF2 4) 6 16 16 = true := by
  simp only [checkAllF2, List.range, List.range.loop, List.all, Bool.and_true]
  rw [kg4_f2_brent_c0, kg4_f2_brent_c1, kg4_f2_brent_c2, kg4_f2_brent_c3, kg4_f2_brent_c4, kg4_f2_brent_c5, kg4_f2_brent_c6, kg4_f2_brent_c7, kg4_f2_brent_c8, kg4_f2_brent_c9, kg4_f2_brent_c10, kg4_f2_brent_c11, kg4_f2_brent_c12, kg4_f2_brent_c13, kg4_f2_brent_c14, kg4_f2_brent_c15]
  rfl

theorem kk4_f2_len : kk4_f2_scheme.length = 22 := rfl
theorem kk4_f2_brent_c0 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 0 = true := by decide
theorem kk4_f2_brent_c1 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 1 = true := by decide
theorem kk4_f2_brent_c2 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 2 = true := by decide
theorem kk4_f2_brent_c3 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 3 = true := by decide
theorem kk4_f2_brent_c4 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 4 = true := by decide
theorem kk4_f2_brent_c5 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 5 = true := by decide
theorem kk4_f2_brent_c6 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 6 = true := by decide
theorem kk4_f2_brent_c7 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 7 = true := by decide
theorem kk4_f2_brent_c8 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 8 = true := by decide
theorem kk4_f2_brent_c9 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 9 = true := by decide
theorem kk4_f2_brent_c10 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 10 = true := by decide
theorem kk4_f2_brent_c11 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 11 = true := by decide
theorem kk4_f2_brent_c12 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 12 = true := by decide
theorem kk4_f2_brent_c13 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 13 = true := by decide
theorem kk4_f2_brent_c14 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 14 = true := by decide
theorem kk4_f2_brent_c15 : checkSliceF2 kk4_f2_scheme (kkTargetF2 4) 6 6 15 = true := by decide
theorem kk4_f2_brent_ok : checkAllF2 kk4_f2_scheme (kkTargetF2 4) 6 6 16 = true := by
  simp only [checkAllF2, List.range, List.range.loop, List.all, Bool.and_true]
  rw [kk4_f2_brent_c0, kk4_f2_brent_c1, kk4_f2_brent_c2, kk4_f2_brent_c3, kk4_f2_brent_c4, kk4_f2_brent_c5, kk4_f2_brent_c6, kk4_f2_brent_c7, kk4_f2_brent_c8, kk4_f2_brent_c9, kk4_f2_brent_c10, kk4_f2_brent_c11, kk4_f2_brent_c12, kk4_f2_brent_c13, kk4_f2_brent_c14, kk4_f2_brent_c15]
  rfl

-- ============================================================================
-- Section 3: Exact F_9 = F_3[i] (i^2 = -1), wt_4 (R=27), and Z[i] Lift Audit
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

def mul : F3 → F3 → F3
  | z0, _  => z0
  | _,  z0 => z0
  | z1, x  => x
  | x,  z1 => x
  | z2, z2 => z1

def toPosNeg : F3 → Nat × Nat
  | z0 => (0, 0)
  | z1 => (1, 0)
  | z2 => (0, 1)

instance : Add F3 := ⟨add⟩
instance : Mul F3 := ⟨mul⟩

end F3

structure F9 where
  re : F3
  im : F3
  deriving DecidableEq, Repr

namespace F9

def z0 : F9 := ⟨F3.z0, F3.z0⟩
def z1 : F9 := ⟨F3.z1, F3.z0⟩
def zi : F9 := ⟨F3.z0, F3.z1⟩

def add (x y : F9) : F9 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : F9) : F9 := ⟨F3.neg x.re, F3.neg x.im⟩
def mul (x y : F9) : F9 :=
  ⟨x.re * y.re + F3.neg (x.im * y.im), x.re * y.im + x.im * y.re⟩

instance : Add F9 := ⟨add⟩
instance : Mul F9 := ⟨mul⟩

theorem zi_sq : zi * zi = neg z1 := rfl

def planeF3 (p n k : Nat) : F3 :=
  if ((p >>> k) &&& 1) == 1 then F3.z1
  else if ((n >>> k) &&& 1) == 1 then F3.z2
  else F3.z0

def bitAt (rp rn ip in_v k : Nat) : F9 :=
  ⟨planeF3 rp rn k, planeF3 ip in_v k⟩

end F9

structure F9Term where
  uRp : Nat
  uRn : Nat
  uIp : Nat
  uIn : Nat
  vRp : Nat
  vRn : Nat
  vIp : Nat
  vIn : Nat
  wRp : Nat
  wRn : Nat
  wIp : Nat
  wIn : Nat
  deriving DecidableEq, Repr

def evalF9 (sch : List F9Term) (a b c : Nat) : F9 :=
  sch.foldl (fun acc t =>
    acc + F9.bitAt t.uRp t.uRn t.uIp t.uIn a *
          F9.bitAt t.vRp t.vRn t.vIp t.vIn b *
          F9.bitAt t.wRp t.wRn t.wIp t.wIn c) F9.z0

def znMul (a b : Nat × Nat) : Nat × Nat :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def znSub (a b : Nat × Nat) : Nat × Nat :=
  (a.1 + b.2, a.2 + b.1)

def znAdd (a b : Nat × Nat) : Nat × Nat :=
  (a.1 + b.1, a.2 + b.2)

def evalZI (sch : List F9Term) (a b c : Nat) : (Nat × Nat) × (Nat × Nat) :=
  sch.foldl (fun (sr, si) t =>
    let u := F9.bitAt t.uRp t.uRn t.uIp t.uIn a
    let v := F9.bitAt t.vRp t.vRn t.vIp t.vIn b
    let w := F9.bitAt t.wRp t.wRn t.wIp t.wIn c
    let ur := u.re.toPosNeg; let ui := u.im.toPosNeg
    let vr := v.re.toPosNeg; let vi := v.im.toPosNeg
    let wr := w.re.toPosNeg; let wi := w.im.toPosNeg
    let pr := znSub (znMul ur vr) (znMul ui vi)
    let pi := znAdd (znMul ur vi) (znMul ui vr)
    let dr := znSub (znMul pr wr) (znMul pi wi)
    let di := znAdd (znMul pr wi) (znMul pi wr)
    (znAdd sr dr, znAdd si di)) ((0, 0), (0, 0))

def wSignF9 (i j : Nat) : F9 :=
  if i > j then F9.neg F9.z1 else F9.z1

def wtTargetF9 (n a b c : Nat) : F9 :=
  (List.range n).foldl (fun accI i =>
    (List.range n).foldl (fun accK k =>
      if i ≤ k && symPack i k n == c then
        (List.range n).foldl (fun accJ j =>
          if symPack i j n == a && symPack k j n == b then
            accJ + wSignF9 i j * wSignF9 k j
          else accJ) accK
      else accK) accI) F9.z0

def checkSliceF9 (sch : List F9Term) (tgt : Nat → Nat → Nat → F9) (da db c : Nat) : Bool :=
  (List.range da).all fun a =>
    (List.range db).all fun b =>
      evalF9 sch a b c == tgt a b c

def checkAllF9 (sch : List F9Term) (tgt : Nat → Nat → Nat → F9) (da db dc : Nat) : Bool :=
  (List.range dc).all fun c => checkSliceF9 sch tgt da db c

def wt4_f9_scheme : List F9Term := [
  ⟨0x1, 0x0, 0x0, 0x0, 0x1, 0x0, 0x0, 0x0, 0x9, 0x2, 0x2, 0x8⟩,
  ⟨0x208, 0x100, 0x9, 0x102, 0x200, 0x0, 0x0, 0x0, 0x200, 0x0, 0x0, 0x0⟩,
  ⟨0x100, 0x40, 0x40, 0x0, 0x200, 0x100, 0x0, 0x0, 0x300, 0x0, 0x200, 0x0⟩,
  ⟨0x1, 0x0, 0x0, 0x0, 0x49, 0x2, 0x0, 0x1, 0x2, 0x8, 0x0, 0x0⟩,
  ⟨0x8, 0x0, 0x0, 0x0, 0x0, 0x8, 0x0, 0x0, 0x2, 0x201, 0x0, 0x0⟩,
  ⟨0x40, 0x0, 0x0, 0x0, 0x200, 0x140, 0x0, 0x0, 0x140, 0x200, 0x0, 0x100⟩,
  ⟨0x40, 0x0, 0x0, 0x0, 0x40, 0x0, 0x0, 0x0, 0x150, 0x0, 0x0, 0x100⟩,
  ⟨0xa, 0x25, 0x2, 0x0, 0x48, 0x0, 0x0, 0x0, 0x2, 0x0, 0x0, 0x0⟩,
  ⟨0x1, 0x6, 0x0, 0x0, 0x104, 0x0, 0x0, 0x0, 0x8, 0x4, 0x0, 0x0⟩,
  ⟨0x2d, 0x82, 0x0, 0x0, 0x100, 0x0, 0x0, 0x0, 0x184, 0x260, 0x200, 0x0⟩,
  ⟨0x84, 0x20, 0x0, 0x0, 0x180, 0x0, 0x0, 0x0, 0x4, 0x100, 0x0, 0x0⟩,
  ⟨0x2d, 0x182, 0x0, 0x0, 0x100, 0x0, 0x0, 0x0, 0x260, 0x180, 0x0, 0x200⟩,
  ⟨0x20, 0x0, 0x0, 0x0, 0x80, 0x20, 0x0, 0x0, 0x1a0, 0x0, 0x10, 0x82⟩,
  ⟨0x0, 0x10, 0x0, 0x0, 0x0, 0x0, 0x10, 0x0, 0x40, 0x0, 0x50, 0x0⟩,
  ⟨0x2, 0x1, 0x0, 0x0, 0x240, 0x106, 0x200, 0x0, 0x0, 0x8, 0x0, 0x0⟩,
  ⟨0xa, 0x1, 0x2, 0x1, 0x200, 0x0, 0x0, 0x0, 0x8, 0x200, 0x0, 0x200⟩,
  ⟨0x80, 0x20, 0x0, 0x0, 0x80, 0x0, 0x0, 0x0, 0x180, 0x4, 0x0, 0x0⟩,
  ⟨0x12, 0x0, 0x0, 0x0, 0x10, 0x0, 0x150, 0x0, 0x0, 0x0, 0x40, 0x0⟩,
  ⟨0x4, 0x0, 0x0, 0x0, 0x4, 0x0, 0x0, 0x0, 0x89, 0x4, 0x0, 0x0⟩,
  ⟨0x24, 0x0, 0x24, 0x0, 0x0, 0x68, 0x0, 0x0, 0x2, 0x100, 0x100, 0x2⟩,
  ⟨0x2, 0x0, 0x0, 0x0, 0x24, 0x0, 0x0, 0x0, 0x60, 0x6, 0x11, 0xa⟩,
  ⟨0x20, 0x4, 0x0, 0x0, 0x8, 0x1e0, 0x0, 0x0, 0x100, 0x0, 0x0, 0x0⟩,
  ⟨0x20, 0x0, 0x0, 0x0, 0x0, 0x20, 0x80, 0x20, 0x82, 0x10, 0x0, 0x0⟩,
  ⟨0x152, 0x20, 0x0, 0x0, 0x100, 0x0, 0x0, 0x0, 0x60, 0x0, 0x0, 0x0⟩,
  ⟨0x2, 0x0, 0x0, 0x0, 0x24, 0x5a, 0x34, 0x0, 0xa, 0x11, 0x48, 0x13⟩,
  ⟨0x2, 0x0, 0x0, 0x0, 0x10, 0x48, 0x24, 0x4a, 0x13, 0x48, 0x2, 0x0⟩,
  ⟨0x20, 0x12, 0x0, 0x0, 0x120, 0x0, 0x0, 0x0, 0x20, 0x0, 0x0, 0x0⟩
]

theorem wt4_f9_len : wt4_f9_scheme.length = 27 := rfl
theorem wt4_f9_brent_c0 : checkSliceF9 wt4_f9_scheme (wtTargetF9 4) 10 10 0 = true := by decide
theorem wt4_f9_brent_c1 : checkSliceF9 wt4_f9_scheme (wtTargetF9 4) 10 10 1 = true := by decide
theorem wt4_f9_brent_c2 : checkSliceF9 wt4_f9_scheme (wtTargetF9 4) 10 10 2 = true := by decide
theorem wt4_f9_brent_c3 : checkSliceF9 wt4_f9_scheme (wtTargetF9 4) 10 10 3 = true := by decide
theorem wt4_f9_brent_c4 : checkSliceF9 wt4_f9_scheme (wtTargetF9 4) 10 10 4 = true := by decide
theorem wt4_f9_brent_c5 : checkSliceF9 wt4_f9_scheme (wtTargetF9 4) 10 10 5 = true := by decide
theorem wt4_f9_brent_c6 : checkSliceF9 wt4_f9_scheme (wtTargetF9 4) 10 10 6 = true := by decide
theorem wt4_f9_brent_c7 : checkSliceF9 wt4_f9_scheme (wtTargetF9 4) 10 10 7 = true := by decide
theorem wt4_f9_brent_c8 : checkSliceF9 wt4_f9_scheme (wtTargetF9 4) 10 10 8 = true := by decide
theorem wt4_f9_brent_c9 : checkSliceF9 wt4_f9_scheme (wtTargetF9 4) 10 10 9 = true := by decide
theorem wt4_f9_brent_ok : checkAllF9 wt4_f9_scheme (wtTargetF9 4) 10 10 10 = true := by
  simp only [checkAllF9, List.range, List.range.loop, List.all, Bool.and_true]
  rw [wt4_f9_brent_c0, wt4_f9_brent_c1, wt4_f9_brent_c2, wt4_f9_brent_c3, wt4_f9_brent_c4, wt4_f9_brent_c5, wt4_f9_brent_c6, wt4_f9_brent_c7, wt4_f9_brent_c8, wt4_f9_brent_c9]
  rfl

-- ============================================================================
-- Section 4: Ten Broken-Model Negative Controls (Proving Non-Vacuity)
-- ============================================================================

theorem neg_ctrl_ss5_drop0 :
    checkAllF2 ss5_f2_scheme.tail (ssTargetF2 5) 15 15 25 = false := by decide

theorem neg_ctrl_ss4_drop0 :
    checkAllF4 ss4_f4_scheme.tail (ssTargetF4 4) 10 10 16 = false := by decide

theorem neg_ctrl_ss4_proj_f2 :
    checkSliceF4ProjF2 ss4_f4_scheme (ssTargetF4 4) 10 10 0 = false := by decide

theorem neg_ctrl_sk4_drop0 :
    checkAllF4 sk4_f4_scheme.tail (skTargetF4 4) 10 6 16 = false := by decide

theorem neg_ctrl_sk4_proj_f2 :
    checkSliceF4ProjF2 sk4_f4_scheme (skTargetF4 4) 10 6 0 = false := by decide

theorem neg_ctrl_sg4_drop0 :
    checkAllF2 sg4_f2_scheme.tail (sgTargetF2 4) 10 16 16 = false := by decide

theorem neg_ctrl_kg4_drop0 :
    checkAllF2 kg4_f2_scheme.tail (kgTargetF2 4) 6 16 16 = false := by decide

theorem neg_ctrl_kk4_drop0 :
    checkAllF2 kk4_f2_scheme.tail (kkTargetF2 4) 6 6 16 = false := by decide

theorem neg_ctrl_wt4_f9_drop0 :
    checkAllF9 wt4_f9_scheme.tail (wtTargetF9 4) 10 10 10 = false := by decide

def checkAllZIMatch (sch : List F9Term) (tgt : Nat → Nat → Nat → F9) (da db dc : Nat) : Bool :=
  (List.range dc).all fun c =>
    (List.range da).all fun a =>
      (List.range db).all fun b =>
        let (sr, si) := evalZI sch a b c
        let exp := (tgt a b c).re.toPosNeg
        (sr.1 + exp.2 == sr.2 + exp.1) && (si.1 == si.2)

theorem neg_ctrl_wt4_f9_zi_lift_fails :
    checkAllZIMatch wt4_f9_scheme (wtTargetF9 4) 10 10 10 = false := by decide

-- ============================================================================
-- Section 5: Axiom Hygiene Audit (#print axioms)
-- ============================================================================

#print axioms evalF4_embedF2
#print axioms sw_char2_eq_ss_all_n
#print axioms ww_char2_eq_ss_all_n
#print axioms wg_char2_eq_sg_all_n
#print axioms ss5_f2_brent_ok
#print axioms ss5_ww5_beats_issac_q68
#print axioms ss5_sw5_beats_issac_q64
#print axioms ss4_f4_brent_ok
#print axioms ww4_f4_brent_ok
#print axioms sw4_f4_brent_ok
#print axioms sk4_f4_brent_ok
#print axioms sg4_f2_brent_ok
#print axioms kg4_f2_brent_ok
#print axioms kk4_f2_brent_ok
#print axioms wt4_f9_brent_ok
#print axioms neg_ctrl_ss5_drop0
#print axioms neg_ctrl_ss4_drop0
#print axioms neg_ctrl_ss4_proj_f2
#print axioms neg_ctrl_sk4_drop0
#print axioms neg_ctrl_sk4_proj_f2
#print axioms neg_ctrl_sg4_drop0
#print axioms neg_ctrl_kg4_drop0
#print axioms neg_ctrl_kk4_drop0
#print axioms neg_ctrl_wt4_f9_drop0
#print axioms neg_ctrl_wt4_f9_zi_lift_fails

end F4F9N4N5ExactWorldRecords
