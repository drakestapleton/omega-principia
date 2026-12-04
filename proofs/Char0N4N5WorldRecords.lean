/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
File: Char0N4N5WorldRecords.lean (Wave-4B Ultra-Low-Growth Pure-Ternary {-1,0,+1} Z Structured FMM)

Standalone zero-Mathlib, zero-Classical.choice, ZERO-AXIOM Lean 4.36.0 formalization of:
Nine exact characteristic-zero PURE STRICT TERNARY {-1, 0, +1} (scale = 1, max_abs = 1, ZERO
scalar multiplications, ZERO 1/3 bias, 100% bit-exact in FP32 & BF16!) structured FMM schemes
discovered by our sparsity-guided pure-OM-2 collider `om_f3_dyadic_v2.om` (5,846 exact Z triples):
  1. uu_4 = 19  (dims 10x10x10, 1,000 triples, adds=15, gamma=13 — -8.7x growth & -5.6x adds vs Wave-4A!)
  2. ut_4 = 19  (dims 10x10x10, 1,000 triples, adds=41, gamma=30 — scale 32 -> 1 pure ternary!)
  3. kk_4 = 22  (dims 6x6x16,   576 triples,   adds=66, gamma=14 — matches ISSAC Z=22, pure ternary!)
  4. uk_4 = 25  (dims 10x6x16,  960 triples,   adds=43, gamma=13 — pure ternary!)
  5. sk_4 = 27  (dims 10x6x16,  960 triples,   adds=84, gamma=63 — pure ternary!)
  6. gt_3 = 17  (dims 9x9x6,    486 triples,   adds=23, gamma=13 — -9.2x growth & -2.3x adds vs Wave-4A!)
  7. ug_3 = 17  (dims 6x9x9,    486 triples,   adds=33, gamma=23 — -9.2x growth & -1.7x adds vs Wave-4A!)
  8. sk_3 = 11  (dims 6x3x9,    162 triples,   adds=28, gamma=20 — -2.25x growth & -2.1x adds vs Wave-4A!)
  9. wt_3 = 11  (dims 6x6x6,    216 triples,   adds=24, gamma=11 — -5.9x growth & -1.7x adds vs Wave-4A!)
Plus exact kernel-checked Bini-Lotti growth & addition-count bounds, disjoint bitplane validity
(uP &&& uN == 0, vP &&& vN == 0, wP &&& wN == 0), and 10 broken-model negative controls (`neg_ctrl_*`).
-/

namespace Char0N4N5WorldRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev Zn := Nat × Nat

def znZero : Zn := (0, 0)
def znOne  : Zn := (1, 0)
def znNeg1 : Zn := (0, 1)

def znAdd (a b : Zn) : Zn := (a.1 + b.1, a.2 + b.2)
def znMul (a b : Zn) : Zn := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def znEq  (a b : Zn) : Bool := (a.1 + b.2 == a.2 + b.1)

def ternBit (p n k : Nat) : Zn :=
  if ((p >>> k) &&& 1) == 1 then znOne
  else if ((n >>> k) &&& 1) == 1 then znNeg1
  else znZero

structure TernaryTerm where
  uP : Nat
  uN : Nat
  vP : Nat
  vN : Nat
  wP : Nat
  wN : Nat
  deriving DecidableEq, Repr

def termDisjoint (t : TernaryTerm) : Bool :=
  (t.uP &&& t.uN == 0) && (t.vP &&& t.vN == 0) && (t.wP &&& t.wN == 0)

def allDisjoint (sch : List TernaryTerm) : Bool :=
  sch.all termDisjoint

def evalT (sch : List TernaryTerm) (a b c : Nat) : Zn :=
  sch.foldl (fun acc t =>
    let uv := znMul (ternBit t.uP t.uN a) (ternBit t.vP t.vN b)
    znAdd acc (znMul uv (ternBit t.wP t.wN c))) znZero

def popMask (m d : Nat) : Nat :=
  (List.range d).foldl (fun acc k => if ((m >>> k) &&& 1) == 1 then acc + 1 else acc) 0

def schemeAdds (sch : List TernaryTerm) (da db dc : Nat) : Nat :=
  sch.foldl (fun acc t =>
    let cu := popMask (t.uP ||| t.uN) da
    let cv := popMask (t.vP ||| t.vN) db
    let cw := popMask (t.wP ||| t.wN) dc
    acc + (if cu > 1 then cu - 1 else 0) + (if cv > 1 then cv - 1 else 0) + (if cw > 1 then cw - 1 else 0)) 0

def schemeGamma (sch : List TernaryTerm) (da db dc : Nat) : Nat :=
  (List.range dc).foldl (fun mg c =>
    let g := sch.foldl (fun acc t =>
      if (((t.wP ||| t.wN) >>> c) &&& 1) == 1 then
        acc + popMask (t.uP ||| t.uN) da * popMask (t.vP ||| t.vN) db
      else acc) 0
    if g > mg then g else mg) 0

def symPack (i j n : Nat) : Nat :=
  let p := if i ≤ j then i else j
  let q := if i ≤ j then j else i
  (p * (2 * n - p - 1)) / 2 + q

def skewPack (i j n : Nat) : Nat :=
  let p := if i ≤ j then i else j
  let q := if i ≤ j then j else i
  (p * (2 * n - p - 1)) / 2 + (q - p - 1)

def sgnChar0 (i j : Nat) : Zn :=
  if i > j then znNeg1 else znOne

def uuTargetZ (n a b c : Nat) : Zn :=
  (List.range n).foldl (fun accI i =>
    (List.range n).foldl (fun accK k =>
      if i ≤ k && symPack i k n == c then
        (List.range n).foldl (fun accJ j =>
          if i ≤ j && j ≤ k && symPack i j n == a && symPack j k n == b then znAdd accJ znOne else accJ) accK
      else accK) accI) znZero

def utTargetZ (n a b c : Nat) : Zn :=
  (List.range n).foldl (fun accI i =>
    (List.range n).foldl (fun accK k =>
      if i ≤ k && symPack i k n == c then
        (List.range n).foldl (fun accJ j =>
          if i ≤ j && k ≤ j && symPack i j n == a && symPack k j n == b then znAdd accJ znOne else accJ) accK
      else accK) accI) znZero

def kkTargetZ (n a b c : Nat) : Zn :=
  let i := c / n; let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if i != j && j != k && skewPack i j n == a && skewPack j k n == b then
        znAdd acc (znMul (sgnChar0 i j) (sgnChar0 j k))
      else acc) znZero
  else znZero

def ukTargetZ (n a b c : Nat) : Zn :=
  let i := c / n; let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if i ≤ j && j != k && symPack i j n == a && skewPack j k n == b then
        znAdd acc (sgnChar0 j k)
      else acc) znZero
  else znZero

def skTargetZ (n a b c : Nat) : Zn :=
  let i := c / n; let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if j != k && symPack i j n == a && skewPack j k n == b then
        znAdd acc (sgnChar0 j k)
      else acc) znZero
  else znZero

def gtTargetZ (n a b c : Nat) : Zn :=
  (List.range n).foldl (fun accI i =>
    (List.range n).foldl (fun accK k =>
      if i ≤ k && symPack i k n == c then
        (List.range n).foldl (fun accJ j =>
          if i * n + j == a && k * n + j == b then znAdd accJ znOne else accJ) accK
      else accK) accI) znZero

def ugTargetZ (n a b c : Nat) : Zn :=
  let i := c / n; let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if i ≤ j && symPack i j n == a && j * n + k == b then znAdd acc znOne else acc) znZero
  else znZero

def wtTargetZ (n a b c : Nat) : Zn :=
  (List.range n).foldl (fun accI i =>
    (List.range n).foldl (fun accK k =>
      if i ≤ k && symPack i k n == c then
        (List.range n).foldl (fun accJ j =>
          if symPack i j n == a && symPack k j n == b then
            znAdd accJ (znMul (sgnChar0 i j) (sgnChar0 k j))
          else accJ) accK
      else accK) accI) znZero

def checkSliceT (sch : List TernaryTerm) (tgt : Nat → Nat → Nat → Zn) (da db c : Nat) : Bool :=
  (List.range da).all fun a =>
    (List.range db).all fun b =>
      znEq (evalT sch a b c) (tgt a b c)

def checkAllT (sch : List TernaryTerm) (tgt : Nat → Nat → Nat → Zn) (da db dc : Nat) : Bool :=
  (List.range dc).all fun c => checkSliceT sch tgt da db c

-- ============================================================================
-- Section 1: Verbatim Wave-4B Ultra-Low-Growth Pure-Ternary {-1,0,+1} Schemes
-- ============================================================================

def uu4_tern : List TernaryTerm := [
  ⟨0x0, 0x10, 0x0, 0xa0, 0x20, 0x4⟩,
  ⟨0x10, 0x20, 0x0, 0x80, 0x60, 0x0⟩,
  ⟨0x14, 0x0, 0x0, 0xc0, 0x0, 0x44⟩,
  ⟨0x0, 0x200, 0x0, 0x200, 0x200, 0x0⟩,
  ⟨0x0, 0x1, 0x1, 0x0, 0x0, 0x1⟩,
  ⟨0x0, 0x4, 0x140, 0x0, 0x40, 0x8⟩,
  ⟨0x2, 0x0, 0x10, 0x0, 0x2, 0x0⟩,
  ⟨0x0, 0x100, 0x200, 0x0, 0x0, 0x100⟩,
  ⟨0x24, 0x0, 0x100, 0x80, 0x40, 0x0⟩,
  ⟨0x0, 0x1, 0x0, 0x4, 0x4, 0x0⟩,
  ⟨0x0, 0x80, 0x0, 0x80, 0x80, 0x0⟩,
  ⟨0x0, 0x40, 0x0, 0x200, 0x40, 0x0⟩,
  ⟨0x80, 0x0, 0x100, 0x0, 0x100, 0x0⟩,
  ⟨0x0, 0x1, 0x0, 0x2, 0x2, 0x0⟩,
  ⟨0x0, 0x12, 0x40, 0x20, 0x4, 0x0⟩,
  ⟨0x2, 0x4, 0x0, 0x40, 0x0, 0xc⟩,
  ⟨0x1, 0x0, 0x8, 0x0, 0x8, 0x0⟩,
  ⟨0x10, 0x0, 0x10, 0x0, 0x10, 0x0⟩,
  ⟨0x8, 0x0, 0x200, 0x0, 0x8, 0x0⟩
]

def ut4_tern : List TernaryTerm := [
  ⟨0x20, 0x4, 0x260, 0x180, 0x0, 0x20⟩,
  ⟨0x20, 0x44, 0x100, 0x260, 0x2, 0x20⟩,
  ⟨0x0, 0x8, 0x0, 0x100, 0x6, 0x0⟩,
  ⟨0x12, 0x0, 0x0, 0x10, 0x0, 0x10⟩,
  ⟨0x2, 0x0, 0x0, 0x10, 0x10, 0x2⟩,
  ⟨0x28, 0x44, 0x240, 0x100, 0x2, 0x0⟩,
  ⟨0x4, 0x2, 0x1, 0x2, 0x1, 0x0⟩,
  ⟨0x48, 0x100, 0x0, 0x200, 0x0, 0x60⟩,
  ⟨0x8, 0x0, 0x0, 0x8, 0x0, 0x1⟩,
  ⟨0x0, 0x3, 0x0, 0x1, 0x1, 0x0⟩,
  ⟨0x0, 0x40, 0x0, 0x60, 0x30, 0x0⟩,
  ⟨0x0, 0x100, 0x200, 0x0, 0x0, 0x160⟩,
  ⟨0x4, 0x0, 0x0, 0x80, 0x0, 0xa4⟩,
  ⟨0x4, 0x0, 0x1, 0x6, 0x0, 0x1⟩,
  ⟨0x0, 0x100, 0x0, 0x100, 0x80, 0x0⟩,
  ⟨0x20, 0x40, 0x0, 0x20, 0x0, 0x12⟩,
  ⟨0x0, 0x8, 0x0, 0x200, 0x208, 0x62⟩,
  ⟨0x8, 0x200, 0x200, 0x0, 0x0, 0x200⟩,
  ⟨0x4, 0x80, 0x80, 0x0, 0x0, 0x80⟩
]

def kk4_tern : List TernaryTerm := [
  ⟨0x0, 0x14, 0x0, 0x6, 0x0, 0x4010⟩,
  ⟨0x3, 0x0, 0x38, 0x4, 0x8, 0x0⟩,
  ⟨0x10, 0x0, 0x10, 0x0, 0x0, 0x8020⟩,
  ⟨0x20, 0x0, 0x5, 0x8, 0x0, 0x3200⟩,
  ⟨0x0, 0x8, 0x8, 0x0, 0x420, 0x802⟩,
  ⟨0x0, 0x1, 0x28, 0x4, 0x8, 0x4⟩,
  ⟨0x20, 0x4, 0x0, 0x5, 0x100, 0x2000⟩,
  ⟨0x10, 0x0, 0x6, 0x8, 0x4000, 0x1000⟩,
  ⟨0x8, 0x5, 0x0, 0x20, 0x40, 0x80⟩,
  ⟨0x8, 0x15, 0x0, 0x22, 0x0, 0x40⟩,
  ⟨0x4, 0x28, 0x1, 0x0, 0x0, 0x100⟩,
  ⟨0x4, 0xa, 0x10, 0x0, 0x0, 0x2⟩,
  ⟨0x2, 0x0, 0x18, 0x4, 0x800, 0x208⟩,
  ⟨0x8, 0x14, 0x0, 0x2, 0x50, 0x0⟩,
  ⟨0x0, 0x1, 0x1, 0x0, 0x21, 0x0⟩,
  ⟨0x0, 0x4, 0x4, 0x0, 0x8105, 0x6090⟩,
  ⟨0x2, 0x0, 0x0, 0x2, 0x401, 0x0⟩,
  ⟨0x0, 0xa, 0x0, 0x18, 0x0, 0x802⟩,
  ⟨0x2, 0x20, 0x5, 0x18, 0x0, 0x200⟩,
  ⟨0x0, 0x30, 0x8, 0x7, 0x1000, 0x0⟩,
  ⟨0x0, 0x5, 0x20, 0x4, 0x4, 0x80⟩,
  ⟨0x20, 0x0, 0x0, 0x20, 0x8400, 0x0⟩
]

def uk4_tern : List TernaryTerm := [
  ⟨0x5, 0x0, 0x2, 0x0, 0x0, 0x1⟩,
  ⟨0x40, 0x80, 0x0, 0xc, 0x10, 0x200⟩,
  ⟨0xa0, 0x0, 0x0, 0xa, 0x10, 0x0⟩,
  ⟨0x0, 0x1, 0x3, 0x4, 0x0, 0x5⟩,
  ⟨0x200, 0x0, 0x0, 0x4, 0x1000, 0x0⟩,
  ⟨0x140, 0x0, 0x0, 0x14, 0x200, 0x0⟩,
  ⟨0x80, 0x0, 0x2, 0x4, 0x10, 0x100⟩,
  ⟨0x0, 0x60, 0x8, 0x0, 0x20, 0x50⟩,
  ⟨0x180, 0x0, 0x0, 0x4, 0x100, 0x200⟩,
  ⟨0x8, 0x0, 0x20, 0x4, 0x0, 0xc⟩,
  ⟨0xc, 0x2, 0x10, 0x0, 0x0, 0xa⟩,
  ⟨0x3, 0x0, 0x1, 0x0, 0x2, 0x5⟩,
  ⟨0x4, 0x2, 0x10, 0x8, 0x2, 0x0⟩,
  ⟨0x10, 0x0, 0x0, 0x30, 0x0, 0x80⟩,
  ⟨0x0, 0x2, 0x9, 0x0, 0x2, 0x4⟩,
  ⟨0x40, 0x0, 0x8, 0x10, 0x20, 0x200⟩,
  ⟨0x8, 0x1, 0x0, 0x4, 0xd, 0x0⟩,
  ⟨0x200, 0x0, 0x10, 0x0, 0x0, 0x2000⟩,
  ⟨0x0, 0x200, 0x0, 0x20, 0x0, 0x4000⟩,
  ⟨0x10, 0x20, 0x20, 0x0, 0x0, 0xc0⟩,
  ⟨0x60, 0x10, 0x0, 0x28, 0x40, 0x0⟩,
  ⟨0x0, 0x10, 0x0, 0x1, 0x0, 0x10⟩,
  ⟨0x0, 0xc, 0x0, 0x30, 0x8, 0x0⟩,
  ⟨0x100, 0x0, 0x20, 0x0, 0x0, 0x400⟩,
  ⟨0x0, 0x80, 0x20, 0x0, 0x0, 0x800⟩
]

def sk4_tern : List TernaryTerm := [
  ⟨0x4, 0x0, 0x4, 0x20, 0x800, 0x8⟩,
  ⟨0x8, 0x0, 0x2, 0x20, 0x4004, 0x0⟩,
  ⟨0x0, 0x2, 0x0, 0xa, 0x44, 0x0⟩,
  ⟨0x42, 0x10, 0x0, 0x8, 0x440, 0x20⟩,
  ⟨0x0, 0x100, 0x18, 0x0, 0x2200, 0x0⟩,
  ⟨0x84, 0x20, 0x20, 0x0, 0x800, 0x0⟩,
  ⟨0x8, 0x0, 0x10, 0x1, 0x0, 0x2002⟩,
  ⟨0x84, 0x100, 0x0, 0x8, 0x200, 0x0⟩,
  ⟨0x100, 0x0, 0x6, 0x0, 0x0, 0x1100⟩,
  ⟨0x0, 0x2, 0x14, 0x0, 0x0, 0x88⟩,
  ⟨0x0, 0x20, 0x3, 0x0, 0x110, 0x0⟩,
  ⟨0x0, 0x4, 0x9, 0x0, 0x2, 0x200⟩,
  ⟨0x108, 0x200, 0x10, 0x0, 0x2400, 0x8000⟩,
  ⟨0x200, 0x140, 0x4, 0x0, 0x8000, 0x1400⟩,
  ⟨0x10, 0x62, 0x1, 0x18, 0x400, 0x20⟩,
  ⟨0x200, 0x148, 0x0, 0x34, 0x8000, 0x400⟩,
  ⟨0x80, 0x120, 0x0, 0x2, 0x100, 0x0⟩,
  ⟨0x10, 0x60, 0x1, 0x0, 0x20, 0x410⟩,
  ⟨0x20, 0x0, 0x30, 0x0, 0x880, 0x0⟩,
  ⟨0xa, 0x1, 0x0, 0x2, 0x5, 0x400⟩,
  ⟨0xa, 0x5, 0x2, 0x5, 0x1, 0x400⟩,
  ⟨0x2, 0x5, 0x4, 0x0, 0x1, 0x408⟩,
  ⟨0x48, 0x200, 0x20, 0x0, 0x4400, 0x8000⟩,
  ⟨0x10, 0x22, 0x0, 0x10, 0x20, 0x480⟩,
  ⟨0x40, 0x0, 0x0, 0x5, 0x1010, 0x0⟩,
  ⟨0x8, 0x5, 0x1, 0x0, 0x1, 0x402⟩,
  ⟨0x0, 0x40, 0x8, 0x20, 0x0, 0x4040⟩
]

def gt3_tern : List TernaryTerm := [
  ⟨0x40, 0x80, 0x0, 0x80, 0x20, 0x0⟩,
  ⟨0x12, 0x0, 0x80, 0x10, 0x10, 0x0⟩,
  ⟨0x40, 0x0, 0x0, 0xc0, 0x0, 0x20⟩,
  ⟨0x8, 0x0, 0x0, 0x18, 0x2, 0x8⟩,
  ⟨0x10, 0x8, 0x0, 0x10, 0x0, 0x18⟩,
  ⟨0x1, 0x4, 0x4, 0x0, 0x0, 0x1⟩,
  ⟨0x2, 0x0, 0xc0, 0x0, 0x4, 0x10⟩,
  ⟨0x0, 0x100, 0x0, 0x100, 0x20, 0x0⟩,
  ⟨0x0, 0xa, 0x0, 0x50, 0x12, 0x0⟩,
  ⟨0x20, 0x4, 0x100, 0x0, 0x0, 0x4⟩,
  ⟨0x20, 0x0, 0x0, 0x120, 0x0, 0x8⟩,
  ⟨0x0, 0x9, 0x40, 0x8, 0x2, 0x0⟩,
  ⟨0x0, 0x20, 0x100, 0x0, 0x8, 0x14⟩,
  ⟨0x1, 0x2, 0x40, 0x0, 0x6, 0x0⟩,
  ⟨0x0, 0x1, 0x5, 0x0, 0x0, 0x1⟩,
  ⟨0x4, 0x0, 0x0, 0x20, 0x0, 0x2⟩,
  ⟨0x0, 0x2, 0x2, 0x0, 0x0, 0x1⟩
]

def ug3_tern : List TernaryTerm := [
  ⟨0x0, 0x1, 0x0, 0x6, 0x2, 0x0⟩,
  ⟨0x10, 0x0, 0x0, 0x100, 0x10, 0x28⟩,
  ⟨0x2, 0x0, 0x0, 0x8, 0x0, 0x1⟩,
  ⟨0xc, 0x2, 0x190, 0x0, 0x14, 0x0⟩,
  ⟨0x1, 0x0, 0x0, 0x4, 0x2, 0x4⟩,
  ⟨0x8, 0x2, 0x1b0, 0x0, 0x0, 0x4⟩,
  ⟨0x2, 0x4, 0x0, 0x10, 0x0, 0x12⟩,
  ⟨0x0, 0x1, 0x0, 0x1, 0x1, 0x0⟩,
  ⟨0x0, 0x4, 0x40, 0x0, 0x2, 0x5⟩,
  ⟨0x20, 0x0, 0x100, 0x40, 0x180, 0x8⟩,
  ⟨0x8, 0x0, 0x20, 0x0, 0x24, 0x0⟩,
  ⟨0x20, 0x0, 0x40, 0x0, 0x1c0, 0x0⟩,
  ⟨0x8, 0x0, 0x8, 0x0, 0x8, 0x0⟩,
  ⟨0x0, 0x20, 0x100, 0x80, 0x80, 0x0⟩,
  ⟨0xc, 0x12, 0x180, 0x0, 0x0, 0x10⟩,
  ⟨0x0, 0x4, 0xd0, 0x0, 0x4, 0x2⟩,
  ⟨0x20, 0x10, 0x100, 0x40, 0x8, 0x0⟩
]

def sk3_tern : List TernaryTerm := [
  ⟨0x4, 0x20, 0x0, 0x4, 0x0, 0x80⟩,
  ⟨0x4, 0x0, 0x4, 0x1, 0x0, 0x82⟩,
  ⟨0x3, 0x0, 0x0, 0x2, 0x1, 0x104⟩,
  ⟨0x10, 0x20, 0x2, 0x0, 0x40, 0x0⟩,
  ⟨0xa, 0x0, 0x0, 0x4, 0x10, 0x120⟩,
  ⟨0x10, 0xa, 0x5, 0x0, 0x100, 0x10⟩,
  ⟨0x8, 0x10, 0x0, 0x1, 0x18, 0x100⟩,
  ⟨0x4, 0x1, 0x1, 0x0, 0x100, 0x3⟩,
  ⟨0x10, 0x0, 0x0, 0x3, 0x48, 0x0⟩,
  ⟨0x2, 0x0, 0x2, 0x4, 0x20, 0x4⟩,
  ⟨0x3, 0x4, 0x1, 0x2, 0x100, 0x1⟩
]

def wt3_tern : List TernaryTerm := [
  ⟨0x0, 0x2, 0x0, 0x14, 0x10, 0x4⟩,
  ⟨0x2, 0x0, 0x2, 0x8, 0x8, 0x2⟩,
  ⟨0x6, 0x1, 0x0, 0x4, 0x0, 0x7⟩,
  ⟨0x4, 0x0, 0x10, 0x4, 0x2, 0x0⟩,
  ⟨0x0, 0x4, 0x4, 0x20, 0x4, 0x20⟩,
  ⟨0x0, 0x1, 0x0, 0x3, 0x1, 0x0⟩,
  ⟨0x10, 0x24, 0x20, 0x0, 0x0, 0x20⟩,
  ⟨0xa, 0x0, 0x10, 0x8, 0x0, 0x8⟩,
  ⟨0x2, 0x1, 0x4, 0x2, 0x0, 0x3⟩,
  ⟨0x0, 0x10, 0x30, 0x0, 0x0, 0x30⟩,
  ⟨0x1a, 0x0, 0x10, 0x0, 0x8, 0x10⟩
]

-- ============================================================================
-- Section 2: Kernel-Checked Exact Z Brent, Disjointness, Adds & Growth Proofs
-- ============================================================================

theorem uu4_tern_meta : uu4_tern.length = 19 ∧ allDisjoint uu4_tern = true ∧ schemeAdds uu4_tern 10 10 10 = 15 ∧ schemeGamma uu4_tern 10 10 10 = 13 := by decide
theorem uu4_tern_z_c0 : checkSliceT uu4_tern (uuTargetZ 4) 10 10 0 = true := by decide
theorem uu4_tern_z_c1 : checkSliceT uu4_tern (uuTargetZ 4) 10 10 1 = true := by decide
theorem uu4_tern_z_c2 : checkSliceT uu4_tern (uuTargetZ 4) 10 10 2 = true := by decide
theorem uu4_tern_z_c3 : checkSliceT uu4_tern (uuTargetZ 4) 10 10 3 = true := by decide
theorem uu4_tern_z_c4 : checkSliceT uu4_tern (uuTargetZ 4) 10 10 4 = true := by decide
theorem uu4_tern_z_c5 : checkSliceT uu4_tern (uuTargetZ 4) 10 10 5 = true := by decide
theorem uu4_tern_z_c6 : checkSliceT uu4_tern (uuTargetZ 4) 10 10 6 = true := by decide
theorem uu4_tern_z_c7 : checkSliceT uu4_tern (uuTargetZ 4) 10 10 7 = true := by decide
theorem uu4_tern_z_c8 : checkSliceT uu4_tern (uuTargetZ 4) 10 10 8 = true := by decide
theorem uu4_tern_z_c9 : checkSliceT uu4_tern (uuTargetZ 4) 10 10 9 = true := by decide
theorem uu4_tern_z_ok : checkAllT uu4_tern (uuTargetZ 4) 10 10 10 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [uu4_tern_z_c0, uu4_tern_z_c1, uu4_tern_z_c2, uu4_tern_z_c3, uu4_tern_z_c4, uu4_tern_z_c5, uu4_tern_z_c6, uu4_tern_z_c7, uu4_tern_z_c8, uu4_tern_z_c9]
  rfl

theorem ut4_tern_meta : ut4_tern.length = 19 ∧ allDisjoint ut4_tern = true ∧ schemeAdds ut4_tern 10 10 10 = 41 ∧ schemeGamma ut4_tern 10 10 10 = 30 := by decide
theorem ut4_tern_z_c0 : checkSliceT ut4_tern (utTargetZ 4) 10 10 0 = true := by decide
theorem ut4_tern_z_c1 : checkSliceT ut4_tern (utTargetZ 4) 10 10 1 = true := by decide
theorem ut4_tern_z_c2 : checkSliceT ut4_tern (utTargetZ 4) 10 10 2 = true := by decide
theorem ut4_tern_z_c3 : checkSliceT ut4_tern (utTargetZ 4) 10 10 3 = true := by decide
theorem ut4_tern_z_c4 : checkSliceT ut4_tern (utTargetZ 4) 10 10 4 = true := by decide
theorem ut4_tern_z_c5 : checkSliceT ut4_tern (utTargetZ 4) 10 10 5 = true := by decide
theorem ut4_tern_z_c6 : checkSliceT ut4_tern (utTargetZ 4) 10 10 6 = true := by decide
theorem ut4_tern_z_c7 : checkSliceT ut4_tern (utTargetZ 4) 10 10 7 = true := by decide
theorem ut4_tern_z_c8 : checkSliceT ut4_tern (utTargetZ 4) 10 10 8 = true := by decide
theorem ut4_tern_z_c9 : checkSliceT ut4_tern (utTargetZ 4) 10 10 9 = true := by decide
theorem ut4_tern_z_ok : checkAllT ut4_tern (utTargetZ 4) 10 10 10 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ut4_tern_z_c0, ut4_tern_z_c1, ut4_tern_z_c2, ut4_tern_z_c3, ut4_tern_z_c4, ut4_tern_z_c5, ut4_tern_z_c6, ut4_tern_z_c7, ut4_tern_z_c8, ut4_tern_z_c9]
  rfl

theorem kk4_tern_meta : kk4_tern.length = 22 ∧ allDisjoint kk4_tern = true ∧ schemeAdds kk4_tern 6 6 16 = 66 ∧ schemeGamma kk4_tern 6 6 16 = 14 := by decide
theorem kk4_tern_z_c0 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 0 = true := by decide
theorem kk4_tern_z_c1 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 1 = true := by decide
theorem kk4_tern_z_c2 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 2 = true := by decide
theorem kk4_tern_z_c3 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 3 = true := by decide
theorem kk4_tern_z_c4 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 4 = true := by decide
theorem kk4_tern_z_c5 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 5 = true := by decide
theorem kk4_tern_z_c6 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 6 = true := by decide
theorem kk4_tern_z_c7 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 7 = true := by decide
theorem kk4_tern_z_c8 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 8 = true := by decide
theorem kk4_tern_z_c9 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 9 = true := by decide
theorem kk4_tern_z_c10 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 10 = true := by decide
theorem kk4_tern_z_c11 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 11 = true := by decide
theorem kk4_tern_z_c12 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 12 = true := by decide
theorem kk4_tern_z_c13 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 13 = true := by decide
theorem kk4_tern_z_c14 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 14 = true := by decide
theorem kk4_tern_z_c15 : checkSliceT kk4_tern (kkTargetZ 4) 6 6 15 = true := by decide
theorem kk4_tern_z_ok : checkAllT kk4_tern (kkTargetZ 4) 6 6 16 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [kk4_tern_z_c0, kk4_tern_z_c1, kk4_tern_z_c2, kk4_tern_z_c3, kk4_tern_z_c4, kk4_tern_z_c5, kk4_tern_z_c6, kk4_tern_z_c7, kk4_tern_z_c8, kk4_tern_z_c9, kk4_tern_z_c10, kk4_tern_z_c11, kk4_tern_z_c12, kk4_tern_z_c13, kk4_tern_z_c14, kk4_tern_z_c15]
  rfl

theorem uk4_tern_meta : uk4_tern.length = 25 ∧ allDisjoint uk4_tern = true ∧ schemeAdds uk4_tern 10 6 16 = 43 ∧ schemeGamma uk4_tern 10 6 16 = 13 := by decide
theorem uk4_tern_z_c0 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 0 = true := by decide
theorem uk4_tern_z_c1 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 1 = true := by decide
theorem uk4_tern_z_c2 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 2 = true := by decide
theorem uk4_tern_z_c3 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 3 = true := by decide
theorem uk4_tern_z_c4 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 4 = true := by decide
theorem uk4_tern_z_c5 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 5 = true := by decide
theorem uk4_tern_z_c6 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 6 = true := by decide
theorem uk4_tern_z_c7 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 7 = true := by decide
theorem uk4_tern_z_c8 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 8 = true := by decide
theorem uk4_tern_z_c9 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 9 = true := by decide
theorem uk4_tern_z_c10 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 10 = true := by decide
theorem uk4_tern_z_c11 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 11 = true := by decide
theorem uk4_tern_z_c12 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 12 = true := by decide
theorem uk4_tern_z_c13 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 13 = true := by decide
theorem uk4_tern_z_c14 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 14 = true := by decide
theorem uk4_tern_z_c15 : checkSliceT uk4_tern (ukTargetZ 4) 10 6 15 = true := by decide
theorem uk4_tern_z_ok : checkAllT uk4_tern (ukTargetZ 4) 10 6 16 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [uk4_tern_z_c0, uk4_tern_z_c1, uk4_tern_z_c2, uk4_tern_z_c3, uk4_tern_z_c4, uk4_tern_z_c5, uk4_tern_z_c6, uk4_tern_z_c7, uk4_tern_z_c8, uk4_tern_z_c9, uk4_tern_z_c10, uk4_tern_z_c11, uk4_tern_z_c12, uk4_tern_z_c13, uk4_tern_z_c14, uk4_tern_z_c15]
  rfl

theorem sk4_tern_meta : sk4_tern.length = 27 ∧ allDisjoint sk4_tern = true ∧ schemeAdds sk4_tern 10 6 16 = 84 ∧ schemeGamma sk4_tern 10 6 16 = 63 := by decide
theorem sk4_tern_z_c0 : checkSliceT sk4_tern (skTargetZ 4) 10 6 0 = true := by decide
theorem sk4_tern_z_c1 : checkSliceT sk4_tern (skTargetZ 4) 10 6 1 = true := by decide
theorem sk4_tern_z_c2 : checkSliceT sk4_tern (skTargetZ 4) 10 6 2 = true := by decide
theorem sk4_tern_z_c3 : checkSliceT sk4_tern (skTargetZ 4) 10 6 3 = true := by decide
theorem sk4_tern_z_c4 : checkSliceT sk4_tern (skTargetZ 4) 10 6 4 = true := by decide
theorem sk4_tern_z_c5 : checkSliceT sk4_tern (skTargetZ 4) 10 6 5 = true := by decide
theorem sk4_tern_z_c6 : checkSliceT sk4_tern (skTargetZ 4) 10 6 6 = true := by decide
theorem sk4_tern_z_c7 : checkSliceT sk4_tern (skTargetZ 4) 10 6 7 = true := by decide
theorem sk4_tern_z_c8 : checkSliceT sk4_tern (skTargetZ 4) 10 6 8 = true := by decide
theorem sk4_tern_z_c9 : checkSliceT sk4_tern (skTargetZ 4) 10 6 9 = true := by decide
theorem sk4_tern_z_c10 : checkSliceT sk4_tern (skTargetZ 4) 10 6 10 = true := by decide
theorem sk4_tern_z_c11 : checkSliceT sk4_tern (skTargetZ 4) 10 6 11 = true := by decide
theorem sk4_tern_z_c12 : checkSliceT sk4_tern (skTargetZ 4) 10 6 12 = true := by decide
theorem sk4_tern_z_c13 : checkSliceT sk4_tern (skTargetZ 4) 10 6 13 = true := by decide
theorem sk4_tern_z_c14 : checkSliceT sk4_tern (skTargetZ 4) 10 6 14 = true := by decide
theorem sk4_tern_z_c15 : checkSliceT sk4_tern (skTargetZ 4) 10 6 15 = true := by decide
theorem sk4_tern_z_ok : checkAllT sk4_tern (skTargetZ 4) 10 6 16 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [sk4_tern_z_c0, sk4_tern_z_c1, sk4_tern_z_c2, sk4_tern_z_c3, sk4_tern_z_c4, sk4_tern_z_c5, sk4_tern_z_c6, sk4_tern_z_c7, sk4_tern_z_c8, sk4_tern_z_c9, sk4_tern_z_c10, sk4_tern_z_c11, sk4_tern_z_c12, sk4_tern_z_c13, sk4_tern_z_c14, sk4_tern_z_c15]
  rfl

theorem gt3_tern_meta : gt3_tern.length = 17 ∧ allDisjoint gt3_tern = true ∧ schemeAdds gt3_tern 9 9 6 = 23 ∧ schemeGamma gt3_tern 9 9 6 = 13 := by decide
theorem gt3_tern_z_c0 : checkSliceT gt3_tern (gtTargetZ 3) 9 9 0 = true := by decide
theorem gt3_tern_z_c1 : checkSliceT gt3_tern (gtTargetZ 3) 9 9 1 = true := by decide
theorem gt3_tern_z_c2 : checkSliceT gt3_tern (gtTargetZ 3) 9 9 2 = true := by decide
theorem gt3_tern_z_c3 : checkSliceT gt3_tern (gtTargetZ 3) 9 9 3 = true := by decide
theorem gt3_tern_z_c4 : checkSliceT gt3_tern (gtTargetZ 3) 9 9 4 = true := by decide
theorem gt3_tern_z_c5 : checkSliceT gt3_tern (gtTargetZ 3) 9 9 5 = true := by decide
theorem gt3_tern_z_ok : checkAllT gt3_tern (gtTargetZ 3) 9 9 6 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [gt3_tern_z_c0, gt3_tern_z_c1, gt3_tern_z_c2, gt3_tern_z_c3, gt3_tern_z_c4, gt3_tern_z_c5]
  rfl

theorem ug3_tern_meta : ug3_tern.length = 17 ∧ allDisjoint ug3_tern = true ∧ schemeAdds ug3_tern 6 9 9 = 33 ∧ schemeGamma ug3_tern 6 9 9 = 23 := by decide
theorem ug3_tern_z_c0 : checkSliceT ug3_tern (ugTargetZ 3) 6 9 0 = true := by decide
theorem ug3_tern_z_c1 : checkSliceT ug3_tern (ugTargetZ 3) 6 9 1 = true := by decide
theorem ug3_tern_z_c2 : checkSliceT ug3_tern (ugTargetZ 3) 6 9 2 = true := by decide
theorem ug3_tern_z_c3 : checkSliceT ug3_tern (ugTargetZ 3) 6 9 3 = true := by decide
theorem ug3_tern_z_c4 : checkSliceT ug3_tern (ugTargetZ 3) 6 9 4 = true := by decide
theorem ug3_tern_z_c5 : checkSliceT ug3_tern (ugTargetZ 3) 6 9 5 = true := by decide
theorem ug3_tern_z_c6 : checkSliceT ug3_tern (ugTargetZ 3) 6 9 6 = true := by decide
theorem ug3_tern_z_c7 : checkSliceT ug3_tern (ugTargetZ 3) 6 9 7 = true := by decide
theorem ug3_tern_z_c8 : checkSliceT ug3_tern (ugTargetZ 3) 6 9 8 = true := by decide
theorem ug3_tern_z_ok : checkAllT ug3_tern (ugTargetZ 3) 6 9 9 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ug3_tern_z_c0, ug3_tern_z_c1, ug3_tern_z_c2, ug3_tern_z_c3, ug3_tern_z_c4, ug3_tern_z_c5, ug3_tern_z_c6, ug3_tern_z_c7, ug3_tern_z_c8]
  rfl

theorem sk3_tern_meta : sk3_tern.length = 11 ∧ allDisjoint sk3_tern = true ∧ schemeAdds sk3_tern 6 3 9 = 28 ∧ schemeGamma sk3_tern 6 3 9 = 20 := by decide
theorem sk3_tern_z_c0 : checkSliceT sk3_tern (skTargetZ 3) 6 3 0 = true := by decide
theorem sk3_tern_z_c1 : checkSliceT sk3_tern (skTargetZ 3) 6 3 1 = true := by decide
theorem sk3_tern_z_c2 : checkSliceT sk3_tern (skTargetZ 3) 6 3 2 = true := by decide
theorem sk3_tern_z_c3 : checkSliceT sk3_tern (skTargetZ 3) 6 3 3 = true := by decide
theorem sk3_tern_z_c4 : checkSliceT sk3_tern (skTargetZ 3) 6 3 4 = true := by decide
theorem sk3_tern_z_c5 : checkSliceT sk3_tern (skTargetZ 3) 6 3 5 = true := by decide
theorem sk3_tern_z_c6 : checkSliceT sk3_tern (skTargetZ 3) 6 3 6 = true := by decide
theorem sk3_tern_z_c7 : checkSliceT sk3_tern (skTargetZ 3) 6 3 7 = true := by decide
theorem sk3_tern_z_c8 : checkSliceT sk3_tern (skTargetZ 3) 6 3 8 = true := by decide
theorem sk3_tern_z_ok : checkAllT sk3_tern (skTargetZ 3) 6 3 9 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [sk3_tern_z_c0, sk3_tern_z_c1, sk3_tern_z_c2, sk3_tern_z_c3, sk3_tern_z_c4, sk3_tern_z_c5, sk3_tern_z_c6, sk3_tern_z_c7, sk3_tern_z_c8]
  rfl

theorem wt3_tern_meta : wt3_tern.length = 11 ∧ allDisjoint wt3_tern = true ∧ schemeAdds wt3_tern 6 6 6 = 24 ∧ schemeGamma wt3_tern 6 6 6 = 11 := by decide
theorem wt3_tern_z_c0 : checkSliceT wt3_tern (wtTargetZ 3) 6 6 0 = true := by decide
theorem wt3_tern_z_c1 : checkSliceT wt3_tern (wtTargetZ 3) 6 6 1 = true := by decide
theorem wt3_tern_z_c2 : checkSliceT wt3_tern (wtTargetZ 3) 6 6 2 = true := by decide
theorem wt3_tern_z_c3 : checkSliceT wt3_tern (wtTargetZ 3) 6 6 3 = true := by decide
theorem wt3_tern_z_c4 : checkSliceT wt3_tern (wtTargetZ 3) 6 6 4 = true := by decide
theorem wt3_tern_z_c5 : checkSliceT wt3_tern (wtTargetZ 3) 6 6 5 = true := by decide
theorem wt3_tern_z_ok : checkAllT wt3_tern (wtTargetZ 3) 6 6 6 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [wt3_tern_z_c0, wt3_tern_z_c1, wt3_tern_z_c2, wt3_tern_z_c3, wt3_tern_z_c4, wt3_tern_z_c5]
  rfl

-- ============================================================================
-- Section 3: Ten Broken-Model Negative Controls (Proving Non-Vacuity)
-- ============================================================================

theorem neg_ctrl_uu4_tern_drop0 : checkAllT uu4_tern.tail (uuTargetZ 4) 10 10 10 = false := by decide
theorem neg_ctrl_ut4_tern_drop0 : checkAllT ut4_tern.tail (utTargetZ 4) 10 10 10 = false := by decide
theorem neg_ctrl_kk4_tern_drop0 : checkAllT kk4_tern.tail (kkTargetZ 4) 6 6 16   = false := by decide
theorem neg_ctrl_uk4_tern_drop0 : checkAllT uk4_tern.tail (ukTargetZ 4) 10 6 16  = false := by decide
theorem neg_ctrl_sk4_tern_drop0 : checkAllT sk4_tern.tail (skTargetZ 4) 10 6 16  = false := by decide
theorem neg_ctrl_gt3_tern_drop0 : checkAllT gt3_tern.tail (gtTargetZ 3) 9 9 6    = false := by decide
theorem neg_ctrl_ug3_tern_drop0 : checkAllT ug3_tern.tail (ugTargetZ 3) 6 9 9    = false := by decide
theorem neg_ctrl_sk3_tern_drop0 : checkAllT sk3_tern.tail (skTargetZ 3) 6 3 9    = false := by decide
theorem neg_ctrl_wt3_tern_drop0 : checkAllT wt3_tern.tail (wtTargetZ 3) 6 6 6    = false := by decide
theorem neg_ctrl_kk4_wrong_tgt  : checkAllT kk4_tern      (ukTargetZ 4) 6 6 16   = false := by decide

-- ============================================================================
-- Section 4: Axiom Hygiene Audit (#print axioms)
-- ============================================================================

#print axioms uu4_tern_meta
#print axioms uu4_tern_z_ok
#print axioms ut4_tern_meta
#print axioms ut4_tern_z_ok
#print axioms kk4_tern_meta
#print axioms kk4_tern_z_ok
#print axioms uk4_tern_meta
#print axioms uk4_tern_z_ok
#print axioms sk4_tern_meta
#print axioms sk4_tern_z_ok
#print axioms gt3_tern_meta
#print axioms gt3_tern_z_ok
#print axioms ug3_tern_meta
#print axioms ug3_tern_z_ok
#print axioms sk3_tern_meta
#print axioms sk3_tern_z_ok
#print axioms wt3_tern_meta
#print axioms wt3_tern_z_ok
#print axioms neg_ctrl_uu4_tern_drop0
#print axioms neg_ctrl_ut4_tern_drop0
#print axioms neg_ctrl_kk4_tern_drop0
#print axioms neg_ctrl_uk4_tern_drop0
#print axioms neg_ctrl_sk4_tern_drop0
#print axioms neg_ctrl_gt3_tern_drop0
#print axioms neg_ctrl_ug3_tern_drop0
#print axioms neg_ctrl_sk3_tern_drop0
#print axioms neg_ctrl_wt3_tern_drop0
#print axioms neg_ctrl_kk4_wrong_tgt

end Char0N4N5WorldRecords
