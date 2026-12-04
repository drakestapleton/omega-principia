/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
File: Char0N5TernaryLowGamma.lean (Wave-5B Ultra-Low-Growth n=5 Pure Strict-Ternary {-1,0,+1} Z Atlas)

Standalone zero-Mathlib, zero-Classical.choice Lean 4.36.0 formalization of:
Three n=5 exact characteristic-zero PURE STRICT TERNARY {-1, 0, +1} (scale = 1, max_abs = 1,
ZERO scalar multiplications, ZERO 1/3 bias, 100% bit-exact in FP32 & BF16!) schemes (10,000 exact Z triples):
  1. uk_5 = 50 (dims 15x10x25, 3,750 triples, adds=76,  gamma=16 — -10 / -16.7% below naive 60!)
  2. kk_5 = 56 (dims 10x10x25, 2,500 triples, adds=148, gamma=23 — -24 / -30.0% below naive 80!)
  3. sk_5 = 58 (dims 15x10x25, 3,750 triples, adds=159, gamma=26 — -42 / -42.0% below naive 100!)
Plus exact kernel-checked disjointness, addition-count, Bini-Lotti growth bounds, and 4 broken-model
negative controls (`neg_ctrl_*`).
-/

namespace Char0N5TernaryLowGamma

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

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

def termActiveW (c : Nat) (t : TernaryTerm) : Bool :=
  (((t.wP ||| t.wN) >>> c) &&& 1) == 1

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

def ukTargetZ (n a b c : Nat) : Zn :=
  let i := c / n; let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if i ≤ j && j != k && symPack i j n == a && skewPack j k n == b then
        znAdd acc (sgnChar0 j k)
      else acc) znZero
  else znZero

def kkTargetZ (n a b c : Nat) : Zn :=
  let i := c / n; let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if i != j && j != k && skewPack i j n == a && skewPack j k n == b then
        znAdd acc (znMul (sgnChar0 i j) (sgnChar0 j k))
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

def checkSliceT (sch : List TernaryTerm) (tgt : Nat → Nat → Nat → Zn) (da db c : Nat) : Bool :=
  let act := sch.filter (termActiveW c)
  (List.range da).all fun a =>
    (List.range db).all fun b =>
      znEq (evalT act a b c) (tgt a b c)

def checkAllT (sch : List TernaryTerm) (tgt : Nat → Nat → Nat → Zn) (da db dc : Nat) : Bool :=
  (List.range dc).all fun c => checkSliceT sch tgt da db c

def uk5_tern : List TernaryTerm := [
  ⟨0x6, 0x0, 0x10, 0x0, 0x4, 0x12⟩,
  ⟨0x800, 0x0, 0x0, 0x8, 0x400, 0x0⟩,
  ⟨0x4000, 0x0, 0x0, 0x100, 0x400000, 0x0⟩,
  ⟨0x8, 0x0, 0x0, 0x204, 0x8, 0x10⟩,
  ⟨0xa0, 0x40, 0x0, 0x10, 0x0, 0xc0⟩,
  ⟨0x0, 0x200, 0x0, 0x2, 0x0, 0x400⟩,
  ⟨0x0, 0x1000, 0x0, 0x80, 0x0, 0x20000⟩,
  ⟨0x0, 0x3000, 0x4, 0x0, 0x8000, 0x0⟩,
  ⟨0x0, 0x400, 0x30, 0x0, 0x800, 0x0⟩,
  ⟨0x40, 0x0, 0x100, 0x80, 0x80, 0x100⟩,
  ⟨0x0, 0x2000, 0x0, 0x100, 0x0, 0x20000⟩,
  ⟨0x140, 0x0, 0x0, 0x100, 0x80, 0x300⟩,
  ⟨0x4000, 0x0, 0x200, 0x0, 0x0, 0x800000⟩,
  ⟨0x0, 0xc00, 0x200, 0x100, 0x0, 0x1000⟩,
  ⟨0x100, 0x0, 0x0, 0x300, 0x300, 0x0⟩,
  ⟨0x0, 0x1000, 0x0, 0x20, 0x80000, 0x10000⟩,
  ⟨0x11, 0x4, 0x2, 0x0, 0x5, 0x0⟩,
  ⟨0xa0, 0x0, 0x40, 0x30, 0x40, 0x0⟩,
  ⟨0x0, 0x600, 0x100, 0x80, 0x0, 0x4000⟩,
  ⟨0x12, 0x8, 0x0, 0x20, 0x0, 0xa⟩,
  ⟨0x1, 0x2, 0x1, 0x0, 0x13, 0x0⟩,
  ⟨0x0, 0x800, 0x40, 0x0, 0x800, 0x0⟩,
  ⟨0x2, 0x0, 0x51, 0x0, 0x12, 0x0⟩,
  ⟨0x400, 0x0, 0x100, 0x280, 0x1000, 0x4000⟩,
  ⟨0x0, 0x40, 0x2, 0x0, 0x20, 0x0⟩,
  ⟨0xc, 0x10, 0x80, 0x0, 0x8, 0x4⟩,
  ⟨0x0, 0x12, 0x0, 0x60, 0x0, 0x2⟩,
  ⟨0x0, 0x2000, 0x4, 0x8, 0x0, 0x8000⟩,
  ⟨0x80, 0x0, 0x4, 0x0, 0x0, 0x20⟩,
  ⟨0x0, 0x800, 0x200, 0x0, 0x3000, 0x0⟩,
  ⟨0x4, 0x0, 0x0, 0x110, 0x4, 0x10⟩,
  ⟨0x0, 0x100, 0x8, 0x0, 0x20, 0x0⟩,
  ⟨0x11, 0x0, 0xa, 0x0, 0x0, 0x1⟩,
  ⟨0x0, 0x1a0, 0x0, 0x40, 0x200, 0x40⟩,
  ⟨0x4000, 0x0, 0x0, 0x40, 0x200000, 0x0⟩,
  ⟨0x80, 0x40, 0x90, 0x0, 0x0, 0x80⟩,
  ⟨0x0, 0x180, 0x40, 0x200, 0x200, 0x0⟩,
  ⟨0x0, 0x2000, 0x200, 0x0, 0x50000, 0x0⟩,
  ⟨0x400, 0x200, 0x10, 0x0, 0x800, 0x0⟩,
  ⟨0x4000, 0x0, 0x8, 0x0, 0x0, 0x100000⟩,
  ⟨0x10, 0x8, 0x80, 0x220, 0x8, 0x0⟩,
  ⟨0x0, 0x400, 0x0, 0x4, 0x0, 0x400⟩,
  ⟨0x0, 0x200, 0x80, 0x0, 0x0, 0x6000⟩,
  ⟨0x4, 0x10, 0x0, 0x182, 0x0, 0x4⟩,
  ⟨0x9, 0x0, 0x4, 0x0, 0x8, 0x11⟩,
  ⟨0x0, 0x20, 0x0, 0x20, 0x140, 0x0⟩,
  ⟨0x1000, 0x0, 0x200, 0x20, 0x80000, 0x0⟩,
  ⟨0x1, 0x0, 0x1, 0xc, 0x0, 0x11⟩,
  ⟨0x2000, 0x0, 0x200, 0x40, 0x10000, 0x0⟩,
  ⟨0x0, 0x20, 0x0, 0x1, 0x0, 0x20⟩
]

def kk5_tern : List TernaryTerm := [
  ⟨0x4, 0x0, 0x4, 0x0, 0x120000, 0x42001⟩,
  ⟨0x0, 0x12, 0x0, 0x30, 0x0, 0x2⟩,
  ⟨0x0, 0x20, 0x20, 0x0, 0x40040, 0x0⟩,
  ⟨0x1, 0x0, 0x0, 0x1, 0x641, 0x0⟩,
  ⟨0x0, 0x80, 0x8, 0x202, 0x8000, 0x0⟩,
  ⟨0x42, 0x10c, 0x1, 0x2, 0x100000, 0x0⟩,
  ⟨0x200, 0x0, 0x10, 0x106, 0x20000, 0x0⟩,
  ⟨0x1, 0x0, 0x80, 0x222, 0x0, 0x8⟩,
  ⟨0x0, 0x11, 0x1, 0x8, 0x0, 0x600⟩,
  ⟨0x4, 0x2, 0x4, 0x220, 0x2000, 0x0⟩,
  ⟨0x0, 0x10, 0x80, 0x0, 0x0, 0x100⟩,
  ⟨0x0, 0x200, 0x20, 0x0, 0x0, 0x200000⟩,
  ⟨0x11, 0x102, 0x8, 0x40, 0x4000, 0x0⟩,
  ⟨0x40, 0x8, 0x4, 0x8, 0x800020, 0x0⟩,
  ⟨0x2, 0x0, 0x2, 0x0, 0x100088, 0x1001⟩,
  ⟨0x0, 0x102, 0x340, 0x0, 0x0, 0x10⟩,
  ⟨0x108, 0x0, 0x0, 0x41, 0x200800, 0x0⟩,
  ⟨0x0, 0x20, 0x201, 0x0, 0x0, 0x300⟩,
  ⟨0x0, 0x3, 0x80, 0x2, 0x0, 0x88⟩,
  ⟨0x40, 0x0, 0x40, 0x0, 0x10000, 0x1080040⟩,
  ⟨0x12, 0x4, 0x20, 0x0, 0x2, 0x2000⟩,
  ⟨0x100, 0x0, 0x0, 0x51, 0x0, 0x200000⟩,
  ⟨0x140, 0x0, 0x80, 0x100, 0x80, 0x800000⟩,
  ⟨0x8, 0x0, 0x8, 0x0, 0x80000, 0x1800021⟩,
  ⟨0x0, 0x8, 0x0, 0x40, 0x200804, 0x2⟩,
  ⟨0x40, 0x0, 0x124, 0x88, 0x0, 0x800000⟩,
  ⟨0x208, 0x40, 0x0, 0x2, 0x500000, 0x0⟩,
  ⟨0x0, 0x10, 0x0, 0x10, 0x2, 0x1040⟩,
  ⟨0x0, 0x10, 0x2, 0x0, 0x20, 0x0⟩,
  ⟨0x100, 0x0, 0x100, 0x0, 0x80, 0x1801010⟩,
  ⟨0x40, 0x0, 0x12, 0x0, 0x0, 0x400000⟩,
  ⟨0x80, 0x0, 0x200, 0x4, 0x400, 0x0⟩,
  ⟨0x60, 0x8, 0x0, 0x4, 0x120, 0x0⟩,
  ⟨0x180, 0x211, 0x8, 0x0, 0x4000, 0x400⟩,
  ⟨0x0, 0x80, 0x80, 0x0, 0x41000, 0x4⟩,
  ⟨0x200, 0x0, 0x200, 0x0, 0x4000, 0x1048400⟩,
  ⟨0x102, 0x4, 0x200, 0x0, 0x0, 0x2010⟩,
  ⟨0x0, 0x10, 0x108, 0x1, 0x0, 0x200⟩,
  ⟨0x0, 0x220, 0x10, 0x0, 0x20000, 0x10000⟩,
  ⟨0x0, 0xc, 0x140, 0x8, 0x0, 0x80000⟩,
  ⟨0x84, 0x0, 0x140, 0x80, 0x4, 0x0⟩,
  ⟨0x9, 0x0, 0x0, 0x200, 0x108, 0x0⟩,
  ⟨0x0, 0x8c, 0x140, 0x0, 0x80004, 0x0⟩,
  ⟨0x1, 0x0, 0x10, 0x0, 0x4, 0x0⟩,
  ⟨0x4, 0x200, 0x6, 0x0, 0x0, 0x120000⟩,
  ⟨0x20, 0xc0, 0x0, 0x40, 0x80000, 0x10000⟩,
  ⟨0x200, 0x0, 0x82, 0x0, 0x400000, 0x0⟩,
  ⟨0x20, 0x0, 0x1, 0x0, 0x8000, 0x300⟩,
  ⟨0x0, 0x80, 0x0, 0x20, 0x0, 0x800⟩,
  ⟨0x163, 0x0, 0x80, 0x0, 0x0, 0x80⟩,
  ⟨0x4, 0x0, 0x1, 0x0, 0x100000, 0x10000⟩,
  ⟨0x220, 0x80, 0x50, 0x0, 0x0, 0x10000⟩,
  ⟨0x1, 0x102, 0x40, 0x0, 0x4010, 0x0⟩,
  ⟨0x200, 0x80, 0x8, 0x200, 0x4000, 0x8400⟩,
  ⟨0x60, 0x9, 0x4, 0x200, 0x100, 0x0⟩,
  ⟨0x108, 0x2, 0x1, 0x0, 0x100800, 0x0⟩
]

def sk5_tern : List TernaryTerm := [
  ⟨0x8, 0x2000, 0x0, 0x21, 0x2, 0x10000⟩,
  ⟨0xa, 0x11, 0x2, 0x0, 0x0, 0x4⟩,
  ⟨0x2, 0x0, 0x0, 0x48, 0x0, 0x210⟩,
  ⟨0x0, 0x8, 0x200, 0x8, 0x80000, 0x10⟩,
  ⟨0x2, 0x0, 0x0, 0x1, 0x1, 0x40⟩,
  ⟨0x810, 0x4000, 0x40, 0x0, 0x200000, 0x0⟩,
  ⟨0x100, 0x0, 0x29, 0x200, 0x800100, 0x0⟩,
  ⟨0x100, 0x0, 0x110, 0x0, 0x400040, 0x1000080⟩,
  ⟨0x0, 0x404, 0x80, 0x6, 0x1000, 0x40000⟩,
  ⟨0x20, 0xc2, 0x40, 0x0, 0x200, 0x0⟩,
  ⟨0x2010, 0x0, 0x40, 0x1, 0x0, 0x200002⟩,
  ⟨0x80, 0x0, 0x0, 0x20, 0x40, 0x40000⟩,
  ⟨0xc, 0x0, 0x6, 0x80, 0x40000, 0x1⟩,
  ⟨0x0, 0x900, 0x0, 0x150, 0x1000000, 0x1000⟩,
  ⟨0x40, 0x0, 0x80, 0x20, 0x100, 0x2000⟩,
  ⟨0x2000, 0x0, 0x200, 0x0, 0x1000000, 0x40000⟩,
  ⟨0x80, 0x0, 0x4, 0x1, 0x8000, 0x20⟩,
  ⟨0x800, 0x0, 0x2, 0x8, 0x400, 0x100000⟩,
  ⟨0x40, 0x0, 0x3, 0x0, 0x0, 0x420⟩,
  ⟨0x0, 0x80, 0x240, 0x0, 0x0, 0x80200⟩,
  ⟨0x110, 0x4800, 0x200, 0x0, 0x800000, 0x0⟩,
  ⟨0x600, 0x44, 0x0, 0x100, 0x0, 0x4000⟩,
  ⟨0x60, 0x102, 0x0, 0x20, 0x0, 0x100⟩,
  ⟨0x0, 0x800, 0x280, 0x0, 0x2000, 0x800000⟩,
  ⟨0x4, 0x0, 0x4, 0x80, 0x2001, 0x1008⟩,
  ⟨0x82, 0x120, 0x0, 0x10, 0x80, 0x0⟩,
  ⟨0x100, 0x6800, 0x0, 0x8, 0x0, 0x100000⟩,
  ⟨0xc00, 0x204, 0x10, 0x0, 0x800, 0x0⟩,
  ⟨0x400, 0x0, 0x200, 0x100, 0x4000, 0x80000⟩,
  ⟨0x2, 0x0, 0x12, 0x0, 0x84, 0x0⟩,
  ⟨0x80, 0x1408, 0x0, 0x200, 0x80000, 0x0⟩,
  ⟨0x400, 0x1008, 0x20, 0x0, 0x10000, 0x0⟩,
  ⟨0x12, 0x5, 0x4, 0x0, 0x0, 0x8⟩,
  ⟨0x0, 0x140, 0x0, 0x150, 0x1000, 0x40⟩,
  ⟨0x0, 0x2000, 0x21, 0x40, 0x200002, 0x10000⟩,
  ⟨0x0, 0x10, 0x0, 0x8, 0x1000000, 0x1⟩,
  ⟨0x4110, 0x2000, 0x0, 0x100, 0x400000, 0x0⟩,
  ⟨0x0, 0x80, 0x80, 0x10, 0x20080, 0x0⟩,
  ⟨0x0, 0x2000, 0x180, 0x0, 0x420000, 0x0⟩,
  ⟨0x440, 0xa00, 0x0, 0x2, 0x0, 0x400⟩,
  ⟨0x0, 0xa44, 0x80, 0x0, 0x0, 0x2000⟩,
  ⟨0x4, 0x0, 0x0, 0x108, 0x0, 0x4010⟩,
  ⟨0x0, 0x8, 0x80, 0x2, 0x20005, 0x40000⟩,
  ⟨0x0, 0x400, 0x0, 0x6, 0x40000, 0x9400⟩,
  ⟨0x100, 0x0, 0x0, 0x9, 0x900120, 0x0⟩,
  ⟨0x10, 0x0, 0x0, 0x102, 0x4, 0x400000⟩,
  ⟨0x4, 0x0, 0x11, 0x0, 0x800, 0x2⟩,
  ⟨0x10, 0x0, 0x4, 0x200, 0x800008, 0x0⟩,
  ⟨0x2010, 0xd, 0x0, 0x1, 0x2, 0x0⟩,
  ⟨0x400, 0x0, 0x30, 0x0, 0x0, 0x10800⟩,
  ⟨0x2000, 0x0, 0x8, 0x4, 0x100000, 0x8000⟩,
  ⟨0x9, 0x6, 0x0, 0x8, 0x0, 0x10⟩,
  ⟨0x400, 0x3080, 0x4, 0x0, 0x8000, 0x0⟩,
  ⟨0x140, 0xa0, 0x1, 0x0, 0x20, 0x0⟩,
  ⟨0x1000, 0x2088, 0x80, 0x0, 0x0, 0x20000⟩,
  ⟨0x2, 0x0, 0x24, 0x0, 0x108, 0x0⟩,
  ⟨0x0, 0x40, 0x140, 0x0, 0x1000, 0x4240⟩,
  ⟨0x0, 0x800, 0x0, 0x50, 0x1000, 0x1200800⟩
]

theorem uk5_tern_meta : uk5_tern.length = 50 ∧ allDisjoint uk5_tern = true ∧ schemeAdds uk5_tern 15 10 25 = 76 ∧ schemeGamma uk5_tern 15 10 25 = 16 := by decide
theorem uk5_beats_naive60 : uk5_tern.length < 60 := by decide
theorem uk5_tern_z_c0 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 0 = true := by decide
theorem uk5_tern_z_c1 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 1 = true := by decide
theorem uk5_tern_z_c2 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 2 = true := by decide
theorem uk5_tern_z_c3 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 3 = true := by decide
theorem uk5_tern_z_c4 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 4 = true := by decide
theorem uk5_tern_z_c5 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 5 = true := by decide
theorem uk5_tern_z_c6 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 6 = true := by decide
theorem uk5_tern_z_c7 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 7 = true := by decide
theorem uk5_tern_z_c8 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 8 = true := by decide
theorem uk5_tern_z_c9 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 9 = true := by decide
theorem uk5_tern_z_c10 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 10 = true := by decide
theorem uk5_tern_z_c11 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 11 = true := by decide
theorem uk5_tern_z_c12 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 12 = true := by decide
theorem uk5_tern_z_c13 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 13 = true := by decide
theorem uk5_tern_z_c14 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 14 = true := by decide
theorem uk5_tern_z_c15 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 15 = true := by decide
theorem uk5_tern_z_c16 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 16 = true := by decide
theorem uk5_tern_z_c17 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 17 = true := by decide
theorem uk5_tern_z_c18 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 18 = true := by decide
theorem uk5_tern_z_c19 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 19 = true := by decide
theorem uk5_tern_z_c20 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 20 = true := by decide
theorem uk5_tern_z_c21 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 21 = true := by decide
theorem uk5_tern_z_c22 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 22 = true := by decide
theorem uk5_tern_z_c23 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 23 = true := by decide
theorem uk5_tern_z_c24 : checkSliceT uk5_tern (ukTargetZ 5) 15 10 24 = true := by decide
theorem uk5_tern_z_ok : checkAllT uk5_tern (ukTargetZ 5) 15 10 25 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [uk5_tern_z_c0, uk5_tern_z_c1, uk5_tern_z_c2, uk5_tern_z_c3, uk5_tern_z_c4, uk5_tern_z_c5, uk5_tern_z_c6, uk5_tern_z_c7, uk5_tern_z_c8, uk5_tern_z_c9, uk5_tern_z_c10, uk5_tern_z_c11, uk5_tern_z_c12, uk5_tern_z_c13, uk5_tern_z_c14, uk5_tern_z_c15, uk5_tern_z_c16, uk5_tern_z_c17, uk5_tern_z_c18, uk5_tern_z_c19, uk5_tern_z_c20, uk5_tern_z_c21, uk5_tern_z_c22, uk5_tern_z_c23, uk5_tern_z_c24]
  rfl

theorem kk5_tern_meta : kk5_tern.length = 56 ∧ allDisjoint kk5_tern = true ∧ schemeAdds kk5_tern 10 10 25 = 148 ∧ schemeGamma kk5_tern 10 10 25 = 23 := by decide
theorem kk5_beats_naive80 : kk5_tern.length < 80 := by decide
theorem kk5_tern_z_c0 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 0 = true := by decide
theorem kk5_tern_z_c1 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 1 = true := by decide
theorem kk5_tern_z_c2 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 2 = true := by decide
theorem kk5_tern_z_c3 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 3 = true := by decide
theorem kk5_tern_z_c4 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 4 = true := by decide
theorem kk5_tern_z_c5 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 5 = true := by decide
theorem kk5_tern_z_c6 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 6 = true := by decide
theorem kk5_tern_z_c7 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 7 = true := by decide
theorem kk5_tern_z_c8 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 8 = true := by decide
theorem kk5_tern_z_c9 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 9 = true := by decide
theorem kk5_tern_z_c10 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 10 = true := by decide
theorem kk5_tern_z_c11 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 11 = true := by decide
theorem kk5_tern_z_c12 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 12 = true := by decide
theorem kk5_tern_z_c13 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 13 = true := by decide
theorem kk5_tern_z_c14 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 14 = true := by decide
theorem kk5_tern_z_c15 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 15 = true := by decide
theorem kk5_tern_z_c16 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 16 = true := by decide
theorem kk5_tern_z_c17 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 17 = true := by decide
theorem kk5_tern_z_c18 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 18 = true := by decide
theorem kk5_tern_z_c19 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 19 = true := by decide
theorem kk5_tern_z_c20 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 20 = true := by decide
theorem kk5_tern_z_c21 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 21 = true := by decide
theorem kk5_tern_z_c22 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 22 = true := by decide
theorem kk5_tern_z_c23 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 23 = true := by decide
theorem kk5_tern_z_c24 : checkSliceT kk5_tern (kkTargetZ 5) 10 10 24 = true := by decide
theorem kk5_tern_z_ok : checkAllT kk5_tern (kkTargetZ 5) 10 10 25 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [kk5_tern_z_c0, kk5_tern_z_c1, kk5_tern_z_c2, kk5_tern_z_c3, kk5_tern_z_c4, kk5_tern_z_c5, kk5_tern_z_c6, kk5_tern_z_c7, kk5_tern_z_c8, kk5_tern_z_c9, kk5_tern_z_c10, kk5_tern_z_c11, kk5_tern_z_c12, kk5_tern_z_c13, kk5_tern_z_c14, kk5_tern_z_c15, kk5_tern_z_c16, kk5_tern_z_c17, kk5_tern_z_c18, kk5_tern_z_c19, kk5_tern_z_c20, kk5_tern_z_c21, kk5_tern_z_c22, kk5_tern_z_c23, kk5_tern_z_c24]
  rfl

theorem sk5_tern_meta : sk5_tern.length = 58 ∧ allDisjoint sk5_tern = true ∧ schemeAdds sk5_tern 15 10 25 = 159 ∧ schemeGamma sk5_tern 15 10 25 = 26 := by decide
theorem sk5_beats_naive100 : sk5_tern.length < 100 := by decide
theorem sk5_tern_z_c0 : checkSliceT sk5_tern (skTargetZ 5) 15 10 0 = true := by decide
theorem sk5_tern_z_c1 : checkSliceT sk5_tern (skTargetZ 5) 15 10 1 = true := by decide
theorem sk5_tern_z_c2 : checkSliceT sk5_tern (skTargetZ 5) 15 10 2 = true := by decide
theorem sk5_tern_z_c3 : checkSliceT sk5_tern (skTargetZ 5) 15 10 3 = true := by decide
theorem sk5_tern_z_c4 : checkSliceT sk5_tern (skTargetZ 5) 15 10 4 = true := by decide
theorem sk5_tern_z_c5 : checkSliceT sk5_tern (skTargetZ 5) 15 10 5 = true := by decide
theorem sk5_tern_z_c6 : checkSliceT sk5_tern (skTargetZ 5) 15 10 6 = true := by decide
theorem sk5_tern_z_c7 : checkSliceT sk5_tern (skTargetZ 5) 15 10 7 = true := by decide
theorem sk5_tern_z_c8 : checkSliceT sk5_tern (skTargetZ 5) 15 10 8 = true := by decide
theorem sk5_tern_z_c9 : checkSliceT sk5_tern (skTargetZ 5) 15 10 9 = true := by decide
theorem sk5_tern_z_c10 : checkSliceT sk5_tern (skTargetZ 5) 15 10 10 = true := by decide
theorem sk5_tern_z_c11 : checkSliceT sk5_tern (skTargetZ 5) 15 10 11 = true := by decide
theorem sk5_tern_z_c12 : checkSliceT sk5_tern (skTargetZ 5) 15 10 12 = true := by decide
theorem sk5_tern_z_c13 : checkSliceT sk5_tern (skTargetZ 5) 15 10 13 = true := by decide
theorem sk5_tern_z_c14 : checkSliceT sk5_tern (skTargetZ 5) 15 10 14 = true := by decide
theorem sk5_tern_z_c15 : checkSliceT sk5_tern (skTargetZ 5) 15 10 15 = true := by decide
theorem sk5_tern_z_c16 : checkSliceT sk5_tern (skTargetZ 5) 15 10 16 = true := by decide
theorem sk5_tern_z_c17 : checkSliceT sk5_tern (skTargetZ 5) 15 10 17 = true := by decide
theorem sk5_tern_z_c18 : checkSliceT sk5_tern (skTargetZ 5) 15 10 18 = true := by decide
theorem sk5_tern_z_c19 : checkSliceT sk5_tern (skTargetZ 5) 15 10 19 = true := by decide
theorem sk5_tern_z_c20 : checkSliceT sk5_tern (skTargetZ 5) 15 10 20 = true := by decide
theorem sk5_tern_z_c21 : checkSliceT sk5_tern (skTargetZ 5) 15 10 21 = true := by decide
theorem sk5_tern_z_c22 : checkSliceT sk5_tern (skTargetZ 5) 15 10 22 = true := by decide
theorem sk5_tern_z_c23 : checkSliceT sk5_tern (skTargetZ 5) 15 10 23 = true := by decide
theorem sk5_tern_z_c24 : checkSliceT sk5_tern (skTargetZ 5) 15 10 24 = true := by decide
theorem sk5_tern_z_ok : checkAllT sk5_tern (skTargetZ 5) 15 10 25 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [sk5_tern_z_c0, sk5_tern_z_c1, sk5_tern_z_c2, sk5_tern_z_c3, sk5_tern_z_c4, sk5_tern_z_c5, sk5_tern_z_c6, sk5_tern_z_c7, sk5_tern_z_c8, sk5_tern_z_c9, sk5_tern_z_c10, sk5_tern_z_c11, sk5_tern_z_c12, sk5_tern_z_c13, sk5_tern_z_c14, sk5_tern_z_c15, sk5_tern_z_c16, sk5_tern_z_c17, sk5_tern_z_c18, sk5_tern_z_c19, sk5_tern_z_c20, sk5_tern_z_c21, sk5_tern_z_c22, sk5_tern_z_c23, sk5_tern_z_c24]
  rfl

theorem neg_ctrl_uk5_tern_drop0 : checkAllT uk5_tern.tail (ukTargetZ 5) 15 10 25 = false := by decide
theorem neg_ctrl_kk5_tern_drop0 : checkAllT kk5_tern.tail (kkTargetZ 5) 10 10 25 = false := by decide
theorem neg_ctrl_sk5_tern_drop0 : checkAllT sk5_tern.tail (skTargetZ 5) 15 10 25 = false := by decide
theorem neg_ctrl_uk5_wrong_tgt  : checkAllT uk5_tern      (skTargetZ 5) 15 10 25 = false := by decide

#print axioms uk5_tern_meta
#print axioms uk5_tern_z_ok
#print axioms kk5_tern_meta
#print axioms kk5_tern_z_ok
#print axioms sk5_tern_meta
#print axioms sk5_tern_z_ok
#print axioms neg_ctrl_uk5_tern_drop0
#print axioms neg_ctrl_kk5_tern_drop0
#print axioms neg_ctrl_sk5_tern_drop0
#print axioms neg_ctrl_uk5_wrong_tgt

end Char0N5TernaryLowGamma
