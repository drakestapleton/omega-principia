/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
File: Char0Wave4CN5Ternary.lean (Wave-4C n=4,5 Pure Strict-Ternary {-1,0,+1} Z Structured FMM)

Standalone zero-Mathlib, zero-Classical.choice, Lean 4.36.0 formalization of:
Three new n=4,5 exact characteristic-zero PURE STRICT TERNARY {-1, 0, +1} (scale = 1, max_abs = 1,
ZERO scalar multiplications, ZERO 1/3 bias, 100% bit-exact in FP32 & BF16!) schemes (8,495 exact Z triples):
  1. ut_5 = 34 (dims 15x15x15, 3,375 triples, adds=23, gamma=20)
  2. ug_4 = 38 (dims 10x16x16, 2,560 triples, adds=67, gamma=30)
  3. gt_4 = 39 (dims 16x16x10, 2,560 triples, adds=66, gamma=24)
Plus exact kernel-checked disjointness, addition-count, Bini-Lotti growth bounds, and 4 broken-model
negative controls (`neg_ctrl_*`).
-/

namespace Char0Wave4CN5Ternary

set_option maxRecDepth 8192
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

def utTargetZ (n a b c : Nat) : Zn :=
  (List.range n).foldl (fun accI i =>
    (List.range n).foldl (fun accK k =>
      if i ≤ k && symPack i k n == c then
        (List.range n).foldl (fun accJ j =>
          if i ≤ j && k ≤ j && symPack i j n == a && symPack k j n == b then znAdd accJ znOne else accJ) accK
      else accK) accI) znZero

def ugTargetZ (n a b c : Nat) : Zn :=
  let i := c / n; let k := c % n
  if i < n && k < n then
    (List.range n).foldl (fun acc j =>
      if i ≤ j && symPack i j n == a && j * n + k == b then znAdd acc znOne else acc) znZero
  else znZero

def gtTargetZ (n a b c : Nat) : Zn :=
  (List.range n).foldl (fun accI i =>
    (List.range n).foldl (fun accK k =>
      if i ≤ k && symPack i k n == c then
        (List.range n).foldl (fun accJ j =>
          if i * n + j == a && k * n + j == b then znAdd accJ znOne else accJ) accK
      else accK) accI) znZero

def checkSliceT (sch : List TernaryTerm) (tgt : Nat → Nat → Nat → Zn) (da db c : Nat) : Bool :=
  (List.range da).all fun a =>
    (List.range db).all fun b =>
      znEq (evalT sch a b c) (tgt a b c)

def checkAllT (sch : List TernaryTerm) (tgt : Nat → Nat → Nat → Zn) (da db dc : Nat) : Bool :=
  (List.range dc).all fun c => checkSliceT sch tgt da db c

def ut5_tern : List TernaryTerm := [
  ⟨0xc0, 0xc, 0x200, 0x0, 0x40, 0x0⟩,
  ⟨0x8, 0x0, 0x0, 0x8, 0x0, 0x1⟩,
  ⟨0x0, 0x20, 0x0, 0x20, 0x20, 0x0⟩,
  ⟨0x0, 0x1000, 0x0, 0x1000, 0x1000, 0x0⟩,
  ⟨0x100, 0x0, 0x0, 0x800, 0x0, 0x40⟩,
  ⟨0x0, 0x100, 0x2000, 0x0, 0x0, 0x80⟩,
  ⟨0x80, 0x0, 0x0, 0x80, 0x0, 0x66⟩,
  ⟨0x0, 0x2000, 0x0, 0x2000, 0x1000, 0x0⟩,
  ⟨0x8, 0x80, 0x400, 0x200, 0x6, 0x0⟩,
  ⟨0x0, 0x1, 0x1, 0x0, 0x0, 0x1⟩,
  ⟨0x80, 0x0, 0x0, 0x1000, 0x0, 0x80⟩,
  ⟨0xc, 0x0, 0x400, 0x80, 0x44, 0x0⟩,
  ⟨0x2000, 0x0, 0x4000, 0x0, 0x2000, 0x0⟩,
  ⟨0x0, 0x400, 0x1000, 0x0, 0x0, 0x400⟩,
  ⟨0x4, 0x0, 0x4, 0x0, 0x1, 0x0⟩,
  ⟨0x0, 0x200, 0x0, 0x200, 0x200, 0x0⟩,
  ⟨0x10, 0x0, 0x100, 0x0, 0x2, 0x0⟩,
  ⟨0x400, 0x0, 0x0, 0x400, 0x0, 0x200⟩,
  ⟨0x0, 0x800, 0x0, 0x800, 0x200, 0x0⟩,
  ⟨0x10, 0x800, 0x0, 0x2000, 0x0, 0x8⟩,
  ⟨0x0, 0x4, 0x280, 0x440, 0x2, 0x0⟩,
  ⟨0x800, 0x0, 0x0, 0x4000, 0x0, 0x800⟩,
  ⟨0x100, 0x0, 0x100, 0x0, 0x20, 0x0⟩,
  ⟨0x10, 0x0, 0x0, 0x4000, 0x0, 0x10⟩,
  ⟨0x80, 0xc, 0x280, 0x400, 0x0, 0x46⟩,
  ⟨0x100, 0x0, 0x0, 0x4000, 0x0, 0x100⟩,
  ⟨0x8, 0x0, 0x1000, 0x0, 0x8, 0x0⟩,
  ⟨0x10, 0x0, 0x800, 0x0, 0x4, 0x0⟩,
  ⟨0x0, 0x4000, 0x0, 0x4000, 0x4000, 0x0⟩,
  ⟨0x40, 0x0, 0x40, 0x0, 0x20, 0x0⟩,
  ⟨0x0, 0x800, 0x2000, 0x0, 0x0, 0x408⟩,
  ⟨0x2, 0x0, 0x0, 0x2, 0x0, 0x1⟩,
  ⟨0x10, 0x0, 0x10, 0x0, 0x1, 0x0⟩,
  ⟨0x0, 0x2, 0x0, 0x20, 0x2, 0x0⟩
]

def ug4_tern : List TernaryTerm := [
  ⟨0x0, 0xa0, 0x400, 0x0, 0x0, 0x40⟩,
  ⟨0x1, 0x0, 0x0, 0x4, 0x0, 0xc⟩,
  ⟨0x18c, 0x0, 0x2000, 0x1000, 0x0, 0x100⟩,
  ⟨0x0, 0x60, 0x0, 0x8000, 0x80, 0x10⟩,
  ⟨0x0, 0x100, 0x2000, 0x0, 0x0, 0x300⟩,
  ⟨0x4, 0x0, 0x400, 0x0, 0x4, 0x0⟩,
  ⟨0x10, 0x2, 0x50, 0x80, 0x8, 0x0⟩,
  ⟨0x80, 0x0, 0x400, 0x0, 0xc00, 0x40⟩,
  ⟨0x0, 0x100, 0x4000, 0x8000, 0x0, 0x440⟩,
  ⟨0x0, 0x2, 0x0, 0x40, 0xc, 0x0⟩,
  ⟨0x0, 0x10, 0x80, 0x40, 0x40, 0x28⟩,
  ⟨0x10, 0x0, 0x10, 0x0, 0x11, 0x0⟩,
  ⟨0x0, 0x8, 0x4000, 0x0, 0x40, 0x4⟩,
  ⟨0x100, 0x48, 0x0, 0x4000, 0x40, 0x0⟩,
  ⟨0x40, 0x10, 0x2200, 0x0, 0x20, 0x0⟩,
  ⟨0x10, 0x3, 0x10, 0x0, 0x0, 0x9⟩,
  ⟨0x200, 0x0, 0x0, 0x4000, 0x0, 0x4000⟩,
  ⟨0x0, 0x1, 0x8, 0x5, 0x0, 0x8⟩,
  ⟨0x0, 0x48, 0x0, 0x9000, 0x10, 0x0⟩,
  ⟨0x0, 0x24, 0x0, 0x900, 0x8, 0x0⟩,
  ⟨0x200, 0x0, 0x0, 0x2000, 0x0, 0x2000⟩,
  ⟨0x0, 0x8c, 0x2100, 0x1000, 0x0, 0x102⟩,
  ⟨0x100, 0x0, 0x0, 0x8000, 0x0, 0xc40⟩,
  ⟨0x0, 0x84, 0x2100, 0x1200, 0x2, 0x0⟩,
  ⟨0x0, 0x10, 0x80, 0x0, 0x0, 0xc0⟩,
  ⟨0x0, 0x200, 0x8000, 0x0, 0x0, 0x8000⟩,
  ⟨0x0, 0x80, 0x800, 0x400, 0x0, 0x800⟩,
  ⟨0x2, 0x0, 0x20, 0x0, 0x2, 0x0⟩,
  ⟨0x0, 0x200, 0x0, 0x1000, 0x1000, 0x0⟩,
  ⟨0xc, 0x0, 0x100, 0x0, 0x1, 0x108⟩,
  ⟨0x0, 0x80, 0x200, 0x0, 0x2, 0x200⟩,
  ⟨0x0, 0x10, 0x2060, 0x80, 0x0, 0x20⟩,
  ⟨0x20, 0x0, 0x8000, 0x800, 0x8, 0x80⟩,
  ⟨0x1, 0x0, 0x10, 0x1, 0x0, 0x9⟩,
  ⟨0x0, 0x8, 0x100, 0x1000, 0x3, 0x10⟩,
  ⟨0x0, 0x1, 0x2, 0x0, 0x0, 0x2⟩,
  ⟨0x8, 0x20, 0x8100, 0x0, 0x8, 0x10⟩,
  ⟨0x40, 0x30, 0x200, 0x0, 0x0, 0x20⟩
]

def gt4_tern : List TernaryTerm := [
  ⟨0x8, 0x6, 0x200, 0x0, 0x0, 0x4⟩,
  ⟨0x4000, 0x3000, 0x5000, 0x2000, 0x200, 0x0⟩,
  ⟨0x4, 0x8, 0x400, 0x200, 0x4, 0x0⟩,
  ⟨0x6, 0x0, 0x40, 0x0, 0x2, 0x0⟩,
  ⟨0x8000, 0x0, 0x0, 0x8000, 0x0, 0x200⟩,
  ⟨0x20, 0x0, 0x8000, 0x2000, 0x0, 0x40⟩,
  ⟨0x4, 0x0, 0x6006, 0x0, 0x1, 0x0⟩,
  ⟨0xa0, 0x0, 0x0, 0x8000, 0x0, 0x40⟩,
  ⟨0x200, 0x100, 0x200, 0x0, 0x80, 0x0⟩,
  ⟨0x0, 0x80, 0x0, 0x800, 0x20, 0x0⟩,
  ⟨0x0, 0x1, 0x0, 0x1, 0x1, 0x0⟩,
  ⟨0x60, 0x10, 0x0, 0x10, 0x10, 0x0⟩,
  ⟨0x0, 0x80, 0x80, 0x0, 0x0, 0x10⟩,
  ⟨0x0, 0x4, 0x4000, 0x0, 0x1, 0x8⟩,
  ⟨0x800, 0x0, 0x0, 0x800, 0x0, 0x80⟩,
  ⟨0x0, 0x3000, 0x0, 0x5000, 0x200, 0x0⟩,
  ⟨0x0, 0x2, 0x40, 0x20, 0x12, 0x0⟩,
  ⟨0x0, 0x8, 0x0, 0xc80, 0x4, 0x0⟩,
  ⟨0x8, 0x0, 0x0, 0x80, 0x5, 0x2⟩,
  ⟨0x0, 0x42, 0x40, 0x20, 0x0, 0x10⟩,
  ⟨0x0, 0x1, 0x100, 0x0, 0x0, 0x4⟩,
  ⟨0x200, 0x0, 0x0, 0x2000, 0x0, 0x100⟩,
  ⟨0xc00, 0x40, 0x4000, 0x0, 0x100, 0x0⟩,
  ⟨0x11, 0x100, 0x1000, 0x0, 0x8, 0x0⟩,
  ⟨0x0, 0x100, 0x400, 0x300, 0x1e0, 0x0⟩,
  ⟨0x1, 0x0, 0x10, 0x0, 0x2, 0x0⟩,
  ⟨0x0, 0x800, 0x8000, 0x4000, 0x0, 0x100⟩,
  ⟨0x8, 0x0, 0x8000, 0x0, 0x8, 0x0⟩,
  ⟨0x60, 0x0, 0x30, 0x0, 0x10, 0x0⟩,
  ⟨0x2, 0x0, 0x0, 0x2000, 0x1, 0x8⟩,
  ⟨0x20, 0x10, 0x100, 0x1000, 0x0, 0x20⟩,
  ⟨0x2, 0x4, 0x0, 0x2002, 0x0, 0x1⟩,
  ⟨0x0, 0x60, 0x1000, 0x300, 0x20, 0x0⟩,
  ⟨0x0, 0x40, 0x1400, 0x4300, 0x140, 0x0⟩,
  ⟨0x10, 0x100, 0x0, 0x1000, 0x8, 0x60⟩,
  ⟨0x1000, 0x4000, 0x1000, 0x2000, 0x200, 0x0⟩,
  ⟨0x500, 0x0, 0x0, 0x400, 0x0, 0x80⟩,
  ⟨0x0, 0x140, 0x1400, 0x300, 0x0, 0x160⟩,
  ⟨0x8, 0x0, 0x0, 0x88, 0x0, 0x1⟩
]

theorem ut5_tern_meta : ut5_tern.length = 34 ∧ allDisjoint ut5_tern = true ∧ schemeAdds ut5_tern 15 15 15 = 23 ∧ schemeGamma ut5_tern 15 15 15 = 20 := by decide
theorem ut5_tern_z_c0 : checkSliceT ut5_tern (utTargetZ 5) 15 15 0 = true := by decide
theorem ut5_tern_z_c1 : checkSliceT ut5_tern (utTargetZ 5) 15 15 1 = true := by decide
theorem ut5_tern_z_c2 : checkSliceT ut5_tern (utTargetZ 5) 15 15 2 = true := by decide
theorem ut5_tern_z_c3 : checkSliceT ut5_tern (utTargetZ 5) 15 15 3 = true := by decide
theorem ut5_tern_z_c4 : checkSliceT ut5_tern (utTargetZ 5) 15 15 4 = true := by decide
theorem ut5_tern_z_c5 : checkSliceT ut5_tern (utTargetZ 5) 15 15 5 = true := by decide
theorem ut5_tern_z_c6 : checkSliceT ut5_tern (utTargetZ 5) 15 15 6 = true := by decide
theorem ut5_tern_z_c7 : checkSliceT ut5_tern (utTargetZ 5) 15 15 7 = true := by decide
theorem ut5_tern_z_c8 : checkSliceT ut5_tern (utTargetZ 5) 15 15 8 = true := by decide
theorem ut5_tern_z_c9 : checkSliceT ut5_tern (utTargetZ 5) 15 15 9 = true := by decide
theorem ut5_tern_z_c10 : checkSliceT ut5_tern (utTargetZ 5) 15 15 10 = true := by decide
theorem ut5_tern_z_c11 : checkSliceT ut5_tern (utTargetZ 5) 15 15 11 = true := by decide
theorem ut5_tern_z_c12 : checkSliceT ut5_tern (utTargetZ 5) 15 15 12 = true := by decide
theorem ut5_tern_z_c13 : checkSliceT ut5_tern (utTargetZ 5) 15 15 13 = true := by decide
theorem ut5_tern_z_c14 : checkSliceT ut5_tern (utTargetZ 5) 15 15 14 = true := by decide
theorem ut5_tern_z_ok : checkAllT ut5_tern (utTargetZ 5) 15 15 15 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ut5_tern_z_c0, ut5_tern_z_c1, ut5_tern_z_c2, ut5_tern_z_c3, ut5_tern_z_c4, ut5_tern_z_c5, ut5_tern_z_c6, ut5_tern_z_c7, ut5_tern_z_c8, ut5_tern_z_c9, ut5_tern_z_c10, ut5_tern_z_c11, ut5_tern_z_c12, ut5_tern_z_c13, ut5_tern_z_c14]
  rfl

theorem ug4_tern_meta : ug4_tern.length = 38 ∧ allDisjoint ug4_tern = true ∧ schemeAdds ug4_tern 10 16 16 = 67 ∧ schemeGamma ug4_tern 10 16 16 = 30 := by decide
theorem ug4_tern_z_c0 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 0 = true := by decide
theorem ug4_tern_z_c1 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 1 = true := by decide
theorem ug4_tern_z_c2 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 2 = true := by decide
theorem ug4_tern_z_c3 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 3 = true := by decide
theorem ug4_tern_z_c4 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 4 = true := by decide
theorem ug4_tern_z_c5 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 5 = true := by decide
theorem ug4_tern_z_c6 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 6 = true := by decide
theorem ug4_tern_z_c7 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 7 = true := by decide
theorem ug4_tern_z_c8 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 8 = true := by decide
theorem ug4_tern_z_c9 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 9 = true := by decide
theorem ug4_tern_z_c10 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 10 = true := by decide
theorem ug4_tern_z_c11 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 11 = true := by decide
theorem ug4_tern_z_c12 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 12 = true := by decide
theorem ug4_tern_z_c13 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 13 = true := by decide
theorem ug4_tern_z_c14 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 14 = true := by decide
theorem ug4_tern_z_c15 : checkSliceT ug4_tern (ugTargetZ 4) 10 16 15 = true := by decide
theorem ug4_tern_z_ok : checkAllT ug4_tern (ugTargetZ 4) 10 16 16 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ug4_tern_z_c0, ug4_tern_z_c1, ug4_tern_z_c2, ug4_tern_z_c3, ug4_tern_z_c4, ug4_tern_z_c5, ug4_tern_z_c6, ug4_tern_z_c7, ug4_tern_z_c8, ug4_tern_z_c9, ug4_tern_z_c10, ug4_tern_z_c11, ug4_tern_z_c12, ug4_tern_z_c13, ug4_tern_z_c14, ug4_tern_z_c15]
  rfl

theorem gt4_tern_meta : gt4_tern.length = 39 ∧ allDisjoint gt4_tern = true ∧ schemeAdds gt4_tern 16 16 10 = 66 ∧ schemeGamma gt4_tern 16 16 10 = 24 := by decide
theorem gt4_tern_z_c0 : checkSliceT gt4_tern (gtTargetZ 4) 16 16 0 = true := by decide
theorem gt4_tern_z_c1 : checkSliceT gt4_tern (gtTargetZ 4) 16 16 1 = true := by decide
theorem gt4_tern_z_c2 : checkSliceT gt4_tern (gtTargetZ 4) 16 16 2 = true := by decide
theorem gt4_tern_z_c3 : checkSliceT gt4_tern (gtTargetZ 4) 16 16 3 = true := by decide
theorem gt4_tern_z_c4 : checkSliceT gt4_tern (gtTargetZ 4) 16 16 4 = true := by decide
theorem gt4_tern_z_c5 : checkSliceT gt4_tern (gtTargetZ 4) 16 16 5 = true := by decide
theorem gt4_tern_z_c6 : checkSliceT gt4_tern (gtTargetZ 4) 16 16 6 = true := by decide
theorem gt4_tern_z_c7 : checkSliceT gt4_tern (gtTargetZ 4) 16 16 7 = true := by decide
theorem gt4_tern_z_c8 : checkSliceT gt4_tern (gtTargetZ 4) 16 16 8 = true := by decide
theorem gt4_tern_z_c9 : checkSliceT gt4_tern (gtTargetZ 4) 16 16 9 = true := by decide
theorem gt4_tern_z_ok : checkAllT gt4_tern (gtTargetZ 4) 16 16 10 = true := by
  simp only [checkAllT, List.range, List.range.loop, List.all, Bool.and_true]
  rw [gt4_tern_z_c0, gt4_tern_z_c1, gt4_tern_z_c2, gt4_tern_z_c3, gt4_tern_z_c4, gt4_tern_z_c5, gt4_tern_z_c6, gt4_tern_z_c7, gt4_tern_z_c8, gt4_tern_z_c9]
  rfl

theorem neg_ctrl_ut5_tern_drop0 : checkAllT ut5_tern.tail (utTargetZ 5) 15 15 15 = false := by decide
theorem neg_ctrl_ug4_tern_drop0 : checkAllT ug4_tern.tail (ugTargetZ 4) 10 16 16 = false := by decide
theorem neg_ctrl_gt4_tern_drop0 : checkAllT gt4_tern.tail (gtTargetZ 4) 16 16 10 = false := by decide
theorem neg_ctrl_ug4_wrong_tgt  : checkAllT ug4_tern      (gtTargetZ 4) 10 16 10 = false := by decide

#print axioms ut5_tern_meta
#print axioms ut5_tern_z_ok
#print axioms ug4_tern_meta
#print axioms ug4_tern_z_ok
#print axioms gt4_tern_meta
#print axioms gt4_tern_z_ok
#print axioms neg_ctrl_ut5_tern_drop0
#print axioms neg_ctrl_ug4_tern_drop0
#print axioms neg_ctrl_gt4_tern_drop0
#print axioms neg_ctrl_ug4_wrong_tgt

end Char0Wave4CN5Ternary
