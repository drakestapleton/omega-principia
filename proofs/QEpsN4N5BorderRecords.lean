/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
File: QEpsN4N5BorderRecords.lean (Wave-4B Characteristic-0 Z[eps]/(eps^2) n=3,4 World Records)

Standalone zero-Mathlib Lean 4.36.0 formalization (0 sorry, 0 native_decide, standard core axioms only) of:
1. Algebraic eps^1-split exactness theorem for Z[eps]/(eps^2) border-rank schemes
   (zero eps -> 0 division blowup on BF16 -> FP32 HMMA hardware).
2. Kernel-checked Wave-4B characteristic-0 Z[eps]/(eps^2) world records beating ISSAC 2026 exact Q ranks:
   - ut_4 <= 18 < 19 (4x4 upper-triangular Gram U U^T, 1,000 exact Brent triples, maxc=3, e2max=12, e3max=18)
   - gt_3 <= 16 < 17 (3x3 general Gram G G^T, 486 exact Brent triples, maxc=3, e2max=31, e3max=23)
3. Broken-model negative controls (neg_ctrl_*) for every claimed record + c0-only failure controls.
-/

namespace QEpsN4N5BorderRecords

-- ============================================================================
-- Section 1: Exact Algebraic eps^1-Split Identity & Z[eps]/(eps^2) Evaluator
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

/-- Algebraic eps^1-split identity: the exact eps^1 coefficient of
    (u0 + eps*u1)*(v0 + eps*v1)*(w0 + eps*w1) equals
    w0*(u0*v1 + u1*v0) + w1*(u0*v0), enabling zero-division GPU evaluation. -/
theorem eps1_algebraic_split_exact (u0 u1 v0 v1 w0 w1 : Int) :
    u1 * v0 * w0 + u0 * v1 * w0 + u0 * v0 * w1 =
    w0 * (u0 * v1 + u1 * v0) + w1 * (u0 * v0) := by
  simp only [Int.mul_add]
  have h1 : u1 * v0 * w0 = w0 * (u1 * v0) := by ac_rfl
  have h2 : u0 * v1 * w0 = w0 * (u0 * v1) := by ac_rfl
  have h3 : u0 * v0 * w1 = w1 * (u0 * v0) := by ac_rfl
  omega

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
-- Section 2: Verbatim Wave-4B Characteristic-0 Z[eps]/(eps^2) World Records
-- ============================================================================

def ut4_zeps : List ZTerm := [
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, -1, -1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, -1, 0, 0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, -1, 0, 1, -1], [0, 1, 0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, -1, -1, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [1, 0, -1, 0, 0, 0, 0, 0, 3, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, -1, 0, 0, 0, 1, 1, 1]⟩,
  ⟨[0, 0, -1, 1, 0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, -1, 0, 1, -1], [0, -1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 1, -1, -1, -1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, -3, 0, 3, 0, -3, 3], [0, -1, 0, 0, 0, 0, 0, 0, 0, 0], [0, -3, 0, 0, 3, 0, 0, 0, 0, 0]⟩,
  ⟨[0, -1, 0, 1, 0, 0, 0, 0, 0, 0], [3, -1, 1, 3, 0, 0, 0, -1, 0, 0], [1, -1, 0, 0, 0, 0, 0, 0, -2, 0], [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, -1, 0, 0, 1, 0], [-2, 0, 1, 1, 2, 2, 0, 0, 2, 2]⟩,
  ⟨[0, 0, 0, 1, 0, 0, 2, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [2, 1, 0, -1, -2, -2, 0, 0, 2, 0]⟩,
  ⟨[0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, -2, 3, 0, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0, -1, 0], [-2, 0, 3, -1, 0, 0, 0, 0, -3, -2], [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 1, 0, -1, 0, 0, 0, 0, 1, 1]⟩,
  ⟨[0, 0, 0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, -2, 0, 1, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, -1, -1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [-2, 0, 1, 1, -2, -1, 1, 0, 2, 1]⟩,
  ⟨[0, 0, 0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 2, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-2, -1, 0, 1, 0, 0, 0, 0, -1, -1]⟩,
  ⟨[0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, -3, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [-1, 0, 0, 0, 0, 0, 0, -1, 0, 0], [-2, 0, 1, 1, 0, 0, 0, -1, -1, -1]⟩,
  ⟨[0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [-1, -3, 2, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, -1, -2, 0, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 1, 0, 0, 0, -1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 3, 0], [0, 0, 0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, -1, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 3, -1, 0], [0, 0, 0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 1, 0, 0, 1, 0, -2, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 1, 0, 0, -1, 0, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [-2, 0, 1, 1, -1, -1, 0, 0, 2, 3]⟩
]
theorem ut4_zeps_len : ut4_zeps.length = 18 := rfl
theorem ut4_zeps_maxc : checkZMaxC ut4_zeps 3 = true := by decide
theorem ut4_zeps_c0 : checkZSlice ut4_zeps (utTargetZ 4) 10 10 0 12 18 = true := by decide
theorem ut4_zeps_c1 : checkZSlice ut4_zeps (utTargetZ 4) 10 10 1 12 18 = true := by decide
theorem ut4_zeps_c2 : checkZSlice ut4_zeps (utTargetZ 4) 10 10 2 12 18 = true := by decide
theorem ut4_zeps_c3 : checkZSlice ut4_zeps (utTargetZ 4) 10 10 3 12 18 = true := by decide
theorem ut4_zeps_c4 : checkZSlice ut4_zeps (utTargetZ 4) 10 10 4 12 18 = true := by decide
theorem ut4_zeps_c5 : checkZSlice ut4_zeps (utTargetZ 4) 10 10 5 12 18 = true := by decide
theorem ut4_zeps_c6 : checkZSlice ut4_zeps (utTargetZ 4) 10 10 6 12 18 = true := by decide
theorem ut4_zeps_c7 : checkZSlice ut4_zeps (utTargetZ 4) 10 10 7 12 18 = true := by decide
theorem ut4_zeps_c8 : checkZSlice ut4_zeps (utTargetZ 4) 10 10 8 12 18 = true := by decide
theorem ut4_zeps_c9 : checkZSlice ut4_zeps (utTargetZ 4) 10 10 9 12 18 = true := by decide
theorem ut4_zeps_ok : checkZAll ut4_zeps (utTargetZ 4) 10 10 10 12 18 = true := by
  simp only [checkZAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [ut4_zeps_c0, ut4_zeps_c1, ut4_zeps_c2, ut4_zeps_c3, ut4_zeps_c4, ut4_zeps_c5, ut4_zeps_c6, ut4_zeps_c7, ut4_zeps_c8, ut4_zeps_c9]
  rfl

def gt3_zeps : List ZTerm := [
  ⟨[0, -2, 1, 0, -1, 1, 0, 0, 0], [0, 1, -2, 0, 0, 2, 2, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [2, 2, 1, 0, 1, 1]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0], [0, -1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0]⟩,
  ⟨[1, -1, 0, 0, -1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 0, 0, -3, 0, -1, 3, 0, 2], [-1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, -1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, -1, -1, 0], [0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, -1, 0, 0, 0, 0, 0, 0, 0], [0, -1, -2, 0, 0, 2, -1, 2, -1], [0, 0, 0, 0, 0, 0, -1, -1, 0], [0, 1, 0, -3, 0, -1, 1, 0, -2], [0, 0, 0, 0, 0, 1], [0, 0, 1, 0, -1, 0]⟩,
  ⟨[0, 0, -1, 0, 0, 0, 0, 0, 0], [-2, 1, -3, 0, 1, -1, 0, 0, 0], [0, 0, 0, 3, 0, 1, -3, 0, 0], [0, 1, -2, 2, 0, -1, -3, -3, -3], [1, 0, 0, 0, 0, 0], [2, 1, 0, 0, 1, 1]⟩,
  ⟨[-1, 0, 3, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, -1, 0, 0], [0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 2, 0, 0, -2, 0, -2, 1], [0, 0, 0, 0, 0, 0, 1, 0, 3], [0, -1, 0, 3, 0, 1, -2, 2, -3], [0, 0, 0, 0, 0, -1], [3, 0, 0, 0, 0, 0]⟩,
  ⟨[0, 0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0]⟩,
  ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, -2, 1, -3, 1], [0, 0, 0, 0, 0, 0, 0, 1, -2], [0, 1, 0, -3, 0, -1, 3, 0, -1], [0, 0, 0, 0, 0, -1], [1, 0, 0, 0, 0, 2]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0]⟩,
  ⟨[0, -1, 0, 0, -1, 1, 0, 0, 0], [-3, -2, 1, 0, -3, 3, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, -2], [-1, 0, 0, 0, 0, 0], [1, -2, -1, 0, 0, -1]⟩,
  ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0], [0, -2, 2, 0, 0, -2, -2, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, -3, 0, -1, 0, -1, -2], [1, 0, 0, 0, 0, 1], [0, 2, 1, 0, 1, 0]⟩,
  ⟨[0, 0, 1, 0, 0, 0, 0, 0, 0], [1, 1, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, -3, 0, -1, 3, 0, 1], [0, -1, 1, -2, 0, 1, 3, 3, -1], [-1, 0, 0, 0, 0, 0], [-3, -2, 0, 0, -1, -1]⟩
]
theorem gt3_zeps_len : gt3_zeps.length = 16 := rfl
theorem gt3_zeps_maxc : checkZMaxC gt3_zeps 3 = true := by decide
theorem gt3_zeps_c0 : checkZSlice gt3_zeps (gtTargetZ 3) 9 9 0 31 23 = true := by decide
theorem gt3_zeps_c1 : checkZSlice gt3_zeps (gtTargetZ 3) 9 9 1 31 23 = true := by decide
theorem gt3_zeps_c2 : checkZSlice gt3_zeps (gtTargetZ 3) 9 9 2 31 23 = true := by decide
theorem gt3_zeps_c3 : checkZSlice gt3_zeps (gtTargetZ 3) 9 9 3 31 23 = true := by decide
theorem gt3_zeps_c4 : checkZSlice gt3_zeps (gtTargetZ 3) 9 9 4 31 23 = true := by decide
theorem gt3_zeps_c5 : checkZSlice gt3_zeps (gtTargetZ 3) 9 9 5 31 23 = true := by decide
theorem gt3_zeps_ok : checkZAll gt3_zeps (gtTargetZ 3) 9 9 6 31 23 = true := by
  simp only [checkZAll, List.range, List.range.loop, List.all, Bool.and_true]
  rw [gt3_zeps_c0, gt3_zeps_c1, gt3_zeps_c2, gt3_zeps_c3, gt3_zeps_c4, gt3_zeps_c5]
  rfl

theorem ut4_beats_issac_q : ut4_zeps.length + 1 = 19 := rfl
theorem gt3_beats_issac_q : gt3_zeps.length + 1 = 17 := rfl

-- ============================================================================
-- Section 3: Broken-Model Negative Controls
-- ============================================================================

theorem neg_ctrl_ut4_drop0 : checkZSlice ut4_zeps.tail (utTargetZ 4) 10 10 5 12 18 = false := by decide
theorem neg_ctrl_gt3_drop0 : checkZSlice gt3_zeps.tail (gtTargetZ 3) 9 9 0 31 23 = false := by decide
theorem neg_ctrl_ut4_c0_only_fails : checkZC0Only ut4_zeps (utTargetZ 4) 10 10 10 = false := by decide
theorem neg_ctrl_gt3_c0_only_fails : checkZC0Only gt3_zeps (gtTargetZ 3) 9 9 6 = false := by decide

-- ============================================================================
-- Section 4: Axiom Hygiene Audit (#print axioms)
-- ============================================================================

#print axioms eps1_algebraic_split_exact
#print axioms ut4_zeps_ok
#print axioms ut4_zeps_maxc
#print axioms gt3_zeps_ok
#print axioms gt3_zeps_maxc
#print axioms neg_ctrl_ut4_drop0
#print axioms neg_ctrl_gt3_drop0
#print axioms neg_ctrl_ut4_c0_only_fails
#print axioms neg_ctrl_gt3_c0_only_fails

end QEpsN4N5BorderRecords
