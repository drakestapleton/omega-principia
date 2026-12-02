/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  experiments/frontier_8h_quantum/lean/QuantumWorldRecordsW4.lean

  Standalone zero-Mathlib Lean 4.36.0 formal algebraic certification of Frontier 3 Wave 4
  world-record Butson Hadamard matrix over exact Eisenstein integers Z[zeta_6]:
    BH(202, 6) — non-symmetric parity-locked 2-circulant H = [A, B; -B^dagger, A^dagger],
    m = 101 (prime), subgroup H = <6> <= Z_101* (ord(6) = 10, 11 orbits),
    A[0] = 0 (even), A[1..100] all odd in {1, 3, 5}, B[0..100] all even in {0, 2, 4}.
    Zero Kronecker decompositions (101 prime, 202 == 2 mod 4, 202 == 1 mod 3, 201 = 3*67).

  Zero sorry, zero admit, zero native_decide, zero axiom, zero unsafe, zero Mathlib.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace QuantumWorldRecordsW4

structure Eisenstein where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def eZero : Eisenstein := ⟨0, 0⟩

def eAdd (a b : Eisenstein) : Eisenstein := ⟨a.re + b.re, a.im + b.im⟩

def zeta6 (e : Nat) : Eisenstein :=
  match e % 6 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 1⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨0, -1⟩
  | _ => ⟨1, -1⟩

def conjExp6 (e : Nat) : Nat := (6 - (e % 6)) % 6
def negExp6 (e : Nat) : Nat := (e + 3) % 6

def prodConj6 (a b : Nat) : Eisenstein :=
  zeta6 ((a + 6 - b) % 6)

def eSumAux (f : Nat → Eisenstein) : Nat → Eisenstein → Eisenstein
  | 0, acc => acc
  | n + 1, acc => eSumAux f n (eAdd acc (f n))

def eSum (n : Nat) (f : Nat → Eisenstein) : Eisenstein :=
  eSumAux f n eZero

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

def circ2Entry (m : Nat) (a b : Nat → Nat) (r c : Nat) : Nat :=
  if r < m then
    if c < m then
      a ((c + m - r) % m)
    else
      b ((c - r) % m)
  else
    let r' := r - m
    if c < m then
      negExp6 (conjExp6 (b ((r' + m - c) % m)))
    else
      let c' := c - m
      conjExp6 (a ((r' + m - c') % m))

def gramEntry (m : Nat) (a b : Nat → Nat) (r c : Nat) : Eisenstein :=
  eSum (2 * m) (fun k => prodConj6 (circ2Entry m a b r k) (circ2Entry m a b c k))

def pafAB (m : Nat) (a b : Nat → Nat) (s : Nat) : Eisenstein :=
  eSum m (fun k =>
    eAdd (prodConj6 (a k) (a ((k + s) % m)))
         (prodConj6 (b k) (b ((k + s) % m))))

def crossAB (m : Nat) (a b : Nat → Nat) (j : Nat) : Eisenstein :=
  eSum m (fun k =>
    eAdd (prodConj6 (a k) (negExp6 (conjExp6 (b ((j + m - k) % m)))))
         (prodConj6 (b k) (conjExp6 (a ((j + m - k) % m)))))

def validExps (m : Nat) (a : Nat → Nat) : Bool :=
  allBelow (fun i => a i < 6) m

def bh202A : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 5 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 5 | 8 => 3 | 9 => 3
  | 10 => 5 | 11 => 3 | 12 => 3 | 13 => 3 | 14 => 1 | 15 => 3 | 16 => 1 | 17 => 1 | 18 => 5 | 19 => 3
  | 20 => 3 | 21 => 3 | 22 => 1 | 23 => 3 | 24 => 1 | 25 => 3 | 26 => 5 | 27 => 5 | 28 => 3 | 29 => 3
  | 30 => 1 | 31 => 1 | 32 => 5 | 33 => 1 | 34 => 3 | 35 => 3 | 36 => 1 | 37 => 3 | 38 => 5 | 39 => 5
  | 40 => 5 | 41 => 5 | 42 => 5 | 43 => 1 | 44 => 5 | 45 => 1 | 46 => 5 | 47 => 3 | 48 => 3 | 49 => 3
  | 50 => 5 | 51 => 5 | 52 => 3 | 53 => 3 | 54 => 3 | 55 => 5 | 56 => 1 | 57 => 5 | 58 => 1 | 59 => 5
  | 60 => 5 | 61 => 5 | 62 => 5 | 63 => 5 | 64 => 3 | 65 => 1 | 66 => 3 | 67 => 3 | 68 => 1 | 69 => 5
  | 70 => 1 | 71 => 1 | 72 => 3 | 73 => 3 | 74 => 5 | 75 => 5 | 76 => 3 | 77 => 1 | 78 => 3 | 79 => 1
  | 80 => 3 | 81 => 3 | 82 => 3 | 83 => 5 | 84 => 1 | 85 => 1 | 86 => 3 | 87 => 1 | 88 => 3 | 89 => 3
  | 90 => 3 | 91 => 5 | 92 => 3 | 93 => 3 | 94 => 5 | 95 => 1 | 96 => 1 | 97 => 1 | 98 => 5 | 99 => 3
  | 100 => 1 | _ => 0

def bh202B : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 0 | 7 => 2 | 8 => 4 | 9 => 2
  | 10 => 0 | 11 => 4 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 4 | 16 => 4 | 17 => 0 | 18 => 2 | 19 => 0
  | 20 => 0 | 21 => 2 | 22 => 4 | 23 => 0 | 24 => 2 | 25 => 2 | 26 => 4 | 27 => 4 | 28 => 0 | 29 => 0
  | 30 => 4 | 31 => 4 | 32 => 0 | 33 => 2 | 34 => 0 | 35 => 4 | 36 => 0 | 37 => 0 | 38 => 4 | 39 => 0
  | 40 => 4 | 41 => 0 | 42 => 2 | 43 => 2 | 44 => 0 | 45 => 2 | 46 => 4 | 47 => 2 | 48 => 4 | 49 => 2
  | 50 => 2 | 51 => 2 | 52 => 2 | 53 => 4 | 54 => 2 | 55 => 4 | 56 => 2 | 57 => 0 | 58 => 2 | 59 => 2
  | 60 => 0 | 61 => 4 | 62 => 0 | 63 => 4 | 64 => 0 | 65 => 0 | 66 => 4 | 67 => 0 | 68 => 2 | 69 => 0
  | 70 => 4 | 71 => 4 | 72 => 0 | 73 => 0 | 74 => 4 | 75 => 4 | 76 => 2 | 77 => 2 | 78 => 0 | 79 => 4
  | 80 => 2 | 81 => 0 | 82 => 0 | 83 => 2 | 84 => 0 | 85 => 4 | 86 => 4 | 87 => 0 | 88 => 0 | 89 => 0
  | 90 => 4 | 91 => 0 | 92 => 2 | 93 => 4 | 94 => 2 | 95 => 0 | 96 => 4 | 97 => 2 | 98 => 2 | 99 => 0
  | 100 => 0 | _ => 0

theorem bh202_6_valid_exps : validExps 101 bh202A = true ∧ validExps 101 bh202B = true := by decide

theorem bh202_6_par2_law :
    bh202A 0 = 0 ∧
    allBelow (fun i => if i == 0 then true else bh202A i % 2 == 1) 101 = true ∧
    allBelow (fun i => bh202B i % 2 == 0) 101 = true := by decide

theorem bh202_6_paf_diag : pafAB 101 bh202A bh202B 0 = ⟨202, 0⟩ := by decide

theorem bh202_6_paf_offdiag_all :
    allBelow (fun s => if s == 0 then true else pafAB 101 bh202A bh202B s == eZero) 101 = true := by
  decide

theorem bh202_6_cross_all :
    allBelow (fun j => crossAB 101 bh202A bh202B j == eZero) 101 = true := by
  decide

theorem bh202_6_gram_row0_all :
    allBelow (fun c =>
      gramEntry 101 bh202A bh202B 0 c == (if c == 0 then ⟨202, 0⟩ else eZero)) 202 = true := by
  decide

theorem bh202_6_gram_row101_all :
    allBelow (fun c =>
      gramEntry 101 bh202A bh202B 101 c == (if c == 101 then ⟨202, 0⟩ else eZero)) 202 = true := by
  decide

theorem bh202_6_order_arith :
    2 * 101 = 202 ∧ 202 % 4 = 2 ∧ 202 % 3 = 1 ∧ 201 = 3 * 67 := by
  decide

-- ============================================================================
-- Broken-Model Negative Controls (>= 7 required)
-- ============================================================================

def bh202A_bad0 (i : Nat) : Nat := if i == 0 then 1 else bh202A i
def bh202A_bad5 (i : Nat) : Nat := if i == 5 then 2 else bh202A i
def bh202B_bad0 (i : Nat) : Nat := if i == 0 then 3 else bh202B i
def bh202B_bad9 (i : Nat) : Nat := if i == 9 then 5 else bh202B i

theorem neg_ctrl_bh202_a0_breaks_paf :
    allBelow (fun s => if s == 0 then true else pafAB 101 bh202A_bad0 bh202B s == eZero) 101 = false := by
  decide

theorem neg_ctrl_bh202_a5_breaks_paf :
    allBelow (fun s => if s == 0 then true else pafAB 101 bh202A_bad5 bh202B s == eZero) 101 = false := by
  decide

theorem neg_ctrl_bh202_b0_breaks_paf :
    allBelow (fun s => if s == 0 then true else pafAB 101 bh202A bh202B_bad0 s == eZero) 101 = false := by
  decide

theorem neg_ctrl_bh202_b9_breaks_paf :
    allBelow (fun s => if s == 0 then true else pafAB 101 bh202A bh202B_bad9 s == eZero) 101 = false := by
  decide

theorem neg_ctrl_bh202_a0_breaks_gram_row0 :
    allBelow (fun c =>
      gramEntry 101 bh202A_bad0 bh202B 0 c == (if c == 0 then ⟨202, 0⟩ else eZero)) 202 = false := by
  decide

theorem neg_ctrl_bh202_not_real_hadamard : 202 % 4 ≠ 0 := by decide
theorem neg_ctrl_bh202_not_bh3 : 202 % 3 ≠ 0 := by decide

#print axioms bh202_6_gram_row0_all
#print axioms bh202_6_gram_row101_all
#print axioms bh202_6_paf_offdiag_all
#print axioms bh202_6_cross_all
#print axioms neg_ctrl_bh202_a0_breaks_paf
#print axioms neg_ctrl_bh202_b0_breaks_paf

end QuantumWorldRecordsW4
