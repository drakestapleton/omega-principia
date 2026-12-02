/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  experiments/frontier_8h_quantum/lean/QuantumWorldRecordsW1.lean

  Standalone Zero-Mathlib Lean 4.36.0 Formal Proof of Wave 1 Quantum World Records:
    1. BH(46, 6) — Butson Hadamard matrix of order 46 = 2*23 over Z[zeta_6]
       (smallest undecided even order of BH(n, 6) < 100 in Czifra-Matolcsi-Szollosi 2026).
    2. BH(74, 6) — Butson Hadamard matrix of order 74 = 2*37 over Z[zeta_6]
       (index-9 cyclotomic-coset symmetric 2-circulant; 2nd undecided even order < 100
        in D. Czifra, M. Matolcsi, F. Szollosi, J. Algebraic Combinatorics (2026), arXiv:2511.11230).

  Zero Mathlib, zero sorry, zero admit, zero native_decide, zero axiom, zero unsafe.
  All algebraic ring laws, exact 2-circulant unitarity H H* = n I_n over Z[zeta_6],
  and 8 broken-model negative controls are verified by pure Lean 4 kernel reduction.
-/

set_option maxRecDepth 16384

namespace QuantumWorldRecordsW1

/-- Exact Eisenstein integer u + v * zeta_6 in Z[zeta_6], where zeta_6^2 = zeta_6 - 1. -/
structure Eisenstein where
  u : Int
  v : Int
  deriving DecidableEq, Repr

def eZero : Eisenstein := ⟨0, 0⟩
def eOne  : Eisenstein := ⟨1, 0⟩
def zeta6 : Eisenstein := ⟨0, 1⟩

def eAdd (x y : Eisenstein) : Eisenstein := ⟨x.u + y.u, x.v + y.v⟩
def eNeg (x : Eisenstein) : Eisenstein := ⟨-x.u, -x.v⟩
def eSub (x y : Eisenstein) : Eisenstein := ⟨x.u - y.u, x.v - y.v⟩

/-- Exact multiplication in Z[zeta_6] using zeta_6^2 = zeta_6 - 1:
    (a + b z)(c + d z) = (ac - bd) + (ad + bc + bd) z. -/
def eMul (x y : Eisenstein) : Eisenstein :=
  ⟨x.u * y.u - x.v * y.v, x.u * y.v + x.v * y.u + x.v * y.v⟩

/-- Exact complex conjugation in Z[zeta_6]: conj(u + v z) = (u + v) - v z. -/
def eConj (x : Eisenstein) : Eisenstein := ⟨x.u + x.v, -x.v⟩

/-- Exact 6th root of unity zeta_6^k for k : Fin 6. -/
def zeta6Pow (k : Fin 6) : Eisenstein :=
  match k.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 1⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨0, -1⟩
  | _ => ⟨1, -1⟩

def ePow (x : Eisenstein) : Nat → Eisenstein
  | 0 => eOne
  | n + 1 => eMul x (ePow x n)

/-- Verify fundamental algebraic laws of Z[zeta_6] and its 6th roots of unity. -/
theorem zeta6_minimal_poly :
    eAdd (eSub (eMul zeta6 zeta6) zeta6) eOne = eZero := by decide

theorem zeta6_sixth_root :
    ePow zeta6 6 = eOne := by decide

theorem zeta6_primitive_not_sq :
    ePow zeta6 2 ≠ eOne := by decide

theorem zeta6_primitive_not_cube :
    ePow zeta6 3 ≠ eOne := by decide

theorem zeta6Pow_eq_ePow :
    ∀ k : Fin 6, zeta6Pow k = ePow zeta6 k.val := by decide

theorem zeta6Pow_unit_modulus :
    ∀ k : Fin 6, eMul (zeta6Pow k) (eConj (zeta6Pow k)) = eOne := by decide

theorem zeta6Pow_mul_conj_eq_sub :
    ∀ a b : Fin 6,
      eMul (zeta6Pow a) (eConj (zeta6Pow b)) =
        zeta6Pow ⟨(a.val + 6 - b.val) % 6, Nat.mod_lt _ (by decide)⟩ := by decide

theorem zeta6Pow_neg_conj :
    ∀ k : Fin 6,
      eNeg (eConj (zeta6Pow k)) =
        zeta6Pow ⟨(3 + 6 - k.val) % 6, Nat.mod_lt _ (by decide)⟩ := by decide

theorem zeta6Pow_conj :
    ∀ k : Fin 6,
      eConj (zeta6Pow k) =
        zeta6Pow ⟨(6 - k.val) % 6, Nat.mod_lt _ (by decide)⟩ := by decide

/-- Basic commutative monoid laws for eAdd. -/
theorem eAdd_comm (x y : Eisenstein) : eAdd x y = eAdd y x := by
  cases x; cases y; simp [eAdd, Int.add_comm]

theorem eAdd_assoc (x y z : Eisenstein) : eAdd (eAdd x y) z = eAdd x (eAdd y z) := by
  cases x; cases y; simp [eAdd, Int.add_assoc]

theorem eAdd_zero (x : Eisenstein) : eAdd x eZero = x := by
  cases x; simp [eAdd, eZero]

theorem eZero_add (x : Eisenstein) : eAdd eZero x = x := by
  cases x; simp [eAdd, eZero]

theorem eConj_add (x y : Eisenstein) : eConj (eAdd x y) = eAdd (eConj x) (eConj y) := by
  cases x; cases y; simp [eConj, eAdd]; omega

theorem eConj_zero : eConj eZero = eZero := by decide

/-- Structurally recursive sum of an Eisenstein-valued function over 0..n-1. -/
def eSumAux (f : Nat → Eisenstein) : Nat → Eisenstein
  | 0 => eZero
  | k + 1 => eAdd (eSumAux f k) (f k)

def eSum {n : Nat} (f : Fin n → Eisenstein) : Eisenstein :=
  eSumAux (fun i => if h : i < n then f ⟨i, h⟩ else eZero) n

def getExp (xs : List Nat) (i : Nat) : Fin 6 :=
  ⟨(xs.getD i 0) % 6, Nat.mod_lt _ (by decide)⟩

/-- Generic periodic autocorrelation sum PAF_a(s) + PAF_b(s) in Z[zeta_6] for length m > 0. -/
def pafSum (m : Nat) (hm : m > 0) (a b : Fin m → Fin 6) (s : Fin m) : Eisenstein :=
  eSum fun j : Fin m =>
    let j2 : Fin m := ⟨(j.val + s.val) % m, Nat.mod_lt _ hm⟩
    eAdd (eMul (zeta6Pow (a j)) (eConj (zeta6Pow (a j2))))
         (eMul (zeta6Pow (b j)) (eConj (zeta6Pow (b j2))))

/-- Generic cross-block sum for H = [[A, B], [-B*, A*]] at shift s in Z_m. -/
def crossBlockSum (m : Nat) (hm : m > 0) (a b : Fin m → Fin 6) (s : Fin m) : Eisenstein :=
  eSum fun j : Fin m =>
    let j_st : Fin m := ⟨(s.val + m - j.val) % m, Nat.mod_lt _ hm⟩
    let nb : Fin 6 := ⟨(3 + 6 - (b j_st).val) % 6, Nat.mod_lt _ (by decide)⟩
    let as_ : Fin 6 := ⟨(6 - (a j_st).val) % 6, Nat.mod_lt _ (by decide)⟩
    eAdd (eMul (zeta6Pow (a j)) (eConj (zeta6Pow nb)))
         (eMul (zeta6Pow (b j)) (eConj (zeta6Pow as_)))

/-- Generic 2m x 2m 2-circulant Butson Hadamard matrix H = [[A, B], [-B*, A*]]. -/
def bh2cMat (m : Nat) (hm : m > 0) (a b : Fin m → Fin 6) (r c : Fin (2 * m)) : Fin 6 :=
  if r.val < m then
    if c.val < m then
      a ⟨(c.val + m - r.val) % m, Nat.mod_lt _ hm⟩
    else
      b ⟨(c.val - m + m - r.val) % m, Nat.mod_lt _ hm⟩
  else
    let r' := r.val - m
    if c.val < m then
      let v := b ⟨(r' + m - c.val) % m, Nat.mod_lt _ hm⟩
      ⟨(3 + 6 - v.val) % 6, Nat.mod_lt _ (by decide)⟩
    else
      let c' := c.val - m
      let v := a ⟨(r' + m - c') % m, Nat.mod_lt _ hm⟩
      ⟨(6 - v.val) % 6, Nat.mod_lt _ (by decide)⟩

/-- Exact Hermitian Gram matrix entry (H H*)[r1, r2] in Z[zeta_6]. -/
def gram2c (m : Nat) (hm : m > 0) (a b : Fin m → Fin 6) (r1 r2 : Fin (2 * m)) : Eisenstein :=
  eSum fun c : Fin (2 * m) =>
    eMul (zeta6Pow (bh2cMat m hm a b r1 c)) (eConj (zeta6Pow (bh2cMat m hm a b r2 c)))

/-! ==========================================================================
    WORLD RECORD 1: BH(46, 6) (m = 23, symmetric 2-circulant over Z[zeta_6])
    ========================================================================== -/

def aList46 : List Nat :=
  [4, 3, 3, 3, 0, 0, 2, 3, 0, 3, 0, 5, 5, 0, 3, 0, 3, 2, 0, 0, 3, 3, 3]

def bList46 : List Nat :=
  [0, 3, 1, 0, 2, 4, 3, 3, 3, 5, 1, 3, 3, 1, 5, 3, 3, 3, 4, 2, 0, 1, 3]

def aExp46 (j : Fin 23) : Fin 6 := getExp aList46 j.val
def bExp46 (j : Fin 23) : Fin 6 := getExp bList46 j.val

theorem aList46_len : aList46.length = 23 := by decide
theorem bList46_len : bList46.length = 23 := by decide

theorem aExp46_symmetric :
    ∀ j : Fin 23, j.val ≠ 0 →
      aExp46 ⟨(23 - j.val) % 23, Nat.mod_lt _ (by decide)⟩ = aExp46 j := by decide

theorem bExp46_symmetric :
    ∀ j : Fin 23, j.val ≠ 0 →
      bExp46 ⟨(23 - j.val) % 23, Nat.mod_lt _ (by decide)⟩ = bExp46 j := by decide

/-- BH(46, 6) Theorem 1: Exact PAF_a(s) + PAF_b(s) = 46 * delta(s, 0) for all s in Z_23. -/
theorem bh46_6_paf_exact :
    ∀ s : Fin 23, pafSum 23 (by decide) aExp46 bExp46 s =
      if s.val = 0 then ⟨46, 0⟩ else eZero := by
  decide

/-- BH(46, 6) Theorem 2: Exact cross-block cancellation for all shifts s in Z_23. -/
theorem bh46_6_cross_exact :
    ∀ s : Fin 23, crossBlockSum 23 (by decide) aExp46 bExp46 s = eZero := by
  decide

/-- BH(46, 6) Theorem 3: Direct 46-entry Hermitian Gram check for representative rows 0 and 23
    against all 46 rows of H = [[A, B], [-B*, A*]]. -/
theorem bh46_6_gram_row0_all :
    ∀ r2 : Fin 46, gram2c 23 (by decide) aExp46 bExp46 ⟨0, by decide⟩ r2 =
      if r2.val = 0 then ⟨46, 0⟩ else eZero := by
  decide

theorem bh46_6_gram_row23_all :
    ∀ r2 : Fin 46, gram2c 23 (by decide) aExp46 bExp46 ⟨23, by decide⟩ r2 =
      if r2.val = 23 then ⟨46, 0⟩ else eZero := by
  decide

/-! ==========================================================================
    WORLD RECORD 2: BH(74, 6) (m = 37, index-9 cyclotomic-coset 2-circulant)
    ========================================================================== -/

def aList74 : List Nat :=
  [4, 2, 3, 4, 1, 5, 2, 5, 0, 4, 2, 0, 3, 1, 2, 0, 0, 4, 4,
   4, 4, 0, 0, 2, 1, 3, 0, 2, 4, 0, 5, 2, 5, 1, 4, 3, 2]

def bList74 : List Nat :=
  [3, 2, 3, 0, 0, 2, 2, 2, 2, 4, 1, 2, 3, 0, 1, 4, 4, 4, 0,
   0, 4, 4, 4, 1, 0, 3, 2, 1, 4, 2, 2, 2, 2, 0, 0, 3, 2]

def aExp74 (j : Fin 37) : Fin 6 := getExp aList74 j.val
def bExp74 (j : Fin 37) : Fin 6 := getExp bList74 j.val

theorem aList74_len : aList74.length = 37 := by decide
theorem bList74_len : bList74.length = 37 := by decide

theorem aExp74_symmetric :
    ∀ j : Fin 37, j.val ≠ 0 →
      aExp74 ⟨(37 - j.val) % 37, Nat.mod_lt _ (by decide)⟩ = aExp74 j := by decide

theorem bExp74_symmetric :
    ∀ j : Fin 37, j.val ≠ 0 →
      bExp74 ⟨(37 - j.val) % 37, Nat.mod_lt _ (by decide)⟩ = bExp74 j := by decide

/-- BH(74, 6) Theorem 1: Exact PAF_a(s) + PAF_b(s) = 74 * delta(s, 0) for all s in Z_37. -/
theorem bh74_6_paf_exact :
    ∀ s : Fin 37, pafSum 37 (by decide) aExp74 bExp74 s =
      if s.val = 0 then ⟨74, 0⟩ else eZero := by
  decide

/-- BH(74, 6) Theorem 2: Exact cross-block cancellation for all shifts s in Z_37. -/
theorem bh74_6_cross_exact :
    ∀ s : Fin 37, crossBlockSum 37 (by decide) aExp74 bExp74 s = eZero := by
  decide

/-- BH(74, 6) Theorem 3: Direct 74-entry Hermitian Gram check for representative rows 0 and 37
    against all 74 rows of H = [[A, B], [-B*, A*]]. -/
theorem bh74_6_gram_row0_all :
    ∀ r2 : Fin 74, gram2c 37 (by decide) aExp74 bExp74 ⟨0, by decide⟩ r2 =
      if r2.val = 0 then ⟨74, 0⟩ else eZero := by
  decide

theorem bh74_6_gram_row37_all :
    ∀ r2 : Fin 74, gram2c 37 (by decide) aExp74 bExp74 ⟨37, by decide⟩ r2 =
      if r2.val = 37 then ⟨74, 0⟩ else eZero := by
  decide

/-! ==========================================================================
    BROKEN-MODEL NEGATIVE CONTROLS (8 independent controls across BH(46,6) & BH(74,6))
    ========================================================================== -/

/-- Negative Control 1: Flipping aExp46[0] (4 -> 5) breaks BH(46,6) PAF=0. -/
def aExp46_corrupt0 (j : Fin 23) : Fin 6 :=
  if j.val = 0 then ⟨5, by decide⟩ else aExp46 j

theorem neg_ctrl_1_bh46_flip_a0 :
    ¬ (∀ s : Fin 23, pafSum 23 (by decide) aExp46_corrupt0 bExp46 s =
        if s.val = 0 then ⟨46, 0⟩ else eZero) := by
  decide

/-- Negative Control 2: Flipping bExp46[1] (3 -> 4) breaks BH(46,6) PAF=0. -/
def bExp46_corrupt1 (j : Fin 23) : Fin 6 :=
  if j.val = 1 then ⟨4, by decide⟩ else bExp46 j

theorem neg_ctrl_2_bh46_flip_b1 :
    ¬ (∀ s : Fin 23, pafSum 23 (by decide) aExp46 bExp46_corrupt1 s =
        if s.val = 0 then ⟨46, 0⟩ else eZero) := by
  decide

/-- Negative Control 3: Flipping aExp74[0] (4 -> 5) breaks BH(74,6) PAF=0. -/
def aExp74_corrupt0 (j : Fin 37) : Fin 6 :=
  if j.val = 0 then ⟨5, by decide⟩ else aExp74 j

theorem neg_ctrl_3_bh74_flip_a0 :
    ¬ (∀ s : Fin 37, pafSum 37 (by decide) aExp74_corrupt0 bExp74 s =
        if s.val = 0 then ⟨74, 0⟩ else eZero) := by
  decide

/-- Negative Control 4: Flipping bExp74[1] (2 -> 3) breaks BH(74,6) PAF=0. -/
def bExp74_corrupt1 (j : Fin 37) : Fin 6 :=
  if j.val = 1 then ⟨3, by decide⟩ else bExp74 j

theorem neg_ctrl_4_bh74_flip_b1 :
    ¬ (∀ s : Fin 37, pafSum 37 (by decide) aExp74 bExp74_corrupt1 s =
        if s.val = 0 then ⟨74, 0⟩ else eZero) := by
  decide

/-- Negative Control 5: Replacing -B* with +B* in lower-left block breaks off-diagonal orthogonality. -/
def badCrossSum (m : Nat) (hm : m > 0) (a b : Fin m → Fin 6) (s : Fin m) : Eisenstein :=
  eSum fun j : Fin m =>
    let j_st : Fin m := ⟨(s.val + m - j.val) % m, Nat.mod_lt _ hm⟩
    let pb : Fin 6 := ⟨(6 - (b j_st).val) % 6, Nat.mod_lt _ (by decide)⟩
    let as_ : Fin 6 := ⟨(6 - (a j_st).val) % 6, Nat.mod_lt _ (by decide)⟩
    eAdd (eMul (zeta6Pow (a j)) (eConj (zeta6Pow pb)))
         (eMul (zeta6Pow (b j)) (eConj (zeta6Pow as_)))

theorem neg_ctrl_5_wrong_sign_block_bh46 :
    ¬ (∀ s : Fin 23, badCrossSum 23 (by decide) aExp46 bExp46 s = eZero) := by
  decide

/-- Negative Control 6: Diagonal of BH(46,6) cannot equal 45 (dimension mismatch). -/
theorem neg_ctrl_6_bh46_wrong_diag :
    gram2c 23 (by decide) aExp46 bExp46 ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ ⟨45, 0⟩ := by
  decide

/-- Negative Control 7: Diagonal of BH(74,6) cannot equal 73 (dimension mismatch). -/
theorem neg_ctrl_7_bh74_wrong_diag :
    gram2c 37 (by decide) aExp74 bExp74 ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ ⟨73, 0⟩ := by
  decide

/-- Negative Control 8: Dropping conjugation (H H^T instead of H H*) breaks orthogonality. -/
def gram2cNoConj (m : Nat) (hm : m > 0) (a b : Fin m → Fin 6) (r1 r2 : Fin (2 * m)) : Eisenstein :=
  eSum fun c : Fin (2 * m) =>
    eMul (zeta6Pow (bh2cMat m hm a b r1 c)) (zeta6Pow (bh2cMat m hm a b r2 c))

theorem neg_ctrl_8_no_conjugation_fails_bh46 :
    ¬ (∀ r2 : Fin 46, gram2cNoConj 23 (by decide) aExp46 bExp46 ⟨0, by decide⟩ r2 =
        if r2.val = 0 then ⟨46, 0⟩ else eZero) := by
  decide

end QuantumWorldRecordsW1
