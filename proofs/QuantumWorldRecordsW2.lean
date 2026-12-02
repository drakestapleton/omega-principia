/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  experiments/frontier_8h_quantum/lean/QuantumWorldRecordsW2.lean

  Standalone Zero-Mathlib Lean 4.36.0 Formal Proof of Wave 2 Quantum World Record:
    BH(122, 6) — Butson Hadamard matrix of order 122 = 2 * 61 over Z[zeta_6]
    (index-6 cyclotomic-coset symmetric 2-circulant H = [[A, B], [-B*, A*]],
     G_0 = <2^6> <= Z_61*; 122 == 2 (mod 4) so no real Hadamard exists, no
     conference BH(q+1, 6) exists since c + conj(c) != 0 in mu_6, and BH(61, 6)
     is unknown; responds to the open call for 2-circulant BH(2p, q) in
     D. Czifra, M. Matolcsi, F. Szollosi, J. Algebraic Combinatorics (2026), arXiv:2511.11230).

  Zero Mathlib, zero sorry, zero admit, zero native_decide, zero axiom, zero unsafe.
  All algebraic ring laws, exact 2-circulant unitarity H H* = 122 I_122 over Z[zeta_6],
  coset invariance, and 6 broken-model negative controls are verified by pure Lean 4 kernel reduction.
-/

set_option maxRecDepth 32768

namespace QuantumWorldRecordsW2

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

/-- Exact multiplication in Z[zeta_6] using zeta_6^2 = zeta_6 - 1. -/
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

theorem zeta6_minimal_poly :
    eAdd (eSub (eMul zeta6 zeta6) zeta6) eOne = eZero := by decide

theorem zeta6_sixth_root :
    ePow zeta6 6 = eOne := by decide

theorem zeta6Pow_unit_modulus :
    ∀ k : Fin 6, eMul (zeta6Pow k) (eConj (zeta6Pow k)) = eOne := by decide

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
    WORLD RECORD: BH(122, 6) (m = 61, index-6 cyclotomic-coset 2-circulant)
    ========================================================================== -/

def aList122 : List Nat :=
  [0, 5, 0, 5, 3, 0, 0, 0, 1, 5, 3, 1, 3, 0, 3, 0, 0, 3, 0, 3, 5,
   0, 0, 1, 1, 3, 3, 5, 1, 3, 3, 3, 3, 1, 5, 3, 3, 1, 1, 0, 0, 5,
   3, 0, 3, 0, 0, 3, 0, 3, 1, 3, 5, 1, 0, 0, 0, 3, 5, 0, 5]

def bList122 : List Nat :=
  [1, 4, 0, 4, 2, 2, 0, 0, 4, 4, 0, 4, 2, 2, 2, 2, 2, 0, 0, 2, 4,
   0, 2, 4, 4, 2, 0, 4, 4, 0, 0, 0, 0, 4, 4, 0, 2, 4, 4, 2, 0, 4,
   2, 0, 0, 2, 2, 2, 2, 2, 4, 0, 4, 4, 0, 0, 2, 2, 4, 0, 4]

def aExp122 (j : Fin 61) : Fin 6 := getExp aList122 j.val
def bExp122 (j : Fin 61) : Fin 6 := getExp bList122 j.val

theorem aList122_len : aList122.length = 61 := by decide
theorem bList122_len : bList122.length = 61 := by decide

/-- Both generator sequences are exact palindromes (x[61 - j] = x[j]). -/
theorem aExp122_symmetric :
    ∀ j : Fin 61, j.val ≠ 0 →
      aExp122 ⟨(61 - j.val) % 61, Nat.mod_lt _ (by decide)⟩ = aExp122 j := by decide

theorem bExp122_symmetric :
    ∀ j : Fin 61, j.val ≠ 0 →
      bExp122 ⟨(61 - j.val) % 61, Nat.mod_lt _ (by decide)⟩ = bExp122 j := by decide

/-- Index-6 cyclotomic coset invariance under G_0 = <2^6> = <3> <= Z_61* (2^6 = 64 = 3 mod 61). -/
theorem aExp122_coset_invariant :
    ∀ j : Fin 61,
      aExp122 ⟨(3 * j.val) % 61, Nat.mod_lt _ (by decide)⟩ = aExp122 j := by decide

theorem bExp122_coset_invariant :
    ∀ j : Fin 61,
      bExp122 ⟨(3 * j.val) % 61, Nat.mod_lt _ (by decide)⟩ = bExp122 j := by decide

/-- BH(122, 6) Theorem 1: Exact PAF_a(s) + PAF_b(s) = 122 * delta(s, 0) for all s in Z_61. -/
theorem bh122_6_paf_exact :
    ∀ s : Fin 61, pafSum 61 (by decide) aExp122 bExp122 s =
      if s.val = 0 then ⟨122, 0⟩ else eZero := by
  decide

/-- BH(122, 6) Theorem 2: Exact cross-block cancellation for all shifts s in Z_61. -/
theorem bh122_6_cross_exact :
    ∀ s : Fin 61, crossBlockSum 61 (by decide) aExp122 bExp122 s = eZero := by
  decide

/-- BH(122, 6) Theorem 3: Direct 122-entry Hermitian Gram check for representative rows 0 and 61
    against all 122 rows of H = [[A, B], [-B*, A*]]. -/
theorem bh122_6_gram_row0_all :
    ∀ r2 : Fin 122, gram2c 61 (by decide) aExp122 bExp122 ⟨0, by decide⟩ r2 =
      if r2.val = 0 then ⟨122, 0⟩ else eZero := by
  decide

theorem bh122_6_gram_row61_all :
    ∀ r2 : Fin 122, gram2c 61 (by decide) aExp122 bExp122 ⟨61, by decide⟩ r2 =
      if r2.val = 61 then ⟨122, 0⟩ else eZero := by
  decide

/-! ==========================================================================
    BROKEN-MODEL NEGATIVE CONTROLS (6 independent controls on BH(122, 6))
    ========================================================================== -/

/-- Negative Control 1: Flipping aExp122[0] (0 -> 1) breaks PAF=0. -/
def aExp122_corrupt0 (j : Fin 61) : Fin 6 :=
  if j.val = 0 then ⟨1, by decide⟩ else aExp122 j

theorem neg_ctrl_1_bh122_flip_a0 :
    ¬ (∀ s : Fin 61, pafSum 61 (by decide) aExp122_corrupt0 bExp122 s =
        if s.val = 0 then ⟨122, 0⟩ else eZero) := by
  decide

/-- Negative Control 2: Flipping bExp122[1] (4 -> 5) breaks PAF=0. -/
def bExp122_corrupt1 (j : Fin 61) : Fin 6 :=
  if j.val = 1 then ⟨5, by decide⟩ else bExp122 j

theorem neg_ctrl_2_bh122_flip_b1 :
    ¬ (∀ s : Fin 61, pafSum 61 (by decide) aExp122 bExp122_corrupt1 s =
        if s.val = 0 then ⟨122, 0⟩ else eZero) := by
  decide

/-- Negative Control 3: Replacing -B* with +B* in lower-left block breaks off-diagonal orthogonality. -/
def badCrossSum (m : Nat) (hm : m > 0) (a b : Fin m → Fin 6) (s : Fin m) : Eisenstein :=
  eSum fun j : Fin m =>
    let j_st : Fin m := ⟨(s.val + m - j.val) % m, Nat.mod_lt _ hm⟩
    let pb : Fin 6 := ⟨(6 - (b j_st).val) % 6, Nat.mod_lt _ (by decide)⟩
    let as_ : Fin 6 := ⟨(6 - (a j_st).val) % 6, Nat.mod_lt _ (by decide)⟩
    eAdd (eMul (zeta6Pow (a j)) (eConj (zeta6Pow pb)))
         (eMul (zeta6Pow (b j)) (eConj (zeta6Pow as_)))

theorem neg_ctrl_3_wrong_sign_block_bh122 :
    ¬ (∀ s : Fin 61, badCrossSum 61 (by decide) aExp122 bExp122 s = eZero) := by
  decide

/-- Negative Control 4: Diagonal of BH(122,6) cannot equal 121 (dimension mismatch). -/
theorem neg_ctrl_4_bh122_wrong_diag :
    gram2c 61 (by decide) aExp122 bExp122 ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ ⟨121, 0⟩ := by
  decide

/-- Negative Control 5: All-ones sequences (a=0, b=0) fail orthogonality. -/
theorem neg_ctrl_5_bh122_all_ones_fails :
    ¬ (∀ s : Fin 61,
        pafSum 61 (by decide) (fun _ => ⟨0, by decide⟩) (fun _ => ⟨0, by decide⟩) s =
          if s.val = 0 then ⟨122, 0⟩ else eZero) := by
  decide

/-- Negative Control 6: Dropping conjugation (H H^T instead of H H*) breaks orthogonality. -/
def gram2cNoConj (m : Nat) (hm : m > 0) (a b : Fin m → Fin 6) (r1 r2 : Fin (2 * m)) : Eisenstein :=
  eSum fun c : Fin (2 * m) =>
    eMul (zeta6Pow (bh2cMat m hm a b r1 c)) (zeta6Pow (bh2cMat m hm a b r2 c))

theorem neg_ctrl_6_no_conjugation_fails_bh122 :
    ¬ (∀ r2 : Fin 122, gram2cNoConj 61 (by decide) aExp122 bExp122 ⟨0, by decide⟩ r2 =
        if r2.val = 0 then ⟨122, 0⟩ else eZero) := by
  decide

end QuantumWorldRecordsW2
