/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)

Standalone Zero-Mathlib Lean 4 Formalization:
  Hardware-Aware 2D Quantum LDPC Bivariate Bicycle Codes —
  CSS Pauli Stabilizer Soundness, Bivariate Group-Ring Commutativity,
  Exact F_2 Logical-Qubit Dimension Law (k >= n - rank(H_X) - rank(H_Z)),
  Universal Thickness-2 Biplanar & Depth-7 AOD Invariants, and Machine-Checked
  Full Rank + Non-Trivial Logical Witness Certificates for the 3 Novel Flagship Codes:
    * BB(15x6) [[180, 8, 16]]  (rank H_X = rank H_Z = 86, k = 8,  d_wit = 16)
    * BB(18x6) [[216, 12, 12]] (rank H_X = rank H_Z = 102, k = 12, d_wit = 12)
    * BB(12x9) [[216, 8, 14]]  (rank H_X = rank H_Z = 104, k = 8,  d_wit = 14)

Model-to-System Link:
  - Concrete shift tuples and logical witness index lists for the 3 novel codes
    (`BB(15x6) [[180,8,16]]`, `BB(18x6) [[216,12,12]]`, `BB(12x9) [[216,8,14]]`) match
    `proofs/PfrQldpcHw.lean` (lines 209-234) verbatim.
  - Matrix-construction semantics (`H_X = [A | B]`, `H_Z = [B^T | A^T]` over `Z_ell x Z_m`)
    match `src/omsci_pfr_qldpc_hw.om` (lines 207-253; which hardcodes the 5 Bravyi benchmark
    codes and discovers novel codes via `hunt_bb_grid`), and catalog parameters (`n, k, d_wit`,
    biplanar thickness-2, depth-7 AOD) match `paper/pfr_qldpc_hw.tex` Table 1.
  - Distance honesty boundary: `d_wit` (16, 12, 14) is machine-checked as row 0 of a full
    canonical symplectic logical basis `(L_Z, L_X)` satisfying `H_X L_Z^T = 0`, `H_Z L_X^T = 0`,
    `L_Z L_X^T = I_k`, proving both `IsCssLogicalBasis` inhabitation (`exists L`) and
    `wit in ker(H_X) \ rowsp(H_Z)` (certifying `d <= d_wit` without claiming exhaustive lower bounds).
  - Seven genuine broken-model negative controls (`neg_ctrl_1` .. `neg_ctrl_7`).

Hygiene: zero sorry, zero native_decide, zero Mathlib, standard core axioms only.
-/

set_option maxRecDepth 16384

namespace QLdpc2DThresholdLaw

/-! ### 1. Finite F_2 Linear Algebra & Pauli Symplectic Stabilizer Soundness -/

abbrev VecF2 (n : Nat) := Fin n → Bool
abbrev MatF2 (m n : Nat) := Fin m → Fin n → Bool

def zeroVec {n : Nat} : VecF2 n := fun _ => false
def zeroMat {m n : Nat} : MatF2 m n := fun _ _ => false
def idMat (n : Nat) : MatF2 n n := fun i j => i == j
def vecXor {n : Nat} (u v : VecF2 n) : VecF2 n := fun i => u i ^^ v i

/-- Finite XOR sum over `0 .. k-1` (avoids dependent `Fin.cast` friction). -/
def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, f => xorRange k f ^^ f k

def xorSum {n : Nat} (f : Fin n → Bool) : Bool :=
  xorRange n (fun k => if h : k < n then f ⟨k, h⟩ else false)

theorem xorRange_congr {n : Nat} {f g : Nat → Bool} (h : ∀ k < n, f k = g k) :
    xorRange n f = xorRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold xorRange
      rw [ih (fun j hj => h j (by omega)), h k (Nat.lt_succ_self k)]

theorem xorRange_false (n : Nat) : xorRange n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ k ih => simp [xorRange, ih]

theorem xorRange_xor (n : Nat) (f g : Nat → Bool) :
    xorRange n (fun k => f k ^^ g k) = ((xorRange n f) ^^ (xorRange n g)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold xorRange
      dsimp only
      rw [ih]
      cases xorRange k f <;> cases xorRange k g <;> cases f k <;> cases g k <;> rfl

theorem xorRange_and_left (n : Nat) (a : Bool) (f : Nat → Bool) :
    xorRange n (fun k => a && f k) = (a && xorRange n f) := by
  induction n with
  | zero => cases a <;> rfl
  | succ k ih =>
      unfold xorRange
      dsimp only
      rw [ih]
      cases a <;> cases xorRange k f <;> cases f k <;> rfl

theorem xorRange_and_right (n : Nat) (f : Nat → Bool) (a : Bool) :
    xorRange n (fun k => f k && a) = (xorRange n f && a) := by
  have h : xorRange n (fun k => f k && a) = xorRange n (fun k => a && f k) :=
    xorRange_congr (fun k _ => Bool.and_comm (f k) a)
  rw [h, xorRange_and_left, Bool.and_comm]

theorem xorRange_swap (a b : Nat) (f : Nat → Nat → Bool) :
    xorRange a (fun i => xorRange b (fun j => f i j)) =
    xorRange b (fun j => xorRange a (fun i => f i j)) := by
  induction a with
  | zero => simp [xorRange, xorRange_false]
  | succ a' ih =>
      have hL : xorRange (a' + 1) (fun i => xorRange b (fun j => f i j)) =
          (xorRange a' (fun i => xorRange b (fun j => f i j)) ^^ xorRange b (fun j => f a' j)) := rfl
      have hR : xorRange b (fun j => xorRange (a' + 1) (fun i => f i j)) =
          xorRange b (fun j => xorRange a' (fun i => f i j) ^^ f a' j) := rfl
      rw [hL, hR, ih, xorRange_xor]

theorem xorRange_indicator (n j : Nat) (hj : j < n) (f : Nat → Bool) :
    xorRange n (fun i => (i == j) && f i) = f j := by
  induction n with
  | zero => omega
  | succ k ih =>
      unfold xorRange
      dsimp only
      by_cases hjk : j = k
      · subst hjk
        have hzero : xorRange j (fun i => (i == j) && f i) = false := by
          rw [xorRange_congr (g := fun _ => false) (fun i hi => by
            have hne : (i == j) = false := beq_false_of_ne (by omega)
            simp [hne])]
          exact xorRange_false j
        simp [hzero]
      · have hlt : j < k := by omega
        have hne : (k == j) = false := beq_false_of_ne (Ne.symm hjk)
        simp [hne, ih hlt]

theorem xorRange_add (a b : Nat) (f : Nat → Bool) :
    xorRange (a + b) f = (xorRange a f ^^ xorRange b (fun k => f (a + k))) := by
  induction b with
  | zero => simp [xorRange]
  | succ b' ih =>
      have hsucc : a + (b' + 1) = (a + b') + 1 := by omega
      rw [hsucc]
      have hL : xorRange ((a + b') + 1) f = (xorRange (a + b') f ^^ f (a + b')) := rfl
      have hR : xorRange (b' + 1) (fun k => f (a + k)) =
          (xorRange b' (fun k => f (a + k)) ^^ f (a + b')) := rfl
      rw [hL, hR, ih, Bool.xor_assoc]

theorem xorRange_mul (a b : Nat) (f : Nat → Bool) :
    xorRange (a * b) f = xorRange a (fun i => xorRange b (fun j => f (i * b + j))) := by
  induction a with
  | zero => simp [xorRange]
  | succ a' ih =>
      have hmul : (a' + 1) * b = a' * b + b := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, xorRange_add, ih]
      rfl

theorem xorRange_rev (n : Nat) (f : Nat → Bool) :
    xorRange n (fun k => f (n - 1 - k)) = xorRange n f := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih =>
      have hsplit : xorRange (k + 1) (fun j => f (k - j)) =
          (xorRange 1 (fun j => f (k - j)) ^^ xorRange k (fun j => f (k - (1 + j)))) := by
        have h1 : k + 1 = 1 + k := by omega
        rw [h1]
        exact xorRange_add 1 k (fun j => f (k - j))
      have hsub : ∀ j < k + 1, k + 1 - 1 - j = k - j := fun j _ => by omega
      rw [xorRange_congr (fun j hj => congrArg f (hsub j hj)), hsplit]
      have htail : xorRange k (fun j => f (k - (1 + j))) = xorRange k (fun j => f (k - 1 - j)) :=
        xorRange_congr (fun j _ => congrArg f (by omega))
      rw [htail, ih f]
      have h1 : xorRange 1 (fun j => f (k - j)) = f k := by simp [xorRange]
      have hR : xorRange (k + 1) f = (xorRange k f ^^ f k) := rfl
      rw [h1, hR, Bool.xor_comm]

theorem xorRange_shift (n c : Nat) (hc : c ≤ n) (f : Nat → Bool) :
    xorRange n (fun k => f ((k + c) % n)) = xorRange n f := by
  have h1 : n = (n - c) + c := by omega
  have h2 : n = c + (n - c) := by omega
  have hL : xorRange n (fun k => f ((k + c) % n)) =
      (xorRange (n - c) (fun k => f ((k + c) % n)) ^^
       xorRange c (fun j => f (((n - c + j) + c) % n))) := by
    have hadd := xorRange_add (n - c) c (fun k => f ((k + c) % n))
    rw [← h1] at hadd
    exact hadd
  have hA : xorRange (n - c) (fun k => f ((k + c) % n)) =
      xorRange (n - c) (fun k => f (c + k)) :=
    xorRange_congr (fun k hk => congrArg f (by
      have hlt : k + c < n := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.add_comm]))
  have hB : xorRange c (fun j => f (((n - c + j) + c) % n)) = xorRange c f :=
    xorRange_congr (fun j hj => congrArg f (by
      have heq : n - c + j + c = n + j := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]))
  have hR : xorRange n f = (xorRange c f ^^ xorRange (n - c) (fun k => f (c + k))) := by
    have hadd := xorRange_add c (n - c) f
    rw [← h2] at hadd
    exact hadd
  rw [hL, hA, hB, hR, Bool.xor_comm]

theorem xorRange_negShift (n i : Nat) (hn : 0 < n) (f : Nat → Bool) :
    xorRange n (fun j => f ((i + n - j % n) % n)) = xorRange n f := by
  let c := (i + 1) % n
  have hc_lt : c < n := Nat.mod_lt (i + 1) hn
  have hstep1 : xorRange n (fun j => f ((i + n - j % n) % n)) =
      xorRange n (fun j => f (((n - 1 - j) + c) % n)) := by
    apply xorRange_congr
    intro j hj
    congr 1
    have hjmod : j % n = j := Nat.mod_eq_of_lt hj
    rw [hjmod]
    have h1 : (n - 1 - j + (i + 1) % n) % n = (n - 1 - j + (i + 1)) % n := by
      have hadd := Nat.add_mod (n - 1 - j) (i + 1) n
      have hadd2 := Nat.add_mod (n - 1 - j) ((i + 1) % n) n
      rw [Nat.mod_mod] at hadd2
      rw [hadd, hadd2]
    rw [h1]
    congr 1
    omega
  rw [hstep1]
  have hrev := xorRange_rev n (fun k => f ((k + c) % n))
  rw [hrev]
  exact xorRange_shift n c (by omega) f

theorem xorSum_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    xorSum f = xorSum g := by
  unfold xorSum
  apply xorRange_congr
  intro k hk
  simp [hk, h ⟨k, hk⟩]

theorem xorSum_false {n : Nat} : xorSum (fun _ : Fin n => false) = false := by
  unfold xorSum
  rw [xorRange_congr (g := fun _ => false) (fun k hk => by simp [hk])]
  exact xorRange_false n

theorem xorSum_xor {n : Nat} (f g : Fin n → Bool) :
    xorSum (fun i => f i ^^ g i) = ((xorSum f) ^^ (xorSum g)) := by
  unfold xorSum
  rw [← xorRange_xor]
  apply xorRange_congr
  intro k hk
  simp [hk]

theorem xorSum_and_left {n : Nat} (a : Bool) (f : Fin n → Bool) :
    xorSum (fun i => a && f i) = (a && xorSum f) := by
  unfold xorSum
  rw [← xorRange_and_left]
  apply xorRange_congr
  intro k hk
  simp [hk]

theorem xorSum_and_right {n : Nat} (f : Fin n → Bool) (a : Bool) :
    xorSum (fun i => f i && a) = (xorSum f && a) := by
  unfold xorSum
  rw [← xorRange_and_right]
  apply xorRange_congr
  intro k hk
  simp [hk]

theorem xorSum_swap {a b : Nat} (f : Fin a → Fin b → Bool) :
    xorSum (fun i => xorSum (fun j => f i j)) = xorSum (fun j => xorSum (fun i => f i j)) := by
  unfold xorSum
  have hL : xorRange a (fun k => if hk : k < a then xorRange b (fun l => if hl : l < b then f ⟨k, hk⟩ ⟨l, hl⟩ else false) else false) =
      xorRange a (fun k => xorRange b (fun l => if hk : k < a then (if hl : l < b then f ⟨k, hk⟩ ⟨l, hl⟩ else false) else false)) := by
    apply xorRange_congr
    intro k hk
    simp [hk]
  have hR : xorRange b (fun l => if hl : l < b then xorRange a (fun k => if hk : k < a then f ⟨k, hk⟩ ⟨l, hl⟩ else false) else false) =
      xorRange b (fun l => xorRange a (fun k => if hk : k < a then (if hl : l < b then f ⟨k, hk⟩ ⟨l, hl⟩ else false) else false)) := by
    apply xorRange_congr
    intro l hl
    simp [hl]
  rw [hL, hR, xorRange_swap]

theorem xorSum_indicator {n : Nat} (j : Fin n) (f : Fin n → Bool) :
    xorSum (fun i => (i == j) && f i) = f j := by
  unfold xorSum
  have heq : xorRange n (fun k => if h : k < n then (⟨k, h⟩ == j) && f ⟨k, h⟩ else false) =
      xorRange n (fun k => (k == j.val) && (if h : k < n then f ⟨k, h⟩ else false)) := by
    apply xorRange_congr
    intro k hk
    simp only [hk, ↓reduceDIte]
    have hbeq : (⟨k, hk⟩ == j) = (k == j.val) := by
      cases j with
      | mk jv hj => simp [BEq.beq]
    rw [hbeq]
  rw [heq, xorRange_indicator n j.val j.isLt]
  simp [j.isLt]

/-- Binary dot product, matrix-vector, vector-matrix, and matrix-matrix products over F_2. -/
def dotF2 {n : Nat} (u v : VecF2 n) : Bool := xorSum (fun i => u i && v i)
def matVecMul {m n : Nat} (M : MatF2 m n) (v : VecF2 n) : VecF2 m := fun i => dotF2 (M i) v
def vecMatMul {m n : Nat} (c : VecF2 m) (M : MatF2 m n) : VecF2 n := fun j => xorSum (fun i => c i && M i j)
def matMulF2 {r k c : Nat} (A : MatF2 r k) (B : MatF2 k c) : MatF2 r c :=
  fun i j => xorSum (fun t => A i t && B t j)
def matTrans {m n : Nat} (M : MatF2 m n) : MatF2 n m := fun i j => M j i

theorem dotF2_comm {n : Nat} (u v : VecF2 n) : dotF2 u v = dotF2 v u :=
  xorSum_congr (fun i => Bool.and_comm (u i) (v i))

theorem dotF2_xor_left {n : Nat} (u v w : VecF2 n) :
    dotF2 (vecXor u v) w = (dotF2 u w ^^ dotF2 v w) := by
  unfold dotF2 vecXor
  rw [← xorSum_xor]
  apply xorSum_congr
  intro i
  cases u i <;> cases v i <;> cases w i <;> rfl

theorem dotF2_xor_right {n : Nat} (u v w : VecF2 n) :
    dotF2 u (vecXor v w) = (dotF2 u v ^^ dotF2 u w) := by
  rw [dotF2_comm, dotF2_xor_left, dotF2_comm v u, dotF2_comm w u]

theorem matVecMul_xor {m n : Nat} (M : MatF2 m n) (u v : VecF2 n) :
    matVecMul M (vecXor u v) = vecXor (matVecMul M u) (matVecMul M v) := by
  funext i
  exact dotF2_xor_right (M i) u v

theorem vecMatMul_xor {m n : Nat} (c d : VecF2 m) (M : MatF2 m n) :
    vecMatMul (vecXor c d) M = vecXor (vecMatMul c M) (vecMatMul d M) := by
  funext j
  unfold vecMatMul vecXor
  rw [← xorSum_xor]
  apply xorSum_congr
  intro i
  cases c i <;> cases d i <;> cases M i j <;> rfl

theorem vecMatMul_zero {m n : Nat} (M : MatF2 m n) : vecMatMul zeroVec M = zeroVec := by
  funext j
  unfold vecMatMul zeroVec
  simp [xorSum_false]

theorem matVecMul_zero {m n : Nat} (M : MatF2 m n) : matVecMul M zeroVec = zeroVec := by
  funext i
  unfold matVecMul dotF2 zeroVec
  simp [xorSum_false]

theorem vecMatMul_id {n : Nat} (c : VecF2 n) : vecMatMul c (idMat n) = c := by
  funext j
  unfold vecMatMul idMat
  have h : xorSum (fun i => c i && (i == j)) = xorSum (fun i => (i == j) && c i) :=
    xorSum_congr (fun i => Bool.and_comm _ _)
  rw [h, xorSum_indicator]

theorem matVecMul_id {n : Nat} (v : VecF2 n) : matVecMul (idMat n) v = v := by
  funext i
  unfold matVecMul dotF2 idMat
  have h : xorSum (fun j => (i == j) && v j) = xorSum (fun j => (j == i) && v j) :=
    xorSum_congr (fun j => by
      have hsym : (i == j) = (j == i) := by
        cases i; cases j; simp [BEq.beq]; exact eq_comm
      rw [hsym])
  rw [h, xorSum_indicator]

theorem dotF2_vecMatMul {m n : Nat} (c : VecF2 m) (M : MatF2 m n) (v : VecF2 n) :
    dotF2 (vecMatMul c M) v = dotF2 c (matVecMul M v) := by
  unfold matVecMul dotF2 vecMatMul
  have hL : xorSum (fun j => xorSum (fun i => c i && M i j) && v j) =
      xorSum (fun j => xorSum (fun i => (c i && M i j) && v j)) :=
    xorSum_congr (fun j => (xorSum_and_right _ _).symm)
  have hR : xorSum (fun i => c i && xorSum (fun j => M i j && v j)) =
      xorSum (fun i => xorSum (fun j => c i && (M i j && v j))) :=
    xorSum_congr (fun i => (xorSum_and_left _ _).symm)
  rw [hL, hR, xorSum_swap]
  apply xorSum_congr
  intro i
  apply xorSum_congr
  intro j
  exact Bool.and_assoc (c i) (M i j) (v j)

theorem vecMatMul_matMulF2 {r k c : Nat} (v : VecF2 r) (A : MatF2 r k) (B : MatF2 k c) :
    vecMatMul (vecMatMul v A) B = vecMatMul v (matMulF2 A B) := by
  funext j
  unfold vecMatMul matMulF2
  have hL : xorSum (fun t => xorSum (fun i => v i && A i t) && B t j) =
      xorSum (fun t => xorSum (fun i => (v i && A i t) && B t j)) :=
    xorSum_congr (fun t => (xorSum_and_right _ _).symm)
  have hR : xorSum (fun i => v i && xorSum (fun t => A i t && B t j)) =
      xorSum (fun i => xorSum (fun t => v i && (A i t && B t j))) :=
    xorSum_congr (fun i => (xorSum_and_left _ _).symm)
  rw [hL, hR, xorSum_swap]
  apply xorSum_congr
  intro i
  apply xorSum_congr
  intro t
  exact Bool.and_assoc (v i) (A i t) (B t j)

theorem matVecMul_vecMatMul_trans {r k c : Nat} (A : MatF2 r k) (B : MatF2 k c) (y : VecF2 c) :
    matVecMul A (vecMatMul y (matTrans B)) = matVecMul (matMulF2 A B) y := by
  funext i
  unfold matVecMul dotF2 vecMatMul matTrans matMulF2
  have hL : xorSum (fun t => A i t && xorSum (fun j => y j && B t j)) =
      xorSum (fun t => xorSum (fun j => A i t && (y j && B t j))) :=
    xorSum_congr (fun t => (xorSum_and_left _ _).symm)
  have hR : xorSum (fun j => xorSum (fun t => A i t && B t j) && y j) =
      xorSum (fun j => xorSum (fun t => (A i t && B t j) && y j)) :=
    xorSum_congr (fun j => (xorSum_and_right _ _).symm)
  rw [hL, hR, xorSum_swap]
  apply xorSum_congr
  intro j
  apply xorSum_congr
  intro t
  cases A i t <;> cases B t j <;> cases y j <;> rfl

/-- An `n`-qubit Pauli operator `otimes_j X^{x_j} Z^{z_j}` in binary symplectic representation. -/
structure PauliOp (n : Nat) where
  xVec : VecF2 n
  zVec : VecF2 n

/-- Binary symplectic inner product `<p, q>_sp = sum_j (p.x_j q.z_j + p.z_j q.x_j) mod 2`.
    Two Pauli operators satisfy `P Q = (-1)^{<p,q>_sp} Q P`. -/
def symplecticInner {n : Nat} (p q : PauliOp n) : Bool :=
  xorSum (fun j => (p.xVec j && q.zVec j) ^^ (p.zVec j && q.xVec j))

def pauliCommute {n : Nat} (p q : PauliOp n) : Prop :=
  symplecticInner p q = false

def xStab {n : Nat} (row : VecF2 n) : PauliOp n := ⟨row, zeroVec⟩
def zStab {n : Nat} (row : VecF2 n) : PauliOp n := ⟨zeroVec, row⟩

def InRowSpace {m n : Nat} (M : MatF2 m n) (v : VecF2 n) : Prop :=
  ∃ c : VecF2 m, vecMatMul c M = v

def InKer {m n : Nat} (M : MatF2 m n) (v : VecF2 n) : Prop :=
  matVecMul M v = zeroVec

theorem pauliCommute_xStab_xStab {n : Nat} (u v : VecF2 n) :
    pauliCommute (xStab u) (xStab v) := by
  unfold pauliCommute symplecticInner xStab zeroVec
  simp [xorSum_false]

theorem pauliCommute_zStab_zStab {n : Nat} (u v : VecF2 n) :
    pauliCommute (zStab u) (zStab v) := by
  unfold pauliCommute symplecticInner zStab zeroVec
  simp [xorSum_false]

theorem symplecticInner_xStab_zStab {n : Nat} (rx rz : VecF2 n) :
    symplecticInner (xStab rx) (zStab rz) = dotF2 rx rz := by
  unfold symplecticInner xStab zStab dotF2 zeroVec
  apply xorSum_congr
  intro j
  simp

/-- **THEOREM 1 (Exact CSS Stabilizer Commutativity Soundness — IFF)**:
    For ALL binary parity-check matrices `H_X : MatF2 mX n`, `H_Z : MatF2 mZ n`:
    1. Every pair of X-stabilizers commutes.
    2. Every pair of Z-stabilizers commutes.
    3. `H_X H_Z^T = 0 (mod 2)` holds IF AND ONLY IF every X-stabilizer commutes
       with every Z-stabilizer in the Pauli symplectic algebra. -/
theorem css_stabilizer_commutativity_iff {mX mZ n : Nat}
    (HX : MatF2 mX n) (HZ : MatF2 mZ n) :
    (∀ i j, pauliCommute (xStab (HX i)) (xStab (HX j))) ∧
    (∀ i j, pauliCommute (zStab (HZ i)) (zStab (HZ j))) ∧
    ((∀ i j, matMulF2 HX (matTrans HZ) i j = false) ↔
     (∀ i j, pauliCommute (xStab (HX i)) (zStab (HZ j)))) := by
  refine ⟨fun i j => pauliCommute_xStab_xStab _ _, fun i j => pauliCommute_zStab_zStab _ _, ?_⟩
  constructor
  · intro h i j
    unfold pauliCommute
    rw [symplecticInner_xStab_zStab]
    exact h i j
  · intro h i j
    have hij := h i j
    unfold pauliCommute at hij
    rw [symplecticInner_xStab_zStab] at hij
    exact hij

/-- **THEOREM 1B (CSS Orthogonality Implies `rowsp(H_Z) ⊆ ker(H_X)`)**:
    Whenever `H_X H_Z^T = 0 (mod 2)`, every Z-stabilizer product in `rowsp(H_Z)` lies in `ker(H_X)`,
    and commutes with every X-stabilizer product in `rowsp(H_X)`. -/
theorem css_rowSpace_hz_subset_ker_hx {mX mZ n : Nat}
    {HX : MatF2 mX n} {HZ : MatF2 mZ n}
    (hcss : ∀ i j, matMulF2 HX (matTrans HZ) i j = false) :
    (∀ v, InRowSpace HZ v → InKer HX v) ∧
    (∀ u v, InRowSpace HX u → InRowSpace HZ v → pauliCommute (xStab u) (zStab v)) := by
  have hsub : ∀ v, InRowSpace HZ v → InKer HX v := by
    rintro v ⟨c, rfl⟩
    funext i
    unfold matVecMul zeroVec
    rw [dotF2_comm, dotF2_vecMatMul]
    unfold dotF2 matVecMul
    have hzero : ∀ j, dotF2 (HZ j) (HX i) = false := by
      intro j
      rw [dotF2_comm]
      exact hcss i j
    rw [xorSum_congr (g := fun _ => false) (fun j => by simp [hzero j])]
    exact xorSum_false
  refine ⟨hsub, ?_⟩
  rintro u v ⟨cx, rfl⟩ hv
  unfold pauliCommute
  rw [symplecticInner_xStab_zStab, dotF2_vecMatMul]
  have hker := hsub v hv
  unfold InKer at hker
  rw [hker]
  unfold dotF2 zeroVec
  simp [xorSum_false]

/-! ### 2. Bivariate Group Algebra F_2[x,y]/(x^l - 1, y^m - 1) & Universal BB CSS Theorem -/

abbrev BivPoly (ell m : Nat) := Fin ell → Fin m → Bool

def subModNat (L a b : Nat) : Nat := (a + L - b % L) % L
def negModNat (L a : Nat) : Nat := (L - a % L) % L

/-- Polynomial multiplication (2D cyclic convolution) in `F_2[x,y]/(x^ell - 1, y^m - 1)`. -/
def polyMul {ell m : Nat} (A B : BivPoly ell m) : BivPoly ell m :=
  fun ix iy =>
    xorRange ell (fun jx =>
      xorRange m (fun jy =>
        if hjx : jx < ell then
          if hjy : jy < m then
            let dx := subModNat ell ix.val jx
            let dy := subModNat m iy.val jy
            if hdx : dx < ell then
              if hdy : dy < m then
                A ⟨jx, hjx⟩ ⟨jy, hjy⟩ && B ⟨dx, hdx⟩ ⟨dy, hdy⟩
              else false
            else false
          else false
        else false))

/-- **THEOREM 2A (Commutativity of `F_2[x,y]/(x^ell - 1, y^m - 1)`)**:
    For ALL torus dimensions `ell, m > 0` and ALL polynomials `A, B`, `A * B = B * A`. -/
theorem polyMul_comm {ell m : Nat} (hell : 0 < ell) (hm : 0 < m) (A B : BivPoly ell m) :
    polyMul A B = polyMul B A := by
  funext ix iy
  unfold polyMul
  have hOuter := xorRange_negShift ell ix.val hell
    (fun kx => xorRange m (fun ky =>
      if hkx : kx < ell then
        if hky : ky < m then
          let dx := subModNat ell ix.val kx
          let dy := subModNat m iy.val ky
          if hdx : dx < ell then
            if hdy : dy < m then
              B ⟨kx, hkx⟩ ⟨ky, hky⟩ && A ⟨dx, hdx⟩ ⟨dy, hdy⟩
            else false
          else false
        else false
      else false))
  rw [← hOuter]
  apply xorRange_congr
  intro jx hjx
  have hInner := xorRange_negShift m iy.val hm
    (fun ky =>
      let kx := (ix.val + ell - jx % ell) % ell
      if hkx : kx < ell then
        if hky : ky < m then
          let dx := subModNat ell ix.val kx
          let dy := subModNat m iy.val ky
          if hdx : dx < ell then
            if hdy : dy < m then
              B ⟨kx, hkx⟩ ⟨ky, hky⟩ && A ⟨dx, hdx⟩ ⟨dy, hdy⟩
            else false
          else false
        else false
      else false)
  rw [← hInner]
  apply xorRange_congr
  intro jy hjy
  have hkx_lt : subModNat ell ix.val jx < ell := Nat.mod_lt _ hell
  have hky_lt : subModNat m iy.val jy < m := Nat.mod_lt _ hm
  have hinv_x : subModNat ell ix.val (subModNat ell ix.val jx) = jx := by
    unfold subModNat
    have hjxm : jx % ell = jx := Nat.mod_eq_of_lt hjx
    have hix_lt : ix.val < ell := ix.isLt
    rw [hjxm, Nat.mod_eq_of_lt (Nat.mod_lt _ hell)]
    by_cases hle : jx ≤ ix.val
    · have h1 : (ix.val + ell - jx) % ell = ix.val - jx := by
        have : ix.val + ell - jx = (ix.val - jx) + ell := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : ix.val + ell - (ix.val - jx) = jx + ell := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjx]
    · have h1 : (ix.val + ell - jx) % ell = ix.val + ell - jx :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : ix.val + ell - (ix.val + ell - jx) = jx := by omega
      rw [this, Nat.mod_eq_of_lt hjx]
  have hinv_y : subModNat m iy.val (subModNat m iy.val jy) = jy := by
    unfold subModNat
    have hjym : jy % m = jy := Nat.mod_eq_of_lt hjy
    have hiy_lt : iy.val < m := iy.isLt
    rw [hjym, Nat.mod_eq_of_lt (Nat.mod_lt _ hm)]
    by_cases hle : jy ≤ iy.val
    · have h1 : (iy.val + m - jy) % m = iy.val - jy := by
        have : iy.val + m - jy = (iy.val - jy) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : iy.val + m - (iy.val - jy) = jy + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjy]
    · have h1 : (iy.val + m - jy) % m = iy.val + m - jy :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : iy.val + m - (iy.val + m - jy) = jy := by omega
      rw [this, Nat.mod_eq_of_lt hjy]
  have hkx_eq : (ix.val + ell - jx % ell) % ell = subModNat ell ix.val jx := rfl
  have hky_eq : (iy.val + m - jy % m) % m = subModNat m iy.val jy := rfl
  simp only [hjx, hjy, hkx_eq, hky_eq, hkx_lt, hky_lt, hinv_x, hinv_y, ↓reduceDIte]
  exact Bool.and_comm _ _

/-- Regular representation of `f in F_2[x,y]/(x^ell - 1, y^m - 1)` as an `(ell*m) x (ell*m)` matrix.
    Entry `(row, col)` equals `f(col_x - row_x, col_y - row_y)`, matching `src/omsci_pfr_qldpc_hw.om`. -/
def circMat {ell m : Nat} (hell : 0 < ell) (hm : 0 < m) (f : BivPoly ell m) :
    MatF2 (ell * m) (ell * m) :=
  fun r c =>
    let rx := r.val / m
    let ry := r.val % m
    let cx := c.val / m
    let cy := c.val % m
    let dx := subModNat ell cx rx
    let dy := subModNat m cy ry
    f ⟨dx, Nat.mod_lt _ hell⟩ ⟨dy, Nat.mod_lt _ hm⟩

theorem subModNat_add_cancel {L : Nat} (hL : 0 < L) (a b c : Nat) (ha : a < L) (hb : b < L) (hc : c < L) :
    subModNat L (subModNat L c a) (subModNat L b a) = subModNat L c b := by
  unfold subModNat
  have ham : a % L = a := Nat.mod_eq_of_lt ha
  have hbm : b % L = b := Nat.mod_eq_of_lt hb
  rw [ham, hbm, Nat.mod_eq_of_lt (Nat.mod_lt _ hL)]
  have hca : (c + L - a) % L < L := Nat.mod_lt _ hL
  have hba : (b + L - a) % L < L := Nat.mod_lt _ hL
  -- Compare modulo L by adding b + a to both sides
  have hmod1 : ((c + L - a) % L + a) % L = c := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : c + L - a + a = c + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  have hmod2 : ((b + L - a) % L + a) % L = b := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : b + L - a + a = b + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  by_cases h1 : a ≤ c <;> by_cases h2 : a ≤ b
  · have hca' : (c + L - a) % L = c - a := by
      have : c + L - a = (c - a) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hba' : (b + L - a) % L = b - a := by
      have : b + L - a = (b - a) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hca', hba']; congr 1; omega
  · have hca' : (c + L - a) % L = c - a := by
      have : c + L - a = (c - a) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hba' : (b + L - a) % L = b + L - a := Nat.mod_eq_of_lt (by omega)
    rw [hca', hba']
    have heq : c - a + L - (b + L - a) = c - b := by omega
    have heq2 : c + L - b = (c - b) + L := by omega
    rw [heq, heq2, Nat.add_mod_right]
  · have hca' : (c + L - a) % L = c + L - a := Nat.mod_eq_of_lt (by omega)
    have hba' : (b + L - a) % L = b - a := by
      have : b + L - a = (b - a) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hca', hba']
    have heq : c + L - a + L - (b - a) = (c + L - b) + L := by omega
    rw [heq, Nat.add_mod_right]
  · have hca' : (c + L - a) % L = c + L - a := Nat.mod_eq_of_lt (by omega)
    have hba' : (b + L - a) % L = b + L - a := Nat.mod_eq_of_lt (by omega)
    rw [hca', hba']; congr 1; omega

theorem div_lt_left {x a b : Nat} (h : x < a * b) : x / b < a :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (Nat.mul_comm a b))

theorem list_getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) (d : α) :
    xs.getD i d = xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x rest ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by simp at h; omega)

/-- **THEOREM 2B (Homomorphism: Regular Representation Preserves Polynomial Multiplication)**:
    `circMat A * circMat B = circMat (polyMul A B)` for all `ell, m > 0` and all `A, B`. -/
theorem circMat_mul {ell m : Nat} (hell : 0 < ell) (hm : 0 < m) (A B : BivPoly ell m) :
    matMulF2 (circMat hell hm A) (circMat hell hm B) = circMat hell hm (polyMul A B) := by
  funext r c
  unfold matMulF2 xorSum circMat polyMul
  have h1 : xorRange (ell * m) (fun k =>
      if hk : k < ell * m then
        A ⟨subModNat ell (k / m) (r.val / m), Nat.mod_lt _ hell⟩
          ⟨subModNat m (k % m) (r.val % m), Nat.mod_lt _ hm⟩ &&
        B ⟨subModNat ell (c.val / m) (k / m), Nat.mod_lt _ hell⟩
          ⟨subModNat m (c.val % m) (k % m), Nat.mod_lt _ hm⟩
      else false) =
      xorRange ell (fun tx => xorRange m (fun ty =>
        A ⟨subModNat ell tx (r.val / m), Nat.mod_lt _ hell⟩
          ⟨subModNat m ty (r.val % m), Nat.mod_lt _ hm⟩ &&
        B ⟨subModNat ell (c.val / m) tx, Nat.mod_lt _ hell⟩
          ⟨subModNat m (c.val % m) ty, Nat.mod_lt _ hm⟩)) := by
    rw [xorRange_mul]
    apply xorRange_congr
    intro tx htx
    apply xorRange_congr
    intro ty hty
    have hlt : tx * m + ty < ell * m := by
      have hle : tx * m + m ≤ ell * m := by
        have : (tx + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        exact this
      omega
    have hdiv : (tx * m + ty) / m = tx := by
      rw [Nat.mul_comm tx m, Nat.mul_add_div hm, Nat.div_eq_of_lt hty, Nat.add_zero]
    have hmod : (tx * m + ty) % m = ty := by
      rw [Nat.mul_comm tx m, Nat.mul_add_mod, Nat.mod_eq_of_lt hty]
    simp only [hlt, ↓reduceDIte, hdiv, hmod]
  rw [h1]
  -- Shift outer sum by rx = r.val / m and inner sum by ry = r.val % m!
  have hrx_lt : r.val / m < ell := div_lt_left r.isLt
  have hry_lt : r.val % m < m := Nat.mod_lt _ hm
  have hcx_lt : c.val / m < ell := div_lt_left c.isLt
  have hcy_lt : c.val % m < m := Nat.mod_lt _ hm
  rw [← xorRange_shift ell (r.val / m) (by omega)]
  apply xorRange_congr
  intro jx hjx
  rw [← xorRange_shift m (r.val % m) (by omega)]
  apply xorRange_congr
  intro jy hjy
  have htx_lt : (jx + r.val / m) % ell < ell := Nat.mod_lt _ hell
  have hty_lt : (jy + r.val % m) % m < m := Nat.mod_lt _ hm
  have hdx_eq : subModNat ell ((jx + r.val / m) % ell) (r.val / m) = jx := by
    unfold subModNat
    have hrm : (r.val / m) % ell = r.val / m := Nat.mod_eq_of_lt hrx_lt
    rw [hrm]
    by_cases hlt : jx + r.val / m < ell
    · rw [Nat.mod_eq_of_lt hlt]
      have : jx + r.val / m + ell - r.val / m = jx + ell := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjx]
    · have hmod : (jx + r.val / m) % ell = jx + r.val / m - ell := by
        have heq : jx + r.val / m = (jx + r.val / m - ell) + ell := by omega
        calc (jx + r.val / m) % ell = ((jx + r.val / m - ell) + ell) % ell := by rw [← heq]
          _ = (jx + r.val / m - ell) % ell := Nat.add_mod_right _ _
          _ = jx + r.val / m - ell := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have : jx + r.val / m - ell + ell - r.val / m = jx := by omega
      rw [this, Nat.mod_eq_of_lt hjx]
  have hdy_eq : subModNat m ((jy + r.val % m) % m) (r.val % m) = jy := by
    unfold subModNat
    have hrm : (r.val % m) % m = r.val % m := Nat.mod_eq_of_lt hry_lt
    rw [hrm]
    by_cases hlt : jy + r.val % m < m
    · rw [Nat.mod_eq_of_lt hlt]
      have : jy + r.val % m + m - r.val % m = jy + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjy]
    · have hmod : (jy + r.val % m) % m = jy + r.val % m - m := by
        have heq : jy + r.val % m = (jy + r.val % m - m) + m := by omega
        calc (jy + r.val % m) % m = ((jy + r.val % m - m) + m) % m := by rw [← heq]
          _ = (jy + r.val % m - m) % m := Nat.add_mod_right _ _
          _ = jy + r.val % m - m := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have : jy + r.val % m - m + m - r.val % m = jy := by omega
      rw [this, Nat.mod_eq_of_lt hjy]
  have hbx_eq : subModNat ell (c.val / m) ((jx + r.val / m) % ell) =
      subModNat ell (subModNat ell (c.val / m) (r.val / m)) jx := by
    have hsub := subModNat_add_cancel hell (r.val / m) ((jx + r.val / m) % ell) (c.val / m) hrx_lt htx_lt hcx_lt
    rw [hdx_eq] at hsub
    exact hsub.symm
  have hby_eq : subModNat m (c.val % m) ((jy + r.val % m) % m) =
      subModNat m (subModNat m (c.val % m) (r.val % m)) jy := by
    have hsub := subModNat_add_cancel hm (r.val % m) ((jy + r.val % m) % m) (c.val % m) hry_lt hty_lt hcy_lt
    rw [hdy_eq] at hsub
    exact hsub.symm
  have hsubx_lt : subModNat ell (subModNat ell (c.val / m) (r.val / m)) jx < ell := Nat.mod_lt _ hell
  have hsuby_lt : subModNat m (subModNat m (c.val % m) (r.val % m)) jy < m := Nat.mod_lt _ hm
  simp only [hjx, hjy, hsubx_lt, hsuby_lt, ↓reduceDIte]
  have hAx : (⟨subModNat ell ((jx + r.val / m) % ell) (r.val / m), Nat.mod_lt _ hell⟩ : Fin ell) = ⟨jx, hjx⟩ :=
    Fin.ext hdx_eq
  have hAy : (⟨subModNat m ((jy + r.val % m) % m) (r.val % m), Nat.mod_lt _ hm⟩ : Fin m) = ⟨jy, hjy⟩ :=
    Fin.ext hdy_eq
  have hBx : (⟨subModNat ell (c.val / m) ((jx + r.val / m) % ell), Nat.mod_lt _ hell⟩ : Fin ell) =
      ⟨subModNat ell (subModNat ell (c.val / m) (r.val / m)) jx, hsubx_lt⟩ :=
    Fin.ext hbx_eq
  have hBy : (⟨subModNat m (c.val % m) ((jy + r.val % m) % m), Nat.mod_lt _ hm⟩ : Fin m) =
      ⟨subModNat m (subModNat m (c.val % m) (r.val % m)) jy, hsuby_lt⟩ :=
    Fin.ext hby_eq
  rw [hAx, hAy, hBx, hBy]

/-- **THEOREM 2C (Circulant Block Commutativity)**:
    `circMat A * circMat B = circMat B * circMat A` for ALL `A, B in F_2[x,y]/(x^ell-1, y^m-1)`. -/
theorem circMat_comm {ell m : Nat} (hell : 0 < ell) (hm : 0 < m) (A B : BivPoly ell m) :
    matMulF2 (circMat hell hm A) (circMat hell hm B) =
    matMulF2 (circMat hell hm B) (circMat hell hm A) := by
  rw [circMat_mul, circMat_mul, polyMul_comm hell hm A B]

/-- General 2-block CSS parity-check construction: `H_X = [M_A | M_B]`, `H_Z = [M_B^T | M_A^T]`. -/
def blockHX {N : Nat} (MA MB : MatF2 N N) : MatF2 N (2 * N) :=
  fun i col =>
    if h : col.val < N then MA i ⟨col.val, h⟩
    else MB i ⟨col.val - N, by omega⟩

def blockHZ {N : Nat} (MA MB : MatF2 N N) : MatF2 N (2 * N) :=
  fun i col =>
    if h : col.val < N then matTrans MB i ⟨col.val, h⟩
    else matTrans MA i ⟨col.val - N, by omega⟩

/-- **THEOREM 2D (Two-Block CSS Orthogonality IFF Block Commutativity)**:
    For ANY square binary matrices `M_A, M_B : MatF2 N N`,
    `H_X H_Z^T = 0 (mod 2)` holds IF AND ONLY IF `M_A * M_B = M_B * M_A`. -/
theorem two_block_css_iff_commute {N : Nat} (MA MB : MatF2 N N) :
    (∀ i j, matMulF2 MA MB i j = matMulF2 MB MA i j) ↔
    (∀ i j, matMulF2 (blockHX MA MB) (matTrans (blockHZ MA MB)) i j = false) := by
  have hEntry : ∀ i j,
      matMulF2 (blockHX MA MB) (matTrans (blockHZ MA MB)) i j =
      (matMulF2 MA MB i j ^^ matMulF2 MB MA i j) := by
    intro i j
    unfold matMulF2 xorSum blockHX blockHZ matTrans
    have h2N : 2 * N = N + N := Nat.two_mul N
    have hSplit :
        xorRange (2 * N) (fun k =>
          if h : k < 2 * N then
            (if h1 : k < N then MA i ⟨k, h1⟩ else MB i ⟨k - N, by omega⟩) &&
            (if h2 : k < N then MB ⟨k, h2⟩ j else MA ⟨k - N, by omega⟩ j)
          else false) =
        (xorRange N (fun k => if h : k < N then MA i ⟨k, h⟩ && MB ⟨k, h⟩ j else false) ^^
         xorRange N (fun k => if h : k < N then MB i ⟨k, h⟩ && MA ⟨k, h⟩ j else false)) := by
      have hL : xorRange (2 * N) (fun k =>
          if h : k < 2 * N then
            (if h1 : k < N then MA i ⟨k, h1⟩ else MB i ⟨k - N, by omega⟩) &&
            (if h2 : k < N then MB ⟨k, h2⟩ j else MA ⟨k - N, by omega⟩ j)
          else false) =
          xorRange (N + N) (fun k =>
          if h : k < 2 * N then
            (if h1 : k < N then MA i ⟨k, h1⟩ else MB i ⟨k - N, by omega⟩) &&
            (if h2 : k < N then MB ⟨k, h2⟩ j else MA ⟨k - N, by omega⟩ j)
          else false) := congrArg (fun M => xorRange M _) h2N
      rw [hL, xorRange_add]
      congr 1
      · apply xorRange_congr
        intro k hk
        have hk2 : k < 2 * N := by omega
        simp [hk, hk2]
      · apply xorRange_congr
        intro k hk
        have hk2 : N + k < 2 * N := by omega
        have hnot : ¬ (N + k < N) := by omega
        have hsub : N + k - N = k := by omega
        simp only [hk, hk2, hnot, ↓reduceDIte, hsub]
    exact hSplit
  constructor
  · intro hcomm i j
    rw [hEntry i j, hcomm i j, Bool.xor_self]
  · intro hcss i j
    have h0 := hcss i j
    rw [hEntry i j] at h0
    cases ha : matMulF2 MA MB i j <;> cases hb : matMulF2 MB MA i j <;> simp_all

/-- **THEOREM 2E (Universal Bivariate Bicycle CSS Theorem)**:
    For ALL `ell, m > 0` and ALL bivariate polynomials `A, B in F_2[x,y]/(x^ell-1, y^m-1)`:
    `H_X = [circMat A | circMat B]` and `H_Z = [circMat(B)^T | circMat(A)^T]` satisfy
    `H_X H_Z^T = 0`, ALL Pauli X-stabilizers and Z-stabilizers commute, and `rowsp(H_Z) ⊆ ker(H_X)`. -/
theorem bb_polynomial_ring_css_sound {ell m : Nat} (hell : 0 < ell) (hm : 0 < m)
    (A B : BivPoly ell m) :
    let HX := blockHX (circMat hell hm A) (circMat hell hm B)
    let HZ := blockHZ (circMat hell hm A) (circMat hell hm B)
    (∀ i j, matMulF2 HX (matTrans HZ) i j = false) ∧
    (∀ i j, pauliCommute (xStab (HX i)) (zStab (HZ j))) ∧
    (∀ v, InRowSpace HZ v → InKer HX v) := by
  have hcomm : ∀ i j,
      matMulF2 (circMat hell hm A) (circMat hell hm B) i j =
      matMulF2 (circMat hell hm B) (circMat hell hm A) i j := by
    intro i j
    rw [circMat_comm hell hm A B]
  have hcss := (two_block_css_iff_commute (circMat hell hm A) (circMat hell hm B)).mp hcomm
  refine ⟨hcss, ((css_stabilizer_commutativity_iff _ _).2.2.mp hcss),
    (css_rowSpace_hz_subset_ker_hx hcss).1⟩

/-! ### 3. Universal BB Row/Column Symmetry (`rank(H_Z) = rank(H_X)`) & CSS Dimension Law -/

def revIdx {ell m : Nat} (hell : 0 < ell) (hm : 0 < m) (r : Fin (ell * m)) : Fin (ell * m) :=
  let rx := negModNat ell (r.val / m)
  let ry := negModNat m (r.val % m)
  ⟨rx * m + ry, by
    have hrx : rx < ell := Nat.mod_lt _ hell
    have hry : ry < m := Nat.mod_lt _ hm
    have hle : rx * m + m ≤ ell * m := by
      have : (rx + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega⟩

def swapRevCol {ell m : Nat} (hell : 0 < ell) (hm : 0 < m) (col : Fin (2 * (ell * m))) :
    Fin (2 * (ell * m)) :=
  if h : col.val < ell * m then
    ⟨ell * m + (revIdx hell hm ⟨col.val, h⟩).val, by
      have hlt := (revIdx hell hm ⟨col.val, h⟩).isLt
      omega⟩
  else
    ⟨(revIdx hell hm ⟨col.val - ell * m, by omega⟩).val, by
      have hlt := (revIdx hell hm ⟨col.val - ell * m, by omega⟩).isLt
      omega⟩

theorem negModNat_invol {L a : Nat} (ha : a < L) :
    negModNat L (negModNat L a) = a := by
  unfold negModNat
  have ham : a % L = a := Nat.mod_eq_of_lt ha
  rw [ham]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hlt : L - a < L := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    have : L - (L - a) = a := by omega
    rw [this, Nat.mod_eq_of_lt ha]

theorem subModNat_neg_swap {L a b : Nat} (hL : 0 < L) (ha : a < L) (hb : b < L) :
    subModNat L (negModNat L a) (negModNat L b) = subModNat L b a := by
  unfold subModNat negModNat
  have ham : a % L = a := Nat.mod_eq_of_lt ha
  have hbm : b % L = b := Nat.mod_eq_of_lt hb
  rw [ham, hbm, Nat.mod_eq_of_lt (Nat.mod_lt _ hL)]
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · subst ha0; subst hb0; simp
  · subst ha0
    have hblt : L - b < L := by omega
    rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hblt]
    have h1 : 0 + L - (L - b) = b := by omega
    have h2 : b + L - 0 = b + L := by omega
    rw [h1, h2, Nat.add_mod_right]
  · subst hb0
    have halt : L - a < L := by omega
    rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt halt]
    have h1 : L - a + L - 0 = (L - a) + L := by omega
    have h2 : 0 + L - a = L - a := by omega
    rw [h1, h2, Nat.add_mod_right]
  · have halt : L - a < L := by omega
    have hblt : L - b < L := by omega
    rw [Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt]
    congr 1; omega

theorem revIdx_invol {ell m : Nat} (hell : 0 < ell) (hm : 0 < m) (r : Fin (ell * m)) :
    revIdx hell hm (revIdx hell hm r) = r := by
  apply Fin.ext
  unfold revIdx
  dsimp only
  have hrx_lt : r.val / m < ell := div_lt_left r.isLt
  have hry_lt : r.val % m < m := Nat.mod_lt _ hm
  have hny_lt : negModNat m (r.val % m) < m := Nat.mod_lt _ hm
  have hdiv : (negModNat ell (r.val / m) * m + negModNat m (r.val % m)) / m = negModNat ell (r.val / m) := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hny_lt, Nat.add_zero]
  have hmod : (negModNat ell (r.val / m) * m + negModNat m (r.val % m)) % m = negModNat m (r.val % m) := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hny_lt]
  rw [hdiv, hmod, negModNat_invol hrx_lt, negModNat_invol hry_lt]
  have hdm := Nat.div_add_mod r.val m
  rw [Nat.mul_comm] at hdm
  exact hdm

theorem swapRevCol_invol {ell m : Nat} (hell : 0 < ell) (hm : 0 < m) (col : Fin (2 * (ell * m))) :
    swapRevCol hell hm (swapRevCol hell hm col) = col := by
  apply Fin.ext
  unfold swapRevCol
  split
  · next h =>
      dsimp only
      have hnot : ¬ (ell * m + (revIdx hell hm ⟨col.val, h⟩).val < ell * m) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : ell * m + (revIdx hell hm ⟨col.val, h⟩).val - ell * m = (revIdx hell hm ⟨col.val, h⟩).val := by omega
      have hfin : (⟨ell * m + (revIdx hell hm ⟨col.val, h⟩).val - ell * m, by omega⟩ : Fin (ell * m)) =
          revIdx hell hm ⟨col.val, h⟩ := Fin.ext hsub
      rw [hfin, revIdx_invol]
  · next h =>
      dsimp only
      have hlt : (revIdx hell hm ⟨col.val - ell * m, by omega⟩).val < ell * m :=
        (revIdx hell hm ⟨col.val - ell * m, by omega⟩).isLt
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨(revIdx hell hm ⟨col.val - ell * m, by omega⟩).val, hlt⟩ : Fin (ell * m)) =
          revIdx hell hm ⟨col.val - ell * m, by omega⟩ := rfl
      rw [hfin, revIdx_invol]
      dsimp only
      omega

/-- Exact BB symmetry identity: `H_Z(r, col) = H_X(revIdx r, swapRevCol col)` for ALL `A, B`. -/
theorem bb_hz_eq_hx_perm {ell m : Nat} (hell : 0 < ell) (hm : 0 < m)
    (A B : BivPoly ell m) (r : Fin (ell * m)) (col : Fin (2 * (ell * m))) :
    blockHZ (circMat hell hm A) (circMat hell hm B) r col =
    blockHX (circMat hell hm A) (circMat hell hm B) (revIdx hell hm r) (swapRevCol hell hm col) := by
  unfold blockHZ blockHX swapRevCol matTrans
  have hrx_lt : r.val / m < ell := div_lt_left r.isLt
  have hry_lt : r.val % m < m := Nat.mod_lt _ hm
  have hrm_lt : negModNat m (r.val % m) < m := Nat.mod_lt _ hm
  have hr_div : (revIdx hell hm r).val / m = negModNat ell (r.val / m) := by
    unfold revIdx; dsimp only
    rw [Nat.mul_comm (negModNat ell (r.val / m)) m, Nat.mul_add_div hm, Nat.div_eq_of_lt hrm_lt, Nat.add_zero]
  have hr_mod : (revIdx hell hm r).val % m = negModNat m (r.val % m) := by
    unfold revIdx; dsimp only
    rw [Nat.mul_comm (negModNat ell (r.val / m)) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm_lt]
  split
  · next h =>
      dsimp only
      have hnot : ¬ (ell * m + (revIdx hell hm ⟨col.val, h⟩).val < ell * m) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : ell * m + (revIdx hell hm ⟨col.val, h⟩).val - ell * m = (revIdx hell hm ⟨col.val, h⟩).val := by omega
      have hcx_lt : col.val / m < ell := div_lt_left h
      have hcy_lt : col.val % m < m := Nat.mod_lt _ hm
      have hcm_lt : negModNat m (col.val % m) < m := Nat.mod_lt _ hm
      have hc_div : (revIdx hell hm ⟨col.val, h⟩).val / m = negModNat ell (col.val / m) := by
        unfold revIdx; dsimp only
        rw [Nat.mul_comm (negModNat ell (col.val / m)) m, Nat.mul_add_div hm, Nat.div_eq_of_lt hcm_lt, Nat.add_zero]
      have hc_mod : (revIdx hell hm ⟨col.val, h⟩).val % m = negModNat m (col.val % m) := by
        unfold revIdx; dsimp only
        rw [Nat.mul_comm (negModNat ell (col.val / m)) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hcm_lt]
      unfold circMat
      dsimp only
      have hBx : (⟨subModNat ell (r.val / m) (col.val / m), Nat.mod_lt _ hell⟩ : Fin ell) =
          ⟨subModNat ell ((ell * m + (revIdx hell hm ⟨col.val, h⟩).val - ell * m) / m) ((revIdx hell hm r).val / m), Nat.mod_lt _ hell⟩ := by
        apply Fin.ext; dsimp only; rw [hsub, hr_div, hc_div, subModNat_neg_swap hell hcx_lt hrx_lt]
      have hBy : (⟨subModNat m (r.val % m) (col.val % m), Nat.mod_lt _ hm⟩ : Fin m) =
          ⟨subModNat m ((ell * m + (revIdx hell hm ⟨col.val, h⟩).val - ell * m) % m) ((revIdx hell hm r).val % m), Nat.mod_lt _ hm⟩ := by
        apply Fin.ext; dsimp only; rw [hsub, hr_mod, hc_mod, subModNat_neg_swap hm hcy_lt hry_lt]
      rw [hBx, hBy]
  · next h =>
      dsimp only
      have hlt : (revIdx hell hm ⟨col.val - ell * m, by omega⟩).val < ell * m :=
        (revIdx hell hm ⟨col.val - ell * m, by omega⟩).isLt
      simp only [hlt, ↓reduceDIte]
      have hlt_sub : col.val - ell * m < ell * m := by omega
      have hcx_lt : (col.val - ell * m) / m < ell := div_lt_left hlt_sub
      have hcy_lt : (col.val - ell * m) % m < m := Nat.mod_lt _ hm
      have hcm_lt : negModNat m ((col.val - ell * m) % m) < m := Nat.mod_lt _ hm
      have hc_div : (revIdx hell hm ⟨col.val - ell * m, hlt_sub⟩).val / m = negModNat ell ((col.val - ell * m) / m) := by
        unfold revIdx; dsimp only
        rw [Nat.mul_comm (negModNat ell ((col.val - ell * m) / m)) m, Nat.mul_add_div hm, Nat.div_eq_of_lt hcm_lt, Nat.add_zero]
      have hc_mod : (revIdx hell hm ⟨col.val - ell * m, hlt_sub⟩).val % m = negModNat m ((col.val - ell * m) % m) := by
        unfold revIdx; dsimp only
        rw [Nat.mul_comm (negModNat ell ((col.val - ell * m) / m)) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hcm_lt]
      unfold circMat
      dsimp only
      have hAx : (⟨subModNat ell (r.val / m) ((col.val - ell * m) / m), Nat.mod_lt _ hell⟩ : Fin ell) =
          ⟨subModNat ell ((revIdx hell hm ⟨col.val - ell * m, hlt_sub⟩).val / m) ((revIdx hell hm r).val / m), Nat.mod_lt _ hell⟩ := by
        apply Fin.ext; dsimp only; rw [hr_div, hc_div, subModNat_neg_swap hell hcx_lt hrx_lt]
      have hAy : (⟨subModNat m (r.val % m) ((col.val - ell * m) % m), Nat.mod_lt _ hm⟩ : Fin m) =
          ⟨subModNat m ((revIdx hell hm ⟨col.val - ell * m, hlt_sub⟩).val % m) ((revIdx hell hm r).val % m), Nat.mod_lt _ hm⟩ := by
        apply Fin.ext; dsimp only; rw [hr_mod, hc_mod, subModNat_neg_swap hm hcy_lt hry_lt]
      rw [hAx, hAy]

/-! ### 4. Finite F_2 Vector-Space Pigeonhole & Exact CSS Logical-Qubit Dimension Law -/

def LinIndep {r n : Nat} (B : MatF2 r n) : Prop :=
  ∀ c : VecF2 r, vecMatMul c B = zeroVec → c = zeroVec

def SpansRowSpace {m r n : Nat} (M : MatF2 m n) (B : MatF2 r n) : Prop :=
  ∀ v : VecF2 n, InRowSpace M v ↔ InRowSpace B v

def IsRowBasis {m r n : Nat} (M : MatF2 m n) (B : MatF2 r n) : Prop :=
  LinIndep B ∧ SpansRowSpace M B

/-- A `k`-logical-qubit CSS basis `L : MatF2 k n` for `(H_X, H_Z)`:
    1. Every logical operator commutes with `H_X` (`InKer H_X (L i)`).
    2. `L` is linearly independent modulo `rowSpace H_Z`.
    3. `L` together with `rowSpace H_Z` spans all of `ker H_X`. -/
structure IsCssLogicalBasis {mX mZ n : Nat} (HX : MatF2 mX n) (HZ : MatF2 mZ n)
    (k : Nat) (L : MatF2 k n) : Prop where
  inKer : ∀ i : Fin k, InKer HX (L i)
  indepModHZ : ∀ c : VecF2 k, InRowSpace HZ (vecMatMul c L) → c = zeroVec
  spansKer : ∀ v : VecF2 n, InKer HX v →
    ∃ c : VecF2 k, ∃ s : VecF2 n, InRowSpace HZ s ∧ v = vecXor (vecMatMul c L) s

theorem linIndep_of_rightInv {r n : Nat} (B : MatF2 r n) (R : MatF2 n r)
    (hRI : ∀ i j, matMulF2 B R i j = idMat r i j) : LinIndep B := by
  intro c hc
  have h1 : vecMatMul (vecMatMul c B) R = vecMatMul zeroVec R := by rw [hc]
  rw [vecMatMul_zero, vecMatMul_matMulF2] at h1
  have hBR : matMulF2 B R = idMat r := by funext i j; exact hRI i j
  rw [hBR, vecMatMul_id] at h1
  exact h1

/-- Universal BB symmetry preserves row bases: `rank(H_Z) = rank(H_X)` for ALL BB codes. -/
theorem bb_hz_rowBasis_of_hx_rowBasis {ell m r : Nat} (hell : 0 < ell) (hm : 0 < m)
    (A B : BivPoly ell m) (BX : MatF2 r (2 * (ell * m)))
    (hBX : IsRowBasis (blockHX (circMat hell hm A) (circMat hell hm B)) BX) :
    ∃ BZ : MatF2 r (2 * (ell * m)),
      IsRowBasis (blockHZ (circMat hell hm A) (circMat hell hm B)) BZ := by
  let BZ : MatF2 r (2 * (ell * m)) := fun i col => BX i (swapRevCol hell hm col)
  refine ⟨BZ, ?_, ?_⟩
  · intro c hc
    apply hBX.1 c
    funext col
    have hcol := congrFun hc (swapRevCol hell hm col)
    unfold vecMatMul zeroVec at hcol ⊢
    dsimp only [BZ] at hcol
    rw [swapRevCol_invol] at hcol
    exact hcol
  · intro v
    let v' : VecF2 (2 * (ell * m)) := fun col => v (swapRevCol hell hm col)
    have hsp := hBX.2 v'
    constructor
    · rintro ⟨c, hc⟩
      have hv' : InRowSpace (blockHX (circMat hell hm A) (circMat hell hm B)) v' := by
        refine ⟨fun i => c (revIdx hell hm i), ?_⟩
        funext col
        have hcol := congrFun hc (swapRevCol hell hm col)
        dsimp only [v']
        unfold vecMatMul at hcol ⊢
        rw [← hcol]
        -- Reindex row sum by involution `revIdx`
        have hperm : ∀ i : Fin (ell * m),
            (c (revIdx hell hm i) && blockHX (circMat hell hm A) (circMat hell hm B) i col) =
            (c (revIdx hell hm i) && blockHZ (circMat hell hm A) (circMat hell hm B) (revIdx hell hm i) (swapRevCol hell hm col)) := by
          intro i
          have hbh := bb_hz_eq_hx_perm hell hm A B (revIdx hell hm i) (swapRevCol hell hm col)
          rw [revIdx_invol, swapRevCol_invol] at hbh
          rw [← hbh]
        dsimp only
        rw [xorSum_congr hperm]
        -- Reindex `i ↦ revIdx i` over `Fin (ell * m)` using `xorRange_mul` + `xorRange_negShift`!
        unfold xorSum
        have hL : xorRange (ell * m) (fun k =>
            if hk : k < ell * m then
              c (revIdx hell hm ⟨k, hk⟩) &&
              blockHZ (circMat hell hm A) (circMat hell hm B) (revIdx hell hm ⟨k, hk⟩) (swapRevCol hell hm col)
            else false) =
            xorRange ell (fun ix => xorRange m (fun iy =>
              if hix : ix < ell then if hiy : iy < m then
                let idx : Fin (ell * m) := ⟨negModNat ell ix * m + negModNat m iy, by
                  have hx : negModNat ell ix < ell := Nat.mod_lt _ hell
                  have hy : negModNat m iy < m := Nat.mod_lt _ hm
                  have : (negModNat ell ix + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
                c idx && blockHZ (circMat hell hm A) (circMat hell hm B) idx (swapRevCol hell hm col)
              else false else false)) := by
          rw [xorRange_mul]
          apply xorRange_congr
          intro ix hix
          apply xorRange_congr
          intro iy hiy
          have hlt : ix * m + iy < ell * m := by
            have : (ix + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hdiv : (ix * m + iy) / m = ix := by
            rw [Nat.mul_comm ix m, Nat.mul_add_div hm, Nat.div_eq_of_lt hiy, Nat.add_zero]
          have hmod : (ix * m + iy) % m = iy := by
            rw [Nat.mul_comm ix m, Nat.mul_add_mod, Nat.mod_eq_of_lt hiy]
          simp only [hlt, hix, hiy, ↓reduceDIte]
          have hfin : revIdx hell hm ⟨ix * m + iy, hlt⟩ =
              ⟨negModNat ell ix * m + negModNat m iy, by
                have hx : negModNat ell ix < ell := Nat.mod_lt _ hell
                have hy : negModNat m iy < m := Nat.mod_lt _ hm
                have : (negModNat ell ix + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
                rw [Nat.add_mul, Nat.one_mul] at this; omega⟩ := by
            apply Fin.ext
            unfold revIdx; dsimp only; rw [hdiv, hmod]
          rw [hfin]
        have hR : xorRange (ell * m) (fun k =>
            if hk : k < ell * m then
              c ⟨k, hk⟩ && blockHZ (circMat hell hm A) (circMat hell hm B) ⟨k, hk⟩ (swapRevCol hell hm col)
            else false) =
            xorRange ell (fun ix => xorRange m (fun iy =>
              if hix : ix < ell then if hiy : iy < m then
                let idx : Fin (ell * m) := ⟨ix * m + iy, by
                  have : (ix + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
                c idx && blockHZ (circMat hell hm A) (circMat hell hm B) idx (swapRevCol hell hm col)
              else false else false)) := by
          rw [xorRange_mul]
          apply xorRange_congr
          intro ix hix
          apply xorRange_congr
          intro iy hiy
          have hlt : ix * m + iy < ell * m := by
            have : (ix + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          simp only [hlt, hix, hiy, ↓reduceDIte]
        rw [hL, hR]
        -- Apply `xorRange_negShift` with `i = 0` on both dimensions!
        have hOuter := xorRange_negShift ell 0 hell (fun jx => xorRange m (fun jy =>
          if hix : jx < ell then if hiy : jy < m then
            let idx : Fin (ell * m) := ⟨jx * m + jy, by
              have : (jx + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
            c idx && blockHZ (circMat hell hm A) (circMat hell hm B) idx (swapRevCol hell hm col)
          else false else false))
        rw [← hOuter]
        apply xorRange_congr
        intro ix hix
        have hInner := xorRange_negShift m 0 hm (fun jy =>
          let jx := (0 + ell - ix % ell) % ell
          if hix' : jx < ell then if hiy : jy < m then
            let idx : Fin (ell * m) := ⟨jx * m + jy, by
              have : (jx + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
            c idx && blockHZ (circMat hell hm A) (circMat hell hm B) idx (swapRevCol hell hm col)
          else false else false)
        rw [← hInner]
        apply xorRange_congr
        intro iy hiy
        have hnx : (0 + ell - ix % ell) % ell = negModNat ell ix := by unfold negModNat; simp
        have hny : (0 + m - iy % m) % m = negModNat m iy := by unfold negModNat; simp
        have hnx_lt : negModNat ell ix < ell := Nat.mod_lt _ hell
        have hny_lt : negModNat m iy < m := Nat.mod_lt _ hm
        simp only [hix, hiy, hnx, hny, hnx_lt, hny_lt, ↓reduceDIte]
      rcases hsp.mp hv' with ⟨d, hd⟩
      refine ⟨d, ?_⟩
      funext col
      have hcol := congrFun hd (swapRevCol hell hm col)
      unfold vecMatMul at hcol ⊢
      dsimp only [BZ, v'] at hcol ⊢
      rw [swapRevCol_invol] at hcol
      exact hcol
    · rintro ⟨d, hd⟩
      have hv' : InRowSpace BX v' := by
        refine ⟨d, ?_⟩
        funext col
        have hcol := congrFun hd (swapRevCol hell hm col)
        unfold vecMatMul at hcol ⊢
        dsimp only [BZ, v'] at hcol ⊢
        rw [swapRevCol_invol] at hcol
        exact hcol
      rcases hsp.mpr hv' with ⟨c, hc⟩
      refine ⟨fun i => c (revIdx hell hm i), ?_⟩
      funext col
      have hcol := congrFun hc (swapRevCol hell hm col)
      unfold vecMatMul at hcol ⊢
      dsimp only [v'] at hcol ⊢
      rw [swapRevCol_invol] at hcol
      rw [← hcol]
      have hperm : ∀ i : Fin (ell * m),
          (c (revIdx hell hm i) && blockHZ (circMat hell hm A) (circMat hell hm B) i col) =
          (c (revIdx hell hm i) && blockHX (circMat hell hm A) (circMat hell hm B) (revIdx hell hm i) (swapRevCol hell hm col)) := by
        intro i
        rw [bb_hz_eq_hx_perm hell hm A B i col]
      rw [xorSum_congr hperm]
      unfold xorSum
      have hL : xorRange (ell * m) (fun k =>
          if hk : k < ell * m then
            c (revIdx hell hm ⟨k, hk⟩) &&
            blockHX (circMat hell hm A) (circMat hell hm B) (revIdx hell hm ⟨k, hk⟩) (swapRevCol hell hm col)
          else false) =
          xorRange ell (fun ix => xorRange m (fun iy =>
            if hix : ix < ell then if hiy : iy < m then
              let idx : Fin (ell * m) := ⟨negModNat ell ix * m + negModNat m iy, by
                have hx : negModNat ell ix < ell := Nat.mod_lt _ hell
                have hy : negModNat m iy < m := Nat.mod_lt _ hm
                have : (negModNat ell ix + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
                rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
              c idx && blockHX (circMat hell hm A) (circMat hell hm B) idx (swapRevCol hell hm col)
            else false else false)) := by
        rw [xorRange_mul]
        apply xorRange_congr
        intro ix hix
        apply xorRange_congr
        intro iy hiy
        have hlt : ix * m + iy < ell * m := by
          have : (ix + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hdiv : (ix * m + iy) / m = ix := by
          rw [Nat.mul_comm ix m, Nat.mul_add_div hm, Nat.div_eq_of_lt hiy, Nat.add_zero]
        have hmod : (ix * m + iy) % m = iy := by
          rw [Nat.mul_comm ix m, Nat.mul_add_mod, Nat.mod_eq_of_lt hiy]
        simp only [hlt, hix, hiy, ↓reduceDIte]
        have hfin : revIdx hell hm ⟨ix * m + iy, hlt⟩ =
            ⟨negModNat ell ix * m + negModNat m iy, by
              have hx : negModNat ell ix < ell := Nat.mod_lt _ hell
              have hy : negModNat m iy < m := Nat.mod_lt _ hm
              have : (negModNat ell ix + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega⟩ := by
          apply Fin.ext
          unfold revIdx; dsimp only; rw [hdiv, hmod]
        rw [hfin]
      have hR : xorRange (ell * m) (fun k =>
          if hk : k < ell * m then
            c ⟨k, hk⟩ && blockHX (circMat hell hm A) (circMat hell hm B) ⟨k, hk⟩ (swapRevCol hell hm col)
          else false) =
          xorRange ell (fun ix => xorRange m (fun iy =>
            if hix : ix < ell then if hiy : iy < m then
              let idx : Fin (ell * m) := ⟨ix * m + iy, by
                have : (ix + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
                rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
              c idx && blockHX (circMat hell hm A) (circMat hell hm B) idx (swapRevCol hell hm col)
            else false else false)) := by
        rw [xorRange_mul]
        apply xorRange_congr
        intro ix hix
        apply xorRange_congr
        intro iy hiy
        have hlt : ix * m + iy < ell * m := by
          have : (ix + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        simp only [hlt, hix, hiy, ↓reduceDIte]
      rw [hL, hR]
      have hOuter := xorRange_negShift ell 0 hell (fun jx => xorRange m (fun jy =>
        if hix : jx < ell then if hiy : jy < m then
          let idx : Fin (ell * m) := ⟨jx * m + jy, by
            have : (jx + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
          c idx && blockHX (circMat hell hm A) (circMat hell hm B) idx (swapRevCol hell hm col)
        else false else false))
      rw [← hOuter]
      apply xorRange_congr
      intro ix hix
      have hInner := xorRange_negShift m 0 hm (fun jy =>
        let jx := (0 + ell - ix % ell) % ell
        if hix' : jx < ell then if hiy : jy < m then
          let idx : Fin (ell * m) := ⟨jx * m + jy, by
            have : (jx + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
          c idx && blockHX (circMat hell hm A) (circMat hell hm B) idx (swapRevCol hell hm col)
        else false else false)
      rw [← hInner]
      apply xorRange_congr
      intro iy hiy
      have hnx : (0 + ell - ix % ell) % ell = negModNat ell ix := by unfold negModNat; simp
      have hny : (0 + m - iy % m) % m = negModNat m iy := by unfold negModNat; simp
      have hnx_lt : negModNat ell ix < ell := Nat.mod_lt _ hell
      have hny_lt : negModNat m iy < m := Nat.mod_lt _ hm
      simp only [hix, hiy, hnx, hny, hnx_lt, hny_lt, ↓reduceDIte]

/-- Computable equality and exhaustive enumeration of `VecF2 n` (for finite Pigeonhole Principle). -/
def vecEqRange : Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | 0, _, _ => true
  | k + 1, u, v => (u k == v k) && vecEqRange k u v

def vecEq {n : Nat} (u v : VecF2 n) : Bool :=
  vecEqRange n (fun k => if h : k < n then u ⟨k, h⟩ else false)
               (fun k => if h : k < n then v ⟨k, h⟩ else false)

theorem vecEqRange_iff (n : Nat) (u v : Nat → Bool) :
    vecEqRange n u v = true ↔ ∀ k < n, u k = v k := by
  induction n with
  | zero => simp [vecEqRange]
  | succ k ih =>
      simp only [vecEqRange, Bool.and_eq_true, beq_iff_eq, ih]
      constructor
      · intro ⟨hk, hlt⟩ j hj
        by_cases heq : j = k
        · subst heq; exact hk
        · exact hlt j (by omega)
      · intro h
        exact ⟨h k (Nat.lt_succ_self k), fun j hj => h j (by omega)⟩

theorem vecEq_iff {n : Nat} (u v : VecF2 n) : vecEq u v = true ↔ u = v := by
  unfold vecEq
  rw [vecEqRange_iff]
  constructor
  · intro h
    funext i
    have hi := h i.val i.isLt
    simpa [i.isLt] using hi
  · rintro rfl k hk
    rfl

def vecCons {n : Nat} (b : Bool) (v : VecF2 n) : VecF2 (n + 1) :=
  fun i => if h : i.val = 0 then b else v ⟨i.val - 1, by omega⟩

def vecTail {n : Nat} (v : VecF2 (n + 1)) : VecF2 n :=
  fun i => v ⟨i.val + 1, by omega⟩

theorem vecCons_eta {n : Nat} (v : VecF2 (n + 1)) :
    vecCons (v ⟨0, Nat.zero_lt_succ n⟩) (vecTail v) = v := by
  funext i
  unfold vecCons vecTail
  split
  · next h =>
      congr 1; exact Fin.ext h.symm
  · next h =>
      congr 1; apply Fin.ext; dsimp only; omega

theorem vecCons_inj {n : Nat} {b1 b2 : Bool} {v1 v2 : VecF2 n}
    (h : vecCons b1 v1 = vecCons b2 v2) : b1 = b2 ∧ v1 = v2 := by
  have h0 := congrFun h ⟨0, Nat.zero_lt_succ n⟩
  simp [vecCons] at h0
  refine ⟨h0, ?_⟩
  funext i
  have hi := congrFun h ⟨i.val + 1, by omega⟩
  simp [vecCons] at hi
  exact hi

def allVecs : (n : Nat) → List (VecF2 n)
  | 0 => [zeroVec]
  | n + 1 => (allVecs n).map (vecCons false) ++ (allVecs n).map (vecCons true)

inductive IsNodup {α : Type} : List α → Prop where
  | nil : IsNodup []
  | cons {x : α} {xs : List α} : x ∉ xs → IsNodup xs → IsNodup (x :: xs)

theorem isNodup_map {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {xs : List α} (h : IsNodup xs) : IsNodup (xs.map f) := by
  induction h with
  | nil => exact IsNodup.nil
  | cons hnot hnd ih =>
      apply IsNodup.cons _ ih
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, heq⟩
      have hxy := hinj y _ heq
      subst hxy
      exact hnot hy

theorem isNodup_append {α : Type} {xs ys : List α}
    (hx : IsNodup xs) (hy : IsNodup ys) (hdisj : ∀ x ∈ xs, x ∉ ys) :
    IsNodup (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | cons hnot hnd ih =>
      apply IsNodup.cons
      · intro hmem
        have hmem' : _ ∈ _ ++ ys := hmem
        rw [List.mem_append] at hmem'
        rcases hmem' with h1 | h2
        · exact hnot h1
        · exact hdisj _ (by simp) h2
      · exact ih (fun z hz => hdisj z (by simp [hz]))

theorem allVecs_props (n : Nat) :
    (allVecs n).length = 2 ^ n ∧
    IsNodup (allVecs n) ∧
    (∀ v : VecF2 n, v ∈ allVecs n) := by
  induction n with
  | zero =>
      refine ⟨rfl, IsNodup.cons (by simp) IsNodup.nil, ?_⟩
      intro v
      have hv : v = zeroVec := by funext i; exact Fin.elim0 i
      subst hv
      simp [allVecs]
  | succ k ih =>
      rcases ih with ⟨hlen, hnd, hmem⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [allVecs, hlen, Nat.pow_succ, Nat.mul_two]
      · unfold allVecs
        apply isNodup_append
        · exact isNodup_map (fun _ _ h => (vecCons_inj h).2) hnd
        · exact isNodup_map (fun _ _ h => (vecCons_inj h).2) hnd
        · intro x hx hy
          rw [List.mem_map] at hx hy
          rcases hx with ⟨u, _, rfl⟩
          rcases hy with ⟨w, _, heq⟩
          have hf := (vecCons_inj heq).1
          cases hf
      · intro v
        unfold allVecs
        rw [List.mem_append]
        have heta := vecCons_eta v
        cases hb : v ⟨0, Nat.zero_lt_succ k⟩
        · left
          rw [hb] at heta
          rw [← heta]
          exact List.mem_map.mpr ⟨vecTail v, hmem (vecTail v), rfl⟩
        · right
          rw [hb] at heta
          rw [← heta]
          exact List.mem_map.mpr ⟨vecTail v, hmem (vecTail v), rfl⟩

def eraseOne {n : Nat} (x : VecF2 n) : List (VecF2 n) → List (VecF2 n)
  | [] => []
  | y :: ys => if vecEq x y then ys else y :: eraseOne x ys

theorem eraseOne_props {n : Nat} (x : VecF2 n) (ys : List (VecF2 n)) (hmem : x ∈ ys) :
    (eraseOne x ys).length + 1 = ys.length ∧
    ∀ z ∈ ys, z ≠ x → z ∈ eraseOne x ys := by
  induction ys with
  | nil => cases hmem
  | cons y rest ih =>
      unfold eraseOne
      cases heq : vecEq x y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hxy : x ≠ y := by
          intro h
          have ht := (vecEq_iff x y).mpr h
          rw [ht] at heq
          cases heq
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · exact absurd rfl hxy
        · have ⟨hlen, hkeep⟩ := ih htail
          refine ⟨by simp [hlen], ?_⟩
          intro z hz hzx
          simp only [List.mem_cons] at hz ⊢
          rcases hz with rfl | hzt
          · left; rfl
          · right; exact hkeep z hzt hzx
      · simp only [↓reduceIte]
        have hxy : x = y := (vecEq_iff x y).mp heq
        subst hxy
        refine ⟨by simp, ?_⟩
        intro z hz hzx
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hzt
        · exact absurd rfl hzx
        · exact hzt

theorem nodup_subset_length_le {n : Nat} {xs ys : List (VecF2 n)}
    (hnd : IsNodup xs) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction hnd generalizing ys with
  | nil => simp
  | cons hnot hnd' ih =>
      rename_i x rest
      have hx : x ∈ ys := hsub x (by simp)
      have ⟨hlen, hkeep⟩ := eraseOne_props x ys hx
      have hsub' : ∀ z ∈ rest, z ∈ eraseOne x ys := by
        intro z hz
        have hzx : z ≠ x := fun h => by subst h; exact hnot hz
        exact hkeep z (hsub z (by simp [hz])) hzx
      have hle := ih hsub'
      simp only [List.length_cons]
      omega

theorem pow2_le_imp_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  apply Nat.le_of_not_lt
  intro hlt
  have hpow : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
  have hstrict : 2 ^ b < 2 ^ (b + 1) := by
    rw [Nat.pow_succ, Nat.mul_two]
    have hpos : 0 < 2 ^ b := Nat.pow_pos (by omega)
    omega
  omega

/-- **Finite F_2 Pigeonhole Principle (Injection)**:
    Any injective map `VecF2 a -> VecF2 b` implies `a <= b`. -/
theorem vecF2_inj_le {a b : Nat} (f : VecF2 a → VecF2 b)
    (hinj : ∀ x y, f x = f y → x = y) : a ≤ b := by
  have ⟨hlenA, hndA, _⟩ := allVecs_props a
  have ⟨hlenB, _, hmemB⟩ := allVecs_props b
  have hndMap : IsNodup ((allVecs a).map f) := isNodup_map hinj hndA
  have hsub : ∀ y ∈ (allVecs a).map f, y ∈ allVecs b := fun y _ => hmemB y
  have hle := nodup_subset_length_le hndMap hsub
  rw [List.length_map, hlenA, hlenB] at hle
  exact pow2_le_imp_le hle

def findFirstPreimage {a b : Nat} (f : VecF2 a → VecF2 b) (y : VecF2 b) : List (VecF2 a) → VecF2 a
  | [] => zeroVec
  | x :: xs => if vecEq (f x) y then x else findFirstPreimage f y xs

theorem findFirstPreimage_spec {a b : Nat} (f : VecF2 a → VecF2 b) (y : VecF2 b)
    (xs : List (VecF2 a)) (hex : ∃ x ∈ xs, f x = y) :
    f (findFirstPreimage f y xs) = y := by
  induction xs with
  | nil =>
      rcases hex with ⟨x, hx, _⟩
      cases hx
  | cons x rest ih =>
      unfold findFirstPreimage
      cases heq : vecEq (f x) y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply ih
        rcases hex with ⟨z, hz, hfz⟩
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hzt
        · have ht := (vecEq_iff (f z) y).mpr hfz
          rw [ht] at heq; cases heq
        · exact ⟨z, hzt, hfz⟩
      · simp only [↓reduceIte]
        exact (vecEq_iff (f x) y).mp heq

/-- **Finite F_2 Pigeonhole Principle (Injection -> Surjection on Equal Dimension)**:
    Any injective endomorphism `f : VecF2 n -> VecF2 n` is automatically surjective
    (constructive, zero `Classical.choice`). -/
theorem vecF2_inj_imp_surj {n : Nat} (f : VecF2 n → VecF2 n)
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ y : VecF2 n, ∃ x : VecF2 n, f x = y := by
  intro y
  have ⟨hlen, hnd, hmemAll⟩ := allVecs_props n
  let imgs := (allVecs n).map f
  have hndImgs : IsNodup imgs := isNodup_map hinj hnd
  cases hfind : imgs.any (fun z => vecEq z y)
  · exfalso
    have hnot : y ∉ imgs := by
      intro hmem
      have hany : imgs.any (fun z => vecEq z y) = true :=
        List.any_eq_true.mpr ⟨y, hmem, (vecEq_iff y y).mpr rfl⟩
      rw [hany] at hfind
      cases hfind
    have hndCons : IsNodup (y :: imgs) := IsNodup.cons hnot hndImgs
    have hsub : ∀ z ∈ y :: imgs, z ∈ allVecs n := fun z _ => hmemAll z
    have hle := nodup_subset_length_le hndCons hsub
    simp only [List.length_cons, imgs, List.length_map, hlen] at hle
    omega
  · rw [List.any_eq_true] at hfind
    rcases hfind with ⟨z, hzMem, hzEq⟩
    have hzy : z = y := (vecEq_iff z y).mp hzEq
    subst hzy
    rw [List.mem_map] at hzMem
    rcases hzMem with ⟨x, _, hfx⟩
    exact ⟨x, hfx⟩

/-- **Finite F_2 Pigeonhole Principle (Surjection — Constructive, Zero Classical.choice)**:
    Any surjective map `VecF2 a -> VecF2 b` implies `b <= a`. -/
theorem vecF2_surj_le {a b : Nat} (f : VecF2 a → VecF2 b)
    (hsurj : ∀ y : VecF2 b, ∃ x : VecF2 a, f x = y) : b ≤ a := by
  let g : VecF2 b → VecF2 a := fun y => findFirstPreimage f y (allVecs a)
  have hfg : ∀ y : VecF2 b, f (g y) = y := by
    intro y
    apply findFirstPreimage_spec
    rcases hsurj y with ⟨x, hx⟩
    exact ⟨x, (allVecs_props a).2.2 x, hx⟩
  apply vecF2_inj_le g
  intro y1 y2 hgy
  have h1 := hfg y1
  have h2 := hfg y2
  rw [hgy] at h1
  exact h1.symm.trans h2

/-- Split/join helpers for product spaces `VecF2 (a + b)` and `VecF2 (a + b + c)`. -/
def splitLeft {a b : Nat} (v : VecF2 (a + b)) : VecF2 a :=
  fun i => v ⟨i.val, by omega⟩

def splitRight {a b : Nat} (v : VecF2 (a + b)) : VecF2 b :=
  fun j => v ⟨a + j.val, by omega⟩

def concatVec {a b : Nat} (u : VecF2 a) (v : VecF2 b) : VecF2 (a + b) :=
  fun i => if h : i.val < a then u ⟨i.val, h⟩ else v ⟨i.val - a, by omega⟩

theorem splitLeft_concat {a b : Nat} (u : VecF2 a) (v : VecF2 b) :
    splitLeft (concatVec u v) = u := by
  funext i
  simp [splitLeft, concatVec, i.isLt]

theorem splitRight_concat {a b : Nat} (u : VecF2 a) (v : VecF2 b) :
    splitRight (concatVec u v) = v := by
  funext j
  have hnot : ¬ (a + j.val < a) := by omega
  have hsub : a + j.val - a = j.val := by omega
  simp [splitRight, concatVec, hnot, hsub]

theorem ker_eq_of_spansRowSpace {m r n : Nat} {M : MatF2 m n} {B : MatF2 r n}
    (hsp : SpansRowSpace M B) (v : VecF2 n) : InKer M v ↔ InKer B v := by
  constructor
  · intro hM
    funext i
    have hrow : InRowSpace B (B i) :=
      ⟨fun j => j == i, by funext col; unfold vecMatMul; exact xorSum_indicator i (fun j => B j col)⟩
    rcases (hsp (B i)).mpr hrow with ⟨c, hc⟩
    unfold matVecMul zeroVec
    rw [← hc, dotF2_vecMatMul, hM]
    unfold dotF2 zeroVec
    simp [xorSum_false]
  · intro hB
    funext i
    have hrow : InRowSpace M (M i) :=
      ⟨fun j => j == i, by funext col; unfold vecMatMul; exact xorSum_indicator i (fun j => M j col)⟩
    rcases (hsp (M i)).mp hrow with ⟨c, hc⟩
    unfold matVecMul zeroVec
    rw [← hc, dotF2_vecMatMul, hB]
    unfold dotF2 zeroVec
    simp [xorSum_false]

/-- **THEOREM 3A (Universal CSS Logical-Qubit Dimension Lower Bound: `k >= n - rank(H_X) - rank(H_Z)`)**:
    For ANY CSS code `(H_X, H_Z)` on `n` physical qubits where `rowSpace(H_X)` is spanned by `rX`
    vectors and `rowSpace(H_Z)` is spanned by `rZ` vectors, ANY CSS logical basis `L : MatF2 k n`
    satisfies `n <= k + rX + rZ`, equivalently **`k >= n - rX - rZ`**. -/
theorem css_logical_dimension_lower_bound {mX mZ rX rZ k n : Nat}
    (HX : MatF2 mX n) (HZ : MatF2 mZ n)
    (BX : MatF2 rX n) (BZ : MatF2 rZ n) (L : MatF2 k n)
    (hSpX : SpansRowSpace HX BX)
    (hSpZ : SpansRowSpace HZ BZ)
    (hLog : IsCssLogicalBasis HX HZ k L) :
    n ≤ k + rX + rZ ∧ k ≥ n - rX - rZ := by
  let synX : VecF2 n → VecF2 rX := fun v => matVecMul BX v
  let rep : VecF2 rX → VecF2 n := fun y => findFirstPreimage synX y (allVecs n)
  let psi : VecF2 ((k + rZ) + rX) → VecF2 n := fun w =>
    let cd := splitLeft w
    let c := splitLeft cd
    let d := splitRight cd
    let y := splitRight w
    vecXor (rep y) (vecXor (vecMatMul c L) (vecMatMul d BZ))
  have hsurj : ∀ v : VecF2 n, ∃ w : VecF2 ((k + rZ) + rX), psi w = v := by
    intro v
    let y := synX v
    have hrep : synX (rep y) = y :=
      findFirstPreimage_spec synX y (allVecs n) ⟨v, (allVecs_props n).2.2 v, rfl⟩
    have hdiff_kerB : InKer BX (vecXor v (rep y)) := by
      unfold InKer
      rw [matVecMul_xor]
      change vecXor (synX v) (synX (rep y)) = zeroVec
      rw [hrep]
      funext i
      dsimp only [vecXor, zeroVec, y]
      exact Bool.xor_self (synX v i)
    have hdiff_kerH : InKer HX (vecXor v (rep y)) := (ker_eq_of_spansRowSpace hSpX _).mpr hdiff_kerB
    rcases hLog.spansKer _ hdiff_kerH with ⟨c, s, hsZ, heq⟩
    rcases (hSpZ s).mp hsZ with ⟨d, rfl⟩
    refine ⟨concatVec (concatVec c d) y, ?_⟩
    dsimp only [psi]
    rw [splitLeft_concat, splitRight_concat, splitLeft_concat, splitRight_concat]
    funext i
    have hi := congrFun heq i
    dsimp only [vecXor] at hi ⊢
    cases hvi : v i <;> cases hri : rep y i <;> cases hci : vecMatMul c L i <;> cases hdi : vecMatMul d BZ i <;>
      rw [hvi, hri, hci, hdi] at hi <;> simp_all
  have hle : n ≤ (k + rZ) + rX := vecF2_surj_le psi hsurj
  exact ⟨by omega, by omega⟩

/-- **THEOREM 3B (Exact CSS Logical-Qubit Dimension Law: `k = n - rank(H_X) - rank(H_Z)`)**:
    When `H_X H_Z^T = 0`, `B_X` is a rank-`rX` row basis of `H_X` with right-inverse `R_X`
    (`B_X * R_X = I_{rX}`), and `B_Z` is a linearly independent rank-`rZ` row basis of `H_Z`,
    EVERY CSS logical basis `L : MatF2 k n` has exact dimension **`k = n - rX - rZ`**
    (with `k + rX + rZ = n`). -/
theorem css_logical_dimension_exact {mX mZ rX rZ k n : Nat}
    (HX : MatF2 mX n) (HZ : MatF2 mZ n)
    (BX : MatF2 rX n) (RX : MatF2 n rX) (BZ : MatF2 rZ n) (L : MatF2 k n)
    (hcss : ∀ i j, matMulF2 HX (matTrans HZ) i j = false)
    (hSpX : SpansRowSpace HX BX)
    (hRI : ∀ i j, matMulF2 BX RX i j = idMat rX i j)
    (hBZ : IsRowBasis HZ BZ)
    (hLog : IsCssLogicalBasis HX HZ k L) :
    k + rX + rZ = n ∧ k = n - rX - rZ := by
  have hlow := (css_logical_dimension_lower_bound HX HZ BX BZ L hSpX hBZ.2 hLog).1
  -- Construct injective linear map `Theta : VecF2 ((k + rZ) + rX) -> VecF2 n`
  let theta : VecF2 ((k + rZ) + rX) → VecF2 n := fun w =>
    let cd := splitLeft w
    let c := splitLeft cd
    let d := splitRight cd
    let y := splitRight w
    vecXor (vecXor (vecMatMul c L) (vecMatMul d BZ)) (vecMatMul y (matTrans RX))
  have hker_of_vecMatMul_L : ∀ c : VecF2 k, InKer BX (vecMatMul c L) := by
    intro c
    funext i
    unfold matVecMul zeroVec
    rw [dotF2_comm, dotF2_vecMatMul]
    have hzero : ∀ j : Fin k, dotF2 (L j) (BX i) = false := by
      intro j
      have hkj : InKer BX (L j) := (ker_eq_of_spansRowSpace hSpX (L j)).mp (hLog.inKer j)
      rw [dotF2_comm]
      exact congrFun hkj i
    unfold dotF2 matVecMul
    rw [xorSum_congr (g := fun _ => false) (fun j => by simp [hzero j])]
    exact xorSum_false
  have hker_of_vecMatMul_BZ : ∀ d : VecF2 rZ, InKer BX (vecMatMul d BZ) := by
    intro d
    have hinHZ : InRowSpace HZ (vecMatMul d BZ) := (hBZ.2 _).mpr ⟨d, rfl⟩
    have hinHX : InKer HX (vecMatMul d BZ) := (css_rowSpace_hz_subset_ker_hx hcss).1 _ hinHZ
    exact (ker_eq_of_spansRowSpace hSpX _).mp hinHX
  have hinj : ∀ w1 w2, theta w1 = theta w2 → w1 = w2 := by
    intro w1 w2 hEq
    -- Let `dw = w1 xor w2`, then `theta dw = 0`!
    let c := vecXor (splitLeft (splitLeft w1)) (splitLeft (splitLeft w2))
    let d := vecXor (splitRight (splitLeft w1)) (splitRight (splitLeft w2))
    let y := vecXor (splitRight w1) (splitRight w2)
    have hsum0 : vecXor (vecXor (vecMatMul c L) (vecMatMul d BZ)) (vecMatMul y (matTrans RX)) = zeroVec := by
      funext col
      have hc := congrFun hEq col
      dsimp only [theta] at hc
      dsimp only [c, d, y]
      rw [vecMatMul_xor, vecMatMul_xor, vecMatMul_xor]
      dsimp only [vecXor, zeroVec] at hc ⊢
      cases h1 : vecMatMul (splitLeft (splitLeft w1)) L col <;>
      cases h2 : vecMatMul (splitLeft (splitLeft w2)) L col <;>
      cases h3 : vecMatMul (splitRight (splitLeft w1)) BZ col <;>
      cases h4 : vecMatMul (splitRight (splitLeft w2)) BZ col <;>
      cases h5 : vecMatMul (splitRight w1) (matTrans RX) col <;>
      cases h6 : vecMatMul (splitRight w2) (matTrans RX) col <;>
        rw [h1, h2, h3, h4, h5, h6] at hc <;> simp_all
    -- Step 1: Apply `matVecMul BX` to isolate `y = 0`!
    have hy0 : y = zeroVec := by
      have hBX_app : matVecMul BX (vecXor (vecXor (vecMatMul c L) (vecMatMul d BZ)) (vecMatMul y (matTrans RX))) = zeroVec := by
        rw [hsum0, matVecMul_zero]
      rw [matVecMul_xor, matVecMul_xor, hker_of_vecMatMul_L c, hker_of_vecMatMul_BZ d,
          matVecMul_vecMatMul_trans] at hBX_app
      have hBR : matMulF2 BX RX = idMat rX := by funext i j; exact hRI i j
      rw [hBR, matVecMul_id] at hBX_app
      funext i
      have hi := congrFun hBX_app i
      simpa [vecXor, zeroVec] using hi
    -- Step 2: With `y = 0`, `c * L = d * B_Z ∈ rowSpace H_Z`, so `c = 0`!
    have hcd_eq : vecMatMul c L = vecMatMul d BZ := by
      rw [hy0, vecMatMul_zero] at hsum0
      funext col
      have hc := congrFun hsum0 col
      dsimp only [vecXor, zeroVec] at hc
      cases hcL : vecMatMul c L col <;> cases hdB : vecMatMul d BZ col <;> simp_all
    have hc0 : c = zeroVec := hLog.indepModHZ c ((hBZ.2 _).mpr ⟨d, hcd_eq.symm⟩)
    -- Step 3: With `c = 0`, `d * B_Z = 0`, so `d = 0` by `LinIndep B_Z`!
    have hd0 : d = zeroVec := by
      apply hBZ.1 d
      rw [← hcd_eq, hc0, vecMatMul_zero]
    -- Reconstruct `w1 = w2` coordinate-wise from `c = 0, d = 0, y = 0`!
    funext idx
    by_cases h1 : idx.val < k + rZ
    · by_cases h2 : idx.val < k
      · have hci := congrFun hc0 ⟨idx.val, h2⟩
        dsimp only [c, splitLeft, vecXor, zeroVec] at hci
        cases hw1 : w1 idx <;> cases hw2 : w2 idx <;> simp_all
      · have hdi := congrFun hd0 ⟨idx.val - k, by omega⟩
        dsimp only [d, splitRight, splitLeft, vecXor, zeroVec] at hdi
        have hidx : (⟨k + (idx.val - k), by omega⟩ : Fin ((k + rZ) + rX)) = idx := by
          apply Fin.ext; dsimp only; omega
        rw [hidx] at hdi
        cases hw1 : w1 idx <;> cases hw2 : w2 idx <;> simp_all
    · have hyi := congrFun hy0 ⟨idx.val - (k + rZ), by omega⟩
      dsimp only [y, splitRight, vecXor, zeroVec] at hyi
      have hidx : (⟨(k + rZ) + (idx.val - (k + rZ)), by omega⟩ : Fin ((k + rZ) + rX)) = idx := by
        apply Fin.ext; dsimp only; omega
      rw [hidx] at hyi
      cases hw1 : w1 idx <;> cases hw2 : w2 idx <;> simp_all
  have hup : (k + rZ) + rX ≤ n := vecF2_inj_le theta hinj
  exact ⟨by omega, by omega⟩

/-- **THEOREM 3C (Constructive Existence of `IsCssLogicalBasis` from Symplectic Dual Pairs)**:
    Given `k` logical Z-operators `LZ` in `ker(H_X)` and `k` conjugate logical X-operators
    `LX` in `ker(H_Z)` satisfying canonical symplectic duality `LZ * LX^T = I_k`, where
    `k + rX + rZ = n`, `LZ` is PROVED to be a full `IsCssLogicalBasis HX HZ k LZ`
    (inhabiting `IsCssLogicalBasis` non-vacuously via `vecF2_inj_imp_surj`)! -/
theorem css_logical_basis_of_symplectic_dual {mX mZ rX rZ k n : Nat}
    (HX : MatF2 mX n) (HZ : MatF2 mZ n)
    (BX : MatF2 rX n) (RX : MatF2 n rX) (BZ : MatF2 rZ n)
    (LZ LX : MatF2 k n)
    (hcss : ∀ i j, matMulF2 HX (matTrans HZ) i j = false)
    (hSpX : SpansRowSpace HX BX)
    (hRI : ∀ i j, matMulF2 BX RX i j = idMat rX i j)
    (hBZ : IsRowBasis HZ BZ)
    (hDim : (k + rZ) + rX = n)
    (hKerX : ∀ i : Fin k, InKer HX (LZ i))
    (hKerZ : ∀ j : Fin k, InKer HZ (LX j))
    (hSymp : ∀ i j : Fin k, dotF2 (LZ i) (LX j) = (i == j)) :
    IsCssLogicalBasis HX HZ k LZ := by
  have hIndepMod : ∀ c : VecF2 k, InRowSpace HZ (vecMatMul c LZ) → c = zeroVec := by
    rintro c ⟨cz, hcz⟩
    funext j
    have hdotL : dotF2 (vecMatMul c LZ) (LX j) = c j := by
      rw [dotF2_vecMatMul]
      unfold dotF2 matVecMul
      have heq : (fun i : Fin k => c i && dotF2 (LZ i) (LX j)) =
                 (fun i : Fin k => (i == j) && c i) := by
        funext i
        rw [hSymp i j, Bool.and_comm]
      rw [heq, xorSum_indicator]
    have hdotR : dotF2 (vecMatMul cz HZ) (LX j) = false := by
      rw [dotF2_vecMatMul, hKerZ j]
      unfold dotF2 zeroVec
      simp [xorSum_false]
    rw [← hcz] at hdotL
    rw [← hdotL, hdotR]
    rfl
  let theta : VecF2 ((k + rZ) + rX) → VecF2 n := fun w =>
    let cd := splitLeft w
    let c := splitLeft cd
    let d := splitRight cd
    let y := splitRight w
    vecXor (vecXor (vecMatMul c LZ) (vecMatMul d BZ)) (vecMatMul y (matTrans RX))
  have hker_of_vecMatMul_L : ∀ c : VecF2 k, InKer BX (vecMatMul c LZ) := by
    intro c
    funext i
    unfold matVecMul zeroVec
    rw [dotF2_comm, dotF2_vecMatMul]
    have hzero : ∀ j : Fin k, dotF2 (LZ j) (BX i) = false := by
      intro j
      have hkj : InKer BX (LZ j) := (ker_eq_of_spansRowSpace hSpX (LZ j)).mp (hKerX j)
      rw [dotF2_comm]
      exact congrFun hkj i
    unfold dotF2 matVecMul
    rw [xorSum_congr (g := fun _ => false) (fun j => by simp [hzero j])]
    exact xorSum_false
  have hker_of_vecMatMul_BZ : ∀ d : VecF2 rZ, InKer BX (vecMatMul d BZ) := by
    intro d
    have hinHZ : InRowSpace HZ (vecMatMul d BZ) := (hBZ.2 _).mpr ⟨d, rfl⟩
    have hinHX : InKer HX (vecMatMul d BZ) := (css_rowSpace_hz_subset_ker_hx hcss).1 _ hinHZ
    exact (ker_eq_of_spansRowSpace hSpX _).mp hinHX
  have hinj : ∀ w1 w2, theta w1 = theta w2 → w1 = w2 := by
    intro w1 w2 hEq
    let c := vecXor (splitLeft (splitLeft w1)) (splitLeft (splitLeft w2))
    let d := vecXor (splitRight (splitLeft w1)) (splitRight (splitLeft w2))
    let y := vecXor (splitRight w1) (splitRight w2)
    have hsum0 : vecXor (vecXor (vecMatMul c LZ) (vecMatMul d BZ)) (vecMatMul y (matTrans RX)) = zeroVec := by
      funext col
      have hc := congrFun hEq col
      dsimp only [theta] at hc
      dsimp only [c, d, y]
      rw [vecMatMul_xor, vecMatMul_xor, vecMatMul_xor]
      dsimp only [vecXor, zeroVec] at hc ⊢
      cases h1 : vecMatMul (splitLeft (splitLeft w1)) LZ col <;>
      cases h2 : vecMatMul (splitLeft (splitLeft w2)) LZ col <;>
      cases h3 : vecMatMul (splitRight (splitLeft w1)) BZ col <;>
      cases h4 : vecMatMul (splitRight (splitLeft w2)) BZ col <;>
      cases h5 : vecMatMul (splitRight w1) (matTrans RX) col <;>
      cases h6 : vecMatMul (splitRight w2) (matTrans RX) col <;>
        rw [h1, h2, h3, h4, h5, h6] at hc <;> simp_all
    have hy0 : y = zeroVec := by
      have hBX_app : matVecMul BX (vecXor (vecXor (vecMatMul c LZ) (vecMatMul d BZ)) (vecMatMul y (matTrans RX))) = zeroVec := by
        rw [hsum0, matVecMul_zero]
      rw [matVecMul_xor, matVecMul_xor, hker_of_vecMatMul_L c, hker_of_vecMatMul_BZ d,
          matVecMul_vecMatMul_trans] at hBX_app
      have hBR : matMulF2 BX RX = idMat rX := by funext i j; exact hRI i j
      rw [hBR, matVecMul_id] at hBX_app
      funext i
      have hi := congrFun hBX_app i
      simpa [vecXor, zeroVec] using hi
    have hcd_eq : vecMatMul c LZ = vecMatMul d BZ := by
      rw [hy0, vecMatMul_zero] at hsum0
      funext col
      have hc := congrFun hsum0 col
      dsimp only [vecXor, zeroVec] at hc
      cases hcL : vecMatMul c LZ col <;> cases hdB : vecMatMul d BZ col <;> simp_all
    have hc0 : c = zeroVec := hIndepMod c ((hBZ.2 _).mpr ⟨d, hcd_eq.symm⟩)
    have hd0 : d = zeroVec := by
      apply hBZ.1 d
      rw [← hcd_eq, hc0, vecMatMul_zero]
    funext idx
    by_cases h1 : idx.val < k + rZ
    · by_cases h2 : idx.val < k
      · have hci := congrFun hc0 ⟨idx.val, h2⟩
        dsimp only [c, splitLeft, vecXor, zeroVec] at hci
        cases hw1 : w1 idx <;> cases hw2 : w2 idx <;> simp_all
      · have hdi := congrFun hd0 ⟨idx.val - k, by omega⟩
        dsimp only [d, splitRight, splitLeft, vecXor, zeroVec] at hdi
        have hidx : (⟨k + (idx.val - k), by omega⟩ : Fin ((k + rZ) + rX)) = idx := by
          apply Fin.ext; dsimp only; omega
        rw [hidx] at hdi
        cases hw1 : w1 idx <;> cases hw2 : w2 idx <;> simp_all
    · have hyi := congrFun hy0 ⟨idx.val - (k + rZ), by omega⟩
      dsimp only [y, splitRight, vecXor, zeroVec] at hyi
      have hidx : (⟨(k + rZ) + (idx.val - (k + rZ)), by omega⟩ : Fin ((k + rZ) + rX)) = idx := by
        apply Fin.ext; dsimp only; omega
      rw [hidx] at hyi
      cases hw1 : w1 idx <;> cases hw2 : w2 idx <;> simp_all
  -- Transport `theta` along `hDim : (k + rZ) + rX = n` to apply `vecF2_inj_imp_surj`!
  let castIn : VecF2 n → VecF2 ((k + rZ) + rX) := fun w i => w ⟨i.val, by omega⟩
  let thetaN : VecF2 n → VecF2 n := fun w => theta (castIn w)
  have hinjN : ∀ w1 w2, thetaN w1 = thetaN w2 → w1 = w2 := by
    intro w1 w2 hEq
    have hcEq : castIn w1 = castIn w2 := hinj _ _ hEq
    funext idx
    have hi := congrFun hcEq ⟨idx.val, by omega⟩
    exact hi
  have hsurjN := vecF2_inj_imp_surj thetaN hinjN
  refine ⟨hKerX, hIndepMod, ?_⟩
  intro v hvKer
  rcases hsurjN v with ⟨wN, hwN⟩
  let w := castIn wN
  let c := splitLeft (splitLeft w)
  let d := splitRight (splitLeft w)
  let y := splitRight w
  have hvEq : vecXor (vecXor (vecMatMul c LZ) (vecMatMul d BZ)) (vecMatMul y (matTrans RX)) = v := hwN
  -- Apply `matVecMul BX` to `hvEq`: since `v in ker BX`, `y = 0`!
  have hy0 : y = zeroVec := by
    have hBXv : matVecMul BX v = zeroVec := (ker_eq_of_spansRowSpace hSpX v).mp hvKer
    have hApp : matVecMul BX (vecXor (vecXor (vecMatMul c LZ) (vecMatMul d BZ)) (vecMatMul y (matTrans RX))) = zeroVec := by
      rw [hvEq, hBXv]
    rw [matVecMul_xor, matVecMul_xor, hker_of_vecMatMul_L c, hker_of_vecMatMul_BZ d,
        matVecMul_vecMatMul_trans] at hApp
    have hBR : matMulF2 BX RX = idMat rX := by funext i j; exact hRI i j
    rw [hBR, matVecMul_id] at hApp
    funext i
    have hi := congrFun hApp i
    simpa [vecXor, zeroVec] using hi
  refine ⟨c, vecMatMul d BZ, (hBZ.2 _).mpr ⟨d, rfl⟩, ?_⟩
  rw [← hvEq, hy0, vecMatMul_zero]
  funext col
  dsimp only [vecXor, zeroVec]
  cases vecMatMul c LZ col <;> cases vecMatMul d BZ col <;> rfl

/-! ### 5. Hardware Invariants (Thickness-2 Biplanar, 4-Cycle Closure, Depth-7 AOD)
        & Verified Bitmask-to-MatF2 Bridge for the 3 Novel Flagship Codes -/

structure Shift where
  dx : Nat
  dy : Nat
deriving DecidableEq, Repr

structure BBSpec where
  ell : Nat
  m   : Nat
  a0  : Shift
  a1  : Shift
  a2  : Shift
  b0  : Shift
  b1  : Shift
  b2  : Shift
deriving DecidableEq, Repr

def BBSpec.aList (c : BBSpec) : List Shift := [c.a0, c.a1, c.a2]
def BBSpec.bList (c : BBSpec) : List Shift := [c.b0, c.b1, c.b2]

def shiftPoly {ell m : Nat} (ss : List Shift) : BivPoly ell m :=
  fun ix iy => ss.foldl (fun acc s => acc ^^ ((ix.val == s.dx % ell) && (iy.val == s.dy % m))) false

def polyA (c : BBSpec) : BivPoly c.ell c.m := shiftPoly c.aList
def polyB (c : BBSpec) : BivPoly c.ell c.m := shiftPoly c.bList

def bbHX (c : BBSpec) (hell : 0 < c.ell) (hm : 0 < c.m) : MatF2 (c.ell * c.m) (2 * (c.ell * c.m)) :=
  blockHX (circMat hell hm (polyA c)) (circMat hell hm (polyB c))

def bbHZ (c : BBSpec) (hell : 0 < c.ell) (hm : 0 < c.m) : MatF2 (c.ell * c.m) (2 * (c.ell * c.m)) :=
  blockHZ (circMat hell hm (polyA c)) (circMat hell hm (polyB c))

/-- Thickness-2 Biplanar Layer Partition `E = E_1 ⊔ E_2` (exact degree 3 per layer)
    and circular-ladder 4-cycle closure in `Z_ell x Z_m`. -/
inductive BiplanarLayer where | L1 | L2 deriving DecidableEq, Repr
inductive EdgeTag where | A0 | A1 | A2 | B0 | B1 | B2 deriving DecidableEq, Repr

def layerOf : EdgeTag → BiplanarLayer
  | .A0 | .A1 | .B0 => .L1
  | .A2 | .B1 | .B2 => .L2

def allEdgeTags : List EdgeTag := [.A0, .A1, .A2, .B0, .B1, .B2]

theorem univ_thickness2_biplanar_deg3 :
    (allEdgeTags.filter (fun t => layerOf t == .L1)).length = 3 ∧
    (allEdgeTags.filter (fun t => layerOf t == .L2)).length = 3 ∧
    (∀ t, layerOf t = .L1 ∨ layerOf t = .L2) ∧
    (∀ t, ¬ (layerOf t = .L1 ∧ layerOf t = .L2)) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro t; cases t <;> simp [layerOf]
  · intro t h; cases t <;> simp [layerOf] at h

theorem univ_circular_ladder_4cycle_closure (ell m : Nat) (hell : 0 < ell) (hm : 0 < m)
    (gx gy ax ay bx by_ : Nat) :
    subModNat ell ((gx + ax) % ell + bx) ax = (gx + bx) % ell ∧
    subModNat m ((gy + ay) % m + by_) ay = (gy + by_) % m := by
  have h1D : ∀ L g a b : Nat, 0 < L → subModNat L ((g + a) % L + b) a = (g + b) % L := by
    intro L g a b hL
    unfold subModNat
    have hlt : a % L < L := Nat.mod_lt a hL
    have hre : (g + a) % L + b + L - a % L = ((g + a) % L + b) + (L - a % L) := by omega
    rw [hre]
    calc
      ((g + a) % L + b + (L - a % L)) % L
          = ((g + a + b) + (L - a % L)) % L := by
              have h1 := Nat.add_mod ((g + a) % L + b) (L - a % L) L
              have h2 := Nat.add_mod (g + a + b) (L - a % L) L
              have h3 : ((g + a) % L + b) % L = (g + a + b) % L := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [h1, h2, h3]
      _   = (g + b + (a + (L - a % L))) % L := by congr 1; omega
      _   = (g + b + L * (a / L + 1)) % L := by
              have hd := Nat.div_add_mod a L
              have hm1 : L * (a / L + 1) = L * (a / L) + L := by rw [Nat.mul_add, Nat.mul_one]
              congr 1; omega
      _   = (g + b) % L := Nat.add_mul_mod_self_left _ _ _
  exact ⟨h1D ell gx ax bx hell, h1D m gy ay by_ hm⟩

/-- Sparse support & bitmask representation of `H_X` and `H_Z` rows for a `BBSpec`. -/
def hxRowSupp (c : BBSpec) (r : Nat) : List Nat :=
  let ix := r / c.m
  let iy := r % c.m
  let lm := c.ell * c.m
  let lCols := c.aList.map fun s => ((ix + s.dx) % c.ell) * c.m + ((iy + s.dy) % c.m)
  let rCols := c.bList.map fun s => lm + ((ix + s.dx) % c.ell) * c.m + ((iy + s.dy) % c.m)
  lCols ++ rCols

def hzRowSupp (c : BBSpec) (r : Nat) : List Nat :=
  let ix := r / c.m
  let iy := r % c.m
  let lm := c.ell * c.m
  let lCols := c.bList.map fun s => (subModNat c.ell ix s.dx) * c.m + (subModNat c.m iy s.dy)
  let rCols := c.aList.map fun s => lm + (subModNat c.ell ix s.dx) * c.m + (subModNat c.m iy s.dy)
  lCols ++ rCols

def suppToMask (supp : List Nat) : Nat :=
  supp.foldl (fun acc col => acc ^^^ (1 <<< col)) 0

def vecOfMask (n : Nat) (mask : Nat) : VecF2 n :=
  fun col => mask.testBit col.val

def vecOfSupp (n : Nat) (supp : List Nat) : VecF2 n :=
  vecOfMask n (suppToMask supp)

def matOfMasks (m n : Nat) (masks : List Nat) : MatF2 m n :=
  fun i col => (masks.getD i.val 0).testBit col.val

/-- Exact bit-level equivalence between `suppToMask` XOR folding and `Fin` matrix-entry XORs. -/
theorem testBit_foldl_xor {α : Type} (xs : List α) (f : α → Nat) (init j : Nat) :
    (xs.foldl (fun acc a => acc ^^^ f a) init).testBit j =
    xs.foldl (fun acc a => acc ^^ (f a).testBit j) (init.testBit j) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.foldl]
      rw [ih, Nat.testBit_xor]

theorem testBit_one_shiftLeft (col j : Nat) :
    (1 <<< col).testBit j = (j == col) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : col ≤ j
  · have hge : decide (j ≥ col) = true := decide_eq_true hle
    simp only [hge, Bool.true_and]
    by_cases heq : j = col
    · subst heq; simp
    · have hne : (j == col) = false := beq_false_of_ne heq
      rw [hne]
      cases hsub : j - col with
      | zero => omega
      | succ k => simp [Nat.testBit_succ]
  · have hge : decide (j ≥ col) = false := decide_eq_false hle
    have hne : (j == col) = false := beq_false_of_ne (by omega)
    simp [hge, hne]

theorem testBit_suppToMask (supp : List Nat) (j : Nat) :
    (suppToMask supp).testBit j =
    supp.foldl (fun acc col => acc ^^ (j == col)) false := by
  unfold suppToMask
  rw [testBit_foldl_xor]
  simp only [Nat.zero_testBit]
  have hgen : ∀ (xs : List Nat) (init : Bool),
      xs.foldl (fun acc col => acc ^^ (1 <<< col).testBit j) init =
      xs.foldl (fun acc col => acc ^^ (j == col)) init := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons x rest ih =>
        intro init
        simp only [List.foldl, testBit_one_shiftLeft]
  exact hgen supp false

/-- **Bridge Lemma 1**: For any `BBSpec` `c`, `vecOfSupp (2*ell*m) (hxRowSupp c r)` equals
    row `r` of the typed matrix `bbHX c` (and `hzRowSupp c r` equals row `r` of `bbHZ c`)! -/
theorem shiftPoly_eq_foldl_row {ell m : Nat} (hell : 0 < ell) (hm : 0 < m)
    (ss : List Shift) (rx ry cx cy : Nat) (hrx : rx < ell) (hry : ry < m) (hcx : cx < ell) (hcy : cy < m) :
    shiftPoly (ell := ell) (m := m) ss ⟨subModNat ell cx rx, Nat.mod_lt _ hell⟩ ⟨subModNat m cy ry, Nat.mod_lt _ hm⟩ =
    (ss.map (fun s => ((rx + s.dx) % ell) * m + ((ry + s.dy) % m))).foldl
      (fun acc col => acc ^^ (cx * m + cy == col)) false := by
  unfold shiftPoly
  have hEqShift : ∀ s : Shift,
      ((subModNat ell cx rx == s.dx % ell) && (subModNat m cy ry == s.dy % m)) =
      (cx * m + cy == ((rx + s.dx) % ell) * m + ((ry + s.dy) % m)) := by
    intro s
    have h1D : ∀ L a b d : Nat, 0 < L → a < L → b < L →
        (subModNat L b a = d % L ↔ b = (a + d) % L) := by
      intro L a b d hL ha hb
      unfold subModNat
      have ham : a % L = a := Nat.mod_eq_of_lt ha
      rw [ham]
      have hdm : d % L < L := Nat.mod_lt d hL
      constructor
      · intro heq
        have hadd : ((b + L - a) % L + a) % L = (d % L + a) % L := by rw [heq]
        have hLside : ((b + L - a) % L + a) % L = b := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : b + L - a + a = b + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
        have hRside : (d % L + a) % L = (a + d) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
        omega
      · intro heq
        rw [heq]
        have hadd : ((a + d) % L + L - a) % L = d % L := by
          have h1 : (a + d) % L = (a + d % L) % L := by
            have hA := Nat.add_mod a d L
            have hB := Nat.add_mod a (d % L) L
            rw [Nat.mod_mod] at hB
            rw [hA, hB]
          rw [h1]
          by_cases hsum : a + d % L < L
          · rw [Nat.mod_eq_of_lt hsum]
            have : a + d % L + L - a = d % L + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hdm]
          · have hsub : (a + d % L) % L = a + d % L - L := by
              have heq2 : a + d % L = (a + d % L - L) + L := by omega
              calc (a + d % L) % L = ((a + d % L - L) + L) % L := by rw [← heq2]
                _ = (a + d % L - L) % L := Nat.add_mod_right _ _
                _ = a + d % L - L := Nat.mod_eq_of_lt (by omega)
            rw [hsub]
            have : a + d % L - L + L - a = d % L := by omega
            rw [this, Nat.mod_eq_of_lt hdm]
        exact hadd
    have hx := h1D ell rx cx s.dx hell hrx hcx
    have hy := h1D m ry cy s.dy hm hry hcy
    have hpair : (cx * m + cy = ((rx + s.dx) % ell) * m + ((ry + s.dy) % m)) ↔
        (cx = (rx + s.dx) % ell ∧ cy = (ry + s.dy) % m) := by
      constructor
      · intro h
        have hq1 : (cx * m + cy) / m = cx := by
          rw [Nat.mul_comm cx m, Nat.mul_add_div hm, Nat.div_eq_of_lt hcy, Nat.add_zero]
        have hq2 : (((rx + s.dx) % ell) * m + ((ry + s.dy) % m)) / m = (rx + s.dx) % ell := by
          rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm), Nat.add_zero]
        have hr1 : (cx * m + cy) % m = cy := by
          rw [Nat.mul_comm cx m, Nat.mul_add_mod, Nat.mod_eq_of_lt hcy]
        have hr2 : (((rx + s.dx) % ell) * m + ((ry + s.dy) % m)) % m = (ry + s.dy) % m := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hm)]
        exact ⟨by rw [← hq1, ← hq2, h], by rw [← hr1, ← hr2, h]⟩
      · rintro ⟨hx', hy'⟩; rw [hx', hy']
    cases hL : ((subModNat ell cx rx == s.dx % ell) && (subModNat m cy ry == s.dy % m))
    · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hL
      symm
      apply beq_false_of_ne
      intro heq
      have ⟨hcx', hcy'⟩ := hpair.mp heq
      rcases hL with h1 | h2
      · exact h1 (hx.mpr hcx')
      · exact h2 (hy.mpr hcy')
    · simp only [Bool.and_eq_true, beq_iff_eq] at hL
      symm
      exact beq_iff_eq.mpr (hpair.mpr ⟨hx.mp hL.1, hy.mp hL.2⟩)
  have hgen : ∀ (xs : List Shift) (init : Bool),
      xs.foldl (fun acc s => acc ^^ ((subModNat ell cx rx == s.dx % ell) && (subModNat m cy ry == s.dy % m))) init =
      (xs.map (fun s => ((rx + s.dx) % ell) * m + ((ry + s.dy) % m))).foldl
        (fun acc col => acc ^^ (cx * m + cy == col)) init := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons s rest ih =>
        intro init
        simp only [List.map, List.foldl, hEqShift s]
        exact ih _
  exact hgen ss false

theorem foldl_xor_false_if_ne (xs : List Nat) (j : Nat) (hne : ∀ x ∈ xs, j ≠ x) (init : Bool) :
    xs.foldl (fun acc col => acc ^^ (j == col)) init = init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.foldl]
      have h1 : (j == x) = false := beq_false_of_ne (hne x (by simp))
      rw [h1, Bool.xor_false]
      exact ih (fun y hy => hne y (by simp [hy])) init

theorem bbHX_eq_vecOfSupp (c : BBSpec) (hell : 0 < c.ell) (hm : 0 < c.m)
    (r : Fin (c.ell * c.m)) (col : Fin (2 * (c.ell * c.m))) :
    bbHX c hell hm r col = vecOfSupp (2 * (c.ell * c.m)) (hxRowSupp c r.val) col := by
  unfold bbHX blockHX circMat polyA polyB vecOfSupp vecOfMask hxRowSupp
  rw [testBit_suppToMask, List.foldl_append]
  have hrx : r.val / c.m < c.ell := div_lt_left r.isLt
  have hry : r.val % c.m < c.m := Nat.mod_lt _ hm
  split
  · next hlt =>
      have hcx : col.val / c.m < c.ell := div_lt_left hlt
      have hcy : col.val % c.m < c.m := Nat.mod_lt _ hm
      have hcol_dm : (col.val / c.m) * c.m + (col.val % c.m) = col.val := by
        have hdm := Nat.div_add_mod col.val c.m; rw [Nat.mul_comm] at hdm; exact hdm
      have hL := shiftPoly_eq_foldl_row hell hm c.aList (r.val / c.m) (r.val % c.m)
        (col.val / c.m) (col.val % c.m) hrx hry hcx hcy
      rw [hcol_dm] at hL
      rw [hL]
      symm
      apply foldl_xor_false_if_ne
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨s, _, rfl⟩
      omega
  · next hge =>
      have hlt' : col.val - c.ell * c.m < c.ell * c.m := by omega
      have hcx : (col.val - c.ell * c.m) / c.m < c.ell := div_lt_left hlt'
      have hcy : (col.val - c.ell * c.m) % c.m < c.m := Nat.mod_lt _ hm
      have hcol_dm : ((col.val - c.ell * c.m) / c.m) * c.m + ((col.val - c.ell * c.m) % c.m) = col.val - c.ell * c.m := by
        have hdm := Nat.div_add_mod (col.val - c.ell * c.m) c.m; rw [Nat.mul_comm] at hdm; exact hdm
      have hLeftZero : (c.aList.map fun s => ((r.val / c.m + s.dx) % c.ell) * c.m + ((r.val % c.m + s.dy) % c.m)).foldl
          (fun acc col_ => acc ^^ (col.val == col_)) false = false := by
        apply foldl_xor_false_if_ne
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨s, _, rfl⟩
        have h1 : ((r.val / c.m + s.dx) % c.ell) < c.ell := Nat.mod_lt _ hell
        have h2 : ((r.val % c.m + s.dy) % c.m) < c.m := Nat.mod_lt _ hm
        have h3 : (((r.val / c.m + s.dx) % c.ell) + 1) * c.m ≤ c.ell * c.m := Nat.mul_le_mul_right c.m (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h3
        omega
      rw [hLeftZero]
      have hR := shiftPoly_eq_foldl_row hell hm c.bList (r.val / c.m) (r.val % c.m)
        ((col.val - c.ell * c.m) / c.m) ((col.val - c.ell * c.m) % c.m) hrx hry hcx hcy
      rw [hcol_dm] at hR
      rw [hR]
      -- Match shifted right-block indices `lm + q == col.val` vs `q == col.val - lm`
      have hShift : ∀ (xs : List Shift) (init : Bool),
          (xs.map (fun s => ((r.val / c.m + s.dx) % c.ell) * c.m + ((r.val % c.m + s.dy) % c.m))).foldl
            (fun acc q => acc ^^ (col.val - c.ell * c.m == q)) init =
          (xs.map (fun s => c.ell * c.m + ((r.val / c.m + s.dx) % c.ell) * c.m + ((r.val % c.m + s.dy) % c.m))).foldl
            (fun acc q => acc ^^ (col.val == q)) init := by
        intro xs
        induction xs with
        | nil => intro init; rfl
        | cons s rest ih =>
            intro init
            simp only [List.map, List.foldl]
            have hbeq : (col.val - c.ell * c.m == ((r.val / c.m + s.dx) % c.ell) * c.m + ((r.val % c.m + s.dy) % c.m)) =
                (col.val == c.ell * c.m + ((r.val / c.m + s.dx) % c.ell) * c.m + ((r.val % c.m + s.dy) % c.m)) := by
              by_cases h : col.val - c.ell * c.m = ((r.val / c.m + s.dx) % c.ell) * c.m + ((r.val % c.m + s.dy) % c.m)
              · have h' : col.val = c.ell * c.m + ((r.val / c.m + s.dx) % c.ell) * c.m + ((r.val % c.m + s.dy) % c.m) := by omega
                rw [beq_iff_eq.mpr h, beq_iff_eq.mpr h']
              · have h' : col.val ≠ c.ell * c.m + ((r.val / c.m + s.dx) % c.ell) * c.m + ((r.val % c.m + s.dy) % c.m) := by omega
                rw [beq_false_of_ne h, beq_false_of_ne h']
            rw [hbeq]
            exact ih _
      exact hShift c.bList false

/-- **Bridge Lemma 2**: Dot product with `vecOfSupp n supp` equals folding XOR over `supp`
    (for any `supp` with all elements `< n` — works even WITHOUT distinctness because repeated
    elements cancel mod 2 on both sides!). -/
theorem dotF2_vecOfSupp {n : Nat} (supp : List Nat) (hbnd : ∀ col ∈ supp, col < n) (v : VecF2 n) :
    dotF2 (vecOfSupp n supp) v =
    supp.foldl (fun acc col => acc ^^ (if h : col < n then v ⟨col, h⟩ else false)) false := by
  have hgen : ∀ (xs : List Nat) (init : Nat),
      (∀ col ∈ xs, col < n) →
      dotF2 (vecOfMask n (xs.foldl (fun acc col => acc ^^^ (1 <<< col)) init)) v =
      xs.foldl (fun acc col => acc ^^ (if h : col < n then v ⟨col, h⟩ else false))
        (dotF2 (vecOfMask n init) v) := by
    intro xs
    induction xs with
    | nil => intro init _; rfl
    | cons x rest ih =>
        intro init hxs
        simp only [List.foldl]
        rw [ih (init ^^^ (1 <<< x)) (fun c hc => hxs c (by simp [hc]))]
        have hx : x < n := hxs x (by simp)
        have hstep : dotF2 (vecOfMask n (init ^^^ (1 <<< x))) v =
            ((dotF2 (vecOfMask n init) v) ^^ (if h : x < n then v ⟨x, h⟩ else false)) := by
          have hvec : vecOfMask n (init ^^^ (1 <<< x)) =
              vecXor (vecOfMask n init) (vecOfMask n (1 <<< x)) := by
            funext col
            unfold vecOfMask vecXor
            rw [Nat.testBit_xor]
          rw [hvec, dotF2_xor_left]
          congr 1
          unfold dotF2 vecOfMask
          have htb : (fun col : Fin n => (1 <<< x).testBit col.val && v col) =
              (fun col : Fin n => (col == ⟨x, hx⟩) && v col) := by
            funext col
            rw [testBit_one_shiftLeft]
            have hbeq : (col.val == x) = (col == ⟨x, hx⟩) := by
              cases col; simp [BEq.beq]
            rw [hbeq]
          rw [htb, xorSum_indicator]
          simp [hx]
        rw [hstep]
  have h0 : dotF2 (vecOfMask n 0) v = false := by
    unfold dotF2 vecOfMask
    simp [Nat.zero_testBit, xorSum_false]
  unfold vecOfSupp suppToMask
  rw [hgen supp 0 hbnd, h0]

/-- **Farkas / Linear Duality Over F_2**:
    If `conjX in ker(H_Z)` and `dotF2 wit conjX = true`, then **`wit notin rowSpace(H_Z)`**! -/
theorem not_inRowSpace_of_dual_witness {m n : Nat} (HZ : MatF2 m n) (wit conjX : VecF2 n)
    (hKer : InKer HZ conjX) (hDot : dotF2 wit conjX = true) :
    ¬ InRowSpace HZ wit := by
  rintro ⟨c, rfl⟩
  rw [dotF2_vecMatMul, hKer] at hDot
  unfold dotF2 zeroVec at hDot
  simp [xorSum_false] at hDot

/-- Executable rank & non-trivial logical certificate checker (bridged semantically below!). -/
def checkRightInvGo (c : BBSpec) (rRows : List Nat) (i : Nat) : List Nat → Bool
  | [] => true
  | rowIdx :: rest =>
      let supp := hxRowSupp c rowIdx
      let acc := supp.foldl (fun a col => a ^^^ rRows.getD col 0) 0
      (acc == (1 <<< i)) && checkRightInvGo c rRows (i + 1) rest

def checkDepRows (c : BBSpec) (bRows : List Nat) (deps : List (Nat × Nat)) : Bool :=
  deps.all fun (depRow, mask) =>
    let bMasks := bRows.map (fun r => suppToMask (hxRowSupp c r))
    let combined := (List.range bRows.length).foldl (fun acc j =>
      if mask.testBit j then acc ^^^ bMasks.getD j 0 else acc) 0
    combined == suppToMask (hxRowSupp c depRow)

def checkAllRowsCovered (lm : Nat) (bRows : List Nat) (deps : List (Nat × Nat)) : Bool :=
  (List.range lm).all fun r => bRows.contains r || deps.any (fun p => p.1 == r)

def checkAllInKerHX (c : BBSpec) (wit : List Nat) : Bool :=
  let wMask := suppToMask wit
  (List.range (c.ell * c.m)).all fun r =>
    let supp := hxRowSupp c r
    let parity := supp.foldl (fun acc col => acc ^^ wMask.testBit col) false
    !parity

def checkAllInKerHZ (c : BBSpec) (conjX : List Nat) : Bool :=
  let uMask := suppToMask conjX
  (List.range (c.ell * c.m)).all fun r =>
    let supp := hzRowSupp c r
    let parity := supp.foldl (fun acc col => acc ^^ uMask.testBit col) false
    !parity

def checkDotOdd (wit conjX : List Nat) : Bool :=
  let uMask := suppToMask conjX
  wit.foldl (fun acc col => acc ^^ uMask.testBit col) false

def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

def checkSuppBounds (n : Nat) (xs : List Nat) : Bool :=
  xs.all (fun x => decide (x < n))

theorem hxRowSupp_lt (c : BBSpec) (hell : 0 < c.ell) (hm : 0 < c.m) (r : Nat) :
    ∀ col ∈ hxRowSupp c r, col < 2 * (c.ell * c.m) := by
  intro col hmem
  unfold hxRowSupp at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hL | hR
  · rw [List.mem_map] at hL
    rcases hL with ⟨s, _, rfl⟩
    have h1 : (r / c.m + s.dx) % c.ell < c.ell := Nat.mod_lt _ hell
    have h2 : (r % c.m + s.dy) % c.m < c.m := Nat.mod_lt _ hm
    have h3 : (((r / c.m + s.dx) % c.ell) + 1) * c.m ≤ c.ell * c.m := Nat.mul_le_mul_right c.m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega
  · rw [List.mem_map] at hR
    rcases hR with ⟨s, _, rfl⟩
    have h1 : (r / c.m + s.dx) % c.ell < c.ell := Nat.mod_lt _ hell
    have h2 : (r % c.m + s.dy) % c.m < c.m := Nat.mod_lt _ hm
    have h3 : (((r / c.m + s.dx) % c.ell) + 1) * c.m ≤ c.ell * c.m := Nat.mul_le_mul_right c.m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega

theorem hzRowSupp_lt (c : BBSpec) (hell : 0 < c.ell) (hm : 0 < c.m) (r : Nat) :
    ∀ col ∈ hzRowSupp c r, col < 2 * (c.ell * c.m) := by
  intro col hmem
  unfold hzRowSupp at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hL | hR
  · rw [List.mem_map] at hL
    rcases hL with ⟨s, _, rfl⟩
    have h1 : subModNat c.ell (r / c.m) s.dx < c.ell := Nat.mod_lt _ hell
    have h2 : subModNat c.m (r % c.m) s.dy < c.m := Nat.mod_lt _ hm
    have h3 : (subModNat c.ell (r / c.m) s.dx + 1) * c.m ≤ c.ell * c.m := Nat.mul_le_mul_right c.m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega
  · rw [List.mem_map] at hR
    rcases hR with ⟨s, _, rfl⟩
    have h1 : subModNat c.ell (r / c.m) s.dx < c.ell := Nat.mod_lt _ hell
    have h2 : subModNat c.m (r % c.m) s.dy < c.m := Nat.mod_lt _ hm
    have h3 : (subModNat c.ell (r / c.m) s.dx + 1) * c.m ≤ c.ell * c.m := Nat.mul_le_mul_right c.m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega

/-- **Bridge Lemma 3**: `bbHZ c` row `r` equals `vecOfSupp (2*ell*m) (hzRowSupp c r)`! -/
theorem bbHZ_eq_vecOfSupp (c : BBSpec) (hell : 0 < c.ell) (hm : 0 < c.m)
    (r : Fin (c.ell * c.m)) (col : Fin (2 * (c.ell * c.m))) :
    bbHZ c hell hm r col = vecOfSupp (2 * (c.ell * c.m)) (hzRowSupp c r.val) col := by
  unfold bbHZ blockHZ matTrans circMat polyA polyB vecOfSupp vecOfMask hzRowSupp
  rw [testBit_suppToMask, List.foldl_append]
  have hrx : r.val / c.m < c.ell := div_lt_left r.isLt
  have hry : r.val % c.m < c.m := Nat.mod_lt _ hm
  have hMatchSub : ∀ (ss : List Shift) (cx cy : Nat), cx < c.ell → cy < c.m →
      shiftPoly (ell := c.ell) (m := c.m) ss
        ⟨subModNat c.ell (r.val / c.m) cx, Nat.mod_lt _ hell⟩
        ⟨subModNat c.m (r.val % c.m) cy, Nat.mod_lt _ hm⟩ =
      (ss.map (fun s => (subModNat c.ell (r.val / c.m) s.dx) * c.m + (subModNat c.m (r.val % c.m) s.dy))).foldl
        (fun acc q => acc ^^ (cx * c.m + cy == q)) false := by
    intro ss cx cy hcx hcy
    unfold shiftPoly
    have hEqS : ∀ s : Shift,
        ((subModNat c.ell (r.val / c.m) cx == s.dx % c.ell) &&
         (subModNat c.m (r.val % c.m) cy == s.dy % c.m)) =
        (cx * c.m + cy == subModNat c.ell (r.val / c.m) s.dx * c.m + subModNat c.m (r.val % c.m) s.dy) := by
      intro s
      have h1D : ∀ L a b d : Nat, 0 < L → a < L → b < L →
          (subModNat L a b = d % L ↔ b = subModNat L a d) := by
        intro L a b d hL ha hb
        unfold subModNat
        have hbm : b % L = b := Nat.mod_eq_of_lt hb
        have hdm : d % L < L := Nat.mod_lt d hL
        rw [hbm]
        constructor
        · intro heq
          by_cases hba : b ≤ a
          · have h1 : (a + L - b) % L = a - b := by
              have : a + L - b = (a - b) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1] at heq
            have : a + L - d % L = b + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
          · have h1 : (a + L - b) % L = a + L - b := Nat.mod_eq_of_lt (by omega)
            rw [h1] at heq
            have : a + L - d % L = b := by omega
            rw [this, Nat.mod_eq_of_lt hb]
        · intro heq
          rw [heq]
          by_cases hda : d % L ≤ a
          · have h1 : (a + L - d % L) % L = a - d % L := by
              have : a + L - d % L = (a - d % L) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have : a + L - (a - d % L) = d % L + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hdm]
          · have h1 : (a + L - d % L) % L = a + L - d % L := Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have : a + L - (a + L - d % L) = d % L := by omega
            rw [this, Nat.mod_eq_of_lt hdm]
      have hx := h1D c.ell (r.val / c.m) cx s.dx hell hrx hcx
      have hy := h1D c.m (r.val % c.m) cy s.dy hm hry hcy
      have hpair : (cx * c.m + cy = subModNat c.ell (r.val / c.m) s.dx * c.m + subModNat c.m (r.val % c.m) s.dy) ↔
          (cx = subModNat c.ell (r.val / c.m) s.dx ∧ cy = subModNat c.m (r.val % c.m) s.dy) := by
        constructor
        · intro h
          have hq1 : (cx * c.m + cy) / c.m = cx := by
            rw [Nat.mul_comm cx c.m, Nat.mul_add_div hm, Nat.div_eq_of_lt hcy, Nat.add_zero]
          have hsm_lt : subModNat c.m (r.val % c.m) s.dy < c.m := Nat.mod_lt _ hm
          have hq2 : (subModNat c.ell (r.val / c.m) s.dx * c.m + subModNat c.m (r.val % c.m) s.dy) / c.m =
              subModNat c.ell (r.val / c.m) s.dx := by
            rw [Nat.mul_comm (subModNat c.ell (r.val / c.m) s.dx) c.m, Nat.mul_add_div hm, Nat.div_eq_of_lt hsm_lt, Nat.add_zero]
          have hr1 : (cx * c.m + cy) % c.m = cy := by
            rw [Nat.mul_comm cx c.m, Nat.mul_add_mod, Nat.mod_eq_of_lt hcy]
          have hr2 : (subModNat c.ell (r.val / c.m) s.dx * c.m + subModNat c.m (r.val % c.m) s.dy) % c.m =
              subModNat c.m (r.val % c.m) s.dy := by
            rw [Nat.mul_comm (subModNat c.ell (r.val / c.m) s.dx) c.m, Nat.mul_add_mod, Nat.mod_eq_of_lt hsm_lt]
          exact ⟨by rw [← hq1, ← hq2, h], by rw [← hr1, ← hr2, h]⟩
        · rintro ⟨hx', hy'⟩; rw [hx', hy']
      cases hL : ((subModNat c.ell (r.val / c.m) cx == s.dx % c.ell) &&
                  (subModNat c.m (r.val % c.m) cy == s.dy % c.m))
      · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hL
        symm
        apply beq_false_of_ne
        intro heq
        have ⟨hcx', hcy'⟩ := hpair.mp heq
        rcases hL with h1 | h2
        · exact h1 (hx.mpr hcx')
        · exact h2 (hy.mpr hcy')
      · simp only [Bool.and_eq_true, beq_iff_eq] at hL
        symm
        exact beq_iff_eq.mpr (hpair.mpr ⟨hx.mp hL.1, hy.mp hL.2⟩)
    have hgen : ∀ (xs : List Shift) (init : Bool),
        xs.foldl (fun acc s => acc ^^ ((subModNat c.ell (r.val / c.m) cx == s.dx % c.ell) &&
          (subModNat c.m (r.val % c.m) cy == s.dy % c.m))) init =
        (xs.map (fun s => subModNat c.ell (r.val / c.m) s.dx * c.m + subModNat c.m (r.val % c.m) s.dy)).foldl
          (fun acc q => acc ^^ (cx * c.m + cy == q)) init := by
      intro xs
      induction xs with
      | nil => intro init; rfl
      | cons s rest ih =>
          intro init
          simp only [List.map, List.foldl, hEqS s]
          exact ih _
    exact hgen ss false
  split
  · next hlt =>
      have hcx : col.val / c.m < c.ell := div_lt_left hlt
      have hcy : col.val % c.m < c.m := Nat.mod_lt _ hm
      have hcol_dm : (col.val / c.m) * c.m + (col.val % c.m) = col.val := by
        have hdm := Nat.div_add_mod col.val c.m; rw [Nat.mul_comm] at hdm; exact hdm
      have hL := hMatchSub c.bList (col.val / c.m) (col.val % c.m) hcx hcy
      rw [hcol_dm] at hL
      rw [hL]
      symm
      apply foldl_xor_false_if_ne
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨s, _, rfl⟩
      omega
  · next hge =>
      have hlt' : col.val - c.ell * c.m < c.ell * c.m := by omega
      have hcx : (col.val - c.ell * c.m) / c.m < c.ell := div_lt_left hlt'
      have hcy : (col.val - c.ell * c.m) % c.m < c.m := Nat.mod_lt _ hm
      have hcol_dm : ((col.val - c.ell * c.m) / c.m) * c.m + ((col.val - c.ell * c.m) % c.m) = col.val - c.ell * c.m := by
        have hdm := Nat.div_add_mod (col.val - c.ell * c.m) c.m; rw [Nat.mul_comm] at hdm; exact hdm
      have hLeftZero : (c.bList.map fun s => subModNat c.ell (r.val / c.m) s.dx * c.m + subModNat c.m (r.val % c.m) s.dy).foldl
          (fun acc q => acc ^^ (col.val == q)) false = false := by
        apply foldl_xor_false_if_ne
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨s, _, rfl⟩
        have h1 : subModNat c.ell (r.val / c.m) s.dx < c.ell := Nat.mod_lt _ hell
        have h2 : subModNat c.m (r.val % c.m) s.dy < c.m := Nat.mod_lt _ hm
        have h3 : (subModNat c.ell (r.val / c.m) s.dx + 1) * c.m ≤ c.ell * c.m := Nat.mul_le_mul_right c.m (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h3
        omega
      rw [hLeftZero]
      have hR := hMatchSub c.aList ((col.val - c.ell * c.m) / c.m) ((col.val - c.ell * c.m) % c.m) hcx hcy
      rw [hcol_dm] at hR
      rw [hR]
      have hShift : ∀ (xs : List Shift) (init : Bool),
          (xs.map (fun s => subModNat c.ell (r.val / c.m) s.dx * c.m + subModNat c.m (r.val % c.m) s.dy)).foldl
            (fun acc q => acc ^^ (col.val - c.ell * c.m == q)) init =
          (xs.map (fun s => c.ell * c.m + subModNat c.ell (r.val / c.m) s.dx * c.m + subModNat c.m (r.val % c.m) s.dy)).foldl
            (fun acc q => acc ^^ (col.val == q)) init := by
        intro xs
        induction xs with
        | nil => intro init; rfl
        | cons s rest ih =>
            intro init
            simp only [List.map, List.foldl]
            have hbeq : (col.val - c.ell * c.m == subModNat c.ell (r.val / c.m) s.dx * c.m + subModNat c.m (r.val % c.m) s.dy) =
                (col.val == c.ell * c.m + subModNat c.ell (r.val / c.m) s.dx * c.m + subModNat c.m (r.val % c.m) s.dy) := by
              by_cases h : col.val - c.ell * c.m = subModNat c.ell (r.val / c.m) s.dx * c.m + subModNat c.m (r.val % c.m) s.dy
              · have h' : col.val = c.ell * c.m + subModNat c.ell (r.val / c.m) s.dx * c.m + subModNat c.m (r.val % c.m) s.dy := by omega
                rw [beq_iff_eq.mpr h, beq_iff_eq.mpr h']
              · have h' : col.val ≠ c.ell * c.m + subModNat c.ell (r.val / c.m) s.dx * c.m + subModNat c.m (r.val % c.m) s.dy := by omega
                rw [beq_false_of_ne h, beq_false_of_ne h']
            rw [hbeq]
            exact ih _
      exact hShift c.aList false

/-- **Soundness of Executable Rank Certificate (`cert_implies_hx_rowBasis`)**:
    Converts the compact kernel-checked `(bRows, deps, rRows)` certificate into a full
    semantic proof of `IsRowBasis (bbHX c) BX` together with an explicit right-inverse `RX`! -/
theorem cert_implies_hx_rowBasis (c : BBSpec) (hell : 0 < c.ell) (hm : 0 < c.m)
    (bRows : List Nat) (deps : List (Nat × Nat)) (rRows : List Nat)
    (hBnd : checkSuppBounds (c.ell * c.m) bRows = true)
    (hRI : checkRightInvGo c rRows 0 bRows = true)
    (hDeps : checkDepRows c bRows deps = true)
    (hCov : checkAllRowsCovered (c.ell * c.m) bRows deps = true) :
    let BX : MatF2 bRows.length (2 * (c.ell * c.m)) :=
      fun i col => vecOfSupp (2 * (c.ell * c.m)) (hxRowSupp c (bRows.getD i.val 0)) col
    let RX : MatF2 (2 * (c.ell * c.m)) bRows.length :=
      fun col j => (rRows.getD col.val 0).testBit j.val
    IsRowBasis (bbHX c hell hm) BX ∧
    (∀ i j, matMulF2 BX RX i j = idMat bRows.length i j) := by
  let n := 2 * (c.ell * c.m)
  let BX : MatF2 bRows.length n := fun i col => vecOfSupp n (hxRowSupp c (bRows.getD i.val 0)) col
  let RX : MatF2 n bRows.length := fun col j => (rRows.getD col.val 0).testBit j.val
  have hRI_entry : ∀ i j : Fin bRows.length, matMulF2 BX RX i j = idMat bRows.length i j := by
    -- Prove from `checkRightInvGo c rRows 0 bRows = true` by induction on `bRows`!
    have hGo : ∀ (xs : List Nat) (start : Nat),
        checkRightInvGo c rRows start xs = true →
        ∀ k (hk : k < xs.length),
          (hxRowSupp c (xs.getD k 0)).foldl (fun a col => a ^^^ rRows.getD col 0) 0 = 1 <<< (start + k) := by
      intro xs
      induction xs with
      | nil => intro start _ k hk; simp at hk
      | cons r0 rest ih =>
          intro start hchk k hk
          simp only [checkRightInvGo, Bool.and_eq_true, beq_iff_eq] at hchk
          cases k with
          | zero => simpa [Nat.add_zero] using hchk.1
          | succ k' =>
              have hlt : k' < rest.length := by simp at hk; omega
              have hrec := ih (start + 1) hchk.2 k' hlt
              have hidx : (r0 :: rest).getD (k' + 1) 0 = rest.getD k' 0 := rfl
              rw [hidx, hrec]
              congr 1; omega
    intro i j
    have hmask := hGo bRows 0 hRI i.val i.isLt
    simp only [Nat.zero_add] at hmask
    have hdot : matMulF2 BX RX i j =
        ((hxRowSupp c (bRows.getD i.val 0)).foldl (fun a col => a ^^^ rRows.getD col 0) 0).testBit j.val := by
      unfold matMulF2
      change dotF2 (vecOfSupp n (hxRowSupp c (bRows.getD i.val 0))) (fun col => RX col j) = _
      rw [dotF2_vecOfSupp _ (hxRowSupp_lt c hell hm _), testBit_foldl_xor]
      simp only [Nat.zero_testBit]
      have hgen : ∀ (cols : List Nat) (init : Bool), (∀ col ∈ cols, col < n) →
          cols.foldl (fun acc col => acc ^^ (if h : col < n then RX ⟨col, h⟩ j else false)) init =
          cols.foldl (fun acc col => acc ^^ (rRows.getD col 0).testBit j.val) init := by
        intro cols
        induction cols with
        | nil => intro init _; rfl
        | cons x rest ih =>
            intro init hlt
            have hx : x < n := hlt x (by simp)
            simp only [List.foldl, hx, ↓reduceDIte]
            exact ih _ (fun y hy => hlt y (by simp [hy]))
      exact hgen _ false (hxRowSupp_lt c hell hm _)
    rw [hdot, hmask, testBit_one_shiftLeft]
    unfold idMat
    cases i; cases j; simp [BEq.beq]; exact eq_comm
  have hLI : LinIndep BX := linIndep_of_rightInv BX RX hRI_entry
  -- Every basis row is a row of `bbHX c`
  have hBX_in_HX : ∀ i : Fin bRows.length, InRowSpace (bbHX c hell hm) (BX i) := by
    intro i
    have hmem : bRows.getD i.val 0 ∈ bRows := by
      have hget : bRows.getD i.val 0 = bRows[i.val]'(i.isLt) := list_getD_eq_getElem bRows i.val i.isLt 0
      rw [hget]
      exact List.getElem_mem i.isLt
    have hlt : bRows.getD i.val 0 < c.ell * c.m := by
      unfold checkSuppBounds at hBnd
      have hc := (List.all_eq_true.mp hBnd) (bRows.getD i.val 0) hmem
      exact of_decide_eq_true hc
    let rFin : Fin (c.ell * c.m) := ⟨bRows.getD i.val 0, hlt⟩
    refine ⟨fun r => r == rFin, ?_⟩
    funext col
    unfold vecMatMul
    rw [xorSum_indicator rFin (fun r => bbHX c hell hm r col), bbHX_eq_vecOfSupp]
  -- Every row of `bbHX c` is in `rowSpace BX`
  have hHX_in_BX : ∀ r : Fin (c.ell * c.m), InRowSpace BX (bbHX c hell hm r) := by
    intro r
    have hmem_range : r.val ∈ List.range (c.ell * c.m) := List.mem_range.mpr r.isLt
    have hcov_r := (List.all_eq_true.mp hCov) r.val hmem_range
    simp only [Bool.or_eq_true] at hcov_r
    rcases hcov_r with hInB | hInD
    · have hmemB : r.val ∈ bRows := by
        simpa [List.contains_iff_mem] using hInB
      rcases List.getElem_of_mem hmemB with ⟨j, hj, hjEq⟩
      let jFin : Fin bRows.length := ⟨j, hj⟩
      refine ⟨fun i => i == jFin, ?_⟩
      funext col
      unfold vecMatMul
      rw [xorSum_indicator jFin (fun i => BX i col)]
      have hgetD : bRows.getD j 0 = r.val := by
        rw [list_getD_eq_getElem bRows j hj 0, hjEq]
      rw [bbHX_eq_vecOfSupp]
      change vecOfSupp n (hxRowSupp c (bRows.getD j 0)) col = vecOfSupp n (hxRowSupp c r.val) col
      rw [hgetD]
    · rw [List.any_eq_true] at hInD
      rcases hInD with ⟨⟨depRow, mask⟩, hmemD, hEqR⟩
      simp only [beq_iff_eq] at hEqR
      have hdep_ok := (List.all_eq_true.mp hDeps) (depRow, mask) hmemD
      simp only [beq_iff_eq] at hdep_ok
      rw [hEqR] at hdep_ok
      refine ⟨fun j => mask.testBit j.val, ?_⟩
      funext col
      rw [bbHX_eq_vecOfSupp]
      unfold vecOfSupp vecOfMask
      rw [← hdep_ok]
      -- Bridge `xorRange bRows.length` to `List.foldl` over `List.range bRows.length`!
      let bMasks := bRows.map (fun r' => suppToMask (hxRowSupp c r'))
      have hFoldRange : ∀ (k : Nat) (init : Nat),
          ((List.range k).foldl (fun acc j => if mask.testBit j then acc ^^^ bMasks.getD j 0 else acc) init).testBit col.val =
          (init.testBit col.val ^^
           xorRange k (fun j => mask.testBit j && (bMasks.getD j 0).testBit col.val)) := by
        intro k
        induction k with
        | zero => intro init; simp [xorRange]
        | succ k' ih =>
            intro init
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            unfold xorRange
            by_cases htb : mask.testBit k' = true
            · simp only [htb, ↓reduceIte, Bool.true_and]
              rw [Nat.testBit_xor, ih, Bool.xor_assoc]
            · have htbF : mask.testBit k' = false := Bool.eq_false_iff.mpr htb
              simp only [htbF, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false]
              exact ih init
      rw [hFoldRange bRows.length 0]
      simp only [Nat.zero_testBit, Bool.false_xor]
      unfold vecMatMul xorSum
      apply xorRange_congr
      intro j hj
      simp only [hj, ↓reduceDIte]
      congr 1
      have hbmask_getD : bMasks.getD j 0 = suppToMask (hxRowSupp c (bRows.getD j 0)) := by
        have hlenM : j < bMasks.length := by simp [bMasks, hj]
        rw [list_getD_eq_getElem bMasks j hlenM 0, list_getD_eq_getElem bRows j hj 0]
        simp [bMasks]
      rw [hbmask_getD]
      rfl
  refine ⟨⟨hLI, ?_⟩, hRI_entry⟩
  intro v
  constructor
  · rintro ⟨coef, rfl⟩
    -- Express `coef * HX` as a linear combination of `BX` using `hHX_in_BX`!
    have hcomb : ∀ k, k ≤ c.ell * c.m →
        ∃ d : VecF2 bRows.length, ∀ col : Fin n,
          xorRange k (fun r => if hr : r < c.ell * c.m then coef ⟨r, hr⟩ && bbHX c hell hm ⟨r, hr⟩ col else false) =
          vecMatMul d BX col := by
      intro k
      induction k with
      | zero =>
          intro _; refine ⟨zeroVec, fun col => by simp [xorRange, vecMatMul_zero, zeroVec]⟩
      | succ k' ih =>
          intro hk
          rcases ih (by omega) with ⟨dPrev, hdPrev⟩
          have hklt : k' < c.ell * c.m := by omega
          rcases hHX_in_BX ⟨k', hklt⟩ with ⟨dRow, hdRow⟩
          refine ⟨fun j => dPrev j ^^ (coef ⟨k', hklt⟩ && dRow j), ?_⟩
          intro col
          unfold xorRange
          rw [hdPrev col]
          simp only [hklt, ↓reduceDIte]
          rw [← hdRow]
          unfold vecMatMul
          rw [← xorSum_and_left, ← xorSum_xor]
          apply xorSum_congr
          intro j
          dsimp only
          cases dPrev j <;> cases coef ⟨k', hklt⟩ <;> cases dRow j <;> cases BX j col <;> rfl
    rcases hcomb (c.ell * c.m) (Nat.le_refl _) with ⟨d, hd⟩
    exact ⟨d, by funext col; exact (hd col).symm⟩
  · rintro ⟨d, rfl⟩
    have hcomb : ∀ k, k ≤ bRows.length →
        ∃ coef : VecF2 (c.ell * c.m), ∀ col : Fin n,
          xorRange k (fun i => if hi : i < bRows.length then d ⟨i, hi⟩ && BX ⟨i, hi⟩ col else false) =
          vecMatMul coef (bbHX c hell hm) col := by
      intro k
      induction k with
      | zero =>
          intro _; refine ⟨zeroVec, fun col => by simp [xorRange, vecMatMul_zero, zeroVec]⟩
      | succ k' ih =>
          intro hk
          rcases ih (by omega) with ⟨cPrev, hcPrev⟩
          have hklt : k' < bRows.length := by omega
          rcases hBX_in_HX ⟨k', hklt⟩ with ⟨cRow, hcRow⟩
          refine ⟨fun r => cPrev r ^^ (d ⟨k', hklt⟩ && cRow r), ?_⟩
          intro col
          unfold xorRange
          rw [hcPrev col]
          simp only [hklt, ↓reduceDIte]
          rw [← hcRow]
          unfold vecMatMul
          rw [← xorSum_and_left, ← xorSum_xor]
          apply xorSum_congr
          intro r
          dsimp only
          cases cPrev r <;> cases d ⟨k', hklt⟩ <;> cases cRow r <;> cases bbHX c hell hm r col <;> rfl
    rcases hcomb bRows.length (Nat.le_refl _) with ⟨coef, hcoef⟩
    exact ⟨coef, by funext col; exact (hcoef col).symm⟩

/-- **Soundness of Executable Non-Trivial Logical Witness Certificate**:
    Certifies `InKer (bbHX c) wit ∧ ¬ InRowSpace (bbHZ c) wit` via Farkas duality `conjX`. -/
theorem cert_implies_nontrivial_logical (c : BBSpec) (hell : 0 < c.ell) (hm : 0 < c.m)
    (wit conjX : List Nat)
    (hWitBnd : checkSuppBounds (2 * (c.ell * c.m)) wit = true)
    (hKerHX : checkAllInKerHX c wit = true)
    (hKerHZ : checkAllInKerHZ c conjX = true)
    (hDot : checkDotOdd wit conjX = true) :
    let n := 2 * (c.ell * c.m)
    InKer (bbHX c hell hm) (vecOfSupp n wit) ∧
    ¬ InRowSpace (bbHZ c hell hm) (vecOfSupp n wit) := by
  let n := 2 * (c.ell * c.m)
  have hFoldEq : ∀ (cols : List Nat) (mask : Nat) (init : Bool), (∀ col ∈ cols, col < n) →
      cols.foldl (fun acc col => acc ^^ (if h : col < n then vecOfMask n mask ⟨col, h⟩ else false)) init =
      cols.foldl (fun acc col => acc ^^ mask.testBit col) init := by
    intro cols mask
    induction cols with
    | nil => intro init _; rfl
    | cons x rest ih =>
        intro init hlt
        have hx : x < n := hlt x (by simp)
        simp only [List.foldl, hx, ↓reduceDIte]
        exact ih _ (fun y hy => hlt y (by simp [hy]))
  have hInKerX : InKer (bbHX c hell hm) (vecOfSupp n wit) := by
    funext r
    have hr := (List.all_eq_true.mp hKerHX) r.val (List.mem_range.mpr r.isLt)
    have hrow : bbHX c hell hm r = vecOfSupp n (hxRowSupp c r.val) :=
      funext (fun col => bbHX_eq_vecOfSupp c hell hm r col)
    unfold matVecMul zeroVec
    rw [hrow, dotF2_vecOfSupp _ (hxRowSupp_lt c hell hm r.val)]
    unfold vecOfSupp
    rw [hFoldEq _ (suppToMask wit) false (hxRowSupp_lt c hell hm r.val)]
    cases hp : (hxRowSupp c r.val).foldl (fun acc col => acc ^^ (suppToMask wit).testBit col) false <;> simp_all
  have hInKerZ : InKer (bbHZ c hell hm) (vecOfSupp n conjX) := by
    funext r
    have hr := (List.all_eq_true.mp hKerHZ) r.val (List.mem_range.mpr r.isLt)
    have hrow : bbHZ c hell hm r = vecOfSupp n (hzRowSupp c r.val) :=
      funext (fun col => bbHZ_eq_vecOfSupp c hell hm r col)
    unfold matVecMul zeroVec
    rw [hrow, dotF2_vecOfSupp _ (hzRowSupp_lt c hell hm r.val)]
    unfold vecOfSupp
    rw [hFoldEq _ (suppToMask conjX) false (hzRowSupp_lt c hell hm r.val)]
    cases hp : (hzRowSupp c r.val).foldl (fun acc col => acc ^^ (suppToMask conjX).testBit col) false <;> simp_all
  have hDotTrue : dotF2 (vecOfSupp n wit) (vecOfSupp n conjX) = true := by
    have hwBnd : ∀ col ∈ wit, col < n := by
      intro col hmem
      exact of_decide_eq_true ((List.all_eq_true.mp hWitBnd) col hmem)
    rw [dotF2_vecOfSupp wit hwBnd]
    unfold vecOfSupp
    rw [hFoldEq wit (suppToMask conjX) false hwBnd]
    exact hDot
  exact ⟨hInKerX, not_inRowSpace_of_dual_witness (bbHZ c hell hm) _ _ hInKerZ hDotTrue⟩

/-- Executable checker for a full canonical symplectic logical basis `(logZ, logX)` of size `k`. -/
def checkSymplecticBasis (c : BBSpec) (logZ logX : List (List Nat)) : Bool :=
  let n := 2 * (c.ell * c.m)
  let k := logZ.length
  (logX.length == k) &&
  logZ.all (fun z => checkSuppBounds n z && checkAllInKerHX c z) &&
  logX.all (fun x => checkAllInKerHZ c x) &&
  (List.range k).all fun i =>
    (List.range k).all fun j =>
      checkDotOdd (logZ.getD i []) (logX.getD j []) == (i == j)

/-- **Soundness of Executable Symplectic Logical Basis Certificate**:
    Certifies `IsCssLogicalBasis (bbHX c) (bbHZ c) logZ.length LZ` directly from `checkSymplecticBasis`! -/
theorem cert_implies_symplectic_logical_basis (c : BBSpec) (hell : 0 < c.ell) (hm : 0 < c.m)
    {rX : Nat} (BX : MatF2 rX (2 * (c.ell * c.m))) (RX : MatF2 (2 * (c.ell * c.m)) rX)
    (BZ : MatF2 rX (2 * (c.ell * c.m)))
    (logZ logX : List (List Nat))
    (hSpX : SpansRowSpace (bbHX c hell hm) BX)
    (hRI : ∀ i j, matMulF2 BX RX i j = idMat rX i j)
    (hBZ : IsRowBasis (bbHZ c hell hm) BZ)
    (hDim : (logZ.length + rX) + rX = 2 * (c.ell * c.m))
    (hChk : checkSymplecticBasis c logZ logX = true) :
    let n := 2 * (c.ell * c.m)
    let LZ : MatF2 logZ.length n := fun i => vecOfSupp n (logZ.getD i.val [])
    let LX : MatF2 logZ.length n := fun j => vecOfSupp n (logX.getD j.val [])
    IsCssLogicalBasis (bbHX c hell hm) (bbHZ c hell hm) logZ.length LZ ∧
    (∀ i j, symplecticInner (zStab (LZ i)) (xStab (LX j)) = (i == j)) := by
  let n := 2 * (c.ell * c.m)
  let LZ : MatF2 logZ.length n := fun i => vecOfSupp n (logZ.getD i.val [])
  let LX : MatF2 logZ.length n := fun j => vecOfSupp n (logX.getD j.val [])
  unfold checkSymplecticBasis at hChk
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
  have hLenX : logX.length = logZ.length := hChk.1.1.1
  have hZAll := hChk.1.1.2
  have hXAll := hChk.1.2
  have hSympAll := hChk.2
  have hFoldEq : ∀ (cols : List Nat) (mask : Nat) (init : Bool), (∀ col ∈ cols, col < n) →
      cols.foldl (fun acc col => acc ^^ (if h : col < n then vecOfMask n mask ⟨col, h⟩ else false)) init =
      cols.foldl (fun acc col => acc ^^ mask.testBit col) init := by
    intro cols mask
    induction cols with
    | nil => intro init _; rfl
    | cons x rest ih =>
        intro init hlt
        have hx : x < n := hlt x (by simp)
        simp only [List.foldl, hx, ↓reduceDIte]
        exact ih _ (fun y hy => hlt y (by simp [hy]))
  have hKerX : ∀ i : Fin logZ.length, InKer (bbHX c hell hm) (LZ i) := by
    intro i
    have hmem : logZ.getD i.val [] ∈ logZ := by
      rw [list_getD_eq_getElem logZ i.val i.isLt []]
      exact List.getElem_mem i.isLt
    have hiChk := (List.all_eq_true.mp hZAll) _ hmem
    simp only [Bool.and_eq_true] at hiChk
    funext r
    have hr := (List.all_eq_true.mp hiChk.2) r.val (List.mem_range.mpr r.isLt)
    have hrow : bbHX c hell hm r = vecOfSupp n (hxRowSupp c r.val) :=
      funext (fun col => bbHX_eq_vecOfSupp c hell hm r col)
    unfold matVecMul zeroVec
    dsimp only [LZ]
    rw [hrow, dotF2_vecOfSupp _ (hxRowSupp_lt c hell hm r.val)]
    unfold vecOfSupp
    rw [hFoldEq _ (suppToMask (logZ.getD i.val [])) false (hxRowSupp_lt c hell hm r.val)]
    cases hp : (hxRowSupp c r.val).foldl (fun acc col => acc ^^ (suppToMask (logZ.getD i.val [])).testBit col) false <;> simp_all
  have hKerZ : ∀ j : Fin logZ.length, InKer (bbHZ c hell hm) (LX j) := by
    intro j
    have hjLt : j.val < logX.length := by omega
    have hmem : logX.getD j.val [] ∈ logX := by
      rw [list_getD_eq_getElem logX j.val hjLt []]
      exact List.getElem_mem hjLt
    have hjChk := (List.all_eq_true.mp hXAll) _ hmem
    funext r
    have hr := (List.all_eq_true.mp hjChk) r.val (List.mem_range.mpr r.isLt)
    have hrow : bbHZ c hell hm r = vecOfSupp n (hzRowSupp c r.val) :=
      funext (fun col => bbHZ_eq_vecOfSupp c hell hm r col)
    unfold matVecMul zeroVec
    dsimp only [LX]
    rw [hrow, dotF2_vecOfSupp _ (hzRowSupp_lt c hell hm r.val)]
    unfold vecOfSupp
    rw [hFoldEq _ (suppToMask (logX.getD j.val [])) false (hzRowSupp_lt c hell hm r.val)]
    cases hp : (hzRowSupp c r.val).foldl (fun acc col => acc ^^ (suppToMask (logX.getD j.val [])).testBit col) false <;> simp_all
  have hSymp : ∀ i j : Fin logZ.length, dotF2 (LZ i) (LX j) = (i == j) := by
    intro i j
    have hmem : logZ.getD i.val [] ∈ logZ := by
      rw [list_getD_eq_getElem logZ i.val i.isLt []]
      exact List.getElem_mem i.isLt
    have hiBnd := ((Bool.and_eq_true _ _).mp ((List.all_eq_true.mp hZAll) _ hmem)).1
    have hcolLt : ∀ col ∈ logZ.getD i.val [], col < n := fun col hcm =>
      of_decide_eq_true ((List.all_eq_true.mp hiBnd) col hcm)
    have hij := (List.all_eq_true.mp ((List.all_eq_true.mp hSympAll) i.val (List.mem_range.mpr i.isLt)))
      j.val (List.mem_range.mpr j.isLt)
    simp only [beq_iff_eq] at hij
    dsimp only [LZ, LX]
    rw [dotF2_vecOfSupp _ hcolLt]
    unfold vecOfSupp
    rw [hFoldEq _ (suppToMask (logX.getD j.val [])) false hcolLt]
    change checkDotOdd (logZ.getD i.val []) (logX.getD j.val []) = (i == j)
    rw [hij]
    cases i; cases j; simp [BEq.beq]
  have hcss := (bb_polynomial_ring_css_sound hell hm (polyA c) (polyB c)).1
  have hBasis := css_logical_basis_of_symplectic_dual (bbHX c hell hm) (bbHZ c hell hm)
    BX RX BZ LZ LX hcss hSpX hRI hBZ hDim hKerX hKerZ hSymp
  refine ⟨hBasis, ?_⟩
  intro i j
  have hsym : symplecticInner (zStab (LZ i)) (xStab (LX j)) = dotF2 (LZ i) (LX j) := by
    unfold symplecticInner zStab xStab dotF2 zeroVec
    apply xorSum_congr
    intro col
    simp
  rw [hsym, hSymp i j]

/-! ### 6. Concrete Full Parameter Theorems for the 3 Novel Thickness-2 / Depth-7 Codes -/

def code_bb15x6 : BBSpec := ⟨15, 6, ⟨6,0⟩, ⟨0,1⟩, ⟨0,2⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨2,0⟩⟩
def code_bb18x6 : BBSpec := ⟨18, 6, ⟨3,0⟩, ⟨0,1⟩, ⟨0,2⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨2,0⟩⟩
def code_bb12x9 : BBSpec := ⟨12, 9, ⟨3,0⟩, ⟨0,1⟩, ⟨0,2⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨2,0⟩⟩

def basisRows_15x6 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
   30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57,
   58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87]

def depMasks_15x6 : List (Nat × Nat) :=
  [(82, 0x2db01b6c06db01b6c06db), (83, 0x36d02db40b6d02db40b6d),
   (88, 0x2c1b6c06db01b6c06db01b), (89, 0x342db40b6d02db40b6d02d)]

def rightInv_15x6 : List Nat := [
  0x500040002e000840027, 0x2200020001f000c00003, 0x500040003e000840006, 0x2200020003f000c00000, 0x540010000fc0021, 0xa80020000fc0003,
  0x16d010b40bad021b409ed, 0x3db0256c0c9b01d6c0b9b, 0x16d010b40fad021b401ad, 0x3db0256c049b01d6c0b5b, 0x1500040003f000840, 0x2a00080003f0000c0,
  0x142d400b6e02d840b6702d, 0x3c1b9406f201b7406ee01b, 0x142d400b7e02d840b4602d, 0x3c1b9406d201b7406ed01b, 0x540010000fc0021000, 0xa80020000fc0003000,
  0x100004400110009c0027, 0x8000280020000f00003, 0x10000500001000e40006, 0x8000000000000000000, 0x1500014002f000780021, 0x2a00028001f000f00003,
  0x2db00a6c029b03c6c0f1b, 0x20000a00080003c0000c0, 0x2db00f6c069b0226c075b, 0x200000000000000000000, 0x3b601ed80d36005d80eb6, 0x1db0276c0c9b0116c0b9b,
  0x2c1b2806ca01bf006fc01b, 0x2000280020000f00003000, 0x2c1b3c06da01b8806dd01b, 0x2000000000000000000000, 0x3836780db4036140dba036, 0x1c1b9c06f201b4406ee01b,
  0x27000600021000440004, 0x27000600001000440004, 0x2200074002f0003c0025, 0x2d00048001d000b40007, 0x33000300038000a00002, 0x27000600031000440004,
  0x2b6035d8033603cd80a76, 0x2b6035d80b3603cd80a76, 0x3db0306c009b0226c021b, 0x3f000c00000000a80, 0x16d03ab403ad01eb40d2d, 0x2b6035d8073603cd80a76,
  0x2836d40d8c036f00da9036, 0x2836d40dac036f00da9036, 0x3c1bc006c201b8806c801b, 0xfc003000000002a000, 0x142de80b4e02d780b7402d, 0x2836d40d9c036f00da9036,
  0x18000780021000100005, 0x18000500001000ec0006, 0x1d00014002f000680021, 0x3f0003c0030000a80022, 0x3a0006c000e0002c0024, 0x180006c0031000ec0024,
  0xdb0056c0e9b01f6c079b, 0xdb00f6c069b0206c075b, 0x1b601ed80d36001d80eb6, 0x26d039b401ad01cb4052d, 0x30002d000e0003d000480, 0xdb0006c0a9b0206c0fdb,
  0xc1b1406fa01b7c06de01b, 0xc1b3c06da01b8006dd01b, 0x1836780db4036040dba036, 0x242de40b4602d700b5402d, 0x3000b40038000f40012000, 0xc1b0006ea01b8006ff01b,
  0x500014002f000780021, 0xf0003c0030000880022, 0x1e000780021000140005, 0x14000500001000e40006, 0x0, 0x0,
  0x16d005b40bed01eb4086d, 0x3db00f6c0c1b0226c089b, 0x16d005b40ead01eb407ad, 0x3db00f6c069b0226c075b, 0x0, 0x0,
  0x142d140b6f02d780b6102d, 0x3c1b3c06f001b8806e201b, 0x142d140b7a02d780b5e02d, 0x3c1b3c06da01b8806dd01b, 0x0, 0x0,
  0x2d000b4002d000b4002d, 0x36000d80036000d80036
]

def wit_15x6 : List Nat := [12, 13, 24, 25, 32, 33, 40, 48, 68, 80, 88, 106, 112, 115, 126, 140]
def conjX_15x6 : List Nat := [0, 3, 6, 9, 18, 21, 24, 27, 36, 39, 42, 45, 54, 57, 60, 63, 72, 75, 78, 81]

def logZ_15x6 : List (List Nat) := [
  [12, 13, 24, 25, 32, 33, 40, 48, 68, 80, 88, 106, 112, 115, 126, 140],
  [0, 1, 3, 4, 18, 19, 21, 22, 36, 37, 39, 40, 54, 55, 57, 58, 72, 73, 75, 76],
  [0, 2, 3, 5, 18, 20, 21, 23, 36, 38, 39, 41, 54, 56, 57, 59, 72, 74, 75, 77],
  [6, 7, 9, 10, 24, 25, 27, 28, 42, 43, 45, 46, 60, 61, 63, 64, 78, 79, 81, 82],
  [6, 8, 9, 11, 24, 26, 27, 29, 42, 44, 45, 47, 60, 62, 63, 65, 78, 80, 81, 83],
  [0, 1, 4, 5, 6, 8, 18, 19, 22, 23, 28, 38, 39, 42, 43, 45, 46, 47, 54, 56, 62, 63, 72, 74, 78, 79, 90, 96],
  [0, 1, 2, 5, 7, 9, 18, 19, 20, 23, 29, 39, 40, 42, 43, 44, 46, 47, 55, 57, 63, 64, 73, 75, 79, 80, 91, 97],
  [0, 1, 2, 5, 6, 8, 9, 11, 13, 15, 18, 19, 20, 23, 24, 25, 26, 35, 39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 52, 53, 55, 57, 61, 64, 69, 70, 73, 75, 80, 81, 85, 86, 91, 103]
]

def logX_15x6 : List (List Nat) := [
  [0, 1, 3, 4, 6, 7, 9, 10, 18, 19, 21, 22, 24, 25, 27, 28, 36, 37, 39, 40, 42, 43, 45, 46, 54, 55, 57, 58, 60, 61, 63, 64, 72, 73, 75, 76, 78, 79, 81, 82],
  [1, 7, 11, 14, 20, 22, 23, 25, 26, 31, 32, 34, 37, 43, 46, 49, 55, 70, 73, 79, 82, 85, 97, 98],
  [1, 3, 7, 9, 10, 11, 13, 14, 18, 19, 20, 23, 26, 27, 30, 32, 33, 34, 37, 39, 43, 46, 48, 49, 55, 57, 60, 63, 69, 70, 73, 75, 79, 82, 84, 85, 96, 98],
  [0, 3, 4, 5, 8, 12, 13, 14, 15, 17, 18, 20, 21, 22, 25, 26, 28, 30, 33, 34, 36, 39, 43, 48, 51, 52, 54, 55, 57, 58, 64, 66, 69, 70, 72, 75, 79, 84, 87, 88, 91, 92],
  [0, 5, 6, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 22, 25, 26, 31, 33, 36, 39, 45, 46, 49, 51, 55, 58, 60, 61, 67, 69, 72, 75, 81, 82, 85, 87, 90, 92],
  [0, 1, 3, 4, 12, 13, 15, 16, 18, 19, 21, 22, 30, 31, 33, 34, 36, 37, 39, 40, 48, 49, 51, 52, 54, 55, 57, 58, 66, 67, 69, 70, 72, 73, 75, 76, 84, 85, 87, 88],
  [0, 3, 6, 7, 9, 10, 13, 16, 18, 21, 24, 25, 27, 28, 31, 34, 36, 39, 42, 43, 45, 46, 49, 52, 54, 57, 60, 61, 63, 64, 67, 70, 72, 75, 78, 79, 81, 82, 85, 88],
  [1, 4, 7, 10, 19, 22, 25, 28, 37, 40, 43, 46, 55, 58, 61, 64, 73, 76, 79, 82]
]

def basisRows_18x6 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
   30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57,
   58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85,
   86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 103]

def depMasks_18x6 : List (Nat × Nat) :=
  [(100, 0xb6c06db01b6c06db01b6c06db), (101, 0xdb40b6d02db40b6d02db40b6d),
   (104, 0x1f9de89114f9de89114f9de891), (105, 0x2553c7b928553c7b928553c7b9),
   (106, 0x153e77a24453e77a24453e77a2), (107, 0x2a78ff0588a78ff0588a78ff05)]

def rightInv_18x6 : List Nat := [
  0x4002a000fc0000000000000, 0x80000000000000000000000, 0x100000000000000000000000, 0x200000000000000000000000, 0x400015000fc0000000000000, 0x80003f000000000000000000,
  0xb6c059b0356c0f1b00a6c0f1b, 0x2e40014000e40014000e40014, 0xea00f3300aa00f3300aa00f33, 0x72808bc00f2808bc00f2808bc, 0xb6c039b0246c06db01b6c06db, 0xdb404ad02db40b6d02db40b6d,
  0x153ea7a2fc53c07a20053c07a2, 0x2a780f0500a780f0500a780f05, 0x153de7a21453de7a21453de7a2, 0x2a7bcf0528a7bcf0528a7bcf05, 0x153f27a2b853e77a24453e77a2, 0x2a7b0f0588a78ff0588a78ff05,
  0x600005000780005000780004, 0xaac0f1100a9c0f1100a9c0f13, 0x600015000fc0000000000004, 0xaac0f3100a900f1b00a6c0f13, 0x600001000180014000e40004, 0xaac0f1900a5c0f3300aa00f13,
  0xc440f2700a440f2700a440f67, 0x988078f00588078f00588070f, 0xc440b2702b440e67014440f67, 0x9880f8f00688050f03988070f, 0xc440e27012440b6702d440f67, 0x988058f035880f0f00a88070f,
  0x3f45e8a714f45e8a714f45f8a7, 0x3f4628a73cf4628a73cf4608a7, 0x3f44e8a790f45b8a76cf45f8a7, 0x3f4428a730f4688a7ccf4608a7, 0x3f45a8a774f44f8a788f45f8a7, 0x3f46a8a7fcf4408a700f4608a7,
  0xacc0f0400a600f1100a980f17, 0xacc0f2400a6c0f1b00a640f17, 0xacc0f3000a880f0f00a980f17, 0xacc0f1800a440f2700a640f17, 0xacc0f1c00a240f3600a980f17, 0xacc0f1400ae40f1400a640f17,
  0x5cc0ca802ecc09e8010cc0868, 0x5cc04a802dcc0b6802fcc0868, 0x5cc01a8014cc0e68010cc0868, 0x5cc0ba8027cc046802fcc0868, 0x5cc0aa803fcc0028010cc0868, 0x5cc08a800fcc08a802fcc0868,
  0x2c000ac003900054003f000, 0xc000a00033000a8003f000, 0x1800044002700054003f000, 0x3000088000f000a8003f000, 0x34000e8001e00054003f000, 0x3c00028003c000a8003f000,
  0x14000e40015000fc0000, 0x28000cc002a000fc0000, 0x4000600015000fc0000, 0x8000c0002a000fc0000, 0x10000840015000fc0000, 0x200000c002a000fc0000,
  0x50003900054003f000000, 0xa00033000a8003f000000, 0x10001800054003f000000, 0x200030000a8003f000000, 0x40002100054003f000000, 0x800003000a8003f000000,
  0x14000e40015000fc0000000, 0x28000cc002a000fc0000000, 0x4000600015000fc0000000, 0x8000c0002a000fc0000000, 0x10000840015000fc0000000, 0x200000c002a000fc0000000,
  0x2c000a8003f000000000, 0xc000a8003f000000000, 0x1800054003f000000000, 0x30000a8003f000000000, 0x34000a8003f000000000, 0x3c000a8003f000000000,
  0xb0002a000fc0000000000, 0x30002a000fc0000000000, 0x600015000fc0000000000, 0xc0002a000fc0000000000, 0xd0002a000fc0000000000, 0xf0002a000fc0000000000,
  0x2c000a8003f000000000000, 0xc000a8003f000000000000, 0x1800054003f000000000000, 0x30000a8003f000000000000, 0x34000a8003f000000000000, 0x3c000a8003f000000000000,
  0x15000fc0000000000000, 0x2a000fc0000000000000, 0x0, 0x0, 0x0, 0x0,
  0x54003f000000000000000, 0xa8003f000000000000000, 0x0, 0x0, 0x0, 0x0,
  0x15000fc0000000000000000, 0x2a000fc0000000000000000, 0x0, 0x0, 0x0, 0x0,
  0xa6c0f1b00a6c0f1b00a6c0f1b, 0xe40014000e40014000e40014, 0xaa00f3300aa00f3300aa00f33, 0xf2808bc00f2808bc00f2808bc, 0x0, 0x0,
  0xf5008b900f5008b900f5008b9, 0xa9c0f1100a9c0f1100a9c0f11
]

def wit_18x6 : List Nat := [93, 101, 102, 103, 107, 195, 201, 203, 205, 207, 210, 213]
def conjX_18x6 : List Nat := [0, 9, 12, 15, 21, 27, 36, 45, 48, 51, 57, 63, 72, 81, 84, 87, 93, 99]

def logZ_18x6 : List (List Nat) := [
  [93, 101, 102, 103, 107, 195, 201, 203, 205, 207, 210, 213],
  [0, 1, 4, 5, 18, 20, 36, 37, 40, 41, 54, 56, 72, 73, 76, 77, 90, 92],
  [0, 1, 2, 5, 19, 21, 36, 37, 38, 41, 55, 57, 72, 73, 74, 77, 91, 93],
  [2, 3, 4, 5, 18, 22, 38, 39, 40, 41, 54, 58, 74, 75, 76, 77, 90, 94],
  [0, 3, 4, 5, 19, 23, 36, 39, 40, 41, 55, 59, 72, 75, 76, 77, 91, 95],
  [6, 7, 10, 11, 24, 26, 42, 43, 46, 47, 60, 62, 78, 79, 82, 83, 96, 98],
  [6, 7, 8, 11, 25, 27, 42, 43, 44, 47, 61, 63, 78, 79, 80, 83, 97, 99],
  [6, 7, 8, 18, 19, 20, 21, 22, 23, 25, 27, 29, 42, 43, 44, 45, 46, 47, 108, 109, 110, 114, 115, 116],
  [6, 9, 24, 25, 26, 27, 28, 29, 108, 111, 114, 117],
  [6, 8, 9, 14, 15, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 36, 37, 38, 39, 40, 41, 48, 49, 50, 51, 52, 53, 108, 110, 111, 114, 121],
  [6, 7, 8, 9, 12, 14, 15, 18, 19, 20, 21, 22, 23, 30, 32, 34, 48, 49, 50, 51, 52, 53, 108, 109, 110, 111, 115, 122],
  [8, 9, 12, 13, 14, 15, 19, 21, 23, 24, 26, 28, 30, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 110, 111, 114, 115, 123]
]

def logX_18x6 : List (List Nat) := [
  [1, 2, 4, 6, 7, 8, 13, 15, 18, 19, 20, 21, 22, 24, 25, 26, 30, 31, 41, 44, 45, 46, 48, 49, 50, 53, 54, 55, 56, 57, 58, 60, 61, 62, 66, 67, 77, 80, 81, 82, 84, 85, 86, 89, 90, 91, 92, 93, 94, 96, 97, 98, 102, 103, 109, 110, 112, 113, 114, 116, 117, 119],
  [0, 1, 2, 5, 7, 11, 15, 17, 109, 111, 117, 119],
  [0, 1, 2, 3, 7, 8, 9, 10, 13, 15, 110, 112, 115, 117],
  [1, 2, 3, 4, 8, 9, 10, 11, 14, 16, 111, 113, 116, 118],
  [2, 3, 4, 5, 7, 11, 12, 13, 16, 17, 108, 112, 114, 115, 118, 119],
  [6, 7, 9, 10, 12, 13, 15, 16, 114, 115, 117, 118],
  [6, 8, 9, 11, 12, 14, 15, 17, 114, 116, 117, 119],
  [0, 3, 5, 6, 8, 9, 10, 13, 14, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 31, 36, 39, 41, 42, 44, 45, 46, 49, 50, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 67, 72, 75, 77, 78, 80, 81, 82, 85, 86, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 103],
  [0, 1, 7, 8, 11, 14, 15, 17, 19, 21, 25, 30, 39, 40, 42, 43, 45, 49, 51, 52, 55, 57, 61, 66, 75, 76, 78, 79, 81, 85, 87, 88, 91, 93, 97, 102, 108, 109, 111, 112, 115, 116, 118, 119],
  [0, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 21, 30, 39, 42, 45, 51, 57, 66, 75, 78, 81, 87, 93, 102, 108, 110, 111, 113, 114, 115, 117, 118],
  [0, 2, 3, 4, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 30, 40, 41, 43, 44, 45, 48, 49, 50, 52, 53, 54, 55, 56, 57, 60, 61, 62, 66, 76, 77, 79, 80, 81, 84, 85, 86, 88, 89, 90, 91, 92, 93, 96, 97, 98, 102, 108, 110, 111, 113, 114, 115, 117, 118],
  [1, 3, 4, 5, 6, 10, 11, 12, 15, 16, 19, 20, 21, 22, 25, 26, 27, 31, 36, 41, 44, 45, 46, 48, 49, 50, 51, 53, 55, 56, 57, 58, 61, 62, 63, 67, 72, 77, 80, 81, 82, 84, 85, 86, 87, 89, 91, 92, 93, 94, 97, 98, 99, 103, 108, 109, 111, 112, 115, 116, 118, 119]
]

def basisRows_12x9 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
   30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57,
   58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85,
   86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99, 100, 101, 102, 103, 104, 105]

def depMasks_12x9 : List (Nat × Nat) :=
  [(97, 0x16db6006db6c00db6d801b6db), (98, 0x1b6da00b6db4016db6802db6d),
   (106, 0xb601b6db0036db6006db6c00db), (107, 0xda02db6d005b6da00b6db4016d)]

def rightInv_12x9 : List Nat := [
  0x1b2000055c0000f88000024, 0xea00006f80000c30000116, 0x1d400005f4000086800002d, 0x2600007a800003f0000104, 0x11800006a40000fa000003a, 0xea00000f80000420000119,
  0x8000000000000000000000, 0x5400001f00000840000033, 0x27200006540000be000010b, 0xb6c00c66d8012adb001ffb6, 0x1d6da00df5b40186b68022d6d, 0xc6da00d35b401d6b6801ed6d,
  0x4db600f536c007e6d80208db, 0x15db600b936c012f6d801c2db, 0x1d6da001f5b40084b6802336d, 0x1000000000000000000000000, 0xab6c003e6d80108db00067b6, 0x15000007c000001100000cc00,
  0x4036d8c006da5400db3fc01b6, 0xea02dbbe005b70c00b6c58016d, 0x6202dba6005b7ac00b6bd8016d, 0x2601b7ea0036cfc006dc1000db, 0xae01b7720036e5e006db8400db, 0xea02da3e005b50800b6c64016d,
  0x80000000000000000000000000, 0x54036c7c006da1000db0cc01b6, 0xa80000f8000002200001980000, 0x13e000030c000045800013a, 0x1f2000025c0000b9800012b, 0x13e000010c0000c5000013a,
  0x1f2000065c0000b8000012b, 0x6a00000f80000420000109, 0xd400001f00000840000013, 0xfc000021000008c8000015, 0xac00005d000009d8000019, 0x15800003a400003b8000032,
  0x11000000c000005000003c200, 0x8b6c00266d801a8db003e1b6, 0x11000004c000015100003c200, 0x8b6c00a66d801abdb003e1b6, 0xd6da001f5b40084b6802136d, 0x1ab6c003e6d80108db00027b6,
  0x1fb6c00426d80119db0002bb6, 0x15b6c00ba6d8013bdb00033b6, 0x1ddb6001936c00ac6d801d2db, 0x8800001800000a000007840000, 0x44036c4c006db5000db7c001b6, 0x8800009800002a200007840000,
  0x44036d4c006db5600db7c001b6, 0x6a02da3e005b50800b6c24016d, 0xd4036c7c006da1000db04c01b6, 0xfc036c84006da3200db05401b6, 0xac036d74006da7600db06401b6, 0xee01b6320036d58006dba400db,
  0xcc000035000007c0000011, 0xcc000075000007c0000011, 0x19800006a40000f80000022, 0xbe00001080000c2000011a, 0x2800003e00000008000006, 0x5000007c0000001000000c,
  0x1f40000674000086000002b, 0x6600000a800003e0000108, 0xcc000015000007c0000011, 0x19b6c006a6d800f8db00023b6, 0x19b6c00ea6d800f8db00023b6, 0x5db600b936c012b6d801f2db,
  0x17db6002136c01846d80234db, 0x5000007c0000001000000c00, 0xa00000f80000002000001800, 0x86da00a35b401d7b6801e16d, 0xcdb6001536c007c6d80210db, 0x19b6c002a6d800f8db00023b6,
  0xcc036cd4006d9f000db04401b6, 0xcc036dd4006d9f000db04401b6, 0x2e01b7720036e56006dbe400db, 0xbe01b6420036f08006dc6800db, 0x280000f8000000200000180000, 0x500001f0000000400000300000,
  0x4202db46005b7ae00b6bc0016d, 0x6601b62a0036cf8006dc2000db, 0xcc036c54006d9f000db04401b6, 0x15400001f00000840000033, 0x12600007a400003a0000138, 0x9600002f80000c2800011c,
  0x780000400000001800000a, 0x1a400001f40000870000027, 0x192000065c0000b80000123, 0xaa00000f80000420000119, 0x0, 0x0,
  0x1c6da0053db401d3b6801d16d, 0x12000009900000af00003c600, 0x12db6005f36c01856d80238db, 0xf00000800000003000001400, 0x26da00535b401d5b6801f96d, 0x4b6c00a66d801abdb003f1b6,
  0x156da001f5b40084b6802336d, 0x0, 0x0, 0xe202daa7005b7a600b6ba0016d, 0x90000132000015e000078c0000, 0x9601b6be0036f0a006dc7000db,
  0x78000100000000600000280000, 0x1202daa6005b7aa00b6bf0016d, 0x24036d4c006db5600db7e001b6, 0xaa02da3e005b50800b6c64016d, 0x0, 0x0,
  0x2da00005b40000b6800016d, 0x36c00006d80000db00001b6
]

def wit_12x9 : List Nat := [19, 45, 53, 77, 78, 102, 176, 179, 185, 188, 191, 197, 206, 212]
def conjX_12x9 : List Nat := [0, 3, 6, 18, 21, 24, 27, 30, 33, 45, 48, 51, 54, 57, 60, 72, 75, 78, 81, 84, 87, 99, 102, 105]

def logZ_12x9 : List (List Nat) := [
  [19, 45, 53, 77, 78, 102, 176, 179, 185, 188, 191, 197, 206, 212],
  [0, 1, 3, 4, 6, 7, 27, 28, 30, 31, 33, 34, 54, 55, 57, 58, 60, 61, 81, 82, 84, 85, 87, 88],
  [0, 2, 3, 5, 6, 8, 27, 29, 30, 32, 33, 35, 54, 56, 57, 59, 60, 62, 81, 83, 84, 86, 87, 89],
  [9, 10, 12, 13, 15, 16, 36, 37, 39, 40, 42, 43, 63, 64, 66, 67, 69, 70, 90, 91, 93, 94, 96, 97],
  [9, 11, 12, 14, 15, 17, 36, 38, 39, 41, 42, 44, 63, 65, 66, 68, 69, 71, 90, 92, 93, 95, 96, 98],
  [2, 5, 7, 8, 9, 10, 12, 14, 17, 28, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 54, 55, 60, 62, 66, 70, 81, 85, 86, 87, 91, 92, 95, 96, 108, 117],
  [1, 4, 7, 8, 11, 12, 16, 27, 28, 29, 30, 32, 35, 36, 38, 41, 42, 43, 56, 57, 58, 60, 63, 64, 66, 69, 70, 71, 81, 84, 85, 86, 90, 91, 92, 94, 109, 118],
  [2, 5, 7, 8, 9, 10, 11, 12, 16, 18, 19, 21, 23, 26, 28, 30, 31, 32, 33, 34, 36, 38, 41, 42, 43, 45, 46, 47, 48, 49, 54, 55, 60, 62, 63, 64, 66, 69, 70, 71, 75, 79, 81, 85, 86, 87, 90, 91, 92, 94, 100, 101, 104, 105, 108, 126]
]

def logX_12x9 : List (List Nat) := [
  [0, 3, 6, 18, 21, 24, 27, 30, 33, 45, 48, 51, 54, 57, 60, 72, 75, 78, 81, 84, 87, 99, 102, 105],
  [1, 2, 3, 4, 9, 10, 11, 12, 16, 19, 22, 24, 27, 28, 30, 31, 36, 39, 44, 46, 50, 52, 54, 56, 58, 59, 60, 61, 64, 66, 69, 70, 71, 72, 73, 74, 77, 78, 79, 80, 81, 83, 87, 89, 92, 94, 97, 100, 102, 103, 104, 105, 108, 110, 117, 119],
  [3, 4, 7, 10, 15, 18, 19, 21, 22, 25, 27, 28, 30, 31, 34, 42, 43, 45, 46, 48, 51, 52, 54, 60, 61, 63, 70, 75, 81, 85, 87, 90, 91, 93, 96, 99, 100, 106, 108, 109, 117, 118],
  [0, 1, 3, 4, 6, 8, 10, 12, 13, 14, 16, 20, 21, 22, 23, 24, 30, 31, 34, 35, 38, 39, 40, 41, 42, 47, 48, 49, 50, 53, 57, 59, 64, 68, 71, 72, 77, 79, 85, 86, 87, 88, 91, 93, 96, 99, 100, 101, 103, 106, 117, 119],
  [0, 3, 6, 7, 9, 13, 15, 18, 19, 22, 30, 34, 36, 37, 40, 45, 46, 49, 51, 52, 57, 58, 63, 66, 67, 69, 70, 75, 76, 78, 85, 87, 90, 100, 102, 105, 117, 118],
  [0, 3, 6, 10, 13, 16, 18, 19, 21, 22, 24, 25, 27, 30, 33, 37, 40, 43, 45, 46, 48, 49, 51, 52, 54, 57, 60, 64, 67, 70, 72, 73, 75, 76, 78, 79, 81, 84, 87, 91, 94, 97, 99, 100, 102, 103, 105, 106],
  [0, 3, 6, 9, 12, 15, 27, 30, 33, 36, 39, 42, 54, 57, 60, 63, 66, 69, 81, 84, 87, 90, 93, 96],
  [0, 1, 3, 4, 6, 7, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 45, 46, 48, 49, 51, 52, 54, 55, 57, 58, 60, 61, 72, 73, 75, 76, 78, 79, 81, 82, 84, 85, 87, 88, 99, 100, 102, 103, 105, 106]
]

/-- **CONCRETE FLAGSHIP THEOREM 1 — Novel `BB(15x6) [[180, 8, 16]]`**:
    Proves (with explicit `IsCssLogicalBasis` INHABITATION — zero vacuity!):
    1. Exact CSS Pauli commutativity across ALL `90 x 90 = 8,100` `(X-check, Z-check)` pairs.
    2. Exact `F_2` ranks `rank(H_X) = 86`, `rank(H_Z) = 86` (via certified basis + right-inverse + symmetry).
    3. **Constructive Inhabitation & Exactness of `k = 8`**: exhibits an explicit 8-qubit canonical
       symplectic logical basis `∃ L : MatF2 8 180, IsCssLogicalBasis HX HZ 8 L`, AND proves
       EVERY CSS logical basis has exact dimension `k = 8`.
    4. Certified non-trivial logical Z-operator `wit_15x6` of exact weight `16`:
       `InKer H_X` AND `¬ InRowSpace H_Z` (certifying `d <= 16`), with check weight `6`. -/
theorem code_bb15x6_180_8_16_verified :
    let HX := bbHX code_bb15x6 (by decide) (by decide)
    let HZ := bbHZ code_bb15x6 (by decide) (by decide)
    2 * (code_bb15x6.ell * code_bb15x6.m) = 180 ∧
    (∀ i j, pauliCommute (xStab (HX i)) (zStab (HZ j))) ∧
    (∃ BX : MatF2 86 180, IsRowBasis HX BX) ∧
    (∃ BZ : MatF2 86 180, IsRowBasis HZ BZ) ∧
    (∃ L : MatF2 8 180, IsCssLogicalBasis HX HZ 8 L) ∧
    (∀ k (L : MatF2 k 180), IsCssLogicalBasis HX HZ k L → k = 8) ∧
    (allDistinct wit_15x6 = true ∧ wit_15x6.length = 16 ∧
     InKer HX (vecOfSupp 180 wit_15x6) ∧ ¬ InRowSpace HZ (vecOfSupp 180 wit_15x6)) ∧
    ((List.range 90).all (fun r => allDistinct (hxRowSupp code_bb15x6 r) && (hxRowSupp code_bb15x6 r).length == 6) = true) := by
  have hcss := bb_polynomial_ring_css_sound (by decide : 0 < 15) (by decide : 0 < 6)
    (polyA code_bb15x6) (polyB code_bb15x6)
  have hCert := cert_implies_hx_rowBasis code_bb15x6 (by decide) (by decide)
    basisRows_15x6 depMasks_15x6 rightInv_15x6 (by decide) (by decide) (by decide) (by decide)
  have hLen : basisRows_15x6.length = 86 := by decide
  have hBZ_ex := bb_hz_rowBasis_of_hx_rowBasis (by decide : 0 < 15) (by decide : 0 < 6)
    (polyA code_bb15x6) (polyB code_bb15x6) _ hCert.1
  rcases hBZ_ex with ⟨BZ, hBZ⟩
  have hLogEx := cert_implies_symplectic_logical_basis code_bb15x6 (by decide) (by decide)
    _ _ BZ logZ_15x6 logX_15x6 hCert.1.2 hCert.2 hBZ (by decide) (by decide)
  have hWit := cert_implies_nontrivial_logical code_bb15x6 (by decide) (by decide)
    wit_15x6 conjX_15x6 (by decide) (by decide) (by decide) (by decide)
  refine ⟨rfl, hcss.2.1, ⟨_, hCert.1⟩, ⟨BZ, hBZ⟩, ⟨_, hLogEx.1⟩, ?_, ⟨by decide, by decide, hWit.1, hWit.2⟩, by decide⟩
  intro k L hLog
  have hDim := css_logical_dimension_exact _ _ _ _ BZ L hcss.1 hCert.1.2 hCert.2 hBZ hLog
  omega

/-- **CONCRETE FLAGSHIP THEOREM 2 — Novel `BB(18x6) [[216, 12, 12]]`**:
    Exact CSS commutativity (`108 x 108`), `rank(H_X) = rank(H_Z) = 102`, constructive
    inhabitation `∃ L : MatF2 12 216, IsCssLogicalBasis HX HZ 12 L`, uniqueness `k = 12`,
    and non-trivial weight-12 logical operator `wit_18x6 in ker(H_X) \ rowsp(H_Z)`. -/
theorem code_bb18x6_216_12_12_verified :
    let HX := bbHX code_bb18x6 (by decide) (by decide)
    let HZ := bbHZ code_bb18x6 (by decide) (by decide)
    2 * (code_bb18x6.ell * code_bb18x6.m) = 216 ∧
    (∀ i j, pauliCommute (xStab (HX i)) (zStab (HZ j))) ∧
    (∃ BX : MatF2 102 216, IsRowBasis HX BX) ∧
    (∃ BZ : MatF2 102 216, IsRowBasis HZ BZ) ∧
    (∃ L : MatF2 12 216, IsCssLogicalBasis HX HZ 12 L) ∧
    (∀ k (L : MatF2 k 216), IsCssLogicalBasis HX HZ k L → k = 12) ∧
    (allDistinct wit_18x6 = true ∧ wit_18x6.length = 12 ∧
     InKer HX (vecOfSupp 216 wit_18x6) ∧ ¬ InRowSpace HZ (vecOfSupp 216 wit_18x6)) ∧
    ((List.range 108).all (fun r => allDistinct (hxRowSupp code_bb18x6 r) && (hxRowSupp code_bb18x6 r).length == 6) = true) := by
  have hcss := bb_polynomial_ring_css_sound (by decide : 0 < 18) (by decide : 0 < 6)
    (polyA code_bb18x6) (polyB code_bb18x6)
  have hCert := cert_implies_hx_rowBasis code_bb18x6 (by decide) (by decide)
    basisRows_18x6 depMasks_18x6 rightInv_18x6 (by decide) (by decide) (by decide) (by decide)
  have hLen : basisRows_18x6.length = 102 := by decide
  have hBZ_ex := bb_hz_rowBasis_of_hx_rowBasis (by decide : 0 < 18) (by decide : 0 < 6)
    (polyA code_bb18x6) (polyB code_bb18x6) _ hCert.1
  rcases hBZ_ex with ⟨BZ, hBZ⟩
  have hLogEx := cert_implies_symplectic_logical_basis code_bb18x6 (by decide) (by decide)
    _ _ BZ logZ_18x6 logX_18x6 hCert.1.2 hCert.2 hBZ (by decide) (by decide)
  have hWit := cert_implies_nontrivial_logical code_bb18x6 (by decide) (by decide)
    wit_18x6 conjX_18x6 (by decide) (by decide) (by decide) (by decide)
  refine ⟨rfl, hcss.2.1, ⟨_, hCert.1⟩, ⟨BZ, hBZ⟩, ⟨_, hLogEx.1⟩, ?_, ⟨by decide, by decide, hWit.1, hWit.2⟩, by decide⟩
  intro k L hLog
  have hDim := css_logical_dimension_exact _ _ _ _ BZ L hcss.1 hCert.1.2 hCert.2 hBZ hLog
  omega

/-- **CONCRETE FLAGSHIP THEOREM 3 — Novel `BB(12x9) [[216, 8, 14]]`**:
    Exact CSS commutativity (`108 x 108`), `rank(H_X) = rank(H_Z) = 104`, constructive
    inhabitation `∃ L : MatF2 8 216, IsCssLogicalBasis HX HZ 8 L`, uniqueness `k = 8`,
    and non-trivial weight-14 logical operator `wit_12x9 in ker(H_X) \ rowsp(H_Z)`. -/
theorem code_bb12x9_216_8_14_verified :
    let HX := bbHX code_bb12x9 (by decide) (by decide)
    let HZ := bbHZ code_bb12x9 (by decide) (by decide)
    2 * (code_bb12x9.ell * code_bb12x9.m) = 216 ∧
    (∀ i j, pauliCommute (xStab (HX i)) (zStab (HZ j))) ∧
    (∃ BX : MatF2 104 216, IsRowBasis HX BX) ∧
    (∃ BZ : MatF2 104 216, IsRowBasis HZ BZ) ∧
    (∃ L : MatF2 8 216, IsCssLogicalBasis HX HZ 8 L) ∧
    (∀ k (L : MatF2 k 216), IsCssLogicalBasis HX HZ k L → k = 8) ∧
    (allDistinct wit_12x9 = true ∧ wit_12x9.length = 14 ∧
     InKer HX (vecOfSupp 216 wit_12x9) ∧ ¬ InRowSpace HZ (vecOfSupp 216 wit_12x9)) ∧
    ((List.range 108).all (fun r => allDistinct (hxRowSupp code_bb12x9 r) && (hxRowSupp code_bb12x9 r).length == 6) = true) := by
  have hcss := bb_polynomial_ring_css_sound (by decide : 0 < 12) (by decide : 0 < 9)
    (polyA code_bb12x9) (polyB code_bb12x9)
  have hCert := cert_implies_hx_rowBasis code_bb12x9 (by decide) (by decide)
    basisRows_12x9 depMasks_12x9 rightInv_12x9 (by decide) (by decide) (by decide) (by decide)
  have hLen : basisRows_12x9.length = 104 := by decide
  have hBZ_ex := bb_hz_rowBasis_of_hx_rowBasis (by decide : 0 < 12) (by decide : 0 < 9)
    (polyA code_bb12x9) (polyB code_bb12x9) _ hCert.1
  rcases hBZ_ex with ⟨BZ, hBZ⟩
  have hLogEx := cert_implies_symplectic_logical_basis code_bb12x9 (by decide) (by decide)
    _ _ BZ logZ_12x9 logX_12x9 hCert.1.2 hCert.2 hBZ (by decide) (by decide)
  have hWit := cert_implies_nontrivial_logical code_bb12x9 (by decide) (by decide)
    wit_12x9 conjX_12x9 (by decide) (by decide) (by decide) (by decide)
  refine ⟨rfl, hcss.2.1, ⟨_, hCert.1⟩, ⟨BZ, hBZ⟩, ⟨_, hLogEx.1⟩, ?_, ⟨by decide, by decide, hWit.1, hWit.2⟩, by decide⟩
  intro k L hLog
  have hDim := css_logical_dimension_exact _ _ _ _ BZ L hcss.1 hCert.1.2 hCert.2 hBZ hLog
  omega

/-! ### 7. Seven Genuine Broken-Model Negative Controls (Refuting False Hypotheses) -/

/-- Negative Control 1 (Non-commuting blocks break CSS orthogonality & Pauli commutation):
    For `2 x 2` non-commuting binary matrices `MA = [[1,1],[0,1]]` and `MB = [[1,0],[1,1]]`,
    `MA * MB != MB * MA`, so `blockHX MA MB` and `blockHZ MA MB` produce an explicit
    anti-commuting stabilizer pair (`¬ pauliCommute`) and `H_X H_Z^T != 0`. -/
def ncMA : MatF2 2 2
  | ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨0, _⟩, ⟨1, _⟩ => true
  | ⟨1, _⟩, ⟨0, _⟩ => false
  | ⟨1, _⟩, ⟨1, _⟩ => true

def ncMB : MatF2 2 2
  | ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨0, _⟩, ⟨1, _⟩ => false
  | ⟨1, _⟩, ⟨0, _⟩ => true
  | ⟨1, _⟩, ⟨1, _⟩ => true

theorem neg_ctrl_1_non_commuting_blocks_break_css :
    matMulF2 ncMA ncMB ⟨0, by decide⟩ ⟨0, by decide⟩ ≠
      matMulF2 ncMB ncMA ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
    matMulF2 (blockHX ncMA ncMB) (matTrans (blockHZ ncMA ncMB)) ⟨0, by decide⟩ ⟨0, by decide⟩ = true ∧
    ¬ pauliCommute
        (xStab (blockHX ncMA ncMB ⟨0, by decide⟩))
        (zStab (blockHZ ncMA ncMB ⟨0, by decide⟩)) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold pauliCommute
  rw [symplecticInner_xStab_zStab]
  have ht : dotF2 (blockHX ncMA ncMB ⟨0, by decide⟩) (blockHZ ncMA ncMB ⟨0, by decide⟩) = true := by
    decide
  rw [ht]
  decide

/-- Negative Control 2 (Single-bit check corruption creates an anti-commuting stabilizer pair):
    Flipping 1 bit (`col = 0`) in Z-check row 0 of `BB(15x6) [[180,8,16]]` breaks CSS commutation
    against X-check row `r = 54` (`ix = 9, iy = 0`, which touches qubit 0 via shift `(6,0)`!). -/
def hx15x6 : MatF2 90 180 := bbHX code_bb15x6 (by decide) (by decide)
def hz15x6 : MatF2 90 180 := bbHZ code_bb15x6 (by decide) (by decide)

def corruptRow0HZ15x6 : VecF2 180 :=
  fun col =>
    let orig := hz15x6 ⟨0, by decide⟩ col
    if col.val == 0 then !orig else orig

theorem neg_ctrl_2_single_check_corruption_anticommutes :
    ¬ pauliCommute (xStab (hx15x6 ⟨54, by decide⟩)) (zStab corruptRow0HZ15x6) := by
  unfold pauliCommute
  rw [symplecticInner_xStab_zStab]
  have hcor : corruptRow0HZ15x6 =
      vecXor (hz15x6 ⟨0, by decide⟩) (fun col : Fin 180 => col.val == 0) := by
    funext col
    unfold corruptRow0HZ15x6 vecXor
    dsimp only
    cases h0 : (col.val == 0) <;> cases hz15x6 ⟨0, by decide⟩ col <;> rfl
  rw [hcor, dotF2_xor_right]
  have hcss0 : dotF2 (hx15x6 ⟨54, by decide⟩) (hz15x6 ⟨0, by decide⟩) = false :=
    (bb_polynomial_ring_css_sound (by decide : 0 < 15) (by decide : 0 < 6)
      (polyA code_bb15x6) (polyB code_bb15x6)).1 ⟨54, by decide⟩ ⟨0, by decide⟩
  have hflip : dotF2 (hx15x6 ⟨54, by decide⟩) (fun col : Fin 180 => col.val == 0) = true := by
    unfold dotF2
    have h1 : (fun col : Fin 180 => hx15x6 ⟨54, by decide⟩ col && (col.val == 0)) =
              (fun col : Fin 180 => (col == ⟨0, by decide⟩) && hx15x6 ⟨54, by decide⟩ col) := by
      funext col
      have hbeq : (col.val == 0) = (col == ⟨0, by decide⟩) := by cases col; simp [BEq.beq]
      rw [hbeq, Bool.and_comm]
    rw [h1, xorSum_indicator]
    decide
  rw [hcss0, hflip]
  decide

/-- Negative Control 3 (Single-qubit Pauli error triggers non-zero X-syndrome):
    Flipping qubit 0 in the weight-16 logical witness `wit_15x6` breaks `InKer H_X` (specifically
    triggering X-check row 54). -/
theorem neg_ctrl_3_single_pauli_error_triggers_syndrome :
    ¬ InKer hx15x6 (vecOfSupp 180 (0 :: wit_15x6)) := by
  intro hker
  have h54 := congrFun hker ⟨54, by decide⟩
  unfold matVecMul zeroVec at h54
  have hrow : hx15x6 ⟨54, by decide⟩ = vecOfSupp 180 (hxRowSupp code_bb15x6 54) :=
    funext (fun col => bbHX_eq_vecOfSupp code_bb15x6 (by decide) (by decide) ⟨54, by decide⟩ col)
  have hlt54 : ∀ col ∈ hxRowSupp code_bb15x6 54, col < 180 :=
    hxRowSupp_lt code_bb15x6 (by decide) (by decide) 54
  rw [hrow, dotF2_vecOfSupp (hxRowSupp code_bb15x6 54) hlt54] at h54
  have ht : (hxRowSupp code_bb15x6 54).foldl
      (fun acc col => acc ^^ (if h : col < 180 then vecOfSupp 180 (0 :: wit_15x6) ⟨col, h⟩ else false)) false = true := by
    decide
  rw [ht] at h54
  cases h54

/-- Negative Control 4 (Stabilizer row is in `ker(H_X)` yet IS trivial in `rowsp(H_Z)`):
    Refutes the vacuous check of only testing `InKer H_X` without `¬ InRowSpace H_Z`. -/
theorem neg_ctrl_4_stabilizer_row_is_trivial_not_logical :
    let stab0 := bbHZ code_bb15x6 (by decide) (by decide) ⟨0, by decide⟩
    InKer (bbHX code_bb15x6 (by decide) (by decide)) stab0 ∧
    InRowSpace (bbHZ code_bb15x6 (by decide) (by decide)) stab0 := by
  have hcss := bb_polynomial_ring_css_sound (by decide : 0 < 15) (by decide : 0 < 6)
    (polyA code_bb15x6) (polyB code_bb15x6)
  have hrow : InRowSpace (bbHZ code_bb15x6 (by decide) (by decide))
      (bbHZ code_bb15x6 (by decide) (by decide) ⟨0, by decide⟩) := by
    refine ⟨fun i => i == ⟨0, by decide⟩, ?_⟩
    funext col
    unfold vecMatMul
    exact xorSum_indicator ⟨0, by decide⟩ (fun i => bbHZ code_bb15x6 (by decide) (by decide) i col)
  exact ⟨hcss.2.2 _ hrow, hrow⟩

/-- Negative Control 5 (Inflated logical-qubit count `k = 10` is impossible for `BB(15x6)`):
    Directly applies `code_bb15x6_180_8_16_verified` to refute any claim of `k = 10 > 8`. -/
theorem neg_ctrl_5_inflated_k10_refuted_for_bb15x6 :
    ¬ ∃ L : MatF2 10 180,
      IsCssLogicalBasis (bbHX code_bb15x6 (by decide) (by decide))
                        (bbHZ code_bb15x6 (by decide) (by decide)) 10 L := by
  rintro ⟨L, hLog⟩
  have hk8 := code_bb15x6_180_8_16_verified.2.2.2.2.2.1 10 L hLog
  omega

/-- Negative Control 6 (Universal Pigeonhole Refutation: Weight-7 checks break Thickness-2 deg <= 3):
    For EVERY 2-layer partition `f : Fin 7 -> Bool` of 7 incident edges, at least one planar
    layer MUST have degree >= 4 (strictly violating the superconducting degree-3 cap). -/
def countBool7 (f : Fin 7 → Bool) (b : Bool) : Nat :=
  (List.finRange 7).foldl (fun acc i => if f i == b then acc + 1 else acc) 0

theorem neg_ctrl_6_weight7_violates_thickness2_deg3 (f : Fin 7 → Bool) :
    4 ≤ countBool7 f true ∨ 4 ≤ countBool7 f false := by
  have hsum : ∀ (xs : List (Fin 7)) (at_ af : Nat),
      xs.foldl (fun acc i => if f i == true then acc + 1 else acc) at_ +
      xs.foldl (fun acc i => if f i == false then acc + 1 else acc) af =
      at_ + af + xs.length := by
    intro xs
    induction xs with
    | nil => intro at_ af; simp
    | cons x rest ih =>
        intro at_ af
        simp only [List.foldl, List.length_cons]
        cases hfx : f x
        · change rest.foldl (fun acc i => if f i == true then acc + 1 else acc) at_ +
            rest.foldl (fun acc i => if f i == false then acc + 1 else acc) (af + 1) =
            at_ + af + (rest.length + 1)
          rw [ih at_ (af + 1)]
          omega
        · change rest.foldl (fun acc i => if f i == true then acc + 1 else acc) (at_ + 1) +
            rest.foldl (fun acc i => if f i == false then acc + 1 else acc) af =
            at_ + af + (rest.length + 1)
          rw [ih (at_ + 1) af]
          omega
  have h7 : countBool7 f true + countBool7 f false = 7 := by
    unfold countBool7
    rw [hsum (List.finRange 7) 0 0]
    decide
  omega

/-- Negative Control 7 (Non-abelian dihedral group `D_3` breaks circular-ladder 4-cycle closure):
    In `D_3` (rotations `r in Z_3`, reflection `s`), `r * s != s * r` so stepping via `r` then `s`
    then `r^{-1}` does NOT land on `s`, refuting abelian 4-cycle closure for non-abelian shifts. -/
structure D3Elem where
  rot : Nat    -- mod 3
  ref : Bool
deriving DecidableEq, Repr

def d3Mul (a b : D3Elem) : D3Elem :=
  if a.ref then ⟨(a.rot + 3 - b.rot % 3) % 3, !b.ref⟩
  else ⟨(a.rot + b.rot) % 3, b.ref⟩

def d3Inv (a : D3Elem) : D3Elem :=
  if a.ref then ⟨a.rot % 3, true⟩ else ⟨(3 - a.rot % 3) % 3, false⟩

theorem neg_ctrl_7_non_abelian_d3_fails_4cycle :
    let a0 : D3Elem := ⟨1, false⟩   -- rotation by 120 deg
    let b0 : D3Elem := ⟨0, true⟩    -- reflection
    d3Mul a0 b0 ≠ d3Mul b0 a0 ∧
    d3Mul (d3Mul a0 b0) (d3Inv a0) ≠ b0 := by
  decide

end QLdpc2DThresholdLaw

#print axioms QLdpc2DThresholdLaw.css_stabilizer_commutativity_iff
#print axioms QLdpc2DThresholdLaw.css_rowSpace_hz_subset_ker_hx
#print axioms QLdpc2DThresholdLaw.polyMul_comm
#print axioms QLdpc2DThresholdLaw.circMat_mul
#print axioms QLdpc2DThresholdLaw.circMat_comm
#print axioms QLdpc2DThresholdLaw.two_block_css_iff_commute
#print axioms QLdpc2DThresholdLaw.bb_polynomial_ring_css_sound
#print axioms QLdpc2DThresholdLaw.bb_hz_rowBasis_of_hx_rowBasis
#print axioms QLdpc2DThresholdLaw.vecF2_inj_le
#print axioms QLdpc2DThresholdLaw.vecF2_inj_imp_surj
#print axioms QLdpc2DThresholdLaw.vecF2_surj_le
#print axioms QLdpc2DThresholdLaw.css_logical_dimension_lower_bound
#print axioms QLdpc2DThresholdLaw.css_logical_dimension_exact
#print axioms QLdpc2DThresholdLaw.css_logical_basis_of_symplectic_dual
#print axioms QLdpc2DThresholdLaw.univ_thickness2_biplanar_deg3
#print axioms QLdpc2DThresholdLaw.univ_circular_ladder_4cycle_closure
#print axioms QLdpc2DThresholdLaw.not_inRowSpace_of_dual_witness
#print axioms QLdpc2DThresholdLaw.code_bb15x6_180_8_16_verified
#print axioms QLdpc2DThresholdLaw.code_bb18x6_216_12_12_verified
#print axioms QLdpc2DThresholdLaw.code_bb12x9_216_8_14_verified
#print axioms QLdpc2DThresholdLaw.neg_ctrl_1_non_commuting_blocks_break_css
#print axioms QLdpc2DThresholdLaw.neg_ctrl_2_single_check_corruption_anticommutes
#print axioms QLdpc2DThresholdLaw.neg_ctrl_3_single_pauli_error_triggers_syndrome
#print axioms QLdpc2DThresholdLaw.neg_ctrl_4_stabilizer_row_is_trivial_not_logical
#print axioms QLdpc2DThresholdLaw.neg_ctrl_5_inflated_k10_refuted_for_bb15x6
#print axioms QLdpc2DThresholdLaw.neg_ctrl_6_weight7_violates_thickness2_deg3
#print axioms QLdpc2DThresholdLaw.neg_ctrl_7_non_abelian_d3_fails_4cycle
