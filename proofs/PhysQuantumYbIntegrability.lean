/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/PhysQuantumYbIntegrability.lean

  Standalone zero-Mathlib Lean 4.36.0 formal verification of Exact Unitary Entangling
  Yang-Baxter R-Matrices (d = 3 and d = 4) and 3D Zamolodchikov Tetrahedron Operators:
    1. Exact Gaussian integer ring Z[i] and Eisenstein integer ring Z[zeta_3] algebra
    2. d = 3 (9x9) 4-Parameter Drinfeld-Reshetikhin Twisted SU(3) Spectral-Parameter
       Unitary R-Matrix R_SU3(u; w01, w02, w12): universal unitarity, exact 27x27 spectral QYBE
       witness, universal entangling Schmidt minor
    3. d = 3 (9x9) SO(3) Zamolodchikov Spectral-Parameter Unitary R-Matrix R_SO3(u):
       universal unitarity for all u in Z, exact 27x27 spectral QYBE witnesses (u=5,v=3 & u=7,v=2),
       universal full Schmidt-rank-3 determinant for all u != 0
    4. d = 3 (9x9) Exact Z_3 Metaplectic Braided Unitary R-Matrix over Z[zeta_3]:
       exact unitarity R^dag R = 3 I_9, exact 27x27 braided YBE, maximal Schmidt-rank-3 (log2 3 ebits)
    5. d = 4 (16x16) 2-Parameter Continuous Cartan-Twisted SO(4) & Sp(4) Spectral-Parameter
       Unitary R-Matrices R^F_SO4(u; p, q) & R^F_Sp4(u; p, q):
       universal unitarity for all u, p, q in Z, exact 64x64 spectral QYBE witnesses,
       universal full Schmidt-rank-4 entangling determinant (maximal 2-ebit entanglement at u = 1)
    6. d = 4 (16x16) Universal 3-Parameter S^1 x S^2 Clifford-Dirac Cl_4 Braided Unitary R-Matrix:
       exact Cl_4 anticommutation, universal A^2, B^2, {A,B}=0 for all (a1,a2,b3,b4,b5) in Z^5,
       concrete 16x16 unitary witness at Pythagorean point (3,4) x (2,3,6)
    7. Exact 3D Zamolodchikov Tetrahedron Equation T123 T145 T246 T356 = T356 T246 T145 T123:
       non-commuting entangling unitary 8x8 vertex-Bell x Z_3 solution on 64x64 +
       2-parameter spectral-parameter 3D Tetrahedron family (universal unitarity + 64x64 witness)
    8. Five structural broken-model negative controls (neg_ctrl_*)

  Zero sorry, zero admit, zero native_decide, zero custom axiom, zero unsafe, zero Mathlib.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PhysQuantumYbIntegrability

/-! ## 1. Exact Gaussian Integers Z[i], Eisenstein Integers Z[omega], and Canonical Sparse Rows -/

structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def gZero : GInt := ⟨0, 0⟩
def gOne  : GInt := ⟨1, 0⟩
def gI    : GInt := ⟨0, 1⟩
def gAdd (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def gSub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def gMul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def gConj (a : GInt)  : GInt := ⟨a.re, -a.im⟩
def gScale (s : Int) (a : GInt) : GInt := ⟨s * a.re, s * a.im⟩
def gNorm2 (a : GInt) : Int := a.re * a.re + a.im * a.im

theorem gMul_comm (a b : GInt) : gMul a b = gMul b a := by
  cases a; cases b
  simp only [gMul, GInt.mk.injEq]
  exact ⟨by grind, by grind⟩

theorem gMul_assoc (a b c : GInt) : gMul (gMul a b) c = gMul a (gMul b c) := by
  cases a; cases b; cases c
  simp only [gMul, GInt.mk.injEq]
  exact ⟨by grind, by grind⟩

theorem gConj_mul_self (a : GInt) : gMul (gConj a) a = ⟨gNorm2 a, 0⟩ := by
  cases a
  simp only [gMul, gConj, gNorm2, GInt.mk.injEq]
  exact ⟨by grind, by grind⟩

theorem gNorm2_mul (a b : GInt) : gNorm2 (gMul a b) = gNorm2 a * gNorm2 b := by
  cases a; cases b
  simp only [gMul, gNorm2]
  grind

def unitTwist (p q : Int) : GInt := ⟨p * p - q * q, 2 * p * q⟩

theorem unitTwist_norm2 (p q : Int) :
    gNorm2 (unitTwist p q) = (p * p + q * q) * (p * p + q * q) := by
  simp only [unitTwist, gNorm2]
  grind

/-- Exact Eisenstein integers Z[omega], omega^2 + omega + 1 = 0. -/
structure EInt where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def eZero : EInt := ⟨0, 0⟩
def eOne  : EInt := ⟨1, 0⟩
def eOm   : EInt := ⟨0, 1⟩
def eOm2  : EInt := ⟨-1, -1⟩
def eAdd (x y : EInt) : EInt := ⟨x.a + y.a, x.b + y.b⟩
def eMul (x y : EInt) : EInt :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def eConj (x : EInt) : EInt := ⟨x.a - x.b, -x.b⟩

theorem eOm_cube : eMul (eMul eOm eOm) eOm = eOne := by decide
theorem eOm_cyclotomic : eAdd (eAdd eOne eOm) (eMul eOm eOm) = eZero := by decide
theorem eConj_om : eConj eOm = eOm2 := by decide

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

def gSumAux (f : Nat → GInt) : Nat → GInt → GInt
  | 0, acc => acc
  | n + 1, acc => gSumAux f n (gAdd acc (f n))

def gSum (n : Nat) (f : Nat → GInt) : GInt := gSumAux f n gZero

def eSumAux (f : Nat → EInt) : Nat → EInt → EInt
  | 0, acc => acc
  | n + 1, acc => eSumAux f n (eAdd acc (f n))

def eSum (n : Nat) (f : Nat → EInt) : EInt := eSumAux f n eZero

/-- Canonical sorted sparse row accumulators (column-sorted, zero-pruned) for fast exact
    row-by-row 27x27 and 64x64 matrix multiplication in kernel decide! -/
def addSparseG (acc : List (Nat × GInt)) (col : Nat) (val : GInt) : List (Nat × GInt) :=
  if val == gZero then acc
  else match acc with
  | [] => [(col, val)]
  | (c, w) :: rest =>
    if col < c then (col, val) :: (c, w) :: rest
    else if col == c then
      let s := gAdd w val
      if s == gZero then rest else (c, s) :: rest
    else (c, w) :: addSparseG rest col val

def rowApplyG (row : List (Nat × GInt)) (op : Nat → List (Nat × GInt)) : List (Nat × GInt) :=
  row.foldl (fun acc (k, v) =>
    (op k).foldl (fun acc2 (j, w) => addSparseG acc2 j (gMul v w)) acc) []

def addSparseE (acc : List (Nat × EInt)) (col : Nat) (val : EInt) : List (Nat × EInt) :=
  if val == eZero then acc
  else match acc with
  | [] => [(col, val)]
  | (c, w) :: rest =>
    if col < c then (col, val) :: (c, w) :: rest
    else if col == c then
      let s := eAdd w val
      if s == eZero then rest else (c, s) :: rest
    else (c, w) :: addSparseE rest col val

def rowApplyE (row : List (Nat × EInt)) (op : Nat → List (Nat × EInt)) : List (Nat × EInt) :=
  row.foldl (fun acc (k, v) =>
    (op k).foldl (fun acc2 (j, w) => addSparseE acc2 j (eMul v w)) acc) []

def addSparseI (acc : List (Nat × Int)) (col : Nat) (val : Int) : List (Nat × Int) :=
  if val == 0 then acc
  else match acc with
  | [] => [(col, val)]
  | (c, w) :: rest =>
    if col < c then (col, val) :: (c, w) :: rest
    else if col == c then
      let s := w + val
      if s == 0 then rest else (c, s) :: rest
    else (c, w) :: addSparseI rest col val

def rowApplyI (row : List (Nat × Int)) (op : Nat → List (Nat × Int)) : List (Nat × Int) :=
  row.foldl (fun acc (k, v) =>
    (op k).foldl (fun acc2 (j, w) => addSparseI acc2 j (v * w)) acc) []

def matMulG (n : Nat) (A B : Nat → Nat → GInt) (i j : Nat) : GInt :=
  gSum n (fun k => gMul (A i k) (B k j))

def rowLookupG (l : List (Nat × GInt)) (col : Nat) : GInt :=
  match l.find? (fun p => p.1 == col) with
  | some (_, v) => v
  | none => gZero

/-! ## 2. Universal d = 3 (9x9) 4-Parameter Drinfeld-Twisted SU(3) Spectral-Parameter R-Matrix -/

def su3TwistW (w01 w02 w12 : GInt) (n2 : Int) (a b : Nat) : GInt :=
  if a == b then ⟨n2, 0⟩
  else if a == 0 && b == 1 then w01
  else if a == 1 && b == 0 then gConj w01
  else if a == 0 && b == 2 then w02
  else if a == 2 && b == 0 then gConj w02
  else if a == 1 && b == 2 then w12
  else gConj w12

def rSU3 (u : Int) (w01 w02 w12 : GInt) (n2 : Int) (row col : Nat) : GInt :=
  let a := row / 3; let b := row % 3
  let c := col / 3; let d := col % 3
  let dTerm := if a == c && b == d then gMul ⟨0, u⟩ (su3TwistW w01 w02 w12 n2 a b) else gZero
  let pTerm := if a == d && b == c then ⟨n2, 0⟩ else gZero
  gAdd dTerm pTerm

/-- Universal Unitarity of the 4-parameter twisted SU(3) R-matrix for ALL u, n2, w01, w02, w12:
    R(u; w)^dag R(u; w) = n2^2 * (u^2 + 1) * I_9 whenever |w_ab|^2 = n2^2. -/
theorem su3_twisted_unitary_universal
    (u n2 : Int) (w01 w02 w12 : GInt)
    (h01 : gNorm2 w01 = n2 * n2)
    (h02 : gNorm2 w02 = n2 * n2)
    (h12 : gNorm2 w12 = n2 * n2)
    (r c : Nat) (hr : r < 9) (hc : c < 9) :
    gSum 9 (fun k =>
      gMul (gConj (rSU3 u w01 w02 w12 n2 k r)) (rSU3 u w01 w02 w12 n2 k c)) =
    if r == c then ⟨n2 * n2 * (u * u + 1), 0⟩ else gZero := by
  have hcases_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  have hcases_c : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 := by omega
  cases w01 with | mk r01 i01 =>
  cases w02 with | mk r02 i02 =>
  cases w12 with | mk r12 i12 =>
  simp only [gNorm2] at h01 h02 h12
  rcases hcases_r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hcases_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp [gSum, gSumAux, rSU3, su3TwistW, gAdd, gMul, gConj, gZero]; try grind)

/-- Sparse row representation of 27x27 embedding of any 9x9 matrix m into slots R12, R13, R23. -/
def embed3RowG (m : Nat → Nat → GInt) (slot row : Nat) : List (Nat × GInt) :=
  let a := row / 9; let b := (row % 9) / 3; let c := row % 3
  (List.range 9).foldl (fun acc c2 =>
    let x := c2 / 3; let y := c2 % 3
    let (r2, col) :=
      if slot == 0 then (a * 3 + b, x * 9 + y * 3 + c)
      else if slot == 1 then (a * 3 + c, x * 9 + b * 3 + y)
      else (b * 3 + c, a * 9 + x * 3 + y)
    addSparseG acc col (m r2 c2)) []

/-- Exact 27x27 Spectral-Parameter QYBE for 4-parameter twisted SU(3) R-matrix at
    Pythagorean twists w01=(3+4i), w02=(4-3i), w12=(-3+4i) (n2=5) and (u=5, v=3, u-v=2). -/
theorem su3_twisted_qybe_27x27_witness :
    let w01 : GInt := ⟨3, 4⟩
    let w02 : GInt := ⟨4, -3⟩
    let w12 : GInt := ⟨-3, 4⟩
    let r12 := embed3RowG (rSU3 2 w01 w02 w12 5) 0
    let r13 := embed3RowG (rSU3 5 w01 w02 w12 5) 1
    let r23 := embed3RowG (rSU3 3 w01 w02 w12 5) 2
    allBelow (fun i =>
      rowApplyG (rowApplyG (r12 i) r13) r23 == rowApplyG (rowApplyG (r23 i) r13) r12) 27 = true := by
  decide

/-- Universal Entangling Power of R_SU3(u; w): acting on |0> x |1>,
    the 2x2 Schmidt minor is -i*u*n2*w01 != 0 whenever u != 0, n2 != 0, |w01|^2 = n2^2. -/
theorem su3_twisted_entangling_universal (u n2 : Int) (w01 w02 w12 : GInt)
    (hu : u ≠ 0) (hn : n2 ≠ 0) (h01 : gNorm2 w01 = n2 * n2) :
    let c00 := rSU3 u w01 w02 w12 n2 0 1
    let c01 := rSU3 u w01 w02 w12 n2 1 1
    let c10 := rSU3 u w01 w02 w12 n2 3 1
    let c11 := rSU3 u w01 w02 w12 n2 4 1
    gSub (gMul c00 c11) (gMul c01 c10) ≠ gZero := by
  cases w01 with | mk r01 i01 =>
  simp only [gNorm2] at h01
  dsimp only
  intro h
  have h1 := congrArg GInt.re h
  have h2 := congrArg GInt.im h
  simp [rSU3, su3TwistW, gAdd, gSub, gMul, gZero] at h1 h2
  have hsq : (u * n2) * (u * n2) * (r01 * r01 + i01 * i01) = 0 := by grind
  have hun : u * n2 ≠ 0 := Int.mul_ne_zero hu hn
  have h1s : (u * n2) * (u * n2) ≠ 0 := Int.mul_ne_zero hun hun
  have hn2 : n2 * n2 ≠ 0 := Int.mul_ne_zero hn hn
  have htot : (u * n2) * (u * n2) * (n2 * n2) ≠ 0 := Int.mul_ne_zero h1s hn2
  rw [h01] at hsq
  exact htot hsq

/-! ## 3. d = 3 (9x9) SO(3) Zamolodchikov Spectral-Parameter Unitary R-Matrix -/

def rSO3 (u : Int) (row col : Nat) : GInt :=
  let a := row / 3; let b := row % 3
  let c := col / 3; let d := col % 3
  let tI := if a == c && b == d then ⟨2 * u * u, u⟩ else gZero
  let tP := if a == d && b == c then ⟨-1, 2 * u⟩ else gZero
  let tK := if a == b && c == d then ⟨0, -2 * u⟩ else gZero
  gAdd (gAdd tI tP) tK

/-- Universal Unitarity of R_SO3(u) for ALL u in Z:
    R_SO3(u)^dag R_SO3(u) = (u^2 + 1)(4u^2 + 1) I_9. -/
theorem so3_unitary_universal (u : Int) (r c : Nat) (hr : r < 9) (hc : c < 9) :
    gSum 9 (fun k => gMul (gConj (rSO3 u k r)) (rSO3 u k c)) =
    if r == c then ⟨(u * u + 1) * (4 * u * u + 1), 0⟩ else gZero := by
  have hcases_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  have hcases_c : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 := by omega
  rcases hcases_r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hcases_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp [gSum, gSumAux, rSO3, gAdd, gMul, gConj, gZero]; try grind)

theorem so3_qybe_27x27_u5_v3 :
    let r12 := embed3RowG (rSO3 2) 0
    let r13 := embed3RowG (rSO3 5) 1
    let r23 := embed3RowG (rSO3 3) 2
    allBelow (fun i =>
      rowApplyG (rowApplyG (r12 i) r13) r23 == rowApplyG (rowApplyG (r23 i) r13) r12) 27 = true := by
  decide

theorem so3_qybe_27x27_u7_v2 :
    let r12 := embed3RowG (rSO3 5) 0
    let r13 := embed3RowG (rSO3 7) 1
    let r23 := embed3RowG (rSO3 2) 2
    allBelow (fun i =>
      rowApplyG (rowApplyG (r12 i) r13) r23 == rowApplyG (rowApplyG (r23 i) r13) r12) 27 = true := by
  decide

/-- Universal Full Schmidt-Rank-3 Entangling Power of R_SO3(u) for ALL u != 0. -/
theorem so3_full_schmidt_rank3_universal (u : Int) (hu : u ≠ 0) :
    let s00 := rSO3 u 0 0
    let s11 := rSO3 u 4 0
    let s22 := rSO3 u 8 0
    let det3 := gMul (gMul s00 s11) s22
    det3 = ⟨-4 * u * u * (2 * u * u - 1), -4 * u * u * u⟩ ∧ det3 ≠ gZero := by
  refine ⟨?_, ?_⟩
  · simp [rSO3, gAdd, gMul, gZero]
    exact ⟨by grind, by grind⟩
  · intro h
    have him := congrArg GInt.im h
    simp [rSO3, gAdd, gMul, gZero] at him
    have h1 : u * u ≠ 0 := Int.mul_ne_zero hu hu
    have h2 : u * u * u ≠ 0 := Int.mul_ne_zero h1 hu
    have h3 : -4 * (u * u * u) ≠ 0 := Int.mul_ne_zero (by decide) h2
    have h4 : -4 * (u * u * u) = 0 := by grind
    exact h3 h4

/-! ## 4. Exact d = 3 (9x9) Z_3 Metaplectic Braided Unitary R-Matrix over Z[omega] -/

def rMeta3 (row col : Nat) : EInt :=
  let a := row / 3; let b := row % 3
  let c := col / 3; let d := col % 3
  if a != c then eZero
  else
    let k := (b + 3 - d) % 3
    if k == 0 then eOne
    else
      let e := (1 + a * k) % 3
      if e == 0 then eOne else if e == 1 then eOm else eOm2

theorem meta3_unitary :
    allBelow (fun r =>
      allBelow (fun c =>
        let acc := eSum 9 (fun k => eMul (eConj (rMeta3 k r)) (rMeta3 k c))
        acc == (if r == c then ⟨3, 0⟩ else eZero)) 9) 9 = true := by
  decide

def embed3RowE (m : Nat → Nat → EInt) (slot row : Nat) : List (Nat × EInt) :=
  let a := row / 9; let b := (row % 9) / 3; let c := row % 3
  (List.range 9).foldl (fun acc c2 =>
    let x := c2 / 3; let y := c2 % 3
    let (r2, col) :=
      if slot == 0 then (a * 3 + b, x * 9 + y * 3 + c)
      else (b * 3 + c, a * 9 + x * 3 + y)
    addSparseE acc col (m r2 c2)) []

/-- Exact 27x27 Braided Yang-Baxter Equation for R_meta^(3):
    (R x I)(I x R)(R x I) = (I x R)(R x I)(I x R). -/
theorem meta3_braided_ybe_27x27 :
    let r12 := embed3RowE rMeta3 0
    let r23 := embed3RowE rMeta3 1
    allBelow (fun i =>
      rowApplyE (rowApplyE (r12 i) r23) r12 == rowApplyE (rowApplyE (r23 i) r12) r23) 27 = true := by
  decide

def meta3Schmidt (a b : Nat) : EInt := rMeta3 (a * 3 + b) (a * 3)

theorem meta3_maximal_entanglement_rank3 :
    allBelow (fun i =>
      allBelow (fun j =>
        let acc := eSum 3 (fun k => eMul (eConj (meta3Schmidt k i)) (meta3Schmidt k j))
        acc == (if i == j then ⟨3, 0⟩ else eZero)) 3) 3 = true := by
  decide

/-! ## 5. Exact d = 4 (16x16) 2-Parameter Cartan-Twisted SO(4) & Sp(4) Spectral R-Matrices -/

def cartanTwistW (p q : Int) (a b : Nat) : GInt :=
  let n := p * p + q * q
  if a == b || a + b == 3 then ⟨n, 0⟩
  else if (a == 0 && b == 1) || (a == 2 && b == 0) || (a == 1 && b == 3) || (a == 3 && b == 2) then
    ⟨p * p - q * q, 2 * p * q⟩
  else
    ⟨p * p - q * q, -2 * p * q⟩

def rD4Twisted (u p q eps kappa : Int) (row col : Nat) : GInt :=
  let a := row / 4; let b := row % 4
  let c := col / 4; let d := col % 4
  let n := p * p + q * q
  let tI := if a == c && b == d then
              gMul ⟨u * u, u * kappa⟩ (cartanTwistW p q a b)
            else gZero
  let tP := if a == d && b == c then
              ⟨-n * kappa, n * u⟩
            else gZero
  let tK := if a + b == 3 && c + d == 3 then
              let sa : Int := if eps == -1 && a >= 2 then -1 else 1
              let sc : Int := if eps == -1 && c >= 2 then -1 else 1
              ⟨0, -n * u * sa * sc⟩
            else gZero
  gAdd (gAdd tI tP) tK

def d4OrbitId (idx : Nat) : Nat :=
  let a := idx / 4; let b := idx % 4
  if a == b then a
  else if a + b == 3 then 4
  else if a < b then 5 + a * 4 + b
  else 5 + b * 4 + a

def d4OrbitList (r : Nat) : List Nat :=
  let a := r / 4; let b := r % 4
  if a == b then [r]
  else if a + b == 3 then [3, 6, 9, 12]
  else [a * 4 + b, b * 4 + a]

def gListSum (l : List Nat) (f : Nat → GInt) : GInt :=
  l.foldl (fun acc k => gAdd acc (f k)) gZero

theorem d4OrbitId_of_eq_or_swap_or_sum3 (k r : Nat)
    (h : (k / 4 = r / 4 ∧ k % 4 = r % 4) ∨ (k / 4 = r % 4 ∧ k % 4 = r / 4) ∨
         (k / 4 + k % 4 = 3 ∧ r / 4 + r % 4 = 3)) :
    d4OrbitId k = d4OrbitId r := by
  simp only [d4OrbitId]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    by_cases heq : r % 4 = r / 4
    · simp [heq]
    · by_cases hs : r / 4 + r % 4 = 3
      · have hs' : r % 4 + r / 4 = 3 := by omega
        simp [heq, hs, hs', Ne.symm heq]
      · have hs' : r % 4 + r / 4 ≠ 3 := by omega
        by_cases hlt : r / 4 < r % 4
        · have hgt : ¬ (r % 4 < r / 4) := by omega
          simp [heq, Ne.symm heq, hs, hs', hlt, hgt]
        · have hlt' : r % 4 < r / 4 := by omega
          simp [heq, Ne.symm heq, hs, hs', hlt, hlt']
  · have hne1 : k / 4 ≠ k % 4 := by omega
    have hne2 : r / 4 ≠ r % 4 := by omega
    simp [hne1, hne2, h1, h2]

theorem rD4Twisted_zero_off_orbit (u p q eps kappa : Int) (k r : Nat)
    (hne : d4OrbitId k ≠ d4OrbitId r) :
    rD4Twisted u p q eps kappa k r = gZero := by
  have hnot1 : ¬ (k / 4 = r / 4 ∧ k % 4 = r % 4) := fun h =>
    hne (d4OrbitId_of_eq_or_swap_or_sum3 k r (Or.inl h))
  have hnot2 : ¬ (k / 4 = r % 4 ∧ k % 4 = r / 4) := fun h =>
    hne (d4OrbitId_of_eq_or_swap_or_sum3 k r (Or.inr (Or.inl h)))
  have hnot3 : ¬ (k / 4 + k % 4 = 3 ∧ r / 4 + r % 4 = 3) := fun h =>
    hne (d4OrbitId_of_eq_or_swap_or_sum3 k r (Or.inr (Or.inr h)))
  have hb1 : ((k / 4 == r / 4) && (k % 4 == r % 4)) = false := by
    cases h : ((k / 4 == r / 4) && (k % 4 == r % 4))
    · rfl
    · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hnot1 h
  have hb2 : ((k / 4 == r % 4) && (k % 4 == r / 4)) = false := by
    cases h : ((k / 4 == r % 4) && (k % 4 == r / 4))
    · rfl
    · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hnot2 h
  have hb3 : ((k / 4 + k % 4 == 3) && (r / 4 + r % 4 == 3)) = false := by
    cases h : ((k / 4 + k % 4 == 3) && (r / 4 + r % 4 == 3))
    · rfl
    · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hnot3 h
  unfold rD4Twisted
  simp only [hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte, gAdd, gZero]
  rfl

theorem gSum_congr (n : Nat) (f g : Nat → GInt) (h : ∀ k, k < n → f k = g k) :
    gSum n f = gSum n g := by
  have aux : ∀ m acc, m ≤ n → gSumAux f m acc = gSumAux g m acc := by
    intro m
    induction m with
    | zero => intro acc _; rfl
    | succ k ih =>
      intro acc hm
      simp only [gSumAux]
      have hk : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm
      rw [h k hk]
      exact ih _ (Nat.le_of_lt hk)
  exact aux n gZero (Nat.le_refl n)

theorem gSum_zero_of_all_zero (n : Nat) (f : Nat → GInt) (h : ∀ k, k < n → f k = gZero) :
    gSum n f = gZero := by
  have aux : ∀ m, m ≤ n → gSumAux f m gZero = gZero := by
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [gSumAux]
      have hk : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm
      rw [h k hk]
      exact ih (Nat.le_of_lt hk)
  exact aux n (Nat.le_refl n)

/-- Rock-solid orbit-collapse lemma: gSum 16 f = gListSum (d4OrbitList r) f when f vanishes off orbit! -/
theorem gSum16_eq_orbitSum (r : Nat) (hr : r < 16) (f : Nat → GInt)
    (hoff : ∀ k, k < 16 → d4OrbitId k ≠ d4OrbitId r → f k = gZero) :
    gSum 16 f = gListSum (d4OrbitList r) f := by
  have hfilt : ∀ k, k < 16 → f k = if d4OrbitId k == d4OrbitId r then f k else gZero := by
    intro k hk
    cases h : (d4OrbitId k == d4OrbitId r)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hoff k hk (fun heq => by rw [beq_iff_eq.mpr heq] at h; cases h)
    · simp
  rw [gSum_congr 16 f _ hfilt]
  have hcr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
             r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
  rcases hcr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp [gSum, gSumAux, gListSum, d4OrbitList, d4OrbitId, gAdd, gZero];
   try exact ⟨by omega, by omega⟩)

def d4SameOrbitPairs : List (Nat × Nat) :=
  [(0,0),(5,5),(10,10),(15,15),
   (3,3),(3,6),(3,9),(3,12),(6,3),(6,6),(6,9),(6,12),
   (9,3),(9,6),(9,9),(9,12),(12,3),(12,6),(12,9),(12,12),
   (1,1),(1,4),(4,1),(4,4),(2,2),(2,8),(8,2),(8,8),
   (7,7),(7,13),(13,7),(13,13),(11,11),(11,14),(14,11),(14,14)]

def pairIn (x : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => false
  | y :: ys => (x == y) || pairIn x ys

theorem d4_same_orbit_mem (r c : Nat) (hr : r < 16) (hc : c < 16)
    (horb : d4OrbitId r = d4OrbitId c) : (r, c) ∈ d4SameOrbitPairs := by
  have hchk : allBelow (fun i => allBelow (fun j =>
      !(d4OrbitId i == d4OrbitId j) || pairIn (i, j) d4SameOrbitPairs) 16) 16 = true := by
    decide
  have haux : ∀ (p : Nat → Bool) (n : Nat), allBelow p n = true → ∀ i, i < n → p i = true := by
    intro p n
    induction n with
    | zero => intro _ i hi; omega
    | succ t iht =>
      intro h i hi
      simp only [allBelow, Bool.and_eq_true] at h
      by_cases he : i = t
      · rw [he]; exact h.1
      · exact iht h.2 i (by omega)
  have hrow := haux _ 16 hchk r hr
  have hcell := haux _ 16 hrow c hc
  have hbeq : (d4OrbitId r == d4OrbitId c) = true := beq_iff_eq.mpr horb
  rw [hbeq] at hcell
  simp only [Bool.not_true, Bool.false_or] at hcell
  have hmem : ∀ l, pairIn (r, c) l = true → (r, c) ∈ l := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons y ys ih =>
      intro h
      simp only [pairIn, Bool.or_eq_true] at h
      rcases h with heq | hrest
      · have hxy : (r, c) = y := beq_iff_eq.mp heq
        rw [hxy]; exact List.Mem.head ys
      · exact List.Mem.tail y (ih hrest)
  exact hmem d4SameOrbitPairs hcell

theorem so4_twisted_unitary_on_same_orbit (u p q : Int) (r c : Nat)
    (hr : r < 16) (hc : c < 16) (horb : d4OrbitId r = d4OrbitId c) :
    gListSum (d4OrbitList r) (fun k =>
      gMul (gConj (rD4Twisted u p q 1 1 k r)) (rD4Twisted u p q 1 1 k c)) =
    if r == c then ⟨(p * p + q * q) * (p * p + q * q) * (u * u + 1) * (u * u + 1), 0⟩
    else gZero := by
  have hmem := d4_same_orbit_mem r c hr hc horb
  simp only [d4SameOrbitPairs] at hmem
  simp at hmem
  rcases hmem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
  (simp [gListSum, d4OrbitList, rD4Twisted, cartanTwistW, gAdd, gMul, gConj, gZero]; try grind)

theorem sp4_twisted_unitary_on_same_orbit (u p q : Int) (r c : Nat)
    (hr : r < 16) (hc : c < 16) (horb : d4OrbitId r = d4OrbitId c) :
    gListSum (d4OrbitList r) (fun k =>
      gMul (gConj (rD4Twisted u p q (-1) 3 k r)) (rD4Twisted u p q (-1) 3 k c)) =
    if r == c then ⟨(p * p + q * q) * (p * p + q * q) * (u * u + 1) * (u * u + 9), 0⟩
    else gZero := by
  have hmem := d4_same_orbit_mem r c hr hc horb
  simp only [d4SameOrbitPairs] at hmem
  simp at hmem
  rcases hmem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
  (simp [gListSum, d4OrbitList, rD4Twisted, cartanTwistW, gAdd, gMul, gConj, gZero]; try grind)

/-- Universal Unitarity of Cartan-Twisted SO(4) (16x16) for ALL u, p, q in Z:
    R^F_SO4(u; p, q)^dag R^F_SO4(u; p, q) = (p^2 + q^2)^2 * (u^2 + 1)^2 * I_16. -/
theorem so4_twisted_unitary_universal (u p q : Int) (r c : Nat) (hr : r < 16) (hc : c < 16) :
    gSum 16 (fun k =>
      gMul (gConj (rD4Twisted u p q 1 1 k r)) (rD4Twisted u p q 1 1 k c)) =
    if r == c then ⟨(p * p + q * q) * (p * p + q * q) * (u * u + 1) * (u * u + 1), 0⟩
    else gZero := by
  by_cases horb : d4OrbitId r = d4OrbitId c
  · rw [gSum16_eq_orbitSum r hr _ (fun k _ hne => by
      rw [rD4Twisted_zero_off_orbit u p q 1 1 k r hne]; simp [gConj, gMul, gZero])]
    exact so4_twisted_unitary_on_same_orbit u p q r c hr hc horb
  · have hne : (r == c) = false := by
      cases h : (r == c)
      · rfl
      · exfalso; have hrc : r = c := beq_iff_eq.mp h; subst hrc; exact horb rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    apply gSum_zero_of_all_zero
    intro k _
    by_cases hkr : d4OrbitId k = d4OrbitId r
    · have hkc : d4OrbitId k ≠ d4OrbitId c := by rw [hkr]; exact horb
      rw [rD4Twisted_zero_off_orbit u p q 1 1 k c hkc]
      simp [gMul, gZero]
    · rw [rD4Twisted_zero_off_orbit u p q 1 1 k r hkr]
      simp [gConj, gMul, gZero]

/-- Universal Unitarity of Cartan-Twisted Sp(4) (16x16) for ALL u, p, q in Z:
    R^F_Sp4(u; p, q)^dag R^F_Sp4(u; p, q) = (p^2 + q^2)^2 * (u^2 + 1) * (u^2 + 9) * I_16. -/
theorem sp4_twisted_unitary_universal (u p q : Int) (r c : Nat) (hr : r < 16) (hc : c < 16) :
    gSum 16 (fun k =>
      gMul (gConj (rD4Twisted u p q (-1) 3 k r)) (rD4Twisted u p q (-1) 3 k c)) =
    if r == c then ⟨(p * p + q * q) * (p * p + q * q) * (u * u + 1) * (u * u + 9), 0⟩
    else gZero := by
  by_cases horb : d4OrbitId r = d4OrbitId c
  · rw [gSum16_eq_orbitSum r hr _ (fun k _ hne => by
      rw [rD4Twisted_zero_off_orbit u p q (-1) 3 k r hne]; simp [gConj, gMul, gZero])]
    exact sp4_twisted_unitary_on_same_orbit u p q r c hr hc horb
  · have hne : (r == c) = false := by
      cases h : (r == c)
      · rfl
      · exfalso; have hrc : r = c := beq_iff_eq.mp h; subst hrc; exact horb rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    apply gSum_zero_of_all_zero
    intro k _
    by_cases hkr : d4OrbitId k = d4OrbitId r
    · have hkc : d4OrbitId k ≠ d4OrbitId c := by rw [hkr]; exact horb
      rw [rD4Twisted_zero_off_orbit u p q (-1) 3 k c hkc]
      simp [gMul, gZero]
    · rw [rD4Twisted_zero_off_orbit u p q (-1) 3 k r hkr]
      simp [gConj, gMul, gZero]

/-- Fast canonical sparse row embedding of d=4 Cartan-twisted SO(4)/Sp(4) into 64x64 slots. -/
def so4RowMul (u p q eps kappa : Int) (slot row : Nat) : List (Nat × GInt) :=
  let a := row / 16; let b := (row % 16) / 4; let c := row % 4
  let m := rD4Twisted u p q eps kappa
  if slot == 0 then
    let r2 := a * 4 + b
    (d4OrbitList r2).foldl (fun acc c2 =>
      addSparseG acc ((c2 / 4) * 16 + (c2 % 4) * 4 + c) (m r2 c2)) []
  else if slot == 1 then
    let r2 := a * 4 + c
    (d4OrbitList r2).foldl (fun acc c2 =>
      addSparseG acc ((c2 / 4) * 16 + b * 4 + (c2 % 4)) (m r2 c2)) []
  else
    let r2 := b * 4 + c
    (d4OrbitList r2).foldl (fun acc c2 =>
      addSparseG acc (a * 16 + (c2 / 4) * 4 + (c2 % 4)) (m r2 c2)) []

theorem so4_sparse_matches_dense_16x16 :
    allBelow (fun r =>
      allBelow (fun c =>
        let row := (d4OrbitList r).foldl (fun acc c2 => addSparseG acc c2 (rD4Twisted 2 2 1 1 1 r c2)) []
        rowLookupG row c == rD4Twisted 2 2 1 1 1 r c) 16) 16 = true := by
  decide

/-- Exact 64x64 Spectral-Parameter QYBE for Cartan-Twisted SO(4) R^F_SO4(u; p=2, q=1)
    (twist z = (3+4i)/5, u=5, v=3, u-v=2) verified row-by-row across all 64 rows! -/
theorem so4_twisted_qybe_64x64 :
    let r12 := so4RowMul 2 2 1 1 1 0
    let r13 := so4RowMul 5 2 1 1 1 1
    let r23 := so4RowMul 3 2 1 1 1 2
    allBelow (fun i =>
      rowApplyG (rowApplyG (r12 i) r13) r23 == rowApplyG (rowApplyG (r23 i) r13) r12) 64 = true := by
  decide

/-- Exact 64x64 Spectral-Parameter QYBE for Cartan-Twisted Sp(4) R^F_Sp4(u; p=2, q=1)
    (symplectic Bell singlet, kappa=3, twist z = (3+4i)/5, u=5, v=3, u-v=2)! -/
theorem sp4_twisted_qybe_64x64 :
    let r12 := so4RowMul 2 2 1 (-1) 3 0
    let r13 := so4RowMul 5 2 1 (-1) 3 1
    let r23 := so4RowMul 3 2 1 (-1) 3 2
    allBelow (fun i =>
      rowApplyG (rowApplyG (r12 i) r13) r23 == rowApplyG (rowApplyG (r23 i) r13) r12) 64 = true := by
  decide

/-- Universal Full Schmidt-Rank-4 Maximal Entangling Power of R^F_SO4(u; p, q) for ALL u, p, q. -/
theorem so4_twisted_schmidt_rank4_universal (u p q : Int) (hu : u ≠ 0) (hn : p * p + q * q ≠ 0) :
    let s03 := rD4Twisted u p q 1 1 3 3
    let s12 := rD4Twisted u p q 1 1 6 3
    let s21 := rD4Twisted u p q 1 1 9 3
    let s30 := rD4Twisted u p q 1 1 12 3
    let det4 := gMul (gMul s03 s12) (gMul s21 s30)
    det4 = ⟨(p * p + q * q) ^ 4 * u ^ 4, 0⟩ ∧ det4 ≠ gZero := by
  refine ⟨?_, ?_⟩
  · simp [rD4Twisted, cartanTwistW, gAdd, gMul, gZero]
    exact ⟨by grind, by grind⟩
  · simp [rD4Twisted, cartanTwistW, gAdd, gMul, gZero]
    intro hre _
    have hN2 : (p * p + q * q) * (p * p + q * q) ≠ 0 := Int.mul_ne_zero hn hn
    have hN4 : ((p * p + q * q) * (p * p + q * q)) * ((p * p + q * q) * (p * p + q * q)) ≠ 0 :=
      Int.mul_ne_zero hN2 hN2
    have hu2 : u * u ≠ 0 := Int.mul_ne_zero hu hu
    have hu4 : (u * u) * (u * u) ≠ 0 := Int.mul_ne_zero hu2 hu2
    have hnz : ((p * p + q * q) * (p * p + q * q)) * ((p * p + q * q) * (p * p + q * q)) * ((u * u) * (u * u)) ≠ 0 :=
      Int.mul_ne_zero hN4 hu4
    have hz : ((p * p + q * q) * (p * p + q * q)) * ((p * p + q * q) * (p * p + q * q)) * ((u * u) * (u * u)) = 0 := by
      grind
    exact hnz hz

theorem so4_twisted_max_2ebit_at_u1 (p q : Int) :
    let n2 := (p * p + q * q) * (p * p + q * q)
    gNorm2 (rD4Twisted 1 p q 1 1 3 3) = n2 ∧
    gNorm2 (rD4Twisted 1 p q 1 1 6 3) = n2 ∧
    gNorm2 (rD4Twisted 1 p q 1 1 9 3) = n2 ∧
    gNorm2 (rD4Twisted 1 p q 1 1 12 3) = n2 := by
  simp [rD4Twisted, cartanTwistW, gAdd, gMul, gZero, gNorm2]
  grind

theorem sp4_twisted_schmidt_rank4_universal (u p q : Int) (hu : u ≠ 0) (hn : p * p + q * q ≠ 0) :
    let s03 := rD4Twisted u p q (-1) 3 3 3
    let s12 := rD4Twisted u p q (-1) 3 6 3
    let s21 := rD4Twisted u p q (-1) 3 9 3
    let s30 := rD4Twisted u p q (-1) 3 12 3
    let det4 := gMul (gMul s03 s12) (gMul s21 s30)
    det4 ≠ gZero := by
  simp [rD4Twisted, cartanTwistW, gAdd, gMul, gZero]
  intro hre _
  have h1 : (p * p + q * q) * (p * p + q * q) ≠ 0 := Int.mul_ne_zero hn hn
  have hN4 : ((p * p + q * q) * (p * p + q * q)) * ((p * p + q * q) * (p * p + q * q)) ≠ 0 :=
    Int.mul_ne_zero h1 h1
  have hu2 : u * u ≠ 0 := Int.mul_ne_zero hu hu
  have hu4 : (u * u) * (u * u) ≠ 0 := Int.mul_ne_zero hu2 hu2
  have hnz : -7 * (((p * p + q * q) * (p * p + q * q)) * ((p * p + q * q) * (p * p + q * q))) * ((u * u) * (u * u)) ≠ 0 :=
    Int.mul_ne_zero (Int.mul_ne_zero (by decide) hN4) hu4
  have hz : -7 * (((p * p + q * q) * (p * p + q * q)) * ((p * p + q * q) * (p * p + q * q))) * ((u * u) * (u * u)) = 0 := by
    grind
  exact hnz hz

/-! ## 6. Universal 3-Parameter S^1 x S^2 Clifford-Dirac Cl_4 Braided d=4 (16x16) R-Matrix -/

def pauli (k r c : Nat) : GInt :=
  match k with
  | 0 => if r == c then gOne else gZero
  | 1 => if r != c then gOne else gZero
  | 2 => if r == 0 && c == 1 then ⟨0, -1⟩ else if r == 1 && c == 0 then ⟨0, 1⟩ else gZero
  | _ => if r == 0 && c == 0 then gOne else if r == 1 && c == 1 then ⟨-1, 0⟩ else gZero

def kron2 (A B : Nat → Nat → GInt) (r c : Nat) : GInt :=
  gMul (A (r / 2) (c / 2)) (B (r % 2) (c % 2))

def gammaCl4 (idx r c : Nat) : GInt :=
  match idx with
  | 0 => kron2 (pauli 3) (pauli 0) r c
  | 1 => kron2 (pauli 1) (pauli 3) r c
  | 2 => kron2 (pauli 1) (pauli 1) r c
  | 3 => kron2 (pauli 1) (pauli 2) r c
  | _ => kron2 (pauli 2) (pauli 0) r c

theorem cl4_clifford_relations :
    allBelow (fun a =>
      allBelow (fun b =>
        allBelow (fun r =>
          allBelow (fun c =>
            let ab := matMulG 4 (gammaCl4 a) (gammaCl4 b) r c
            let ba := matMulG 4 (gammaCl4 b) (gammaCl4 a) r c
            let tgt := if a == b && r == c then ⟨2, 0⟩ else gZero
            gAdd ab ba == tgt) 4) 4) 5) 5 = true := by
  decide

theorem cl4_hermitian :
    allBelow (fun a =>
      allBelow (fun r =>
        allBelow (fun c =>
          gConj (gammaCl4 a c r) == gammaCl4 a r c) 4) 4) 5 = true := by
  decide

def diracA (a1 a2 : Int) (r c : Nat) : GInt :=
  gAdd (gScale a1 (gammaCl4 0 r c)) (gScale a2 (gammaCl4 1 r c))

def diracB (b3 b4 b5 : Int) (r c : Nat) : GInt :=
  gAdd (gAdd (gScale b3 (gammaCl4 2 r c)) (gScale b4 (gammaCl4 3 r c))) (gScale b5 (gammaCl4 4 r c))

theorem cl4_diracA_sq_universal (a1 a2 : Int) (r c : Nat) (hr : r < 4) (hc : c < 4) :
    matMulG 4 (diracA a1 a2) (diracA a1 a2) r c =
    if r == c then ⟨a1 * a1 + a2 * a2, 0⟩ else gZero := by
  have hcr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hcc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hcr with rfl | rfl | rfl | rfl <;>
  rcases hcc with rfl | rfl | rfl | rfl <;>
  (simp [matMulG, gSum, gSumAux, diracA, gammaCl4, kron2, pauli,
         gAdd, gMul, gScale, gZero, gOne]; try grind)

theorem cl4_diracB_sq_universal (b3 b4 b5 : Int) (r c : Nat) (hr : r < 4) (hc : c < 4) :
    matMulG 4 (diracB b3 b4 b5) (diracB b3 b4 b5) r c =
    if r == c then ⟨b3 * b3 + b4 * b4 + b5 * b5, 0⟩ else gZero := by
  have hcr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hcc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hcr with rfl | rfl | rfl | rfl <;>
  rcases hcc with rfl | rfl | rfl | rfl <;>
  (simp [matMulG, gSum, gSumAux, diracB, gammaCl4, kron2, pauli,
         gAdd, gMul, gScale, gZero, gOne]; try grind)

theorem cl4_diracAB_anticomm_universal (a1 a2 b3 b4 b5 : Int) (r c : Nat) (hr : r < 4) (hc : c < 4) :
    gAdd (matMulG 4 (diracA a1 a2) (diracB b3 b4 b5) r c)
         (matMulG 4 (diracB b3 b4 b5) (diracA a1 a2) r c) = gZero := by
  have hcr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hcc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hcr with rfl | rfl | rfl | rfl <;>
  rcases hcc with rfl | rfl | rfl | rfl <;>
  (simp [matMulG, gSum, gSumAux, diracA, diracB, gammaCl4, kron2, pauli,
         gAdd, gMul, gScale, gZero, gOne]; try grind)

def rCl4Sample (row col : Nat) : GInt :=
  let a := row / 4; let b := row % 4
  let c := col / 4; let d := col % 4
  let tI := if row == col then ⟨35, 0⟩ else gZero
  let tU := gMul gI (gMul (diracA 3 4 a c) (diracB 2 3 6 b d))
  gAdd tI tU

theorem cl4_dirac_sample_unitary :
    allBelow (fun r =>
      allBelow (fun c =>
        let acc := gSum 16 (fun k => gMul (gConj (rCl4Sample k r)) (rCl4Sample k c))
        acc == (if r == c then ⟨2450, 0⟩ else gZero)) 16) 16 = true := by
  decide

/-! ## 7. Exact 3D Zamolodchikov Tetrahedron Equation (8x8 on 64x64) -/

def vBellEntry (r2 c2 : Nat) : Int :=
  match r2, c2 with
  | 0, 0 => 1  | 0, 3 => 1
  | 1, 1 => 1  | 1, 2 => 1
  | 2, 1 => 1  | 2, 2 => -1
  | 3, 0 => -1 | 3, 3 => 1
  | _, _ => 0

def tTetra3D (r c : Nat) : Int :=
  if r % 2 != c % 2 then 0
  else
    let s : Int := if c % 2 == 1 then -1 else 1
    s * vBellEntry (r / 2) (c / 2)

def tetraDot (r c : Nat) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc => tetraDot r c k (acc + tTetra3D k r * tTetra3D k c)

theorem tetra3d_vbell_z3_unitary :
    allBelow (fun r =>
      allBelow (fun c =>
        tetraDot r c 8 0 == (if r == c then 2 else 0)) 8) 8 = true := by
  decide

def bitOf6 (x pos : Nat) : Nat := (x >>> (5 - pos)) &&& 1
def setBit6 (x pos v : Nat) : Nat :=
  let sh := 5 - pos
  (x &&& (63 ^^^ (1 <<< sh))) ||| ((v &&& 1) <<< sh)

def embedTetraRowI (op : Nat → Nat → Int) (p0 p1 p2 r : Nat) : List (Nat × Int) :=
  let ri := (bitOf6 r p0 <<< 2) ||| (bitOf6 r p1 <<< 1) ||| bitOf6 r p2
  (List.range 8).foldl (fun acc ci =>
    let v := op ri ci
    if v == 0 then acc
    else
      let c1 := setBit6 r p0 ((ci >>> 2) &&& 1)
      let c2 := setBit6 c1 p1 ((ci >>> 1) &&& 1)
      let c3 := setBit6 c2 p2 (ci &&& 1)
      addSparseI acc c3 v) []

/-- Exact 64x64 3D Zamolodchikov Tetrahedron Equation:
    T_{123} T_{145} T_{246} T_{356} = T_{356} T_{246} T_{145} T_{123} (row-by-row across all 64 rows!). -/
theorem tetra3d_vbell_z3_eq_64x64 :
    let t123 := embedTetraRowI tTetra3D 0 1 2
    let t145 := embedTetraRowI tTetra3D 0 3 4
    let t246 := embedTetraRowI tTetra3D 1 3 5
    let t356 := embedTetraRowI tTetra3D 2 4 5
    allBelow (fun i =>
      rowApplyI (rowApplyI (rowApplyI (t123 i) t145) t246) t356 ==
      rowApplyI (rowApplyI (rowApplyI (t356 i) t246) t145) t123) 64 = true := by
  decide

theorem tetra3d_vbell_z3_noncommuting :
    let t123 := embedTetraRowI tTetra3D 0 1 2
    let t145 := embedTetraRowI tTetra3D 0 3 4
    rowApplyI (t123 0) t145 ≠ rowApplyI (t145 0) t123 := by
  decide

theorem tetra3d_vbell_z3_entangling :
    tTetra3D 0 0 * tTetra3D 6 0 - tTetra3D 2 0 * tTetra3D 4 0 = -1 := by
  decide

/-- 2-Parameter Spectral-Parameter 3D Zamolodchikov Tetrahedron Family:
    T_{123}(u; c, s) = (i u I_{12} + P_{12}) x (c I_3 + i s Z_3) in U(8). -/
def tTetraSpec (u c s : Int) (row col : Nat) : GInt :=
  if row % 2 != col % 2 then gZero
  else
    let z3 : GInt := if col % 2 == 1 then ⟨c, -s⟩ else ⟨c, s⟩
    let a := row / 4; let b := (row % 4) / 2
    let ap := col / 4; let bp := (col % 4) / 2
    let tI := if a == ap && b == bp then ⟨0, u⟩ else gZero
    let tP := if a == bp && b == ap then gOne else gZero
    gMul (gAdd tI tP) z3

theorem tetra3d_spectral_unitary_universal (u c s : Int) (r col : Nat) (hr : r < 8) (hc : col < 8) :
    gSum 8 (fun k => gMul (gConj (tTetraSpec u c s k r)) (tTetraSpec u c s k col)) =
    if r == col then ⟨(u * u + 1) * (c * c + s * s), 0⟩ else gZero := by
  have hcr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  have hcc : col = 0 ∨ col = 1 ∨ col = 2 ∨ col = 3 ∨ col = 4 ∨ col = 5 ∨ col = 6 ∨ col = 7 := by omega
  rcases hcr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp [gSum, gSumAux, tTetraSpec, gAdd, gMul, gConj, gZero, gOne]; try grind)

def embedTetraRowG (op : Nat → Nat → GInt) (p0 p1 p2 r : Nat) : List (Nat × GInt) :=
  let ri := (bitOf6 r p0 <<< 2) ||| (bitOf6 r p1 <<< 1) ||| bitOf6 r p2
  (List.range 8).foldl (fun acc ci =>
    let v := op ri ci
    if v == gZero then acc
    else
      let c1 := setBit6 r p0 ((ci >>> 2) &&& 1)
      let c2 := setBit6 c1 p1 ((ci >>> 1) &&& 1)
      let c3 := setBit6 c2 p2 (ci &&& 1)
      addSparseG acc c3 v) []

theorem tetra3d_spectral_eq_64x64 :
    let t123 := embedTetraRowG (tTetraSpec 2 2 3) 0 1 2
    let t145 := embedTetraRowG (tTetraSpec 5 2 3) 0 3 4
    let t246 := embedTetraRowG (tTetraSpec 3 2 3) 1 3 5
    let t356 := embedTetraRowG (tTetraSpec 7 2 3) 2 4 5
    allBelow (fun i =>
      rowApplyG (rowApplyG (rowApplyG (t123 i) t145) t246) t356 ==
      rowApplyG (rowApplyG (rowApplyG (t356 i) t246) t145) t123) 64 = true := by
  decide

/-! ## 8. Five Structural Broken-Model Negative Controls (neg_ctrl_*) -/

/-- NC1: Perturbing entry (0,0) of R_SO3(u) by +1 breaks the 27x27 spectral QYBE on row 0. -/
def rSO3Perturbed (u : Int) (row col : Nat) : GInt :=
  if row == 0 && col == 0 then gAdd (rSO3 u row col) gOne else rSO3 u row col

theorem neg_ctrl_1_so3_perturbed_fails_qybe :
    let r12 := embed3RowG (rSO3Perturbed 2) 0
    let r13 := embed3RowG (rSO3Perturbed 5) 1
    let r23 := embed3RowG (rSO3Perturbed 3) 2
    rowApplyG (rowApplyG (r12 0) r13) r23 ≠ rowApplyG (rowApplyG (r23 0) r13) r12 := by
  decide

/-- NC2: Using wrong coupling kappa = 2 (instead of kappa = 1) in Cartan-twisted SO(4)
    breaks unitarity R^dag R = c I_16 on diagonal entries (0,0) vs (3,3). -/
theorem neg_ctrl_2_so4_wrong_kappa_fails_unitarity :
    let diag0 := gSum 16 (fun k => gMul (gConj (rD4Twisted 2 2 1 1 2 k 0)) (rD4Twisted 2 2 1 1 2 k 0))
    let diag3 := gSum 16 (fun k => gMul (gConj (rD4Twisted 2 2 1 1 2 k 3)) (rD4Twisted 2 2 1 1 2 k 3))
    diag0 ≠ diag3 := by
  decide

/-- NC3: Perturbing the quadratic Gauss phase omega on entry (0, 1) of R_meta^(3) to +1
    breaks the 27x27 braided Yang-Baxter equation on row 0. -/
def rMeta3Broken (row col : Nat) : EInt :=
  if row == 0 && col == 1 then eOne else rMeta3 row col

theorem neg_ctrl_3_meta3_broken_phase_fails_braid :
    let r12 := embed3RowE rMeta3Broken 0
    let r23 := embed3RowE rMeta3Broken 1
    rowApplyE (rowApplyE (r12 0) r23) r12 ≠ rowApplyE (rowApplyE (r23 0) r12) r23 := by
  decide

/-- NC4: Choosing a commuting pair (G1, G1) instead of anticommuting Dirac generators (A, B)
    breaks the Clifford anticommutation condition {A, B} = 0. -/
theorem neg_ctrl_4_cl4_commuting_breaks_anticomm :
    gAdd (matMulG 4 (gammaCl4 0) (gammaCl4 0) 0 0) (matMulG 4 (gammaCl4 0) (gammaCl4 0) 0 0) ≠ gZero := by
  decide

/-- NC5: Perturbing entry (0,0) of T_{123} = R^{VBell}_{12} x Z_3 from +1 to +2 breaks
    the 64x64 3D Zamolodchikov Tetrahedron Equation on row 0. -/
def tTetra3DPerturbed (r c : Nat) : Int :=
  if r == 0 && c == 0 then 2 else tTetra3D r c

theorem neg_ctrl_5_tetra3d_perturbed_fails_64x64 :
    let t123 := embedTetraRowI tTetra3DPerturbed 0 1 2
    let t145 := embedTetraRowI tTetra3DPerturbed 0 3 4
    let t246 := embedTetraRowI tTetra3DPerturbed 1 3 5
    let t356 := embedTetraRowI tTetra3DPerturbed 2 4 5
    rowApplyI (rowApplyI (rowApplyI (t123 0) t145) t246) t356 ≠
    rowApplyI (rowApplyI (rowApplyI (t356 0) t246) t145) t123 := by
  decide

end PhysQuantumYbIntegrability
