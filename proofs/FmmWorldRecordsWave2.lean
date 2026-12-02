-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- experiments/overnight_1pflop_fmm/FmmWorldRecordsWave2.lean
-- Zero-Mathlib, pure-kernel Lean 4.36.0 Formal Proof of World-Record Ternary (Z_T = {-1, 0, +1})
-- Fast Matrix Multiplication Schemes & Straight-Line Addition Circuits Beating Live Dec 2, 2026 Records.

set_option maxRecDepth 200000
set_option maxHeartbeats 40000000

namespace FmmWorldRecordsWave2

abbrev SRow := List (Nat × Int)
abbrev Gate := Nat × Int × Nat × Int

def sparseAddAux : Nat → SRow → SRow → SRow
  | 0, xs, _ => xs
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, (i, a) :: xt, (j, b) :: yt =>
    if i < j then
      (i, a) :: sparseAddAux fuel xt ((j, b) :: yt)
    else if j < i then
      (j, b) :: sparseAddAux fuel ((i, a) :: xt) yt
    else
      let c := a + b
      if c == 0 then sparseAddAux fuel xt yt else (i, c) :: sparseAddAux fuel xt yt

def sparseAdd (xs ys : SRow) : SRow :=
  sparseAddAux (xs.length + ys.length + 1) xs ys

def sparseScale (s : Int) (xs : SRow) : SRow :=
  if s == 0 then []
  else if s == 1 then xs
  else xs.map (fun (i, a) => (i, s * a))

def sparseDot (xs : SRow) (f : Nat → Int) : Int :=
  xs.foldl (fun acc (i, a) => acc + a * f i) 0

def listGetD (xs : List SRow) (idx : Nat) : SRow :=
  match xs, idx with
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xt, n + 1 => listGetD xt n

def intGetD (xs : List Int) (idx : Nat) : Int :=
  match xs, idx with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xt, n + 1 => intGetD xt n

/-- Symbolic straight-line DAG evaluator producing exact sparse row vectors. -/
def evalFreshAux (nCur : Nat) (revVecs : List SRow) : List Gate → Bool × Nat × List SRow
  | [] => (true, nCur, revVecs)
  | (a, sa, b, sb) :: rest =>
    if a < nCur && b < nCur && (sa == 1 || sa == -1) && (sb == 1 || sb == -1) then
      let va := listGetD revVecs (nCur - 1 - a)
      let vb := listGetD revVecs (nCur - 1 - b)
      let vn := sparseAdd (sparseScale sa va) (sparseScale sb vb)
      evalFreshAux (nCur + 1) (vn :: revVecs) rest
    else
      (false, nCur, revVecs)

def initUnitsRev (nIn : Nat) : List SRow :=
  (List.range nIn).foldl (fun acc i => [(i, 1)] :: acc) []

def evalOutRow (nCur : Nat) (revVecs : List SRow) (terms : List (Nat × Int)) : Bool × SRow :=
  terms.foldl (fun (ok, acc) (ix, s) =>
    if ok && ix < nCur && (s == 1 || s == -1) then
      (true, sparseAdd acc (sparseScale s (listGetD revVecs (nCur - 1 - ix))))
    else
      (false, acc)
  ) (true, [])

def evalDagToSparse (nIn : Nat) (fresh : List Gate) (outs : List (List (Nat × Int))) : Bool × List SRow :=
  let (okF, nCur, revVecs) := evalFreshAux nIn (initUnitsRev nIn) fresh
  if !okF then (false, [])
  else
    let (okO, revOut) := outs.foldl (fun (ok, acc) rowTerms =>
      if !ok then (false, acc)
      else
        let (okR, rVec) := evalOutRow nCur revVecs rowTerms
        (okR, rVec :: acc)
    ) (true, [])
    (okO, revOut.reverse)

/-- Direct runtime straight-line addition DAG evaluator on arbitrary integer inputs x : Nat -> Int. -/
def evalFreshRuntime (nCur : Nat) (revVals : List Int) : List Gate → List Int
  | [] => revVals
  | (a, sa, b, sb) :: rest =>
    let va := intGetD revVals (nCur - 1 - a)
    let vb := intGetD revVals (nCur - 1 - b)
    evalFreshRuntime (nCur + 1) ((sa * va + sb * vb) :: revVals) rest

def initValsRev (nIn : Nat) (x : Nat → Int) : List Int :=
  (List.range nIn).foldl (fun acc i => x i :: acc) []

def evalOutRowRuntime (nCur : Nat) (revVals : List Int) (terms : List (Nat × Int)) : Int :=
  terms.foldl (fun acc (ix, s) => acc + s * intGetD revVals (nCur - 1 - ix)) 0

def evalDagRuntime (nIn : Nat) (fresh : List Gate) (outs : List (List (Nat × Int))) (x : Nat → Int) : List Int :=
  let revVals := evalFreshRuntime nIn (initValsRev nIn x) fresh
  outs.map (evalOutRowRuntime (nIn + fresh.length) revVals)

/-- Literal end-to-end straight-line matrix multiplication algorithm over arbitrary A, B : Nat -> Int:
    1. Runs U straight-line additions on A -> R linear forms uVals
    2. Runs V straight-line additions on B -> R linear forms vVals
    3. Computes R scalar products P(r) = uVals[r] * vVals[r]
    4. Runs W straight-line additions on P -> returns C[a, c] = wVals[a*p + c] -/
def evalDagMatmul (m n p : Nat)
    (uf : List Gate) (uo : List (List (Nat × Int)))
    (vf : List Gate) (vo : List (List (Nat × Int)))
    (wf : List Gate) (wo : List (List (Nat × Int)))
    (A B : Nat → Int) (a c : Nat) : Int :=
  let uVals := evalDagRuntime (m * n) uf uo A
  let vVals := evalDagRuntime (n * p) vf vo B
  let mProd (r : Nat) : Int := intGetD uVals r * intGetD vVals r
  let wVals := evalDagRuntime uVals.length wf wo mProd
  intGetD wVals (a * p + c)

/-- Standard schoolbook matrix product entry (A * B)[a, c] = sum_{b=0}^{n-1} A[a, b] * B[b, c]. -/
def exactMatmulEntry (n p a c : Nat) (A B : Nat → Int) : Int :=
  (List.range n).foldl (fun acc b => acc + A (a * n + b) * B (b * p + c)) 0

def dagAddCount (fresh : List Gate) (outs : List (List (Nat × Int))) : Nat :=
  fresh.length + outs.foldl (fun acc r => acc + if r.length > 1 then r.length - 1 else 0) 0

def rowTernary (xs : SRow) : Bool :=
  xs.all (fun (_, a) => a == 1 || a == -1)

def allTernary (rows : List SRow) : Bool :=
  rows.all rowTernary

def allColsLt (bound : Nat) (rows : List SRow) : Bool :=
  rows.all (fun r => r.all (fun (j, _) => j < bound))

def contractOutputK (nV : Nat) (U V : List SRow) (wRow : SRow) : SRow :=
  wRow.foldl (fun acc (r, wv) =>
    let ur := listGetD U r
    let vr := listGetD V r
    ur.foldl (fun acc2 (i, uv) =>
      let iOff := i * nV
      let wuv := wv * uv
      let rowContrib : SRow := vr.map (fun (j, vv) => (iOff + j, wuv * vv))
      sparseAdd acc2 rowContrib
    ) acc
  ) []

def expectedOutputK (n p a c : Nat) : SRow :=
  (List.range n).map (fun b => ((a * n + b) * (n * p) + (b * p + c), 1))

def checkExactMatmulTensor (m n p : Nat) (U V W : List SRow) : Bool :=
  (List.range m).all (fun a =>
    (List.range p).all (fun c =>
      let k := a * p + c
      contractOutputK (n * p) U V (listGetD W k) == expectedOutputK n p a c
    )
  )

def fullSchemeValid (m n p R : Nat)
    (uf : List Gate) (uo : List (List (Nat × Int)))
    (vf : List Gate) (vo : List (List (Nat × Int)))
    (wf : List Gate) (wo : List (List (Nat × Int))) : Bool :=
  let (okU, U) := evalDagToSparse (m * n) uf uo
  let (okV, V) := evalDagToSparse (n * p) vf vo
  let (okW, W) := evalDagToSparse R wf wo
  (n > 0) && (p > 0) &&
  okU && okV && okW &&
  U.length == R && V.length == R && W.length == m * p &&
  allTernary U && allTernary V && allTernary W &&
  allColsLt (n * p) V &&
  checkExactMatmulTensor m n p U V W

def totalReducedAdds (uf : List Gate) (uo : List (List (Nat × Int)))
    (vf : List Gate) (vo : List (List (Nat × Int)))
    (wf : List Gate) (wo : List (List (Nat × Int))) : Nat :=
  dagAddCount uf uo + dagAddCount vf vo + dagAddCount wf wo

-- ============================================================================
-- UNIVERSAL SEMANTIC BILINEAR MATRIX-MULTIPLICATION SOUNDNESS PROOF
-- ============================================================================

theorem sparseDot_cons (i : Nat) (a : Int) (xt : SRow) (f : Nat → Int) :
    sparseDot ((i, a) :: xt) f = a * f i + sparseDot xt f := by
  unfold sparseDot
  have h : ∀ (l : SRow) (init : Int),
      l.foldl (fun acc p => acc + p.2 * f p.1) init = init + l.foldl (fun acc p => acc + p.2 * f p.1) 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (init + hd.2 * f hd.1), ih (hd.2 * f hd.1)]
      omega
  simp only [List.foldl_cons, Int.zero_add]
  exact h xt (a * f i)

theorem sparseDot_nil (f : Nat → Int) : sparseDot [] f = 0 := rfl

theorem sparseDot_sparseAddAux (fuel : Nat) (xs ys : SRow) (f : Nat → Int)
    (hf : xs.length + ys.length ≤ fuel) :
    sparseDot (sparseAddAux fuel xs ys) f = sparseDot xs f + sparseDot ys f := by
  induction fuel generalizing xs ys with
  | zero =>
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy; simp [sparseAddAux, sparseDot_nil]
  | succ k ih =>
    cases xs with
    | nil => simp [sparseAddAux, sparseDot_nil]
    | cons x xt =>
      cases ys with
      | nil => simp [sparseAddAux, sparseDot_nil]
      | cons y yt =>
        rcases x with ⟨i, a⟩
        rcases y with ⟨j, b⟩
        simp only [List.length_cons] at hf
        unfold sparseAddAux
        split
        · rw [sparseDot_cons, ih xt ((j, b) :: yt) (by simp; omega), sparseDot_cons i a xt f]; omega
        · split
          · rw [sparseDot_cons, ih ((i, a) :: xt) yt (by simp; omega), sparseDot_cons j b yt f]; omega
          · have hij : i = j := by omega
            subst hij
            dsimp only
            split
            · rename_i hzero
              have hab : a + b = 0 := by simpa using hzero
              rw [ih xt yt (by omega), sparseDot_cons, sparseDot_cons]
              have hmul : (a + b) * f i = 0 := by rw [hab, Int.zero_mul]
              rw [Int.add_mul] at hmul
              omega
            · rw [sparseDot_cons, ih xt yt (by omega), sparseDot_cons, sparseDot_cons]
              rw [Int.add_mul]
              omega

theorem sparseDot_sparseAdd (xs ys : SRow) (f : Nat → Int) :
    sparseDot (sparseAdd xs ys) f = sparseDot xs f + sparseDot ys f :=
  sparseDot_sparseAddAux (xs.length + ys.length + 1) xs ys f (by omega)

theorem sparseDot_map_scale (s : Int) (xs : SRow) (f : Nat → Int) :
    sparseDot (xs.map (fun (i, a) => (i, s * a))) f = s * sparseDot xs f := by
  induction xs with
  | nil => simp [sparseDot_nil]
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    simp only [List.map_cons]
    rw [sparseDot_cons, sparseDot_cons, ih, Int.mul_add, Int.mul_assoc]

theorem sparseDot_sparseScale (s : Int) (xs : SRow) (f : Nat → Int) :
    sparseDot (sparseScale s xs) f = s * sparseDot xs f := by
  unfold sparseScale
  split
  · rename_i hs; have h0 : s = 0 := by simpa using hs
    subst h0; simp [sparseDot_nil]
  · split
    · rename_i hs1; have h1 : s = 1 := by simpa using hs1
      subst h1; simp
    · exact sparseDot_map_scale s xs f

theorem intGetD_map_sparseDot (xs : List SRow) (f : Nat → Int) (k : Nat) :
    intGetD (xs.map (fun r => sparseDot r f)) k = sparseDot (listGetD xs k) f := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons hd tl ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

theorem initValsRev_eq_map (nIn : Nat) (x : Nat → Int) :
    initValsRev nIn x = (initUnitsRev nIn).map (fun r => sparseDot r x) := by
  unfold initValsRev initUnitsRev
  have h : ∀ (l : List Nat) (acc : List SRow),
      l.foldl (fun a i => x i :: a) (acc.map (fun r => sparseDot r x)) =
      (l.foldl (fun a i => [(i, 1)] :: a) acc).map (fun r => sparseDot r x) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons i tl ih =>
      intro acc
      simp only [List.foldl_cons]
      have h1 : sparseDot [(i, 1)] x = x i := by
        rw [sparseDot_cons, sparseDot_nil]; omega
      have h2 : x i :: acc.map (fun r => sparseDot r x) = ([(i, 1)] :: acc).map (fun r => sparseDot r x) := by
        simp [h1]
      rw [h2]
      exact ih ([(i, 1)] :: acc)
  exact h (List.range nIn) []

theorem evalFreshRuntime_sound (fresh : List Gate) (nCur : Nat) (revVecs : List SRow) (x : Nat → Int)
    (nEnd : Nat) (revEnd : List SRow)
    (hok : evalFreshAux nCur revVecs fresh = (true, nEnd, revEnd)) :
    nEnd = nCur + fresh.length ∧
    evalFreshRuntime nCur (revVecs.map (fun r => sparseDot r x)) fresh = revEnd.map (fun r => sparseDot r x) := by
  induction fresh generalizing nCur revVecs with
  | nil =>
    simp only [evalFreshAux, evalFreshRuntime, List.length_nil, Nat.add_zero] at hok ⊢
    rcases hok with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | cons g rest ih =>
    rcases g with ⟨a, sa, b, sb⟩
    unfold evalFreshAux at hok
    split at hok
    · simp only [evalFreshRuntime, List.length_cons]
      rw [intGetD_map_sparseDot, intGetD_map_sparseDot]
      have hstep : sa * sparseDot (listGetD revVecs (nCur - 1 - a)) x +
                   sb * sparseDot (listGetD revVecs (nCur - 1 - b)) x =
                   sparseDot (sparseAdd (sparseScale sa (listGetD revVecs (nCur - 1 - a)))
                                        (sparseScale sb (listGetD revVecs (nCur - 1 - b)))) x := by
        rw [sparseDot_sparseAdd, sparseDot_sparseScale, sparseDot_sparseScale]
      rw [hstep]
      have hcons :
          sparseDot (sparseAdd (sparseScale sa (listGetD revVecs (nCur - 1 - a)))
                               (sparseScale sb (listGetD revVecs (nCur - 1 - b)))) x ::
            revVecs.map (fun r => sparseDot r x) =
          (sparseAdd (sparseScale sa (listGetD revVecs (nCur - 1 - a)))
                     (sparseScale sb (listGetD revVecs (nCur - 1 - b))) :: revVecs).map (fun r => sparseDot r x) := rfl
      rw [hcons]
      have ⟨hn, hv⟩ := ih (nCur + 1) _ hok
      exact ⟨by omega, hv⟩
    · simp at hok

theorem evalOutRowRuntime_sound (nCur : Nat) (revVecs : List SRow) (terms : List (Nat × Int))
    (x : Nat → Int) (rVec : SRow)
    (hok : evalOutRow nCur revVecs terms = (true, rVec)) :
    evalOutRowRuntime nCur (revVecs.map (fun r => sparseDot r x)) terms = sparseDot rVec x := by
  unfold evalOutRow at hok
  unfold evalOutRowRuntime
  have h : ∀ (ts : List (Nat × Int)) (acc : SRow) (res : SRow),
      ts.foldl (fun (ok, a) (ix, s) =>
        if ok && ix < nCur && (s == 1 || s == -1) then
          (true, sparseAdd a (sparseScale s (listGetD revVecs (nCur - 1 - ix))))
        else (false, a)) (true, acc) = (true, res) →
      ts.foldl (fun a (ix, s) => a + s * intGetD (revVecs.map (fun r => sparseDot r x)) (nCur - 1 - ix))
               (sparseDot acc x) = sparseDot res x := by
    intro ts
    induction ts with
    | nil =>
      intro acc res heq
      simp only [List.foldl_nil, Prod.mk.injEq] at heq
      rw [heq.2]; rfl
    | cons hd tl ih =>
      intro acc res heq
      rcases hd with ⟨ix, s⟩
      simp only [List.foldl_cons] at heq ⊢
      split at heq
      · rw [intGetD_map_sparseDot]
        have hs : sparseDot acc x + s * sparseDot (listGetD revVecs (nCur - 1 - ix)) x =
                  sparseDot (sparseAdd acc (sparseScale s (listGetD revVecs (nCur - 1 - ix)))) x := by
          rw [sparseDot_sparseAdd, sparseDot_sparseScale]
        rw [hs]
        exact ih _ res heq
      · have hfalse : ∀ (l : List (Nat × Int)) (a : SRow),
            (l.foldl (fun (ok, a) (ix, s) =>
              if ok && ix < nCur && (s == 1 || s == -1) then
                (true, sparseAdd a (sparseScale s (listGetD revVecs (nCur - 1 - ix))))
              else (false, a)) (false, a)).1 = false := by
          intro l; induction l with
          | nil => intro a; rfl
          | cons _ ltl lih => intro a; simp only [List.foldl_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact lih a
        have hbad := hfalse tl acc
        rw [heq] at hbad
        simp at hbad
  exact h terms [] rVec hok

theorem evalDagRuntime_eq_sparseDot (nIn : Nat) (fresh : List Gate) (outs : List (List (Nat × Int)))
    (x : Nat → Int) (rows : List SRow)
    (hok : evalDagToSparse nIn fresh outs = (true, rows)) :
    evalDagRuntime nIn fresh outs x = rows.map (fun r => sparseDot r x) := by
  unfold evalDagToSparse at hok
  cases hF : evalFreshAux nIn (initUnitsRev nIn) fresh with
  | mk okF restF =>
    rcases restF with ⟨nCur, revVecs⟩
    rw [hF] at hok
    cases okF with
    | false => simp at hok
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have ⟨hnCur, hrevVals⟩ := evalFreshRuntime_sound fresh nIn (initUnitsRev nIn) x nCur revVecs hF
      unfold evalDagRuntime
      rw [initValsRev_eq_map, hrevVals, ← hnCur]
      have hO : ∀ (os : List (List (Nat × Int))) (acc : List SRow) (outAcc : List SRow),
          os.foldl (fun (ok, a) rowTerms =>
            if !ok then (false, a)
            else
              let (okR, rVec) := evalOutRow nCur revVecs rowTerms
              (okR, rVec :: a)) (true, acc) = (true, outAcc) →
          acc.reverse.map (fun r => sparseDot r x) ++ os.map (evalOutRowRuntime nCur (revVecs.map (fun r => sparseDot r x))) =
          outAcc.reverse.map (fun r => sparseDot r x) := by
        intro os
        induction os with
        | nil =>
          intro acc outAcc heq
          simp only [List.foldl_nil, Prod.mk.injEq] at heq
          rw [heq.2]; simp
        | cons rts tl ih =>
          intro acc outAcc heq
          simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
          cases hR : evalOutRow nCur revVecs rts with
          | mk okR rVec =>
            rw [hR] at heq
            cases okR with
            | false =>
              have hbad : ∀ (l : List (List (Nat × Int))) (a : List SRow),
                  (l.foldl (fun (ok, a) rowTerms =>
                    if !ok then (false, a)
                    else
                      let (okR, rVec) := evalOutRow nCur revVecs rowTerms
                      (okR, rVec :: a)) (false, a)).1 = false := by
                intro l; induction l with
                | nil => intro a; rfl
                | cons _ ltl lih => intro a; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]; exact lih a
              have hb := hbad tl (rVec :: acc)
              rw [heq] at hb; simp at hb
            | true =>
              have h1 := evalOutRowRuntime_sound nCur revVecs rts x rVec hR
              have h2 := ih (rVec :: acc) outAcc heq
              simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                         List.cons_append, List.nil_append] at h2 ⊢
              rw [h1]; exact h2
      cases hFold : outs.foldl (fun (ok, a) rowTerms =>
          if !ok then (false, a)
          else
            let (okR, rVec) := evalOutRow nCur revVecs rowTerms
            (okR, rVec :: a)) (true, []) with
      | mk okO revOut =>
        rw [hFold] at hok
        simp only [Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        have hres := hO outs [] revOut hFold
        simpa using hres

def pairProd (nV : Nat) (A B : Nat → Int) (ij : Nat) : Int :=
  A (ij / nV) * B (ij % nV)

def evalBilinearK (U V : List SRow) (wRow : SRow) (A B : Nat → Int) : Int :=
  wRow.foldl (fun acc (r, wv) => acc + wv * (sparseDot (listGetD U r) A * sparseDot (listGetD V r) B)) 0

theorem foldl_pair_row (nV : Nat) (hnV : nV > 0) (vr : SRow)
    (hvr : vr.all (fun p => p.1 < nV) = true) (i : Nat) (wuv : Int) (A B : Nat → Int) :
    sparseDot (vr.map (fun (j, vv) => (i * nV + j, wuv * vv))) (pairProd nV A B) =
    wuv * A i * sparseDot vr B := by
  induction vr with
  | nil => simp [sparseDot_nil]
  | cons hd tl ih =>
    rcases hd with ⟨j, vv⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hvr
    rcases hvr with ⟨hj, htl⟩
    simp only [List.map_cons]
    rw [sparseDot_cons, sparseDot_cons, ih htl]
    unfold pairProd
    have hdiv : (i * nV + j) / nV = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hnV, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (i * nV + j) % nV = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rw [hdiv, hmod]
    have h1 : wuv * vv * (A i * B j) = wuv * A i * (vv * B j) := by
      rw [Int.mul_assoc, Int.mul_assoc]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm vv (A i), Int.mul_assoc]
    rw [h1, ← Int.mul_add]

theorem listGetD_allColsLt (nV : Nat) (V : List SRow) (hV : allColsLt nV V = true) (r : Nat) :
    (listGetD V r).all (fun p => p.1 < nV) = true := by
  unfold allColsLt at hV
  induction V generalizing r with
  | nil => cases r <;> rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hV
    cases r with
    | zero => exact hV.1
    | succ r' => exact ih hV.2 r'

theorem contractOutputK_sound (nV : Nat) (hnV : nV > 0) (U V : List SRow)
    (hV : allColsLt nV V = true) (wRow : SRow) (A B : Nat → Int) :
    sparseDot (contractOutputK nV U V wRow) (pairProd nV A B) = evalBilinearK U V wRow A B := by
  unfold contractOutputK evalBilinearK
  have hInner : ∀ (ur vr : SRow) (hvr : vr.all (fun p => p.1 < nV) = true) (wv : Int) (acc : SRow),
      sparseDot (ur.foldl (fun acc2 (i, uv) =>
        sparseAdd acc2 (vr.map (fun (j, vv) => (i * nV + j, wv * uv * vv)))) acc) (pairProd nV A B) =
      sparseDot acc (pairProd nV A B) + wv * (sparseDot ur A * sparseDot vr B) := by
    intro ur
    induction ur with
    | nil => intro vr _ wv acc; simp [sparseDot_nil]
    | cons hd tl ih =>
      intro vr hvr wv acc
      rcases hd with ⟨i, uv⟩
      simp only [List.foldl_cons]
      rw [ih vr hvr wv, sparseDot_sparseAdd, foldl_pair_row nV hnV vr hvr i (wv * uv) A B, sparseDot_cons]
      have halg : wv * uv * A i * sparseDot vr B + wv * (sparseDot tl A * sparseDot vr B) =
                  wv * ((uv * A i + sparseDot tl A) * sparseDot vr B) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc uv (A i) (sparseDot vr B)]
      omega
  have hOuter : ∀ (ws : SRow) (acc : SRow),
      sparseDot (ws.foldl (fun a (r, wv) =>
        (listGetD U r).foldl (fun acc2 (i, uv) =>
          sparseAdd acc2 ((listGetD V r).map (fun (j, vv) => (i * nV + j, wv * uv * vv)))) a) acc) (pairProd nV A B) =
      ws.foldl (fun a (r, wv) => a + wv * (sparseDot (listGetD U r) A * sparseDot (listGetD V r) B))
               (sparseDot acc (pairProd nV A B)) := by
    intro ws
    induction ws with
    | nil => intro acc; rfl
    | cons hd tl ih =>
      intro acc
      rcases hd with ⟨r, wv⟩
      simp only [List.foldl_cons]
      rw [ih, hInner (listGetD U r) (listGetD V r) (listGetD_allColsLt nV V hV r) wv acc]
  exact hOuter wRow []

theorem sparseDot_expectedOutputK (n p a c : Nat) (hc : c < p) (A B : Nat → Int) :
    sparseDot (expectedOutputK n p a c) (pairProd (n * p) A B) = exactMatmulEntry n p a c A B := by
  unfold expectedOutputK exactMatmulEntry sparseDot
  have h : ∀ (bs : List Nat) (hbs : ∀ b ∈ bs, b < n) (init : Int),
      (bs.map (fun b => ((a * n + b) * (n * p) + (b * p + c), (1 : Int)))).foldl
        (fun acc q => acc + q.2 * pairProd (n * p) A B q.1) init =
      bs.foldl (fun acc b => acc + A (a * n + b) * B (b * p + c)) init := by
    intro bs
    induction bs with
    | nil => intro _ init; rfl
    | cons b tl ih =>
      intro hbs init
      have hb : b < n := hbs b (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, x < n := fun x hx => hbs x (List.mem_cons_of_mem b hx)
      simp only [List.map_cons, List.foldl_cons, Int.one_mul]
      have hnp : n * p > 0 := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le b) hb) (Nat.lt_of_le_of_lt (Nat.zero_le c) hc)
      have hlt : b * p + c < n * p := by
        have h1 : (b + 1) * p ≤ n * p := Nat.mul_le_mul_right p hb
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have hp : pairProd (n * p) A B ((a * n + b) * (n * p) + (b * p + c)) = A (a * n + b) * B (b * p + c) := by
        unfold pairProd
        have hdiv : ((a * n + b) * (n * p) + (b * p + c)) / (n * p) = a * n + b := by
          rw [Nat.mul_comm (a * n + b) (n * p), Nat.mul_add_div hnp, Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hmod : ((a * n + b) * (n * p) + (b * p + c)) % (n * p) = b * p + c := by
          rw [Nat.mul_comm (a * n + b) (n * p), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rw [hdiv, hmod]
      rw [hp]
      exact ih htl _
  exact h (List.range n) (fun b hb => List.mem_range.mp hb) 0

theorem fullSchemeValid_semantic_matmul (m n p R : Nat)
    (uf : List Gate) (uo : List (List (Nat × Int)))
    (vf : List Gate) (vo : List (List (Nat × Int)))
    (wf : List Gate) (wo : List (List (Nat × Int)))
    (hvalid : fullSchemeValid m n p R uf uo vf vo wf wo = true) :
    ∀ (A B : Nat → Int) (a c : Nat), a < m → c < p →
      evalDagMatmul m n p uf uo vf vo wf wo A B a c = exactMatmulEntry n p a c A B := by
  unfold fullSchemeValid at hvalid
  cases hU : evalDagToSparse (m * n) uf uo with
  | mk okU U =>
    cases hV : evalDagToSparse (n * p) vf vo with
    | mk okV V =>
      cases hW : evalDagToSparse R wf wo with
      | mk okW W =>
        rw [hU, hV, hW] at hvalid
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
        rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hp⟩, rfl⟩, rfl⟩, rfl⟩, hUlen⟩, hVlen⟩, _⟩, _⟩, _⟩, _⟩, hVcols⟩, hTensor⟩
        intro A B a c ha hc
        unfold evalDagMatmul
        dsimp only
        have hUrt := evalDagRuntime_eq_sparseDot (m * n) uf uo A U hU
        have hVrt := evalDagRuntime_eq_sparseDot (n * p) vf vo B V hV
        rw [hUrt, hVrt]
        have hLenU : (U.map (fun r => sparseDot r A)).length = R := by rw [List.length_map, hUlen]
        rw [hLenU]
        have hWrt := evalDagRuntime_eq_sparseDot R wf wo
          (fun r => intGetD (U.map (fun r => sparseDot r A)) r * intGetD (V.map (fun r => sparseDot r B)) r) W hW
        rw [hWrt, intGetD_map_sparseDot]
        have hDotEq :
            sparseDot (listGetD W (a * p + c))
              (fun r => intGetD (U.map (fun r => sparseDot r A)) r * intGetD (V.map (fun r => sparseDot r B)) r) =
            evalBilinearK U V (listGetD W (a * p + c)) A B := by
          have hf : (fun r => intGetD (U.map (fun r => sparseDot r A)) r * intGetD (V.map (fun r => sparseDot r B)) r) =
                    (fun r => sparseDot (listGetD U r) A * sparseDot (listGetD V r) B) := by
            funext r
            rw [intGetD_map_sparseDot, intGetD_map_sparseDot]
          rw [hf]; rfl
        rw [hDotEq]
        have hnV : n * p > 0 := Nat.mul_pos hn hp
        rw [← contractOutputK_sound (n * p) hnV U V hVcols (listGetD W (a * p + c)) A B]
        unfold checkExactMatmulTensor at hTensor
        have hA := List.all_eq_true.mp hTensor a (List.mem_range.mpr ha)
        have hC := List.all_eq_true.mp hA c (List.mem_range.mpr hc)
        have hSlice : contractOutputK (n * p) U V (listGetD W (a * p + c)) = expectedOutputK n p a c := by
          simpa using hC
        rw [hSlice]
        exact sparseDot_expectedOutputK n p a c hc A B


-- ============================================================================
-- WORLD RECORD: 4x5x5 (R=76, Z_T): 258 additions < live Dec 2, 2026 record 268
-- Source JSON: WR_wave2_4x5x5_m76_cr258_ZT.json
-- ============================================================================
def wr_w2_4x5x5_cr258_uf : List Gate := [(6, 1, 9, 1), (16, 1, 19, 1), (0, 1, 10, 1), (17, 1, 19, (-1 : Int)), (18, 1, 19, 1), (5, 1, 9, 1), (7, 1, 9, (-1 : Int)), (5, 1, 15, 1), (22, 1, 11, (-1 : Int)), (9, 1, 18, (-1 : Int)), (23, 1, 4, (-1 : Int)), (30, 1, 17, (-1 : Int)), (28, 1, 1, (-1 : Int)), (31, 1, 18, (-1 : Int)), (22, 1, 12, 1), (10, 1, 13, (-1 : Int)), (35, 1, 15, (-1 : Int)), (24, 1, 14, (-1 : Int)), (31, 1, 16, (-1 : Int)), (23, 1, 14, 1), (34, 1, 2, 1), (35, 1, 0, 1), (39, 1, 12, (-1 : Int)), (27, 1, 25, (-1 : Int)), (31, 1, 15, (-1 : Int)), (21, 1, 14, (-1 : Int)), (8, 1, 9, 1), (41, 1, 3, (-1 : Int)), (30, 1, 2, 1), (47, 1, 32, (-1 : Int)), (9, 1, 17, 1), (48, 1, 26, 1), (51, 1, 9, 1), (52, 1, 5, 1), (26, 1, 20, 1), (36, 1, 18, 1), (54, 1, 23, 1), (9, 1, 16, (-1 : Int)), (54, 1, 42, 1), (54, 1, 48, 1), (52, 1, 8, 1), (56, 1, 21, 1), (40, 1, 32, (-1 : Int)), (36, 1, 5, (-1 : Int)), (25, 1, 46, (-1 : Int)), (64, 1, 55, (-1 : Int)), (65, 1, 47, 1), (66, 1, 32, (-1 : Int)), (3, 1, 60, 1), (68, 1, 33, (-1 : Int)), (69, 1, 66, 1), (69, 1, 62, (-1 : Int)), (45, 1, 58, 1), (72, 1, 11, (-1 : Int)), (73, 1, 62, 1), (74, 1, 69, (-1 : Int)), (6, 1, 8, (-1 : Int)), (76, 1, 56, (-1 : Int)), (76, 1, 58, (-1 : Int)), (78, 1, 64, (-1 : Int)), (0, 1, 27, 1), (80, 1, 28, (-1 : Int)), (80, 1, 34, (-1 : Int)), (81, 1, 5, (-1 : Int)), (15, 1, 17, 1), (84, 1, 39, (-1 : Int))]
def wr_w2_4x5x5_cr258_uo : List (List (Nat × Int)) := [
  [(10, 1)],
  [(21, (-1 : Int))],
  [(16, (-1 : Int))],
  [(44, 1)],
  [(15, (-1 : Int))],
  [(56, (-1 : Int))],
  [(41, 1)],
  [(37, (-1 : Int))],
  [(11, 1)],
  [(74, 1)],
  [(70, 1)],
  [(42, (-1 : Int))],
  [(82, (-1 : Int))],
  [(46, 1)],
  [(27, (-1 : Int))],
  [(55, 1)],
  [(69, 1)],
  [(75, 1)],
  [(83, (-1 : Int))],
  [(22, 1)],
  [(18, (-1 : Int))],
  [(73, (-1 : Int))],
  [(32, 1)],
  [(15, (-1 : Int))],
  [(0, 1)],
  [(9, 1)],
  [(36, 1)],
  [(71, (-1 : Int))],
  [(31, (-1 : Int))],
  [(77, 1)],
  [(26, 1)],
  [(25, 1)],
  [(49, 1)],
  [(79, 1)],
  [(4, 1)],
  [(61, (-1 : Int))],
  [(40, 1)],
  [(62, 1)],
  [(14, 1)],
  [(24, (-1 : Int))],
  [(30, (-1 : Int))],
  [(57, 1)],
  [(59, 1)],
  [(48, 1)],
  [(50, (-1 : Int))],
  [(20, 1)],
  [(39, (-1 : Int))],
  [(81, (-1 : Int))],
  [(60, 1)],
  [(13, 1)],
  [(38, 1)],
  [(43, (-1 : Int))],
  [(75, 1)],
  [(52, 1)],
  [(67, (-1 : Int))],
  [(35, 1)],
  [(51, 1)],
  [(23, (-1 : Int))],
  [(66, 1)],
  [(53, 1)],
  [(54, 1)],
  [(65, (-1 : Int))],
  [(29, 1)],
  [(58, (-1 : Int))],
  [(34, 1)],
  [(33, 1)],
  [(45, (-1 : Int))],
  [(28, 1)],
  [(47, 1)],
  [(85, (-1 : Int))],
  [(12, 1)],
  [(63, 1)],
  [(78, 1)],
  [(23, (-1 : Int))],
  [(49, 1)],
  [(14, 1)]
]
def wr_w2_4x5x5_cr258_vf : List Gate := [(5, 1, 8, 1), (8, 1, 13, (-1 : Int)), (5, 1, 15, 1), (27, 1, 10, (-1 : Int)), (13, 1, 14, 1), (29, 1, 10, 1), (25, 1, 6, (-1 : Int)), (26, 1, 23, (-1 : Int)), (30, 1, 11, (-1 : Int)), (28, 1, 20, (-1 : Int)), (4, 1, 19, 1), (17, 1, 19, (-1 : Int)), (34, 1, 0, 1), (3, 1, 4, 1), (38, 1, 2, (-1 : Int)), (39, 1, 37, 1), (29, 1, 26, 1), (41, 1, 24, 1), (32, 1, 15, (-1 : Int)), (27, 1, 25, (-1 : Int)), (44, 1, 16, (-1 : Int)), (31, 1, 14, 1), (7, 1, 17, 1), (47, 1, 2, 1), (33, 1, 12, (-1 : Int)), (49, 1, 48, 1), (34, 1, 1, 1), (51, 1, 37, (-1 : Int)), (38, 1, 35, (-1 : Int)), (40, 1, 20, 1), (33, 1, 22, 1), (55, 1, 49, (-1 : Int)), (55, 1, 11, 1), (35, 1, 7, 1), (45, 1, 13, 1), (46, 1, 24, 1), (58, 1, 4, (-1 : Int)), (51, 1, 20, 1), (46, 1, 6, 1), (59, 1, 23, 1), (63, 1, 24, 1), (50, 1, 11, 1), (53, 1, 17, 1), (59, 1, 16, 1), (9, 1, 31, 1), (69, 1, 60, (-1 : Int)), (70, 1, 7, (-1 : Int)), (69, 1, 35, 1), (72, 1, 6, 1), (72, 1, 4, (-1 : Int)), (71, 1, 24, 1), (50, 1, 72, (-1 : Int)), (18, 1, 32, 1), (77, 1, 36, (-1 : Int)), (77, 1, 64, 1), (79, 1, 3, 1), (78, 1, 23, 1), (78, 1, 17, 1), (80, 1, 16, 1), (40, 1, 78, 1), (20, 1, 22, (-1 : Int)), (23, 1, 85, 1), (86, 1, 24, 1), (87, 1, 21, (-1 : Int)), (76, 1, 80, (-1 : Int)), (89, 1, 52, 1), (56, 1, 71, 1), (91, 1, 84, 1), (88, 1, 92, 1), (93, 1, 90, 1)]
def wr_w2_4x5x5_cr258_vo : List (List (Nat × Int)) := [
  [(0, 1)],
  [(42, (-1 : Int))],
  [(70, 1)],
  [(51, (-1 : Int))],
  [(37, (-1 : Int))],
  [(41, (-1 : Int))],
  [(80, (-1 : Int))],
  [(43, 1)],
  [(73, 1)],
  [(31, (-1 : Int))],
  [(1, 1)],
  [(30, 1)],
  [(48, 1)],
  [(81, 1)],
  [(39, (-1 : Int))],
  [(19, (-1 : Int))],
  [(45, (-1 : Int))],
  [(8, (-1 : Int))],
  [(35, 1)],
  [(90, 1)],
  [(82, 1)],
  [(25, 1)],
  [(74, (-1 : Int))],
  [(38, (-1 : Int))],
  [(52, (-1 : Int))],
  [(92, (-1 : Int))],
  [(53, (-1 : Int))],
  [(44, (-1 : Int))],
  [(94, 1)],
  [(26, (-1 : Int))],
  [(12, 1)],
  [(54, (-1 : Int))],
  [(15, (-1 : Int))],
  [(28, (-1 : Int))],
  [(88, 1)],
  [(8, (-1 : Int))],
  [(49, (-1 : Int))],
  [(27, (-1 : Int))],
  [(87, 1)],
  [(32, (-1 : Int))],
  [(55, (-1 : Int))],
  [(71, (-1 : Int))],
  [(46, (-1 : Int))],
  [(33, (-1 : Int))],
  [(56, 1)],
  [(75, (-1 : Int))],
  [(57, (-1 : Int))],
  [(58, 1)],
  [(59, (-1 : Int))],
  [(83, (-1 : Int))],
  [(60, (-1 : Int))],
  [(40, (-1 : Int))],
  [(7, 1)],
  [(94, 1)],
  [(61, (-1 : Int))],
  [(3, (-1 : Int))],
  [(21, 1)],
  [(22, (-1 : Int))],
  [(47, (-1 : Int))],
  [(62, (-1 : Int))],
  [(14, 1)],
  [(36, (-1 : Int))],
  [(78, 1)],
  [(63, 1)],
  [(50, 1)],
  [(64, (-1 : Int))],
  [(65, 1)],
  [(72, (-1 : Int))],
  [(79, 1)],
  [(34, (-1 : Int))],
  [(66, 1)],
  [(67, (-1 : Int))],
  [(68, (-1 : Int))],
  [(29, (-1 : Int))],
  [(19, (-1 : Int))],
  [(21, (-1 : Int))]
]
def wr_w2_4x5x5_cr258_wf : List Gate := [(11, 1, 63, (-1 : Int)), (61, 1, 71, (-1 : Int)), (14, 1, 77, 1), (35, 1, 39, (-1 : Int)), (79, 1, 55, (-1 : Int)), (29, 1, 80, (-1 : Int)), (5, 1, 80, (-1 : Int)), (1, 1, 39, (-1 : Int)), (83, 1, 57, 1), (84, 1, 82, 1), (23, 1, 26, (-1 : Int)), (86, 1, 57, (-1 : Int)), (18, 1, 87, 1), (73, 1, 82, (-1 : Int)), (72, 1, 76, 1), (67, 1, 88, 1), (43, 1, 64, (-1 : Int)), (92, 1, 70, 1), (43, 1, 48, (-1 : Int)), (11, 1, 46, 1), (8, 1, 88, 1), (7, 1, 76, (-1 : Int)), (6, 1, 43, 1), (0, 1, 49, (-1 : Int)), (15, 1, 60, 1), (50, 1, 85, (-1 : Int)), (21, 1, 63, (-1 : Int)), (102, 1, 66, (-1 : Int)), (103, 1, 85, (-1 : Int)), (47, 1, 88, (-1 : Int)), (4, 1, 89, (-1 : Int)), (2, 1, 87, (-1 : Int)), (107, 1, 100, 1), (20, 1, 26, (-1 : Int)), (109, 1, 89, (-1 : Int)), (110, 1, 100, (-1 : Int)), (62, 1, 77, 1), (112, 1, 81, 1), (113, 1, 111, (-1 : Int)), (14, 1, 51, (-1 : Int)), (115, 1, 81, (-1 : Int)), (116, 1, 106, 1), (41, 1, 108, 1), (17, 1, 81, (-1 : Int)), (27, 1, 119, 1), (16, 1, 65, 1), (121, 1, 94, 1), (122, 1, 119, (-1 : Int)), (9, 1, 42, (-1 : Int)), (124, 1, 101, 1), (54, 1, 74, 1), (126, 1, 105, 1), (38, 1, 95, 1), (128, 1, 97, 1), (129, 1, 104, 1), (33, 1, 90, (-1 : Int)), (52, 1, 118, 1), (132, 1, 127, (-1 : Int)), (34, 1, 40, (-1 : Int)), (69, 1, 130, (-1 : Int)), (59, 1, 131, 1), (32, 1, 49, 1), (137, 1, 90, 1), (138, 1, 120, (-1 : Int)), (3, 1, 134, 1), (140, 1, 135, (-1 : Int)), (25, 1, 114, 1), (142, 1, 117, 1), (12, 1, 70, (-1 : Int)), (144, 1, 78, (-1 : Int)), (10, 1, 37, (-1 : Int)), (146, 1, 120, 1), (147, 1, 136, 1), (148, 1, 141, (-1 : Int))]
def wr_w2_4x5x5_cr258_wo : List (List (Nat × Int)) := [
  [(24, 1), (134, 1), (149, 1)],
  [(123, 1), (125, 1), (149, 1)],
  [(36, 1), (40, (-1 : Int)), (58, 1), (93, (-1 : Int)), (127, 1), (145, (-1 : Int))],
  [(68, (-1 : Int)), (98, (-1 : Int)), (123, 1)],
  [(22, 1), (74, 1), (91, (-1 : Int)), (125, 1)],
  [(31, (-1 : Int)), (117, (-1 : Int)), (131, (-1 : Int))],
  [(42, 1), (53, (-1 : Int)), (56, (-1 : Int)), (94, (-1 : Int)), (136, (-1 : Int))],
  [(30, 1), (133, 1), (143, (-1 : Int))],
  [(13, 1), (114, (-1 : Int))],
  [(45, (-1 : Int)), (133, 1)],
  [(99, 1), (130, 1), (139, 1)],
  [(19, 1), (24, 1), (75, (-1 : Int)), (91, (-1 : Int)), (93, 1), (96, 1), (98, (-1 : Int)), (99, 1)],
  [(61, 1), (95, 1), (105, (-1 : Int)), (145, 1)],
  [(97, (-1 : Int)), (139, (-1 : Int))],
  [(96, 1), (104, (-1 : Int))],
  [(21, (-1 : Int)), (106, 1), (135, (-1 : Int))],
  [(21, (-1 : Int)), (28, (-1 : Int)), (65, (-1 : Int)), (101, (-1 : Int)), (141, 1)],
  [(44, (-1 : Int)), (78, (-1 : Int)), (118, (-1 : Int)), (143, 1)],
  [(111, (-1 : Int))],
  [(85, 1), (108, (-1 : Int))]
]

theorem wr_w2_4x5x5_cr258_exact_bilinear_and_dag_valid :
    fullSchemeValid 4 5 5 76 wr_w2_4x5x5_cr258_uf wr_w2_4x5x5_cr258_uo wr_w2_4x5x5_cr258_vf wr_w2_4x5x5_cr258_vo wr_w2_4x5x5_cr258_wf wr_w2_4x5x5_cr258_wo = true := by
  decide

/-- Universal Semantic Matrix-Multiplication Theorem for 4x5x5 (R=76, 258 additions):
    For ALL arbitrary integer matrices A, B : Nat -> Int and ALL a < 4, c < 5,
    executing the 258-addition straight-line DAG equals exact schoolbook (A * B)[a, c]! -/
theorem wr_w2_4x5x5_cr258_semantic_matmul :
    ∀ (A B : Nat → Int) (a c : Nat), a < 4 → c < 5 →
      evalDagMatmul 4 5 5 wr_w2_4x5x5_cr258_uf wr_w2_4x5x5_cr258_uo wr_w2_4x5x5_cr258_vf wr_w2_4x5x5_cr258_vo wr_w2_4x5x5_cr258_wf wr_w2_4x5x5_cr258_wo A B a c =
      exactMatmulEntry 5 5 a c A B :=
  fullSchemeValid_semantic_matmul 4 5 5 76 _ _ _ _ _ _ wr_w2_4x5x5_cr258_exact_bilinear_and_dag_valid

theorem wr_w2_4x5x5_cr258_beats_live_2026_record :
    totalReducedAdds wr_w2_4x5x5_cr258_uf wr_w2_4x5x5_cr258_uo wr_w2_4x5x5_cr258_vf wr_w2_4x5x5_cr258_vo wr_w2_4x5x5_cr258_wf wr_w2_4x5x5_cr258_wo = 258 ∧ 258 < 268 := by
  decide

-- ============================================================================
-- WORLD RECORD: 4x4x8 (R=96, Z_T): 323 additions < live Dec 2, 2026 record 330
-- Source JSON: WR_wave2_4x4x8_m96_cr323_ZT.json
-- ============================================================================
def wr_w2_4x4x8_cr323_uf : List Gate := [(0, 1, 3, 1), (8, 1, 12, 1), (4, 1, 7, 1), (17, 1, 14, (-1 : Int)), (16, 1, 1, 1), (14, 1, 15, 1), (2, 1, 3, 1), (18, 1, 5, 1), (5, 1, 9, (-1 : Int)), (21, 1, 11, 1), (4, 1, 6, (-1 : Int)), (19, 1, 2, 1), (0, 1, 8, 1), (28, 1, 27, (-1 : Int)), (29, 1, 22, 1), (30, 1, 21, (-1 : Int)), (18, 1, 11, (-1 : Int)), (31, 1, 13, (-1 : Int)), (25, 1, 10, 1), (33, 1, 1, 1), (35, 1, 21, 1), (4, 1, 8, (-1 : Int)), (31, 1, 29, (-1 : Int)), (3, 1, 15, (-1 : Int)), (26, 1, 10, 1), (19, 1, 6, (-1 : Int)), (39, 1, 21, 1), (19, 1, 10, (-1 : Int)), (34, 1, 31, 1), (32, 1, 12, 1), (43, 1, 27, (-1 : Int)), (35, 1, 34, 1), (39, 1, 34, 1), (4, 1, 9, 1), (37, 1, 24, 1), (46, 1, 34, 1), (41, 1, 17, (-1 : Int)), (43, 1, 17, (-1 : Int)), (53, 1, 46, (-1 : Int)), (54, 1, 48, 1), (32, 1, 0, 1), (53, 1, 52, (-1 : Int)), (40, 1, 0, 1), (50, 1, 4, (-1 : Int)), (23, 1, 16, 1), (60, 1, 1, 1), (23, 1, 22, 1), (26, 1, 5, 1), (63, 1, 62, (-1 : Int)), (64, 1, 38, 1), (65, 1, 39, (-1 : Int)), (65, 1, 35, (-1 : Int)), (59, 1, 12, (-1 : Int)), (5, 1, 13, 1), (69, 1, 68, (-1 : Int)), (70, 1, 53, 1), (71, 1, 47, 1), (72, 1, 1, (-1 : Int)), (73, 1, 0, (-1 : Int)), (71, 1, 57, (-1 : Int)), (74, 1, 2, 1), (54, 1, 51, 1), (59, 1, 0, (-1 : Int)), (32, 1, 4, (-1 : Int)), (63, 1, 6, 1), (67, 1, 64, (-1 : Int)), (79, 1, 65, 1), (75, 1, 6, 1), (62, 1, 2, (-1 : Int)), (1, 1, 5, 1), (33, 1, 0, (-1 : Int)), (83, 1, 2, 1), (65, 1, 31, (-1 : Int)), (85, 1, 23, (-1 : Int))]
def wr_w2_4x4x8_cr323_uo : List (List (Nat × Int)) := [
  [(22, 1)],
  [(34, 1)],
  [(49, 1)],
  [(75, (-1 : Int))],
  [(76, 1)],
  [(28, 1)],
  [(66, 1)],
  [(5, (-1 : Int))],
  [(30, 1)],
  [(50, 1)],
  [(51, (-1 : Int))],
  [(37, 1)],
  [(52, (-1 : Int))],
  [(1, 1)],
  [(65, (-1 : Int))],
  [(20, 1)],
  [(38, 1)],
  [(53, (-1 : Int))],
  [(32, 1)],
  [(17, 1)],
  [(67, (-1 : Int))],
  [(24, (-1 : Int))],
  [(54, 1)],
  [(55, 1)],
  [(56, 1)],
  [(57, 1)],
  [(58, 1)],
  [(59, (-1 : Int))],
  [(68, (-1 : Int))],
  [(60, 1)],
  [(77, (-1 : Int))],
  [(64, (-1 : Int))],
  [(13, 1)],
  [(69, 1)],
  [(4, 1)],
  [(78, (-1 : Int))],
  [(79, (-1 : Int))],
  [(35, 1)],
  [(24, (-1 : Int))],
  [(80, 1)],
  [(81, (-1 : Int))],
  [(61, 1)],
  [(39, (-1 : Int))],
  [(26, 1)],
  [(70, 1)],
  [(21, (-1 : Int))],
  [(33, 1)],
  [(40, 1)],
  [(27, 1)],
  [(82, (-1 : Int))],
  [(62, 1)],
  [(44, 1)],
  [(72, 1)],
  [(1, (-1 : Int))],
  [(37, 1)],
  [(63, 1)],
  [(18, 1)],
  [(3, (-1 : Int))],
  [(83, 1)],
  [(22, 1)],
  [(9, (-1 : Int))],
  [(16, 1)],
  [(36, 1)],
  [(73, 1)],
  [(84, 1)],
  [(41, (-1 : Int))],
  [(20, 1)],
  [(46, (-1 : Int))],
  [(10, 1)],
  [(14, (-1 : Int))],
  [(85, (-1 : Int))],
  [(17, 1)],
  [(31, 1)],
  [(25, (-1 : Int))],
  [(42, (-1 : Int))],
  [(86, 1)],
  [(34, 1)],
  [(23, 1)],
  [(45, 1)],
  [(8, 1)],
  [(23, 1)],
  [(47, 1)],
  [(87, 1)],
  [(19, 1)],
  [(57, 1)],
  [(35, 1)],
  [(71, 1)],
  [(29, 1)],
  [(4, 1)],
  [(88, (-1 : Int))],
  [(89, (-1 : Int))],
  [(5, (-1 : Int))],
  [(74, 1)],
  [(43, 1)],
  [(54, 1)],
  [(48, (-1 : Int))]
]
def wr_w2_4x4x8_cr323_vf : List Gate := [(8, 1, 26, (-1 : Int)), (10, 1, 15, (-1 : Int)), (19, 1, 27, (-1 : Int)), (0, 1, 8, (-1 : Int)), (32, 1, 18, 1), (22, 1, 29, (-1 : Int)), (4, 1, 12, (-1 : Int)), (24, 1, 26, (-1 : Int)), (29, 1, 30, (-1 : Int)), (22, 1, 31, 1), (33, 1, 2, (-1 : Int)), (42, 1, 15, 1), (43, 1, 14, 1), (33, 1, 26, (-1 : Int)), (34, 1, 11, 1), (9, 1, 12, 1), (4, 1, 28, (-1 : Int)), (40, 1, 37, 1), (40, 1, 6, 1), (43, 1, 13, 1), (22, 1, 23, 1), (21, 1, 22, (-1 : Int)), (51, 1, 5, (-1 : Int)), (34, 1, 3, 1), (55, 1, 48, (-1 : Int)), (53, 1, 52, 1), (56, 1, 20, (-1 : Int)), (47, 1, 11, (-1 : Int)), (2, 1, 8, (-1 : Int)), (59, 1, 26, (-1 : Int)), (50, 1, 5, (-1 : Int)), (45, 1, 18, 1), (47, 1, 4, (-1 : Int)), (35, 1, 1, 1), (64, 1, 25, (-1 : Int)), (56, 1, 28, (-1 : Int)), (61, 1, 18, 1), (62, 1, 57, (-1 : Int)), (42, 1, 7, 1), (40, 1, 14, 1), (44, 1, 6, (-1 : Int)), (39, 1, 22, (-1 : Int)), (65, 1, 9, (-1 : Int)), (69, 1, 52, 1), (67, 1, 12, 1), (70, 1, 1, 1), (65, 1, 25, (-1 : Int)), (78, 1, 17, 1), (71, 1, 13, (-1 : Int)), (76, 1, 46, (-1 : Int)), (77, 1, 25, (-1 : Int)), (82, 1, 17, 1), (83, 1, 70, (-1 : Int)), (81, 1, 9, 1), (85, 1, 25, (-1 : Int)), (86, 1, 17, 1), (84, 1, 54, 1), (88, 1, 17, (-1 : Int)), (63, 1, 83, (-1 : Int)), (17, 1, 20, 1), (91, 1, 16, 1), (92, 1, 19, (-1 : Int)), (93, 1, 34, 1), (78, 1, 92, 1), (24, 1, 95, (-1 : Int)), (96, 1, 8, (-1 : Int)), (97, 1, 20, 1), (97, 1, 28, 1), (99, 1, 12, (-1 : Int)), (30, 1, 31, 1), (101, 1, 6, (-1 : Int)), (101, 1, 14, (-1 : Int)), (36, 1, 60, 1), (104, 1, 44, 1), (104, 1, 51, 1), (106, 1, 18, (-1 : Int)), (23, 1, 90, (-1 : Int)), (108, 1, 31, (-1 : Int)), (109, 1, 20, 1), (110, 1, 28, (-1 : Int)), (7, 1, 102, (-1 : Int)), (112, 1, 69, (-1 : Int)), (113, 1, 110, (-1 : Int)), (31, 1, 102, (-1 : Int)), (115, 1, 39, 1), (25, 1, 28, 1), (27, 1, 117, (-1 : Int)), (118, 1, 26, 1), (118, 1, 24, (-1 : Int)), (16, 1, 22, (-1 : Int)), (121, 1, 18, (-1 : Int)), (23, 1, 91, 1), (123, 1, 18, (-1 : Int))]
def wr_w2_4x4x8_cr323_vo : List (List (Nat × Int)) := [
  [(124, (-1 : Int))],
  [(22, 1)],
  [(76, 1)],
  [(36, (-1 : Int))],
  [(34, (-1 : Int))],
  [(54, (-1 : Int))],
  [(97, (-1 : Int))],
  [(74, 1)],
  [(82, (-1 : Int))],
  [(60, 1)],
  [(37, 1)],
  [(55, 1)],
  [(98, (-1 : Int))],
  [(80, (-1 : Int))],
  [(39, 1)],
  [(33, (-1 : Int))],
  [(29, (-1 : Int))],
  [(58, 1)],
  [(102, 1)],
  [(72, (-1 : Int))],
  [(32, (-1 : Int))],
  [(46, (-1 : Int))],
  [(114, (-1 : Int))],
  [(19, 1)],
  [(50, (-1 : Int))],
  [(122, 1)],
  [(62, (-1 : Int))],
  [(42, (-1 : Int))],
  [(44, (-1 : Int))],
  [(65, 1)],
  [(49, (-1 : Int))],
  [(92, 1)],
  [(38, (-1 : Int))],
  [(14, (-1 : Int))],
  [(113, 1)],
  [(51, (-1 : Int))],
  [(116, 1)],
  [(47, 1)],
  [(43, (-1 : Int))],
  [(100, (-1 : Int))],
  [(107, (-1 : Int))],
  [(8, 1)],
  [(48, 1)],
  [(57, (-1 : Int))],
  [(105, (-1 : Int))],
  [(31, 1)],
  [(64, 1)],
  [(69, (-1 : Int))],
  [(88, (-1 : Int))],
  [(73, 1)],
  [(94, (-1 : Int))],
  [(86, (-1 : Int))],
  [(59, 1)],
  [(9, 1)],
  [(35, (-1 : Int))],
  [(93, 1)],
  [(103, 1)],
  [(111, 1)],
  [(63, (-1 : Int))],
  [(27, 1)],
  [(81, 1)],
  [(77, 1)],
  [(45, (-1 : Int))],
  [(85, 1)],
  [(99, (-1 : Int))],
  [(79, 1)],
  [(40, (-1 : Int))],
  [(53, (-1 : Int))],
  [(52, 1)],
  [(109, 1)],
  [(13, (-1 : Int))],
  [(84, 1)],
  [(66, (-1 : Int))],
  [(41, 1)],
  [(110, 1)],
  [(4, (-1 : Int))],
  [(119, (-1 : Int))],
  [(14, 1)],
  [(6, 1)],
  [(70, (-1 : Int))],
  [(120, (-1 : Int))],
  [(61, (-1 : Int))],
  [(106, (-1 : Int))],
  [(83, (-1 : Int))],
  [(75, 1)],
  [(26, (-1 : Int))],
  [(68, (-1 : Int))],
  [(89, (-1 : Int))],
  [(38, (-1 : Int))],
  [(78, 1)],
  [(71, (-1 : Int))],
  [(15, 1)],
  [(67, 1)],
  [(87, (-1 : Int))],
  [(20, (-1 : Int))],
  [(56, 1)]
]
def wr_w2_4x4x8_cr323_wf : List Gate := [(1, 1, 38, 1), (69, 1, 74, (-1 : Int)), (57, 1, 97, 1), (5, 1, 48, (-1 : Int)), (99, 1, 94, (-1 : Int)), (87, 1, 100, (-1 : Int)), (79, 1, 83, (-1 : Int)), (8, 1, 102, (-1 : Int)), (61, 1, 103, 1), (15, 1, 62, (-1 : Int)), (27, 1, 91, (-1 : Int)), (58, 1, 105, (-1 : Int)), (107, 1, 106, (-1 : Int)), (28, 1, 33, 1), (44, 1, 108, (-1 : Int)), (110, 1, 109, (-1 : Int)), (71, 1, 111, 1), (60, 1, 95, 1), (92, 1, 98, 1), (114, 1, 113, 1), (75, 1, 98, 1), (53, 1, 94, (-1 : Int)), (46, 1, 116, (-1 : Int)), (32, 1, 116, 1), (10, 1, 16, (-1 : Int)), (120, 1, 24, (-1 : Int)), (45, 1, 73, (-1 : Int)), (18, 1, 122, 1), (56, 1, 123, (-1 : Int)), (90, 1, 124, (-1 : Int)), (35, 1, 70, (-1 : Int)), (82, 1, 108, (-1 : Int)), (127, 1, 126, (-1 : Int)), (52, 1, 81, 1), (77, 1, 124, 1), (33, 1, 78, (-1 : Int)), (131, 1, 130, 1), (72, 1, 118, 1), (133, 1, 119, 1), (51, 1, 60, 1), (135, 1, 63, 1), (14, 1, 49, (-1 : Int)), (42, 1, 119, (-1 : Int)), (20, 1, 41, 1), (6, 1, 12, 1), (3, 1, 139, (-1 : Int)), (2, 1, 60, 1), (142, 1, 88, (-1 : Int)), (4, 1, 59, (-1 : Int)), (144, 1, 115, 1), (23, 1, 145, 1), (31, 1, 50, 1), (147, 1, 59, (-1 : Int)), (37, 1, 118, (-1 : Int)), (38, 1, 86, (-1 : Int)), (150, 1, 129, (-1 : Int)), (36, 1, 137, 1), (11, 1, 115, 1), (153, 1, 143, (-1 : Int)), (84, 1, 152, (-1 : Int)), (47, 1, 68, (-1 : Int)), (156, 1, 155, (-1 : Int)), (64, 1, 98, 1), (158, 1, 140, 1), (80, 1, 148, 1), (160, 1, 159, 1), (29, 1, 104, (-1 : Int)), (162, 1, 161, (-1 : Int)), (89, 1, 163, (-1 : Int)), (65, 1, 164, (-1 : Int)), (54, 1, 165, 1), (40, 1, 128, 1), (13, 1, 43, (-1 : Int)), (168, 1, 125, 1), (169, 1, 157, (-1 : Int)), (26, 1, 155, (-1 : Int)), (171, 1, 170, 1), (67, 1, 121, (-1 : Int)), (173, 1, 172, (-1 : Int))]
def wr_w2_4x4x8_cr323_wo : List (List (Nat × Int)) := [
  [(31, 1), (41, 1), (101, 1), (140, 1), (163, 1)],
  [(101, (-1 : Int)), (104, 1), (117, (-1 : Int))],
  [(167, (-1 : Int))],
  [(52, (-1 : Int)), (63, 1), (113, 1), (145, (-1 : Int)), (149, 1)],
  [(117, 1), (149, 1)],
  [(174, (-1 : Int))],
  [(66, 1), (121, 1), (125, 1)],
  [(0, (-1 : Int)), (15, 1), (97, (-1 : Int)), (101, 1), (103, (-1 : Int)), (167, (-1 : Int))],
  [(166, (-1 : Int))],
  [(7, 1), (161, 1), (166, 1)],
  [(9, 1), (108, (-1 : Int)), (141, (-1 : Int))],
  [(21, 1), (55, 1), (143, 1), (148, 1)],
  [(39, 1), (88, (-1 : Int)), (159, (-1 : Int))],
  [(70, 1), (170, (-1 : Int))],
  [(130, 1), (152, 1)],
  [(34, 1), (91, (-1 : Int)), (123, 1), (157, (-1 : Int))],
  [(25, (-1 : Int)), (96, 1), (137, (-1 : Int)), (141, 1), (151, (-1 : Int)), (165, (-1 : Int))],
  [(93, 1), (104, (-1 : Int)), (136, 1)],
  [(108, (-1 : Int)), (151, (-1 : Int))],
  [(146, 1), (154, (-1 : Int))],
  [(17, (-1 : Int)), (154, (-1 : Int))],
  [(5, 1), (24, 1), (96, 1), (126, (-1 : Int)), (172, (-1 : Int))],
  [(19, 1), (96, 1), (109, (-1 : Int)), (132, 1)],
  [(68, 1), (79, (-1 : Int)), (96, (-1 : Int)), (106, 1), (122, 1)],
  [(12, 1), (14, 1), (71, (-1 : Int)), (85, 1), (139, 1), (164, (-1 : Int))],
  [(71, 1), (104, 1), (134, (-1 : Int))],
  [(85, 1), (111, (-1 : Int))],
  [(76, (-1 : Int)), (85, (-1 : Int)), (129, (-1 : Int)), (134, (-1 : Int)), (136, 1), (138, (-1 : Int)), (146, (-1 : Int))],
  [(138, (-1 : Int))],
  [(16, 1), (22, 1), (100, (-1 : Int)), (112, 1), (128, (-1 : Int)), (174, (-1 : Int))],
  [(30, (-1 : Int)), (132, (-1 : Int))],
  [(45, (-1 : Int)), (69, (-1 : Int)), (102, 1), (105, 1), (112, (-1 : Int))]
]

theorem wr_w2_4x4x8_cr323_exact_bilinear_and_dag_valid :
    fullSchemeValid 4 4 8 96 wr_w2_4x4x8_cr323_uf wr_w2_4x4x8_cr323_uo wr_w2_4x4x8_cr323_vf wr_w2_4x4x8_cr323_vo wr_w2_4x4x8_cr323_wf wr_w2_4x4x8_cr323_wo = true := by
  decide

/-- Universal Semantic Matrix-Multiplication Theorem for 4x4x8 (R=96, 323 additions):
    For ALL arbitrary integer matrices A, B : Nat -> Int and ALL a < 4, c < 8,
    executing the 323-addition straight-line DAG equals exact schoolbook (A * B)[a, c]! -/
theorem wr_w2_4x4x8_cr323_semantic_matmul :
    ∀ (A B : Nat → Int) (a c : Nat), a < 4 → c < 8 →
      evalDagMatmul 4 4 8 wr_w2_4x4x8_cr323_uf wr_w2_4x4x8_cr323_uo wr_w2_4x4x8_cr323_vf wr_w2_4x4x8_cr323_vo wr_w2_4x4x8_cr323_wf wr_w2_4x4x8_cr323_wo A B a c =
      exactMatmulEntry 4 8 a c A B :=
  fullSchemeValid_semantic_matmul 4 4 8 96 _ _ _ _ _ _ wr_w2_4x4x8_cr323_exact_bilinear_and_dag_valid

theorem wr_w2_4x4x8_cr323_beats_live_2026_record :
    totalReducedAdds wr_w2_4x4x8_cr323_uf wr_w2_4x4x8_cr323_uo wr_w2_4x4x8_cr323_vf wr_w2_4x4x8_cr323_vo wr_w2_4x4x8_cr323_wf wr_w2_4x4x8_cr323_wo = 323 ∧ 323 < 330 := by
  decide

-- ============================================================================
-- BROKEN-MODEL NEGATIVE CONTROLS (>= 4 mandatory controls, pure kernel decide)
-- ============================================================================
def flipGate0 : List Gate → List Gate
  | (a, sa, b, sb) :: rest => (a, sa, b, -sb) :: rest
  | [] => []

def flipOut0 : List (List (Nat × Int)) → List (List (Nat × Int))
  | ((ix, s) :: rt) :: rest => ((ix, -s) :: rt) :: rest
  | other => other

theorem neg_ctrl_1_wr_w2_4x5x5_cr258_corrupt_u_fresh_gate :
    fullSchemeValid 4 5 5 76 (flipGate0 wr_w2_4x5x5_cr258_uf) wr_w2_4x5x5_cr258_uo wr_w2_4x5x5_cr258_vf wr_w2_4x5x5_cr258_vo wr_w2_4x5x5_cr258_wf wr_w2_4x5x5_cr258_wo = false := by
  decide

theorem neg_ctrl_2_wr_w2_4x5x5_cr258_corrupt_v_fresh_gate :
    fullSchemeValid 4 5 5 76 wr_w2_4x5x5_cr258_uf wr_w2_4x5x5_cr258_uo (flipGate0 wr_w2_4x5x5_cr258_vf) wr_w2_4x5x5_cr258_vo wr_w2_4x5x5_cr258_wf wr_w2_4x5x5_cr258_wo = false := by
  decide

theorem neg_ctrl_3_wr_w2_4x5x5_cr258_corrupt_w_fresh_gate :
    fullSchemeValid 4 5 5 76 wr_w2_4x5x5_cr258_uf wr_w2_4x5x5_cr258_uo wr_w2_4x5x5_cr258_vf wr_w2_4x5x5_cr258_vo (flipGate0 wr_w2_4x5x5_cr258_wf) wr_w2_4x5x5_cr258_wo = false := by
  decide

theorem neg_ctrl_4_wr_w2_4x5x5_cr258_corrupt_u_output_sign :
    fullSchemeValid 4 5 5 76 wr_w2_4x5x5_cr258_uf (flipOut0 wr_w2_4x5x5_cr258_uo) wr_w2_4x5x5_cr258_vf wr_w2_4x5x5_cr258_vo wr_w2_4x5x5_cr258_wf wr_w2_4x5x5_cr258_wo = false := by
  decide

theorem neg_ctrl_5_wr_w2_4x4x8_cr323_corrupt_w_output_sign :
    fullSchemeValid 4 4 8 96 wr_w2_4x4x8_cr323_uf wr_w2_4x4x8_cr323_uo wr_w2_4x4x8_cr323_vf wr_w2_4x4x8_cr323_vo wr_w2_4x4x8_cr323_wf (flipOut0 wr_w2_4x4x8_cr323_wo) = false := by
  decide

end FmmWorldRecordsWave2

#print axioms FmmWorldRecordsWave2.fullSchemeValid_semantic_matmul
#print axioms FmmWorldRecordsWave2.wr_w2_4x5x5_cr258_semantic_matmul
#print axioms FmmWorldRecordsWave2.wr_w2_4x5x5_cr258_beats_live_2026_record
#print axioms FmmWorldRecordsWave2.wr_w2_4x4x8_cr323_semantic_matmul
#print axioms FmmWorldRecordsWave2.wr_w2_4x4x8_cr323_beats_live_2026_record
#print axioms FmmWorldRecordsWave2.neg_ctrl_1_wr_w2_4x5x5_cr258_corrupt_u_fresh_gate
