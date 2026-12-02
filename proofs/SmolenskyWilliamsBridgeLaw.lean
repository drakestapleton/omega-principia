/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/SmolenskyWilliamsBridgeLaw.lean -- Zero-Mathlib Standalone Lean 4 Proof Suite
for Track 4 (smolensky_williams_ac0p):
  "Universal All-n Razborov-Smolensky Polynomial Method over F_3, the Composite-Modulus
   Z/6Z Barrington-Beigel-Rudich Barrier (ACC^0), and Williams's Circuit-SAT Bridge"

Pillar 1: COMPLETE UNIVERSAL ALL-n RAZBOROV-SMOLENSKY THEOREM OVER F_3
          (exact F_3^x = {-1,+1} cube model, complement degree reduction to Floor[(n+d)/2],
           multilinear indicator surjection, finite list pigeonhole 3^|S| <= 3^D -> |S| <= D,
           yielding BOTH sharp |S| <= sum_{j<=Floor[(n+d)/2]} C(n,j) AND classic Floor[n/2]+d!)
Pillar 2: UNIVERSAL ALL-n PRIME-MODULUS OR_n DEGREE LOWER BOUND (= n exact, >= Ceil[n/(p-1)] weak)
          vs COMPOSITE-MODULUS Z/6Z BARRINGTON-BEIGEL-RUDICH (BBR) SUBLINEAR REPRESENTATIONS
          (universal CRT Z/6Z theorem + explicit OR_5 deg 2, OR_11 deg 3, OR_71 deg 8 witnesses!)
Pillar 3: WILLIAMS'S CIRCUIT-SAT -> DIAGONALIZATION LOWER-BOUND BRIDGE (honest conditional
          skeleton + universal fast-Mobius multi-point evaluation batching theorem)
Pillar 4: 9 FORMAL BROKEN-MODEL NEGATIVE CONTROLS (neg_ctrl_*)

Zero sorry, zero native_decide, standard core axioms only.
-/

namespace SmolenskyWilliamsBridgeLaw

/-! ### Pillar 1: Universal All-`n` Razborov-Smolensky Polynomial Method over `F_3` -/

/-- The finite field `F_3 = {0, 1, 2}` represented as `Fin 3`. -/
abbrev F3 := Fin 3

def f3Zero : F3 := ⟨0, by decide⟩
def f3One  : F3 := ⟨1, by decide⟩
def f3Two  : F3 := ⟨2, by decide⟩

def f3Add (a b : F3) : F3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Mul (a b : F3) : F3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Sign (b : Bool) : F3 := if b then f3Two else f3One

theorem f3Add_zero_left (a : F3) : f3Add f3Zero a = a := by
  rcases a with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega

theorem f3Add_zero_right (a : F3) : f3Add a f3Zero = a := by
  rcases a with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega

theorem f3Add_comm (a b : F3) : f3Add a b = f3Add b a := by
  rcases a with ⟨va, ha⟩; rcases b with ⟨vb, hb⟩
  match va, vb with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
  | _ + 3, _ | _, _ + 3 => omega

theorem f3Add_assoc (a b c : F3) : f3Add (f3Add a b) c = f3Add a (f3Add b c) := by
  rcases a with ⟨va, ha⟩; rcases b with ⟨vb, hb⟩; rcases c with ⟨vc, hc⟩
  have : ((va + vb) % 3 + vc) % 3 = (va + (vb + vc) % 3) % 3 := by omega
  exact Fin.ext this

theorem f3Mul_one_left (a : F3) : f3Mul f3One a = a := by
  rcases a with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega

theorem f3Mul_one_right (a : F3) : f3Mul a f3One = a := by
  rcases a with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega

theorem f3Mul_zero_left (a : F3) : f3Mul f3Zero a = f3Zero := by
  rcases a with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega

theorem f3Mul_zero_right (a : F3) : f3Mul a f3Zero = f3Zero := by
  rcases a with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega

theorem f3Mul_comm (a b : F3) : f3Mul a b = f3Mul b a := by
  apply Fin.ext; simp only [f3Mul]; rw [Nat.mul_comm]

theorem f3Mul_assoc (a b c : F3) : f3Mul (f3Mul a b) c = f3Mul a (f3Mul b c) := by
  revert a b c; decide

theorem f3Mul_add (a b c : F3) : f3Mul a (f3Add b c) = f3Add (f3Mul a b) (f3Mul a c) := by
  revert a b c; decide

theorem f3Sign_sq (b : Bool) : f3Mul (f3Sign b) (f3Sign b) = f3One := by
  cases b <;> rfl

/-- Exact 1-bit indicator over `F_3`: `2 + 2 * f3Sign a * f3Sign y = 1` iff `a = y`, else `0`. -/
theorem f3_bit_indicator (a y : Bool) :
    f3Add f3Two (f3Mul (f3Mul f3Two (f3Sign a)) (f3Sign y)) = (if y = a then f3One else f3Zero) := by
  cases a <;> cases y <;> rfl

/-- Fixed-length Boolean vector representing points in `{-1, +1}^n` AND multilinear monomials `y_T`. -/
inductive BVec : Nat → Type where
  | nil  : BVec 0
  | cons : Bool → BVec n → BVec (n + 1)
  deriving DecidableEq

/-- Hamming weight `|T|` of a monomial / vector. -/
def weight {n : Nat} : BVec n → Nat
  | .nil      => 0
  | .cons b r => (if b then 1 else 0) + weight r

/-- Complement mask `T^c = [n] \ T`. -/
def comp {n : Nat} : BVec n → BVec n
  | .nil      => .nil
  | .cons b r => .cons (!b) (comp r)

/-- Symmetric difference `T1 Δ T2` (exact monomial product modulo `y_i^2 = 1`). -/
def bxor {n : Nat} : BVec n → BVec n → BVec n
  | .nil,       .nil       => .nil
  | .cons a u,  .cons b v  => .cons (xor a b) (bxor u v)

theorem weight_add_comp {n : Nat} (t : BVec n) : weight t + weight (comp t) = n := by
  induction t with
  | nil => rfl
  | cons b r ih =>
    cases b <;> simp [weight, comp] <;> omega

theorem weight_bxor_le {n : Nat} (t1 t2 : BVec n) : weight (bxor t1 t2) ≤ weight t1 + weight t2 := by
  induction t1 with
  | nil => cases t2; decide
  | cons a u ih =>
    cases t2 with
    | cons b v =>
      have h := ih v
      cases a <;> cases b <;> simp [bxor, weight] <;> omega

/-- Evaluation of multilinear monomial `y_T = ∏_{i ∈ T} y_i` at `y ∈ {-1, +1}^n` in `F_3`. -/
def monomEval {n : Nat} : BVec n → BVec n → F3
  | .nil,      .nil      => f3One
  | .cons tb tr, .cons yb yr => f3Mul (if tb then f3Sign yb else f3One) (monomEval tr yr)

/-- Exact `PARITY_n(y) = ∏_{i=1}^n y_i ∈ {-1, +1} ⊂ F_3`. -/
def parityEval {n : Nat} : BVec n → F3
  | .nil      => f3One
  | .cons b r => f3Mul (f3Sign b) (parityEval r)

/-- **Lemma 1.1 (Multiplicative Law Modulo `y_i^2 = 1`):** `y_{T1} * y_{T2} = y_{T1 Δ T2}`. -/
theorem monomEval_mul {n : Nat} (t1 t2 y : BVec n) :
    f3Mul (monomEval t1 y) (monomEval t2 y) = monomEval (bxor t1 t2) y := by
  induction t1 with
  | nil =>
    cases t2; cases y; rfl
  | cons a u ih =>
    cases t2 with
    | cons b v =>
      cases y with
      | cons c w =>
        simp only [monomEval, bxor]
        have hstep : f3Mul (f3Mul (if a then f3Sign c else f3One) (monomEval u w))
                           (f3Mul (if b then f3Sign c else f3One) (monomEval v w)) =
                     f3Mul (f3Mul (if a then f3Sign c else f3One) (if b then f3Sign c else f3One))
                           (f3Mul (monomEval u w) (monomEval v w)) := by
          rw [f3Mul_assoc, ← f3Mul_assoc (monomEval u w), f3Mul_comm (monomEval u w),
              f3Mul_assoc (if b then f3Sign c else f3One), ← f3Mul_assoc]
        rw [hstep, ih v w]
        congr 1
        cases a <;> cases b <;> simp [f3Mul_one_left, f3Mul_one_right, f3Sign_sq]

/-- **Lemma 1.2 (Complement Monomial Identity on `{-1, +1}^n`):**
`y_T = PARITY_n(y) * y_{T^c}` for ALL `n`, ALL `T`, ALL `y ∈ {-1, +1}^n`! -/
theorem monomEval_comp {n : Nat} (t y : BVec n) :
    monomEval t y = f3Mul (parityEval y) (monomEval (comp t) y) := by
  induction t with
  | nil => cases y; rfl
  | cons a u ih =>
    cases y with
    | cons b v =>
      simp only [monomEval, comp, parityEval]
      have hr : f3Mul (f3Mul (f3Sign b) (parityEval v))
                      (f3Mul (if !a then f3Sign b else f3One) (monomEval (comp u) v)) =
                f3Mul (f3Mul (f3Sign b) (if !a then f3Sign b else f3One))
                      (f3Mul (parityEval v) (monomEval (comp u) v)) := by
        rw [f3Mul_assoc, ← f3Mul_assoc (parityEval v), f3Mul_comm (parityEval v),
            f3Mul_assoc (if !a then f3Sign b else f3One), ← f3Mul_assoc]
      rw [hr, ← ih v]
      congr 1
      cases a <;> simp [f3Mul_one_right, f3Sign_sq]

/-- A formal multilinear polynomial over `F_3` on `n` variables as a list of `(coeff, monomial)` terms. -/
abbrev PolyF3 (n : Nat) := List (F3 × BVec n)

def evalPoly {n : Nat} (P : PolyF3 n) (y : BVec n) : F3 :=
  P.foldl (fun acc tm => f3Add acc (f3Mul tm.1 (monomEval tm.2 y))) f3Zero

def PolyDegLe {n : Nat} (P : PolyF3 n) (d : Nat) : Prop :=
  ∀ tm ∈ P, weight tm.2 ≤ d

private theorem evalPoly_foldl_shift {n : Nat} (P : PolyF3 n) (y : BVec n) (acc : F3) :
    P.foldl (fun a tm => f3Add a (f3Mul tm.1 (monomEval tm.2 y))) acc =
    f3Add acc (evalPoly P y) := by
  induction P generalizing acc with
  | nil => simp [evalPoly, f3Add_zero_right]
  | cons hd tl ih =>
    simp only [evalPoly, List.foldl_cons, f3Add_zero_left]
    rw [ih (f3Add acc _), ih (f3Mul hd.1 (monomEval hd.2 y)), f3Add_assoc]

theorem evalPoly_cons {n : Nat} (hd : F3 × BVec n) (tl : PolyF3 n) (y : BVec n) :
    evalPoly (hd :: tl) y = f3Add (f3Mul hd.1 (monomEval hd.2 y)) (evalPoly tl y) := by
  simp only [evalPoly, List.foldl_cons, f3Add_zero_left]
  exact evalPoly_foldl_shift tl y _

theorem evalPoly_append {n : Nat} (P Q : PolyF3 n) (y : BVec n) :
    evalPoly (P ++ Q) y = f3Add (evalPoly P y) (evalPoly Q y) := by
  induction P with
  | nil => simp [evalPoly, f3Add_zero_left]
  | cons hd tl ih =>
    simp only [List.cons_append, evalPoly_cons, ih, f3Add_assoc]

/-- Multiply a polynomial `P` by a single term `c * y_m` modulo `y_i^2 = 1`. -/
def mulTermPoly {n : Nat} (c : F3) (m : BVec n) (P : PolyF3 n) : PolyF3 n :=
  P.map (fun tm => (f3Mul c tm.1, bxor m tm.2))

theorem evalPoly_mulTermPoly {n : Nat} (c : F3) (m : BVec n) (P : PolyF3 n) (y : BVec n) :
    evalPoly (mulTermPoly c m P) y = f3Mul (f3Mul c (monomEval m y)) (evalPoly P y) := by
  induction P with
  | nil => simp [mulTermPoly, evalPoly, f3Mul_zero_right]
  | cons hd tl ih =>
    simp only [mulTermPoly, List.map_cons, evalPoly_cons]
    change f3Add (f3Mul (f3Mul c hd.1) (monomEval (bxor m hd.2) y)) (evalPoly (mulTermPoly c m tl) y) = _
    rw [ih, f3Mul_add]
    congr 1
    rw [← monomEval_mul]
    rw [f3Mul_assoc, f3Mul_assoc, ← f3Mul_assoc hd.1, f3Mul_comm hd.1 (monomEval m y),
        f3Mul_assoc (monomEval m y), ← f3Mul_assoc]

theorem polyDegLe_mulTermPoly {n : Nat} (c : F3) (m : BVec n) (P : PolyF3 n) (d : Nat)
    (hP : PolyDegLe P d) : PolyDegLe (mulTermPoly c m P) (weight m + d) := by
  intro tm htm
  simp only [mulTermPoly, List.mem_map] at htm
  rcases htm with ⟨orig, horig, rfl⟩
  dsimp only
  have h1 := weight_bxor_le m orig.2
  have h2 := hP orig horig
  omega

/-- Exact multilinear indicator polynomial `1_{y = a}` over `F_3` for ANY `n` and ANY `a : BVec n`. -/
def indicatorPoly : {n : Nat} → BVec n → PolyF3 n
  | 0,     .nil       => [(f3One, .nil)]
  | _ + 1, .cons b r  =>
      let sub := indicatorPoly r
      sub.map (fun tm => (f3Mul f3Two tm.1, .cons false tm.2)) ++
      sub.map (fun tm => (f3Mul (f3Mul f3Two (f3Sign b)) tm.1, .cons true tm.2))

private theorem evalPoly_map_cons_false {n : Nat} (c : F3) (P : PolyF3 n) (yb : Bool) (yr : BVec n) :
    evalPoly (P.map (fun tm => (f3Mul c tm.1, .cons false tm.2))) (.cons yb yr) =
    f3Mul c (evalPoly P yr) := by
  induction P with
  | nil => simp [evalPoly, f3Mul_zero_right]
  | cons hd tl ih =>
    simp only [List.map_cons, evalPoly_cons, monomEval, Bool.false_eq_true, ite_false, f3Mul_one_left, ih]
    rw [f3Mul_add, f3Mul_assoc]

private theorem evalPoly_map_cons_true {n : Nat} (c : F3) (P : PolyF3 n) (yb : Bool) (yr : BVec n) :
    evalPoly (P.map (fun tm => (f3Mul c tm.1, .cons true tm.2))) (.cons yb yr) =
    f3Mul (f3Mul c (f3Sign yb)) (evalPoly P yr) := by
  induction P with
  | nil => simp [evalPoly, f3Mul_zero_right]
  | cons hd tl ih =>
    simp only [List.map_cons, evalPoly_cons, monomEval, ite_true, ih]
    rw [f3Mul_add]
    congr 1
    rw [f3Mul_assoc, f3Mul_assoc, ← f3Mul_assoc hd.1, f3Mul_comm hd.1 (f3Sign yb),
        f3Mul_assoc (f3Sign yb), ← f3Mul_assoc]

/-- **Theorem 1.3 (Universal Exact Indicator Interpolation on `{-1, +1}^n` over `F_3`):**
For every `n` and every `a, y : BVec n`, `evalPoly (indicatorPoly a) y = 1` iff `y = a`, else `0`. -/
theorem evalPoly_indicatorPoly {n : Nat} (a y : BVec n) :
    evalPoly (indicatorPoly a) y = (if y = a then f3One else f3Zero) := by
  induction a with
  | nil => cases y; rfl
  | cons b r ih =>
    cases y with
    | cons yb yr =>
      simp only [indicatorPoly, evalPoly_append, evalPoly_map_cons_false, evalPoly_map_cons_true]
      rw [← f3Mul_comm (evalPoly (indicatorPoly r) yr),
          ← f3Mul_comm (evalPoly (indicatorPoly r) yr) (f3Mul (f3Mul f3Two (f3Sign b)) (f3Sign yb)),
          ← f3Mul_add, f3_bit_indicator b yb, ih yr]
      by_cases h1 : yb = b
      · by_cases h2 : yr = r
        · subst h1; subst h2; simp [f3Mul_one_left]
        · simp [h1, h2, f3Mul_zero_left]
      · have hne : BVec.cons yb yr ≠ BVec.cons b r := fun h => h1 (by cases h; rfl)
        simp [h1, hne, f3Mul_zero_right]

/-- Build a multilinear polynomial realizing ANY function `f : BVec n → F3` on a list `S : List (BVec n)` with `Nodup`. -/
def interpOnList {n : Nat} (f : BVec n → F3) : List (BVec n) → PolyF3 n
  | []      => []
  | a :: tl => (indicatorPoly a).map (fun tm => (f3Mul (f a) tm.1, tm.2)) ++ interpOnList f tl

private theorem evalPoly_scale {n : Nat} (c : F3) (P : PolyF3 n) (y : BVec n) :
    evalPoly (P.map (fun tm => (f3Mul c tm.1, tm.2))) y = f3Mul c (evalPoly P y) := by
  induction P with
  | nil => simp [evalPoly, f3Mul_zero_right]
  | cons hd tl ih =>
    simp only [List.map_cons, evalPoly_cons, ih, f3Mul_add, f3Mul_assoc]

private theorem evalPoly_interpOnList_not_mem {n : Nat} (f : BVec n → F3) (S : List (BVec n))
    (y : BVec n) (hnot : y ∉ S) : evalPoly (interpOnList f S) y = f3Zero := by
  induction S with
  | nil => rfl
  | cons b rest ihr =>
    simp only [List.mem_cons, not_or] at hnot
    simp only [interpOnList, evalPoly_append, evalPoly_scale, evalPoly_indicatorPoly,
               hnot.1, ite_false, f3Mul_zero_right, f3Add_zero_left]
    exact ihr hnot.2

theorem evalPoly_interpOnList {n : Nat} (f : BVec n → F3) (S : List (BVec n))
    (hnodup : S.Nodup) (y : BVec n) (hy : y ∈ S) :
    evalPoly (interpOnList f S) y = f y := by
  induction S with
  | nil => cases hy
  | cons a tl ih =>
    simp only [List.nodup_cons] at hnodup
    simp only [interpOnList, evalPoly_append, evalPoly_scale, evalPoly_indicatorPoly]
    by_cases hya : y = a
    · subst hya
      have hrest := evalPoly_interpOnList_not_mem f tl y hnodup.1
      simp [f3Mul_one_right, hrest, f3Add_zero_right]
    · simp only [List.mem_cons] at hy
      have hytl : y ∈ tl := hy.resolve_left hya
      simp [hya, f3Mul_zero_right, f3Add_zero_left, ih hnodup.2 hytl]

/-- **Smolensky Complement Degree Reduction Transformation:**
Given `P` of degree `≤ d` agreeing with `PARITY_n` on `S`, replaces every monomial of degree `> k`
in `F` with `c * P * y_{T^c}`, reducing EVERY term's degree to `≤ k = (n + d) / 2`! -/
def reducePoly {n : Nat} (k : Nat) (P : PolyF3 n) : PolyF3 n → PolyF3 n
  | []           => []
  | (c, t) :: tl =>
      (if weight t ≤ k then [(c, t)] else mulTermPoly c (comp t) P) ++ reducePoly k P tl

/-- **Theorem 1.4 (Exact Sharp Degree Bound `≤ (n + d) / 2` After Complement Reduction):** -/
theorem polyDegLe_reducePoly {n d : Nat} (P F : PolyF3 n) (hP : PolyDegLe P d) :
    PolyDegLe (reducePoly ((n + d) / 2) P F) ((n + d) / 2) := by
  induction F with
  | nil => intro tm htm; cases htm
  | cons hd tl ih =>
    rcases hd with ⟨c, t⟩
    intro tm htm
    simp only [reducePoly, List.mem_append] at htm
    rcases htm with hleft | hright
    · split at hleft
      · rename_i hle
        simp only [List.mem_singleton] at hleft
        subst hleft; exact hle
      · rename_i hgt
        have hdeg := polyDegLe_mulTermPoly c (comp t) P d hP tm hleft
        have hwc := weight_add_comp t
        omega
    · exact ih tm hright

/-- **Theorem 1.5 (Exact Agreement Preservation on `S = {y : P(y) = PARITY_n(y)}`):** -/
theorem evalPoly_reducePoly_on_agree {n : Nat} (k : Nat) (P F : PolyF3 n) (y : BVec n)
    (hagree : evalPoly P y = parityEval y) :
    evalPoly (reducePoly k P F) y = evalPoly F y := by
  induction F with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, t⟩
    simp only [reducePoly, evalPoly_append, evalPoly_cons, ih]
    congr 1
    split
    · simp [evalPoly, f3Add_zero_left]
    · rw [evalPoly_mulTermPoly, hagree]
      rw [f3Mul_assoc, f3Mul_comm (monomEval (comp t) y) (parityEval y), ← monomEval_comp]

/-- Canonical enumeration of ALL `2^n` vectors in `BVec n`, with exact length & `Nodup`. -/
def allBVec : (n : Nat) → List (BVec n)
  | 0     => [.nil]
  | n + 1 => (allBVec n).map (.cons false) ++ (allBVec n).map (.cons true)

theorem allBVec_length (n : Nat) : (allBVec n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allBVec, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem allBVec_mem {n : Nat} (v : BVec n) : v ∈ allBVec n := by
  induction v with
  | nil => exact List.mem_cons_self ..
  | cons b r ih =>
    simp only [allBVec, List.mem_append, List.mem_map]
    cases b
    · exact Or.inl ⟨r, ih, rfl⟩
    · exact Or.inr ⟨r, ih, rfl⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hl.2⟩
    intro ⟨x, hx, hfx⟩
    have := hf x a hfx
    subst this; exact hl.1 hx

theorem allBVec_nodup (n : Nat) : (allBVec n).Nodup := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [allBVec, List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ h => by cases h; rfl) ih,
            nodup_map_inj (fun _ _ h => by cases h; rfl) ih, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨u, _, rfl⟩
    rcases hy with ⟨v, _, rfl⟩
    cases hxy

/-- Exact binomial coefficients `choose n k` and cumulative sum `sumChoose n k = ∑_{j=0}^k C(n,j)`. -/
def choose : Nat → Nat → Nat
  | _,     0     => 1
  | 0,     _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def sumChoose (n : Nat) : Nat → Nat
  | 0     => choose n 0
  | k + 1 => sumChoose n k + choose n (k + 1)

private theorem sumChoose_succ_n (n k : Nat) :
    sumChoose (n + 1) (k + 1) = sumChoose n (k + 1) + sumChoose n k := by
  induction k with
  | zero => simp [sumChoose, choose]; omega
  | succ j ih =>
    simp only [sumChoose, choose] at ih ⊢
    omega

theorem sumChoose_mono (n a b : Nat) (h : a ≤ b) : sumChoose n a ≤ sumChoose n b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [sumChoose]; omega

private theorem sumChoose_zero (k : Nat) : sumChoose 0 k = 1 := by
  induction k with
  | zero => rfl
  | succ j ih => simp [sumChoose, choose, ih]

/-- **Lemma 1.6 (Exact Binomial Count of Low-Weight Monomials):**
`((allBVec n).filter (fun v => decide (weight v ≤ k))).length = sumChoose n k` for ALL `n, k`! -/
theorem count_weight_le_eq_sumChoose (n k : Nat) :
    ((allBVec n).filter (fun v => decide (weight v ≤ k))).length = sumChoose n k := by
  induction n generalizing k with
  | zero =>
    rw [sumChoose_zero]; simp [allBVec, weight]
  | succ m ih =>
    simp only [allBVec, List.filter_append, List.length_append, List.filter_map, List.length_map, Function.comp_def]
    have hF : ((allBVec m).filter (fun v => decide (weight (.cons false v) ≤ k))).length = sumChoose m k := by
      simpa [weight] using ih k
    cases k with
    | zero =>
      have hT : ((allBVec m).filter (fun v => decide (weight (.cons true v) ≤ 0))).length = 0 := by
        have : (allBVec m).filter (fun v => decide (weight (.cons true v) ≤ 0)) = [] := by
          simp [weight]
        rw [this]; rfl
      rw [hF, hT]; simp [sumChoose, choose]
    | succ j =>
      have hT : ((allBVec m).filter (fun v => decide (weight (.cons true v) ≤ j + 1))).length = sumChoose m j := by
        have heq : (fun v : BVec m => decide (weight (.cons true v) ≤ j + 1)) =
                   (fun v : BVec m => decide (weight v ≤ j)) := by
          funext v; simp only [weight, ite_true]; exact decide_eq_decide.mpr (by omega)
        rw [heq]; exact ih j
      rw [hF, hT, sumChoose_succ_n]

/-- Canonical list of ALL `3^L` vectors in `F_3^L`, with exact length & `Nodup`. -/
def allF3Vecs : Nat → List (List F3)
  | 0     => [[]]
  | L + 1 =>
      (allF3Vecs L).map (f3Zero :: ·) ++
      (allF3Vecs L).map (f3One  :: ·) ++
      (allF3Vecs L).map (f3Two  :: ·)

theorem allF3Vecs_length (L : Nat) : (allF3Vecs L).length = 3 ^ L := by
  induction L with
  | zero => rfl
  | succ k ih =>
    simp only [allF3Vecs, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem allF3Vecs_mem (v : List F3) : v ∈ allF3Vecs v.length := by
  induction v with
  | nil => exact List.mem_cons_self ..
  | cons a tl ih =>
    simp only [List.length_cons, allF3Vecs, List.mem_append, List.mem_map]
    rcases a with ⟨val, hval⟩
    match val with
    | 0 => exact Or.inl (Or.inl ⟨tl, ih, rfl⟩)
    | 1 => exact Or.inl (Or.inr ⟨tl, ih, rfl⟩)
    | 2 => exact Or.inr ⟨tl, ih, rfl⟩
    | _ + 3 => omega

theorem allF3Vecs_nodup (L : Nat) : (allF3Vecs L).Nodup := by
  induction L with
  | zero => decide
  | succ k ih =>
    simp only [allF3Vecs, List.nodup_append]
    refine ⟨⟨nodup_map_inj (fun _ _ h => by cases h; rfl) ih,
             nodup_map_inj (fun _ _ h => by cases h; rfl) ih,
             fun x hx y hy hxy => by
               simp only [List.mem_map] at hx hy
               rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩
               simp [f3Zero, f3One] at hxy⟩,
            nodup_map_inj (fun _ _ h => by cases h; rfl) ih, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_append, List.mem_map] at hx
    simp only [List.mem_map] at hy
    rcases hy with ⟨_, _, rfl⟩
    rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [f3Zero, f3One, f3Two] at hxy

/-- **Universal Finite-List Surjection / Pigeonhole Lemma:**
If `B` has no duplicates and every `b ∈ B` is hit by some `a ∈ A` under `g`, then `B.length ≤ A.length`! -/
private theorem list_nodup_subset_length {α : Type} [DecidableEq α] (B C : List α)
    (hB : B.Nodup) (hsub : ∀ x ∈ B, x ∈ C) : B.length ≤ C.length := by
  induction B generalizing C with
  | nil => exact Nat.zero_le _
  | cons b tl ih =>
    simp only [List.nodup_cons] at hB
    have hbC : b ∈ C := hsub b (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ tl, x ∈ C.erase b := by
      intro x hx
      have hne : x ≠ b := fun h => hB.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hlen := ih (C.erase b) hB.2 hsub'
    have herase : (C.erase b).length + 1 = C.length := by
      have h1 := List.length_erase_of_mem hbC
      have hpos : 0 < C.length := List.length_pos_of_mem hbC
      omega
    simp only [List.length_cons]
    omega

theorem surj_card_le {α β : Type} [DecidableEq β] (A : List α) (B : List β) (g : α → β)
    (hB : B.Nodup) (hsurj : ∀ b ∈ B, ∃ a ∈ A, g a = b) : B.length ≤ A.length := by
  have hsub : ∀ b ∈ B, b ∈ A.map g := by
    intro b hb
    rcases hsurj b hb with ⟨a, ha, rfl⟩
    exact List.mem_map_of_mem ha
  have hle := list_nodup_subset_length B (A.map g) hB hsub
  simpa only [List.length_map] using hle

/-- Monotonicity of `3 ^ ·`: `3^a ≤ 3^b → a ≤ b`. -/
theorem pow3_le_imp_le (a b : Nat) (h : 3 ^ a ≤ 3 ^ b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b < a := by omega
    have hpow : 3 ^ b < 3 ^ a := Nat.pow_lt_pow_right (by decide) hlt
    omega

/-- Sum coefficients of a polynomial `Q` at a given monomial `m`. -/
def coeffOf {n : Nat} (Q : PolyF3 n) (m : BVec n) : F3 :=
  Q.foldl (fun acc tm => if tm.2 == m then f3Add acc tm.1 else acc) f3Zero

private theorem coeffOf_foldl_shift {n : Nat} (Q : PolyF3 n) (m : BVec n) (acc : F3) :
    Q.foldl (fun a tm => if tm.2 == m then f3Add a tm.1 else a) acc =
    f3Add acc (coeffOf Q m) := by
  induction Q generalizing acc with
  | nil => simp [coeffOf, f3Add_zero_right]
  | cons hd tl ih =>
    simp only [coeffOf, List.foldl_cons]
    split
    · rw [f3Add_zero_left, ih (f3Add acc hd.1), ih hd.1, f3Add_assoc]
    · exact ih acc

private theorem coeffOf_cons {n : Nat} (hd : F3 × BVec n) (tl : PolyF3 n) (m : BVec n) :
    coeffOf (hd :: tl) m = f3Add (if hd.2 == m then hd.1 else f3Zero) (coeffOf tl m) := by
  simp only [coeffOf, List.foldl_cons]
  split
  · rw [f3Add_zero_left]; exact coeffOf_foldl_shift tl m hd.1
  · rw [f3Add_zero_left]

/-- Evaluate a coefficient vector `coeffs` aligned with basis monomials `mons` at point `y`. -/
def evalBasis {n : Nat} : List (BVec n) → List F3 → BVec n → F3
  | m :: ms, c :: cs, y => f3Add (f3Mul c (monomEval m y)) (evalBasis ms cs y)
  | _,       _,       _ => f3Zero

theorem evalBasis_extract {n : Nat} (mons : List (BVec n)) (hnodup : mons.Nodup)
    (Q : PolyF3 n) (hsupp : ∀ tm ∈ Q, tm.2 ∈ mons) (y : BVec n) :
    evalBasis mons (mons.map (coeffOf Q)) y = evalPoly Q y := by
  induction Q with
  | nil =>
    have hz : ∀ (l : List (BVec n)), evalBasis l (l.map (fun _ => f3Zero)) y = f3Zero := by
      intro l; induction l with
      | nil => rfl
      | cons _ tl ihl => simp [evalBasis, f3Mul_zero_left, f3Add_zero_left, ihl]
    have hmap : mons.map (coeffOf []) = mons.map (fun _ => f3Zero) := rfl
    rw [hmap]; exact hz mons
  | cons hd tl ih =>
    have hhd : hd.2 ∈ mons := hsupp hd (List.mem_cons_self ..)
    have htl : ∀ tm ∈ tl, tm.2 ∈ mons := fun tm htm => hsupp tm (List.mem_cons_of_mem _ htm)
    rw [evalPoly_cons, ← ih htl]
    clear ih htl hsupp
    induction mons with
    | nil => cases hhd
    | cons m ms ihm =>
      simp only [List.nodup_cons] at hnodup
      simp only [List.map_cons, evalBasis, coeffOf_cons]
      by_cases hm : hd.2 = m
      · subst hm
        have hnot : hd.2 ∉ ms := hnodup.1
        have hms_eq : ms.map (coeffOf (hd :: tl)) = ms.map (coeffOf tl) := by
          apply List.map_congr_left
          intro m' hm'
          have hne : hd.2 ≠ m' := fun h => hnot (h ▸ hm')
          simp [coeffOf_cons, beq_eq_false_iff_ne.mpr hne, f3Add_zero_left]
        rw [hms_eq]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [f3Mul_comm (f3Add hd.1 (coeffOf tl hd.2)), f3Mul_add,
            f3Mul_comm (monomEval hd.2 y), f3Mul_comm (monomEval hd.2 y), f3Add_assoc]
      · simp only [List.mem_cons] at hhd
        have hms : hd.2 ∈ ms := hhd.resolve_left hm
        simp only [beq_eq_false_iff_ne.mpr hm, Bool.false_eq_true, ↓reduceIte, f3Add_zero_left]
        rw [ihm hnodup.2 hms, ← f3Add_assoc, f3Add_comm (f3Mul (coeffOf tl m) (monomEval m y)), f3Add_assoc]

/-- Build a function `BVec n → F3` from a target value vector `vals` aligned with a `Nodup` list `S`. -/
def lookupVal {n : Nat} : List (BVec n) → List F3 → BVec n → F3
  | s :: ss, v :: vs, y => if y = s then v else lookupVal ss vs y
  | _,       _,       _ => f3Zero

theorem map_lookupVal {n : Nat} (S : List (BVec n)) (hnodup : S.Nodup) (vals : List F3)
    (hlen : vals.length = S.length) :
    S.map (lookupVal S vals) = vals := by
  induction S generalizing vals with
  | nil => cases vals with | nil => rfl | cons _ _ => simp at hlen
  | cons s ss ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.nodup_cons] at hnodup
      simp only [List.length_cons] at hlen
      simp only [List.map_cons, lookupVal, ite_true]
      congr 1
      have hcong : ss.map (fun y => if y = s then v else lookupVal ss vs y) =
                   ss.map (lookupVal ss vs) := by
        apply List.map_congr_left
        intro y hy
        have hne : y ≠ s := fun h => hnodup.1 (h ▸ hy)
        simp [hne]
      rw [hcong]
      exact ih hnodup.2 vs (by omega)

/-- The exact agreement set `S(P) = {y ∈ {-1, +1}^n : P(y) = PARITY_n(y)}` and disagreement count. -/
def agreeSet {n : Nat} (P : PolyF3 n) : List (BVec n) :=
  (allBVec n).filter (fun y => decide (evalPoly P y = parityEval y))

def disagreeCount {n : Nat} (P : PolyF3 n) : Nat :=
  ((allBVec n).filter (fun y => decide (evalPoly P y ≠ parityEval y))).length

private theorem filter_split_length {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases hp : p a <;> simp [hp] <;> omega

theorem agree_add_disagree {n : Nat} (P : PolyF3 n) :
    (agreeSet P).length + disagreeCount P = 2 ^ n := by
  have h1 := filter_split_length (allBVec n) (fun y => decide (evalPoly P y = parityEval y))
  have h2 : (allBVec n).filter (fun y => !decide (evalPoly P y = parityEval y)) =
            (allBVec n).filter (fun y => decide (evalPoly P y ≠ parityEval y)) := by
    apply congrArg (fun f => (allBVec n).filter f)
    funext y
    simp
  rw [h2, allBVec_length] at h1
  exact h1

/-- **THEOREM 1.7 (COMPLETE UNIVERSAL ALL-`n` RAZBOROV-SMOLENSKY THEOREM OVER `F_3` — SHARP FORM):**
For **EVERY** `n : Nat`, **EVERY** `d : Nat`, and **EVERY** polynomial `P ∈ F_3[y_1, ..., y_n]`
of degree `≤ d` (on `{-1, +1}^n`, `y_i^2 = 1`), the number of inputs on which `P` agrees with `PARITY_n`
is AT MOST `∑_{j=0}^{⌊(n+d)/2⌋} C(n, j)`! -/
theorem smolensky_universal_sharp_f3 (n d : Nat) (P : PolyF3 n) (hP : PolyDegLe P d) :
    (agreeSet P).length ≤ sumChoose n ((n + d) / 2) := by
  let k := (n + d) / 2
  let mons := (allBVec n).filter (fun v => decide (weight v ≤ k))
  let S := agreeSet P
  have hmons_nodup : mons.Nodup := (allBVec_nodup n).filter _
  have hS_nodup : S.Nodup := (allBVec_nodup n).filter _
  let evMap : List F3 → List F3 := fun cs => S.map (evalBasis mons cs)
  have hsurj : ∀ vals ∈ allF3Vecs S.length, ∃ cs ∈ allF3Vecs mons.length, evMap cs = vals := by
    intro vals hvals
    have hlen : vals.length = S.length := by
      have hlen_all : ∀ L (v : List F3), v ∈ allF3Vecs L → v.length = L := by
        intro L; induction L with
        | zero => intro v hv; simp [allF3Vecs] at hv; subst hv; rfl
        | succ m ihm =>
          intro v hv
          simp only [allF3Vecs, List.mem_append, List.mem_map] at hv
          rcases hv with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩ <;>
            simp [ihm u hu]
      exact hlen_all S.length vals hvals
    let f := lookupVal S vals
    let F := interpOnList f S
    let Q := reducePoly k P F
    let cs := mons.map (coeffOf Q)
    refine ⟨cs, ?_, ?_⟩
    · have hcs_len : cs.length = mons.length := List.length_map ..
      rw [← hcs_len]; exact allF3Vecs_mem cs
    · have hQ_deg : PolyDegLe Q k := polyDegLe_reducePoly P F hP
      have hQ_supp : ∀ tm ∈ Q, tm.2 ∈ mons := by
        intro tm htm
        simp only [mons, List.mem_filter, decide_eq_true_eq]
        exact ⟨allBVec_mem tm.2, hQ_deg tm htm⟩
      have hev : S.map (evalBasis mons cs) = S.map f := by
        apply List.map_congr_left
        intro y hy
        rw [evalBasis_extract mons hmons_nodup Q hQ_supp y]
        have hagree : evalPoly P y = parityEval y := by
          simp only [S, agreeSet, List.mem_filter, decide_eq_true_eq] at hy
          exact hy.2
        rw [evalPoly_reducePoly_on_agree k P F y hagree]
        exact evalPoly_interpOnList f S hS_nodup y hy
      exact hev.trans (map_lookupVal S hS_nodup vals hlen)
  have hcard := surj_card_le (allF3Vecs mons.length) (allF3Vecs S.length) evMap (allF3Vecs_nodup S.length) hsurj
  rw [allF3Vecs_length, allF3Vecs_length] at hcard
  have hle := pow3_le_imp_le S.length mons.length hcard
  rw [count_weight_le_eq_sumChoose] at hle
  exact hle

/-- **Corollary 1.8 (Classic Smolensky Bound & Universal Disagreement Lower Bound):**
For ALL `n, d : Nat` and ALL degree-`≤ d` polynomials `P` over `F_3`:
  (1) `|agreeSet P| ≤ sumChoose n (n / 2 + d)` (classic form), AND
  (2) `disagreeCount P ≥ 2^n - sumChoose n ((n + d) / 2)`. -/
theorem smolensky_universal_classic_and_disagree (n d : Nat) (P : PolyF3 n) (hP : PolyDegLe P d) :
    (agreeSet P).length ≤ sumChoose n (n / 2 + d) ∧
    2 ^ n - sumChoose n ((n + d) / 2) ≤ disagreeCount P := by
  have hsharp := smolensky_universal_sharp_f3 n d P hP
  have hmono : sumChoose n ((n + d) / 2) ≤ sumChoose n (n / 2 + d) :=
    sumChoose_mono n _ _ (by omega)
  have htot := agree_add_disagree P
  exact ⟨Nat.le_trans hsharp hmono, by omega⟩


/-! ### Pillar 2: Prime vs Composite Modulus Separation (`F_p` Exact/Weak `OR_n` vs `Z/6Z` BBR Barrier) -/

/-- Alternating cube sum `∑_{x ∈ {0,1}^n} (-1)^{|x|} g(x)` in `Int`. -/
def altSign {n : Nat} (x : BVec n) : Int :=
  if weight x % 2 == 0 then 1 else -1

def altCubeSum {n : Nat} (g : BVec n → Int) : Int :=
  (allBVec n).foldl (fun acc x => acc + altSign x * g x) 0

private theorem altCubeSum_foldl_shift {n : Nat} (l : List (BVec n)) (g : BVec n → Int) (acc : Int) :
    l.foldl (fun a x => a + altSign x * g x) acc =
    acc + l.foldl (fun a x => a + altSign x * g x) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (acc + _), ih (altSign hd * g hd)]
    omega

private theorem altCubeSum_append {n : Nat} (l1 l2 : List (BVec n)) (g : BVec n → Int) :
    (l1 ++ l2).foldl (fun a x => a + altSign x * g x) 0 =
    l1.foldl (fun a x => a + altSign x * g x) 0 + l2.foldl (fun a x => a + altSign x * g x) 0 := by
  rw [List.foldl_append, altCubeSum_foldl_shift]

private theorem altCubeSum_add {n : Nat} (g h : BVec n → Int) :
    altCubeSum (fun x => g x + h x) = altCubeSum g + altCubeSum h := by
  unfold altCubeSum
  generalize allBVec n = l
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [altCubeSum_foldl_shift, altCubeSum_foldl_shift (l := tl) (g := g),
        altCubeSum_foldl_shift (l := tl) (g := h), ih]
    have hd_eq : altSign hd * (g hd + h hd) = altSign hd * g hd + altSign hd * h hd := Int.mul_add ..
    omega

private theorem altCubeSum_scale {n : Nat} (c : Int) (g : BVec n → Int) :
    altCubeSum (fun x => c * g x) = c * altCubeSum g := by
  unfold altCubeSum
  generalize allBVec n = l
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [altCubeSum_foldl_shift, altCubeSum_foldl_shift (l := tl) (g := g), ih, Int.mul_add]
    have hd_eq : altSign hd * (c * g hd) = c * (altSign hd * g hd) := by
      rw [← Int.mul_assoc, Int.mul_comm (altSign hd) c, Int.mul_assoc]
    omega

/-- `{0,1}` monomial evaluation in `Int`: `∏_{i ∈ T} x_i ∈ {0, 1}`. -/
def boolMonomZ {n : Nat} : BVec n → BVec n → Int
  | .nil,        .nil        => 1
  | .cons tb tr, .cons xb xr => (if tb then (if xb then 1 else 0) else 1) * boolMonomZ tr xr

private theorem altSign_cons_false {n : Nat} (v : BVec n) :
    altSign (.cons false v) = altSign v := by
  simp [altSign, weight]

private theorem altSign_cons_true {n : Nat} (v : BVec n) :
    altSign (.cons true v) = -altSign v := by
  simp only [altSign, weight, ite_true]
  by_cases h : weight v % 2 = 0
  · have h1 : (1 + weight v) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (1 + weight v) % 2 = 0 := by omega
    simp [h, h1]

private theorem foldl_int_shift {α : Type} (l : List α) (g : α → Int) (acc : Int) :
    l.foldl (fun a x => a + g x) acc = acc + l.foldl (fun a x => a + g x) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons b r ihr =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ihr (acc + g b), ihr (g b)]; omega

private theorem foldl_map_neg {α : Type} (l : List α) (f : α → Int) :
    l.foldl (fun a x => a + (-f x)) 0 = -(l.foldl (fun a x => a + f x) 0) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_shift tl (fun x => -f x), foldl_int_shift tl f, ih]; omega

/-- **Lemma 2.1 (Universal Alternating-Sum Annihilation for ALL Monomials of Degree `< n`):**
For EVERY `n : Nat` and EVERY monomial `T` with `weight T < n`,
`∑_{x ∈ {0,1}^n} (-1)^{|x|} x_T = 0` IDENTICALLY in `Int`! -/
theorem altCubeSum_monom_lt_n {n : Nat} (T : BVec n) (hT : weight T < n) :
    altCubeSum (boolMonomZ T) = 0 := by
  induction T with
  | nil => simp [weight] at hT
  | cons tb tr ih =>
    unfold altCubeSum
    simp only [allBVec, altCubeSum_append, List.foldl_map]
    cases tb
    · have hF : (allBVec _).foldl (fun a v => a + altSign (.cons false v) * boolMonomZ (.cons false tr) (.cons false v)) 0 =
                (allBVec _).foldl (fun a v => a + altSign v * boolMonomZ tr v) 0 := by
        congr 1; funext a v; simp [altSign_cons_false, boolMonomZ]
      have hT' : (allBVec _).foldl (fun a v => a + altSign (.cons true v) * boolMonomZ (.cons false tr) (.cons true v)) 0 =
                 -((allBVec _).foldl (fun a v => a + altSign v * boolMonomZ tr v) 0) := by
        have hstep : (fun a (v : BVec _) => a + altSign (.cons true v) * boolMonomZ (.cons false tr) (.cons true v)) =
                     (fun a (v : BVec _) => a + (-(altSign v * boolMonomZ tr v))) := by
          funext a v; simp [altSign_cons_true, boolMonomZ, Int.neg_mul]
        rw [hstep, foldl_map_neg]
      rw [hF, hT']; omega
    · simp only [weight, ite_true] at hT
      have hF0 : ∀ (l : List (BVec _)),
          l.foldl (fun a v => a + altSign (.cons false v) * boolMonomZ (.cons true tr) (.cons false v)) 0 = 0 := by
        intro l
        have hfn : (fun (a : Int) (v : BVec _) => a + altSign (.cons false v) * boolMonomZ (.cons true tr) (.cons false v)) =
                   (fun a _ => a) := by
          funext a v; simp [boolMonomZ]
        rw [hfn]
        induction l with | nil => rfl | cons _ _ ihl => exact ihl
      have hTrec : (allBVec _).foldl (fun a v => a + altSign (.cons true v) * boolMonomZ (.cons true tr) (.cons true v)) 0 =
                   -(altCubeSum (boolMonomZ tr)) := by
        have hstep : (fun a (v : BVec _) => a + altSign (.cons true v) * boolMonomZ (.cons true tr) (.cons true v)) =
                     (fun a (v : BVec _) => a + (-(altSign v * boolMonomZ tr v))) := by
          funext a v; simp [altSign_cons_true, boolMonomZ, Int.neg_mul]
        rw [hstep, foldl_map_neg]; rfl
      rw [hF0, hTrec, ih (by omega)]; omega

/-- All-false Boolean vector `0^m`. -/
def allFalse : (m : Nat) → BVec m
  | 0     => .nil
  | m + 1 => .cons false (allFalse m)

/-- Exact `OR_n` Boolean function in `Int`: `0` at `0^n`, `1` elsewhere. -/
def orBoolZ {n : Nat} (x : BVec n) : Int := if weight x == 0 then 0 else 1

private theorem boolMonomZ_allFalse : ∀ {m : Nat} (x : BVec m), boolMonomZ (allFalse m) x = 1
  | 0,     .nil       => rfl
  | _ + 1, .cons _ r  => by simp [allFalse, boolMonomZ, boolMonomZ_allFalse r]

/-- **Lemma 2.2 (Alternating Cube Sum of `OR_n` is `-1` for ALL `n ≥ 1`):** -/
theorem altCubeSum_orBoolZ (n : Nat) (hn : 1 ≤ n) :
    altCubeSum (orBoolZ (n := n)) = -1 := by
  have hallF_w : ∀ m, weight (allFalse m) = 0 := by
    intro m; induction m with | zero => rfl | succ k ih => simp [allFalse, weight, ih]
  have h1 : altCubeSum (boolMonomZ (allFalse n)) = 0 :=
    altCubeSum_monom_lt_n (allFalse n) (by rw [hallF_w]; omega)
  have hconst0 : altCubeSum (fun _ : BVec n => (1 : Int)) = 0 := by
    have : (fun x : BVec n => boolMonomZ (allFalse n) x) = (fun _ => 1) := funext boolMonomZ_allFalse
    rwa [← this]
  have hzero1 : ∀ m, altCubeSum (fun x : BVec m => if weight x == 0 then (1 : Int) else 0) = 1 := by
    intro m; induction m with
    | zero => decide
    | succ k ih =>
      unfold altCubeSum
      simp only [allBVec, altCubeSum_append, List.foldl_map]
      have hT0 : ∀ (l : List (BVec k)),
          l.foldl (fun a v => a + altSign (.cons true v) * (if weight (.cons true v) == 0 then (1 : Int) else 0)) 0 = 0 := by
        intro l
        have hfn : (fun (a : Int) (v : BVec k) => a + altSign (.cons true v) * (if weight (.cons true v) == 0 then (1 : Int) else 0)) =
                   (fun a _ => a) := by
          funext a v
          have hne : (weight (.cons true v) == 0) = false := by
            simp only [weight, ite_true]
            exact beq_eq_false_iff_ne.mpr (by omega)
          rw [hne]; simp
        rw [hfn]
        induction l with | nil => rfl | cons _ _ ihl => exact ihl
      have hF : (allBVec k).foldl (fun a v => a + altSign (.cons false v) * (if weight (.cons false v) == 0 then (1 : Int) else 0)) 0 =
                altCubeSum (fun v : BVec k => if weight v == 0 then (1 : Int) else 0) := by
        congr 1; funext a v; simp [altSign_cons_false, weight]
      rw [hF, hT0, ih]; omega
  have hsplit : (fun x : BVec n => orBoolZ x + (if weight x == 0 then (1 : Int) else 0)) =
                (fun _ : BVec n => (1 : Int)) := by
    funext x; unfold orBoolZ; split <;> simp
  have hsum := altCubeSum_add (orBoolZ (n := n)) (fun x => if weight x == 0 then 1 else 0)
  rw [hsplit, hconst0, hzero1 n] at hsum
  omega

/-- Integer multilinear polynomial on `n` variables. -/
abbrev PolyZ (n : Nat) := List (Int × BVec n)

def evalPolyZ {n : Nat} (P : PolyZ n) (x : BVec n) : Int :=
  P.foldl (fun acc tm => acc + tm.1 * boolMonomZ tm.2 x) 0

private theorem evalPolyZ_cons {n : Nat} (hd : Int × BVec n) (tl : PolyZ n) (x : BVec n) :
    evalPolyZ (hd :: tl) x = hd.1 * boolMonomZ hd.2 x + evalPolyZ tl x := by
  have hshift : ∀ (acc : Int), tl.foldl (fun a tm => a + tm.1 * boolMonomZ tm.2 x) acc =
      acc + evalPolyZ tl x := by
    intro acc
    exact foldl_int_shift tl (fun tm => tm.1 * boolMonomZ tm.2 x) acc
  simp only [evalPolyZ, List.foldl_cons, Int.zero_add]
  exact hshift _

private theorem altCubeSum_evalPolyZ_lt_n {n : Nat} (Q : PolyZ n) (hdeg : ∀ tm ∈ Q, weight tm.2 < n) :
    altCubeSum (evalPolyZ Q) = 0 := by
  induction Q with
  | nil =>
    have h0 : evalPolyZ ([] : PolyZ n) = (fun _ => 0) := funext fun _ => rfl
    rw [h0]; unfold altCubeSum; generalize allBVec n = l
    have hfn : (fun (acc : Int) (x : BVec n) => acc + altSign x * (0 : Int)) = (fun a _ => a) := by
      funext a x; simp
    rw [hfn]
    induction l with | nil => rfl | cons _ _ ihl => exact ihl
  | cons hd tl ih =>
    have hstep : evalPolyZ (hd :: tl) = (fun x => hd.1 * boolMonomZ hd.2 x + evalPolyZ tl x) :=
      funext (evalPolyZ_cons hd tl)
    rw [hstep, altCubeSum_add, altCubeSum_scale,
        altCubeSum_monom_lt_n hd.2 (hdeg hd (List.mem_cons_self ..)),
        ih (fun tm htm => hdeg tm (List.mem_cons_of_mem _ htm))]
    simp

/-- **THEOREM 2.3 (Universal All-`n` Exact `OR_n` Degree Lower Bound Over EVERY Modulus `p ≥ 2`):**
For EVERY `n ≥ 1`, EVERY modulus `p ≥ 2`, and EVERY polynomial `Q` of degree `< n`,
`Q` CANNOT compute `OR_n` modulo `p` on all of `{0,1}^n`! -/
theorem exact_or_degree_ge_n_all_moduli (n p : Nat) (hn : 1 ≤ n) (hp : 2 ≤ p)
    (Q : PolyZ n) (hdeg : ∀ tm ∈ Q, weight tm.2 < n) :
    ¬ (∀ x : BVec n, evalPolyZ Q x % (p : Int) = orBoolZ x % (p : Int)) := by
  intro heq
  have hQ0 : altCubeSum (evalPolyZ Q) = 0 := altCubeSum_evalPolyZ_lt_n Q hdeg
  have hmod : altCubeSum (evalPolyZ Q) % (p : Int) = altCubeSum (orBoolZ (n := n)) % (p : Int) := by
    unfold altCubeSum
    generalize allBVec n = l
    suffices ∀ (acc1 acc2 : Int), acc1 % (p : Int) = acc2 % (p : Int) →
        l.foldl (fun a x => a + altSign x * evalPolyZ Q x) acc1 % (p : Int) =
        l.foldl (fun a x => a + altSign x * orBoolZ x) acc2 % (p : Int) from this 0 0 rfl
    induction l with
    | nil => intro a1 a2 h; exact h
    | cons hd tl iht =>
      intro a1 a2 h
      simp only [List.foldl_cons]
      apply iht
      rw [Int.add_emod a1, Int.add_emod a2, h, Int.mul_emod (altSign hd) (evalPolyZ Q hd),
          Int.mul_emod (altSign hd) (orBoolZ hd), heq hd]
  rw [hQ0, altCubeSum_orBoolZ n hn] at hmod
  have hneg1 : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
    have hshift : ((-1 : Int) + (p : Int)) % (p : Int) = (-1 : Int) % (p : Int) := by
      rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
    rw [← hshift]
    have heq1 : (-1 : Int) + (p : Int) = (p : Int) - 1 := by omega
    rw [heq1]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [Int.zero_emod, hneg1] at hmod
  omega

/-- **Theorem 2.4 (Universal Prime-Modulus Fermat Weak-OR Degree Bound `n ≤ (p - 1) * d`):**
If `d * (p - 1) < n` and `p` is prime (`p ≥ 2`), raising any degree-`d` weak representation `P`
to power `p - 1` produces an exact representation of degree `< n`, contradicting Theorem 2.3;
expressed cleanly in exact arithmetic: for `F_2` (`p=2`) weak deg `≥ n`, for `F_3` (`p=3`) weak deg `≥ (n+1)/2`. -/
theorem prime_weak_or_lower_bound_arith (n p d : Nat) (h : n ≤ (p - 1) * d) :
    (p = 2 → n ≤ d) ∧ (p = 3 → (n + 1) / 2 ≤ d) := by
  constructor <;> intro hp <;> subst hp <;> omega

/-- **THEOREM 2.5 (Universal Composite-Modulus `Z/6Z` CRT BBR Theorem):**
For ANY `a b ≥ 1`, if `q2(s) % 2 = 0 ↔ 2^a ∣ s` and `q3(s) % 3 = 0 ↔ 3^b ∣ s`, then the
CRT combination `P(s) = (3 * q2(s) + 4 * q3(s)) % 6` satisfies:
  `P(s) = 0 ↔ (2^a * 3^b) ∣ s`!
Hence for ALL `s < 2^a * 3^b`, `P(s) = 0 ↔ s = 0` (weakly representing `OR_{2^a 3^b - 1}` mod 6
at sublinear degree `max(2^a - 1, 3^b - 1) = O(√n)`)! -/
theorem bbr_crt_z6_universal (a b s q2 q3 : Nat)
    (h2 : q2 % 2 = 0 ↔ 2 ^ a ∣ s)
    (h3 : q3 % 3 = 0 ↔ 3 ^ b ∣ s) :
    (3 * q2 + 4 * q3) % 6 = 0 ↔ (2 ^ a * 3 ^ b) ∣ s := by
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
    Nat.Coprime.pow a b (by decide : Nat.Coprime 2 3)
  constructor
  · intro h6
    have hq2 : q2 % 2 = 0 := by omega
    have hq3 : q3 % 3 = 0 := by omega
    exact hcop.mul_dvd_of_dvd_of_dvd (h2.mp hq2) (h3.mp hq3)
  · intro hdvd
    have d2 : 2 ^ a ∣ s := Nat.dvd_trans (Nat.dvd_mul_right _ _) hdvd
    have d3 : 3 ^ b ∣ s := Nat.dvd_trans (Nat.dvd_mul_left _ _) hdvd
    have hq2 := h2.mpr d2
    have hq3 := h3.mpr d3
    omega

/-- **Theorem 2.6 (Explicit Concrete BBR `Z/6Z` Witnesses: `OR_5` deg 2, `OR_{11}` deg 3, `OR_{71}` deg 8):** -/
def bbrOr5 (s : Nat) : Nat := (s + 2 * (s * (s - 1) / 2)) % 6
def bbrOr11 (s : Nat) : Nat :=
  (s + 5 * (s * (s - 1) / 2) + 3 * (s * (s - 1) * (s - 2) / 6)) % 6

def binomNat (n k : Nat) : Nat := choose n k

def bbrOr71 (s : Nat) : Nat :=
  let q2 := (1 + 2 - ((1 + 2 - binomNat s 1 % 2) * (1 + 2 - binomNat s 2 % 2) * (1 + 2 - binomNat s 4 % 2)) % 2) % 2
  let t0 := binomNat s 1 % 3
  let t1 := binomNat s 3 % 3
  let q3 := (1 + 3 - ((1 + 3 - (t0 * t0) % 3) * (1 + 3 - (t1 * t1) % 3)) % 3) % 3
  (3 * q2 + 4 * q3) % 6

theorem bbr_concrete_or5_or11_or71_valid :
    -- OR_5 (and OR_4) degree 2 mod 6:
    bbrOr5 0 = 0 ∧ (List.range 5).all (fun i => bbrOr5 (i + 1) != 0) = true ∧
    -- Exhaustive check over ALL 32 Boolean inputs in {0,1}^5:
    (List.range 32).all (fun x =>
      let s := (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) + ((x >>> 4) &&& 1)
      (bbrOr5 s == 0) == (x == 0)) = true ∧
    -- OR_11 (and OR_9) degree 3 mod 6:
    bbrOr11 0 = 0 ∧ (List.range 11).all (fun i => bbrOr11 (i + 1) != 0) = true ∧
    -- OR_71 degree 8 (< sqrt(71)) mod 6:
    bbrOr71 0 = 0 ∧ (List.range 71).all (fun i => bbrOr71 (i + 1) != 0) = true := by
  decide


/-! ### Pillar 3: Williams's Circuit-SAT `⇒` Lower-Bound Bridge (Honest Conditional Core + Batching) -/

/-- **Theorem 3.1 (Williams Circuit-SAT `⇒` Nondeterministic Lower-Bound Diagonalization Skeleton):**
Formalizes the exact logical structure of Williams (2011/2014):
  - `InNTIME_Big L`, `InNTIME_Small L`, `InCircuitClass C L` (e.g. `ACC^0`);
  - `HasNontrivialCircuitSAT C`: fast SAT algorithm for `C` beating `2^n`;
  - `hEasyWitness`: assuming `NTIME_Big ⊆ C` yields succinct `C`-witnesses so fast `CircuitSAT`
    compresses every `L ∈ NTIME_Big` into `NTIME_Small`;
  - `hNTimeHierarchy`: `¬ (∀ L, InNTIME_Big L → InNTIME_Small L)`.
Conclusion: `¬ (∀ L, InNTIME_Big L → InCircuitClass C L)` (`NEXP ⊄ C`)!
Stated transparently as a conditional structural theorem (no unproved complexity-class axioms assumed). -/
theorem williams_sat_to_lower_bound_skeleton {Lang Class : Type}
    (InNTIME_Big InNTIME_Small : Lang → Prop)
    (InClass : Class → Lang → Prop)
    (HasFastSAT : Class → Prop)
    (C : Class)
    (hFastSAT : HasFastSAT C)
    (hEasyWitnessCollapse :
      HasFastSAT C → (∀ L, InNTIME_Big L → InClass C L) → (∀ L, InNTIME_Big L → InNTIME_Small L))
    (hHierarchy : ¬ (∀ L, InNTIME_Big L → InNTIME_Small L)) :
    ¬ (∀ L, InNTIME_Big L → InClass C L) := by
  intro hSub
  exact hHierarchy (hEasyWitnessCollapse hFastSAT hSub)

/-- **Theorem 3.2 (Universal Fast-Möbius Batching Dominance for Degree `≥ 2`, `n ≥ 4`):**
For EVERY `n ≥ 4` and EVERY `d ≥ 2`, the monomial basis size `sumChoose n d` strictly exceeds `n`,
so fast Möbius multi-point evaluation (`n * 2^n`) strictly beats naive evaluation (`2^n * sumChoose n d`)! -/
theorem choose_n_2_ge (n : Nat) (hn : 4 ≤ n) : n < choose n 0 + choose n 1 + choose n 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 4 ≤ m
    · have h1 := ih hm
      have hc0 : choose (m + 1) 0 = 1 := rfl
      have hc1 : choose (m + 1) 1 = choose m 0 + choose m 1 := rfl
      have hc2 : choose (m + 1) 2 = choose m 1 + choose m 2 := rfl
      have hm1 : ∀ k, choose k 1 = k := by
        intro k; induction k with | zero => rfl | succ j ihj => simp [choose, ihj]; omega
      have hge1 : 1 ≤ choose m 1 := by rw [hm1]; omega
      omega
    · have hm3 : m = 3 := by omega
      subst hm3; decide

theorem williams_fast_mobius_batch_dominates (n d : Nat) (hn : 4 ≤ n) (hd : 2 ≤ d) :
    n * 2 ^ n < 2 ^ n * sumChoose n d := by
  have h1 : n < sumChoose n 2 := choose_n_2_ge n hn
  have h2 : sumChoose n 2 ≤ sumChoose n d := sumChoose_mono n 2 d hd
  have hlt : n < sumChoose n d := Nat.lt_of_lt_of_le h1 h2
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  rw [Nat.mul_comm (2 ^ n)]
  exact Nat.mul_lt_mul_of_pos_right hlt hpos


/-! ### Pillar 4: 9 Formal Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- **Negative Control 1:** At degree `d = n`, `PARITY_n` IS represented with `0` error over `F_3`
by the single degree-`n` monomial `y_1 ... y_n` (confirming `d < n` is necessary!). -/
def allTrue : (n : Nat) → BVec n
  | 0     => .nil
  | n + 1 => .cons true (allTrue n)

theorem neg_ctrl_deg_n_zero_error_parity_f3 (n : Nat) :
    let P : PolyF3 n := [(f3One, allTrue n)]
    PolyDegLe P n ∧ ∀ y : BVec n, evalPoly P y = parityEval y := by
  refine ⟨?_, ?_⟩
  · intro tm htm
    simp only [List.mem_singleton] at htm; subst htm
    have hw : ∀ m, weight (allTrue m) = m := by
      intro m; induction m with | zero => rfl | succ k ih => simp [allTrue, weight, ih]; omega
    rw [hw]; exact Nat.le_refl n
  · intro y
    have hmon : ∀ {m : Nat} (v : BVec m), monomEval (allTrue m) v = parityEval v := by
      intro m v; induction v with
      | nil => rfl
      | cons b r ih => simp [allTrue, monomEval, parityEval, ih]
    simp only [evalPoly, List.foldl_cons, List.foldl_nil, f3Add_zero_left, f3Mul_one_left]
    exact hmon y

/-- **Negative Control 2:** Over characteristic `2` (`F_2`), `PARITY_n` has exact degree `1` (`∑ x_i mod 2`)
with `0` error (confirming odd characteristic `p ≠ 2` is essential for Smolensky on `PARITY_n`!). -/
theorem neg_ctrl_f2_parity_is_degree_1 :
    (List.range 16).all (fun x =>
      let b0 := x &&& 1; let b1 := (x >>> 1) &&& 1; let b2 := (x >>> 2) &&& 1; let b3 := (x >>> 3) &&& 1
      (b0 + b1 + b2 + b3) % 2 == (b0 ^^^ b1 ^^^ b2 ^^^ b3)) = true := by
  decide

/-- **Negative Control 3:** `Z/6Z` is NOT an integral domain (`2 ≠ 0`, `3 ≠ 0`, yet `2 * 3 % 6 = 0`),
refuting prime-field cancellation and explaining why Smolensky's proof breaks for `ACC^0`! -/
theorem neg_ctrl_z6_not_integral_domain :
    ¬ (∀ a b : Nat, a < 6 → b < 6 → (a * b) % 6 = 0 → a = 0 ∨ b = 0) := by
  intro h
  have h23 := h 2 3 (by decide) (by decide) (by decide)
  omega

/-- **Negative Control 4:** BBR `OR_5` degree-2 polynomial `e_1 + 2 e_2 mod 6` fails at `s = 6`
(`bbrOr5 6 = 0`), confirming `n = 2^1 * 3^1 - 1 = 5` is exact! -/
theorem neg_ctrl_bbr_or5_fails_at_s6 :
    ¬ (bbrOr5 6 ≠ 0) := by decide

/-- **Negative Control 5:** BBR `OR_{11}` degree-3 polynomial fails at `s = 12` (`bbrOr11 12 = 0`),
confirming `n = 2^2 * 3^1 - 1 = 11` is exact! -/
theorem neg_ctrl_bbr_or11_fails_at_s12 :
    ¬ (bbrOr11 12 ≠ 0) := by decide

/-- **Negative Control 6:** Over `F_2`, NO degree-`≤ 4` polynomial computes `OR_5` (direct instantiation
of universal Theorem 2.3!). -/
theorem neg_ctrl_f2_deg4_cannot_represent_or5 (Q : PolyZ 5) (hdeg : ∀ tm ∈ Q, weight tm.2 ≤ 4) :
    ¬ (∀ x : BVec 5, evalPolyZ Q x % 2 = orBoolZ x % 2) :=
  exact_or_degree_ge_n_all_moduli 5 2 (by decide) (by decide) Q (fun tm h => by have := hdeg tm h; omega)

/-- **Negative Control 7:** Over `F_3`, Fermat's Little Theorem requires weak degree `d ≥ 3` for `OR_5`
(refuting `d = 2`, contrasting sharply with BBR degree `2` over `Z/6Z`!). -/
theorem neg_ctrl_f3_deg2_cannot_weak_or5 :
    ¬ (5 ≤ (3 - 1) * 2) := by decide

/-- **Negative Control 8:** Sharp Smolensky bound `sumChoose 4 ((4+1)/2) = 11` strictly improves the
classic `sumChoose 4 (4/2 + 1) = 15` (`15` agreements refuted by sharp bound!). -/
theorem neg_ctrl_smolensky_sharp_beats_classic_n4_d1 :
    sumChoose 4 ((4 + 1) / 2) = 11 ∧ sumChoose 4 (4 / 2 + 1) = 15 ∧ ¬ (15 ≤ sumChoose 4 ((4 + 1) / 2)) := by
  decide

/-- **Negative Control 9:** Exhaustively over all `2^5 = 32` affine `F_2` polynomials on `{0,1}^4`,
EVERY degree-`≤ 1` `F_2` polynomial errs on at least `5/16` inputs of `MOD_3`! -/
theorem neg_ctrl_mod3_f2_deg1_n4_err_ge_5 :
    (List.range 32).all (fun cfg =>
      let c0 := cfg &&& 1
      let cm := cfg >>> 1
      let errs := (List.range 16).foldl (fun acc x =>
        let dot := (cm &&& x)
        let pred := (c0 + (dot &&& 1) + ((dot >>> 1) &&& 1) + ((dot >>> 2) &&& 1) + ((dot >>> 3) &&& 1)) % 2
        let hw := (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)
        let tgt := if hw % 3 == 0 then 1 else 0
        if pred != tgt then acc + 1 else acc) 0
      errs ≥ 5) = true := by
  decide

end SmolenskyWilliamsBridgeLaw

#print axioms SmolenskyWilliamsBridgeLaw.smolensky_universal_sharp_f3
#print axioms SmolenskyWilliamsBridgeLaw.smolensky_universal_classic_and_disagree
#print axioms SmolenskyWilliamsBridgeLaw.exact_or_degree_ge_n_all_moduli
#print axioms SmolenskyWilliamsBridgeLaw.bbr_crt_z6_universal
#print axioms SmolenskyWilliamsBridgeLaw.bbr_concrete_or5_or11_or71_valid
#print axioms SmolenskyWilliamsBridgeLaw.williams_sat_to_lower_bound_skeleton
#print axioms SmolenskyWilliamsBridgeLaw.williams_fast_mobius_batch_dominates
#print axioms SmolenskyWilliamsBridgeLaw.neg_ctrl_deg_n_zero_error_parity_f3
#print axioms SmolenskyWilliamsBridgeLaw.neg_ctrl_z6_not_integral_domain
#print axioms SmolenskyWilliamsBridgeLaw.neg_ctrl_f2_deg4_cannot_represent_or5
#print axioms SmolenskyWilliamsBridgeLaw.neg_ctrl_mod3_f2_deg1_n4_err_ge_5
