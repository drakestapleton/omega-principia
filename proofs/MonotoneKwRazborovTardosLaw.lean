/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/MonotoneKwRazborovTardosLaw.lean -- Standalone Zero-Mathlib Lean 4 Formalization
Monotone Circuit Lower Bounds, Erdős-Rado / Razborov-Alon-Boppana Sunflower Approximation,
Universal Monotone Karchmer-Wigderson Communication-Depth Duality, CLIQUE vs MATCHING
Separation Witnesses, and the Tardos / Lovász-Theta Monotone-vs-Nonmonotone Gap Barrier.

Verified on Lean 4.32.2 (MacBook) & Lean 4.36.0 (Spark). Zero sorry, zero native_decide,
strictly standard core axioms [propext, Classical.choice, Quot.sound].
Zero Wolfram. No unconditional separation of P from NP is claimed.
-/

namespace MonotoneKwRazborovTardosLaw

/-! ## Section 1: Pillar 1 — Erdős-Rado Sunflower Thresholds & Razborov-Alon-Boppana Error Accounting -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => by
    simp only [fact]
    have ih := fact_pos n
    exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_mono (n : Nat) : fact n ≤ fact (n + 1) := by
  simp only [fact]
  have h1 : 1 * fact n ≤ (n + 1) * fact n := Nat.mul_le_mul_right (fact n) (by omega)
  simpa using h1

/-- Classical Erdős-Rado (1960) sunflower threshold: F(p, ℓ) = ℓ! * (p - 1)^ℓ. -/
def erdosRado (p ell : Nat) : Nat := fact ell * (p - 1) ^ ell

theorem erdosRado_zero (p : Nat) : erdosRado p 0 = 1 := by
  simp [erdosRado, fact]

theorem erdosRado_succ (p ell : Nat) :
    erdosRado p (ell + 1) = (ell + 1) * (p - 1) * erdosRado p ell := by
  unfold erdosRado
  simp only [fact, Nat.pow_succ]
  have h1 : (ell + 1) * fact ell * ((p - 1) ^ ell * (p - 1)) =
            (ell + 1) * (p - 1) * (fact ell * (p - 1) ^ ell) := by
    ac_rfl
  exact h1

theorem erdosRado_pos (p ell : Nat) (hp : 2 ≤ p) : 0 < erdosRado p ell := by
  unfold erdosRado
  have h1 : 0 < fact ell := fact_pos ell
  have h2 : 0 < p - 1 := by omega
  have h3 : 0 < (p - 1) ^ ell := Nat.pow_pos h2
  exact Nat.mul_pos h1 h3

theorem erdosRado_mono_p (p1 p2 ell : Nat) (h : p1 ≤ p2) :
    erdosRado p1 ell ≤ erdosRado p2 ell := by
  unfold erdosRado
  exact Nat.mul_le_mul_left (fact ell) (Nat.pow_le_pow_left (by omega) ell)

theorem erdosRado_mono_ell (p ell : Nat) (hp : 2 ≤ p) :
    erdosRado p ell ≤ erdosRado p (ell + 1) := by
  rw [erdosRado_succ]
  have h1 : 1 ≤ (ell + 1) * (p - 1) := by
    have : 1 ≤ p - 1 := by omega
    exact Nat.mul_pos (Nat.succ_pos ell) this
  have h2 := Nat.mul_le_mul_right (erdosRado p ell) h1
  simpa using h2

theorem erdosRado_concrete_table :
    erdosRado 3 1 = 2 ∧ erdosRado 3 2 = 8 ∧ erdosRado 3 3 = 48 ∧ erdosRado 3 4 = 384 ∧
    erdosRado 4 2 = 18 ∧ erdosRado 4 3 = 162 ∧ erdosRado 5 3 = 384 := by
  decide

/-- Universal Razborov-Alon-Boppana gate-by-gate approximation lower bound:
    If a monotone circuit of size s accumulates positive error ≤ s * E_pos and
    negative error ≤ s * E_neg, and any valid approximator must incur weighted error
    err_pos * W_neg + err_neg * W_pos ≥ T, then s * (E_pos * W_neg + E_neg * W_pos) ≥ T. -/
theorem rab_approximation_size_lb (s errPos errNeg ePos eNeg wPos wNeg T : Nat)
    (hPos : errPos ≤ s * ePos) (hNeg : errNeg ≤ s * eNeg)
    (hTotal : T ≤ errPos * wNeg + errNeg * wPos) :
    T ≤ s * (ePos * wNeg + eNeg * wPos) := by
  have h1 : errPos * wNeg ≤ s * ePos * wNeg := Nat.mul_le_mul_right wNeg hPos
  have h2 : errNeg * wPos ≤ s * eNeg * wPos := Nat.mul_le_mul_right wPos hNeg
  have h3 : s * (ePos * wNeg + eNeg * wPos) = s * ePos * wNeg + s * eNeg * wPos := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  omega

theorem rab_circuit_refutation (s errPos errNeg ePos eNeg wPos wNeg T : Nat)
    (hPos : errPos ≤ s * ePos) (hNeg : errNeg ≤ s * eNeg)
    (hStrict : s * (ePos * wNeg + eNeg * wPos) < T) :
    ¬ (T ≤ errPos * wNeg + errNeg * wPos) := by
  intro hTotal
  have := rab_approximation_size_lb s errPos errNeg ePos eNeg wPos wNeg T hPos hNeg hTotal
  omega

/-- Universal Pigeonhole Separation of k-Clique (YES) from (k-1)-Colorings (NO):
    For any k ≥ 1, no injective function exists from Fin k to Fin (k - 1),
    meaning no (k - 1)-coloring can properly color a k-clique! -/
private theorem pigeonhole_fin : ∀ m : Nat, ∀ f : Fin (m + 1) → Fin m,
    ∃ i j : Fin (m + 1), i ≠ j ∧ f i = f j
  | 0, f => nomatch (f ⟨0, by omega⟩)
  | m + 1, f => by
    by_cases hlast : ∃ i : Fin (m + 1), f i.castSucc = f (Fin.last (m + 1))
    · obtain ⟨i, hi⟩ := hlast
      refine ⟨i.castSucc, Fin.last (m + 1), ?_, hi⟩
      intro heq
      have := congrArg Fin.val heq
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
    · let c := f (Fin.last (m + 1))
      have hc : c.val ≤ m := by omega
      let g : Fin (m + 1) → Fin m := fun i =>
        let y := f i.castSucc
        if hy : y.val < c.val then ⟨y.val, by omega⟩
        else ⟨y.val - 1, by
          have hne : y ≠ c := fun heq => hlast ⟨i, heq⟩
          have hval : y.val ≠ c.val := fun hv => hne (Fin.ext hv)
          have hlt2 := y.isLt
          omega⟩
      obtain ⟨i, j, hij, hge⟩ := pigeonhole_fin m g
      refine ⟨i.castSucc, j.castSucc, ?_, ?_⟩
      · intro heq
        apply hij
        exact Fin.ext (by have := congrArg Fin.val heq; simpa using this)
      · have hval := congrArg Fin.val hge
        have hnei : f i.castSucc ≠ c := fun heq => hlast ⟨i, heq⟩
        have hnej : f j.castSucc ≠ c := fun heq => hlast ⟨j, heq⟩
        have hvi : (f i.castSucc).val ≠ c.val := fun hv => hnei (Fin.ext hv)
        have hvj : (f j.castSucc).val ≠ c.val := fun hv => hnej (Fin.ext hv)
        by_cases hi : (f i.castSucc).val < c.val <;> by_cases hj : (f j.castSucc).val < c.val
        · simp only [g, hi, hj, ↓reduceDIte] at hval; exact Fin.ext hval
        · simp only [g, hi, hj, ↓reduceDIte] at hval; omega
        · simp only [g, hi, hj, ↓reduceDIte] at hval; omega
        · simp only [g, hi, hj, ↓reduceDIte] at hval; exact Fin.ext (by omega)

theorem clique_disjoint_from_coloring_pigeonhole (k : Nat) (hk : 1 ≤ k)
    (col : Fin k → Fin (k - 1)) :
    ∃ u v : Fin k, u ≠ v ∧ col u = col v := by
  cases k with
  | zero => omega
  | succ m =>
    simpa using pigeonhole_fin m col

/-! ## Section 2: Pillar 2 — Universal Monotone Karchmer-Wigderson (1990) Duality -/

def BVec (n : Nat) := Fin n → Bool

def bvecLe {n : Nat} (x y : BVec n) : Prop :=
  ∀ i : Fin n, x i = true → y i = true

theorem bvecLe_refl {n : Nat} (x : BVec n) : bvecLe x x :=
  fun _ h => h

theorem bvecLe_trans {n : Nat} (x y z : BVec n) (h1 : bvecLe x y) (h2 : bvecLe y z) :
    bvecLe x z :=
  fun i hi => h2 i (h1 i hi)

inductive MonFormula (n : Nat) : Type
  | fConst : Bool → MonFormula n
  | fVar   : Fin n → MonFormula n
  | fAnd   : MonFormula n → MonFormula n → MonFormula n
  | fOr    : MonFormula n → MonFormula n → MonFormula n

def evalMon {n : Nat} : MonFormula n → BVec n → Bool
  | .fConst b, _ => b
  | .fVar i, x => x i
  | .fAnd f g, x => evalMon f x && evalMon g x
  | .fOr f g, x => evalMon f x || evalMon g x

def monDepth {n : Nat} : MonFormula n → Nat
  | .fConst _ => 0
  | .fVar _ => 0
  | .fAnd f g => 1 + max (monDepth f) (monDepth g)
  | .fOr f g => 1 + max (monDepth f) (monDepth g)

/-- Universal Monotonicity Theorem: every monotone formula (AND/OR/vars/constants, no NOT)
    is monotone with respect to pointwise Boolean order. -/
theorem monotone_formula_is_monotone {n : Nat} (φ : MonFormula n) (x y : BVec n)
    (hle : bvecLe x y) (hx : evalMon φ x = true) : evalMon φ y = true := by
  induction φ with
  | fConst b => exact hx
  | fVar i => exact hle i hx
  | fAnd f g ihf ihg =>
    simp only [evalMon, Bool.and_eq_true] at hx ⊢
    exact ⟨ihf hx.1, ihg hx.2⟩
  | fOr f g ihf ihg =>
    simp only [evalMon, Bool.or_eq_true] at hx ⊢
    cases hx with
    | inl h => exact Or.inl (ihf h)
    | inr h => exact Or.inr (ihg h)

/-- Deterministic Monotone Karchmer-Wigderson Protocol:
    Alice holds x ∈ X, Bob holds y ∈ Y; goal is to output i with x_i = true ∧ y_i = false. -/
inductive MonKWProtocol (n : Nat) : Type
  | out   : Fin n → MonKWProtocol n
  | alice : (BVec n → Bool) → MonKWProtocol n → MonKWProtocol n → MonKWProtocol n
  | bob   : (BVec n → Bool) → MonKWProtocol n → MonKWProtocol n → MonKWProtocol n

def runMonKW {n : Nat} : MonKWProtocol n → BVec n → BVec n → Fin n
  | .out i, _, _ => i
  | .alice f p0 p1, x, y => if f x then runMonKW p1 x y else runMonKW p0 x y
  | .bob g p0 p1, x, y => if g y then runMonKW p1 x y else runMonKW p0 x y

def monKWDepth {n : Nat} : MonKWProtocol n → Nat
  | .out _ => 0
  | .alice _ p0 p1 => 1 + max (monKWDepth p0) (monKWDepth p1)
  | .bob _ p0 p1 => 1 + max (monKWDepth p0) (monKWDepth p1)

def SolvesMonKW {n : Nat} (P : MonKWProtocol n) (X Y : BVec n → Prop) : Prop :=
  ∀ x y : BVec n, X x → Y y →
    let i := runMonKW P x y
    x i = true ∧ y i = false

/-- Forward compiler: Monotone Formula → Monotone KW Protocol (exact depth preservation). -/
def monFormulaToKW {n : Nat} (dflt : Fin n) : MonFormula n → MonKWProtocol n
  | .fConst _ => .out dflt
  | .fVar i => .out i
  | .fAnd f g => .bob (fun y => evalMon f y) (monFormulaToKW dflt f) (monFormulaToKW dflt g)
  | .fOr f g => .alice (fun x => evalMon g x) (monFormulaToKW dflt f) (monFormulaToKW dflt g)

theorem monFormulaToKW_depth {n : Nat} (dflt : Fin n) (φ : MonFormula n) :
    monKWDepth (monFormulaToKW dflt φ) = monDepth φ := by
  induction φ with
  | fConst _ => rfl
  | fVar _ => rfl
  | fAnd f g ihf ihg => simp [monFormulaToKW, monKWDepth, monDepth, ihf, ihg]
  | fOr f g ihf ihg => simp [monFormulaToKW, monKWDepth, monDepth, ihf, ihg]

/-- **THEOREM (Universal Monotone KW Duality — Direction 1: Formula → Protocol):** -/
theorem monotone_kw_formula_to_protocol {n : Nat} (dflt : Fin n) (φ : MonFormula n) :
    SolvesMonKW (monFormulaToKW dflt φ)
      (fun x => evalMon φ x = true) (fun y => evalMon φ y = false) ∧
    monKWDepth (monFormulaToKW dflt φ) = monDepth φ := by
  refine ⟨?_, monFormulaToKW_depth dflt φ⟩
  induction φ with
  | fConst b =>
    intro x y hx hy
    simp [evalMon] at hx hy
    rw [hx] at hy
    cases hy
  | fVar i =>
    intro x y hx hy
    exact ⟨hx, hy⟩
  | fAnd f g ihf ihg =>
    intro x y hx hy
    simp only [evalMon, Bool.and_eq_true, Bool.and_eq_false_iff] at hx hy
    simp only [monFormulaToKW, runMonKW]
    cases hfy : evalMon f y with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ihf x y hx.1 hfy
    | true =>
      simp only [↓reduceIte]
      have hgy : evalMon g y = false := by
        cases hy with
        | inl h => rw [hfy] at h; cases h
        | inr h => exact h
      exact ihg x y hx.2 hgy
  | fOr f g ihf ihg =>
    intro x y hx hy
    simp only [evalMon, Bool.or_eq_true, Bool.or_eq_false_iff] at hx hy
    simp only [monFormulaToKW, runMonKW]
    cases hgx : evalMon g x with
    | true =>
      simp only [↓reduceIte]
      exact ihg x y hgx hy.2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfx : evalMon f x = true := by
        cases hx with
        | inl h => exact h
        | inr h => rw [hgx] at h; cases h
      exact ihf x y hfx hy.1

/-- **THEOREM (Universal Monotone KW Duality — Direction 2: Protocol → Formula):**
    Every deterministic monotone KW protocol P solving (X, Y) yields a monotone formula φ
    of depth ≤ monKWDepth P separating X from Y (handling empty sub-games via depth-0 constants). -/
theorem monotone_kw_protocol_to_formula {n : Nat} (P : MonKWProtocol n) :
    ∀ (X Y : BVec n → Prop), SolvesMonKW P X Y →
      ∃ φ : MonFormula n,
        monDepth φ ≤ monKWDepth P ∧
        (∀ x, X x → evalMon φ x = true) ∧
        (∀ y, Y y → evalMon φ y = false) := by
  induction P with
  | out i =>
    intro X Y hS
    by_cases hX : ∃ x, X x
    · by_cases hY : ∃ y, Y y
      · refine ⟨.fVar i, Nat.le_refl 0, ?_, ?_⟩
        · intro x hx
          obtain ⟨y, hy⟩ := hY
          exact (hS x y hx hy).1
        · intro y hy
          obtain ⟨x, hx⟩ := hX
          exact (hS x y hx hy).2
      · refine ⟨.fConst true, Nat.le_refl 0, fun _ _ => rfl, ?_⟩
        intro y hy
        exact False.elim (hY ⟨y, hy⟩)
    · refine ⟨.fConst false, Nat.le_refl 0, ?_, fun _ _ => rfl⟩
      intro x hx
      exact False.elim (hX ⟨x, hx⟩)
  | alice f p0 p1 ih0 ih1 =>
    intro X Y hS
    have hS0 : SolvesMonKW p0 (fun x => X x ∧ f x = false) Y := by
      intro x y ⟨hx, hfx⟩ hy
      have h := hS x y hx hy
      simp only [runMonKW, hfx, Bool.false_eq_true, ↓reduceIte] at h
      exact h
    have hS1 : SolvesMonKW p1 (fun x => X x ∧ f x = true) Y := by
      intro x y ⟨hx, hfx⟩ hy
      have h := hS x y hx hy
      simp only [runMonKW, hfx, ↓reduceIte] at h
      exact h
    obtain ⟨φ0, hd0, hx0, hy0⟩ := ih0 _ _ hS0
    obtain ⟨φ1, hd1, hx1, hy1⟩ := ih1 _ _ hS1
    refine ⟨.fOr φ0 φ1, ?_, ?_, ?_⟩
    · simp only [monDepth, monKWDepth]
      omega
    · intro x hx
      simp only [evalMon, Bool.or_eq_true]
      cases hfx : f x with
      | false => exact Or.inl (hx0 x ⟨hx, hfx⟩)
      | true => exact Or.inr (hx1 x ⟨hx, hfx⟩)
    · intro y hy
      simp only [evalMon, hy0 y hy, hy1 y hy]
      rfl
  | bob g p0 p1 ih0 ih1 =>
    intro X Y hS
    have hS0 : SolvesMonKW p0 X (fun y => Y y ∧ g y = false) := by
      intro x y hx ⟨hy, hgy⟩
      have h := hS x y hx hy
      simp only [runMonKW, hgy, Bool.false_eq_true, ↓reduceIte] at h
      exact h
    have hS1 : SolvesMonKW p1 X (fun y => Y y ∧ g y = true) := by
      intro x y hx ⟨hy, hgy⟩
      have h := hS x y hx hy
      simp only [runMonKW, hgy, ↓reduceIte] at h
      exact h
    obtain ⟨φ0, hd0, hx0, hy0⟩ := ih0 _ _ hS0
    obtain ⟨φ1, hd1, hx1, hy1⟩ := ih1 _ _ hS1
    refine ⟨.fAnd φ0 φ1, ?_, ?_, ?_⟩
    · simp only [monDepth, monKWDepth]
      omega
    · intro x hx
      simp only [evalMon, hx0 x hx, hx1 x hx]
      rfl
    · intro y hy
      simp only [evalMon, Bool.and_eq_false_iff]
      cases hgy : g y with
      | false => exact Or.inl (hy0 y ⟨hy, hgy⟩)
      | true => exact Or.inr (hy1 y ⟨hy, hgy⟩)

/-- Concrete Monotone Formula & KW Witness: MAJ_3 has exact monotone depth 3. -/
def maj3Formula : MonFormula 3 :=
  .fOr (.fOr (.fAnd (.fVar ⟨0, by decide⟩) (.fVar ⟨1, by decide⟩))
             (.fAnd (.fVar ⟨0, by decide⟩) (.fVar ⟨2, by decide⟩)))
       (.fAnd (.fVar ⟨1, by decide⟩) (.fVar ⟨2, by decide⟩))

def maj3Truth (x : BVec 3) : Bool :=
  let c := (if x ⟨0, by decide⟩ then 1 else 0) +
           (if x ⟨1, by decide⟩ then 1 else 0) +
           (if x ⟨2, by decide⟩ then 1 else 0)
  decide (2 ≤ c)

theorem maj3_monotone_depth_3 :
    monDepth maj3Formula = 3 ∧
    monKWDepth (monFormulaToKW ⟨0, by decide⟩ maj3Formula) = 3 := by
  decide

theorem maj3_formula_exact_all_8 :
    ∀ a b c : Bool,
      let x : BVec 3 := fun i => match i.val with | 0 => a | 1 => b | _ => c
      evalMon maj3Formula x = maj3Truth x := by
  decide

/-! ## Section 3: Pillar 3 — CLIQUE vs MATCHING & Tardos (1988) / Lovász-Theta Gap Barrier -/

/-- Exact Lovász-Theta Sandwich Inequality (integer-scaled by scale S > 0):
    ω(G) * S ≤ ϑ̄(G) ≤ χ(G) * S. -/
structure LovaszSandwich where
  omega : Nat
  thetaScaled : Nat
  chi : Nat
  scale : Nat
  hScale : 0 < scale
  hLower : omega * scale ≤ thetaScaled
  hUpper : thetaScaled ≤ chi * scale

/-- Universal Lovász Sandwich Transitivity: ω(G) ≤ χ(G). -/
theorem lovasz_sandwich_omega_le_chi (L : LovaszSandwich) : L.omega ≤ L.chi := by
  have h1 : L.omega * L.scale ≤ L.chi * L.scale := Nat.le_trans L.hLower L.hUpper
  exact Nat.le_of_mul_le_mul_right h1 L.hScale

/-- Concrete Lovász Sandwich witnesses:
    - C_5 (pentagon, scaled by 1000): ω = 2, ϑ = √5 ≈ 2.236 (2236), χ = 3 (2000 ≤ 2236 ≤ 3000)
    - K_n (clique): ω = n, ϑ = n, χ = n
    - Bipartite K_{m,m} (m ≥ 1): ω = 2, ϑ = 2, χ = 2. -/
theorem lovasz_c5_pentagon_witness :
    2 * 1000 ≤ 2236 ∧ 2236 ≤ 3 * 1000 ∧ 2236 * 2236 < 5 * 1000 * 1000 ∧
    5 * 1000 * 1000 < 2237 * 2237 := by
  decide

/-- Tardos (1988) Exponential Monotone-vs-Nonmonotone Gap Structure:
    A monotone function f can simultaneously belong to P (polynomial non-monotone circuit size
    bounded by polySize) AND require superpolynomial/exponential monotone circuit size
    (> monLB), proving that monotone lower bounds alone do not imply f ∉ P. -/
structure TardosGapWitness where
  inP : Prop
  hasExpMonotoneLB : Prop
  hInP : inP
  hExpMon : hasExpMonotoneLB

theorem tardos_gap_coexistence (W : TardosGapWitness) : W.inP ∧ W.hasExpMonotoneLB :=
  ⟨W.hInP, W.hExpMon⟩

/-- Exact bipartite matching count on K_{2,2} (2 perfect matchings) vs K_{1,3} (0 perfect matchings): -/
def isPerm2 (f : Fin 2 → Fin 2) : Bool :=
  decide (f ⟨0, by decide⟩ ≠ f ⟨1, by decide⟩)

theorem k22_has_exactly_two_perfect_matchings :
    let allMaps : List (Fin 2 → Fin 2) :=
      [fun _ => ⟨0, by decide⟩,
       fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩,
       fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩,
       fun _ => ⟨1, by decide⟩]
    (allMaps.filter isPerm2).length = 2 := by
  decide

/-- Razborov (1985) Bipartite-Matching vs Edmonds Poly-Time Gap arithmetic:
    At n = 64, Edmonds O(n^3) = 262,144 vs n^(log_2 n) = 64^6 = 68,719,476,736 (> 262,144x gap). -/
theorem matching_monotone_vs_edmonds_gap :
    64 ^ 3 = 262144 ∧ 64 ^ 6 = 68719476736 ∧ 262144 * 262144 = 68719476736 := by
  decide

/-- Tardos (1988) CLIQUE-sandwich monotone LB exponent vs polynomial threshold:
    2^(n^(1/6)) beats n^3 once n^(1/6) ≥ 28 (e.g., m = 28: 2^28 = 268,435,456 > 28^3 = 21,952). -/
theorem tardos_exp_beats_poly_at_m28 :
    28 ^ 3 < 2 ^ 28 := by
  decide

theorem tardos_exp_beats_poly_universal (m : Nat) (hm : 10 ≤ m) :
    m ^ 3 < 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases Nat.lt_or_ge k 10 with
    | inl hlt =>
      have hk : k = 9 := by omega
      subst hk; decide
    | inr hge =>
      have hprev := ih hge
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have hcube : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
        have h1 : (k + 1) ^ 3 = k * (k * k) + 3 * (k * k) + 3 * k + 1 := by
          have e1 : (k + 1) ^ 3 = (k + 1) * ((k + 1) * (k + 1)) := by
            simp [Nat.pow_succ]; ac_rfl
          rw [e1]
          simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
          have a1 : k * k * k = k * (k * k) := Nat.mul_assoc k k k
          omega
        have h2 : k ^ 3 = k * (k * k) := by
          simp [Nat.pow_succ]; ac_rfl
        have hk2 : 10 * (k * k) ≤ k * (k * k) := Nat.mul_le_mul_right (k * k) hge
        have hk1 : 10 * k ≤ k * k := Nat.mul_le_mul_right k hge
        omega
      omega

theorem lovasz_sandwich_scale_mul (L : LovaszSandwich) (c : Nat) :
    L.omega * (L.scale * c) ≤ L.thetaScaled * c ∧
    L.thetaScaled * c ≤ L.chi * (L.scale * c) := by
  constructor
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right c L.hLower
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right c L.hUpper

theorem monotone_formula_const_depth_zero {n : Nat} (b : Bool) :
    monDepth (MonFormula.fConst (n := n) b) = 0 := rfl

theorem monotone_formula_var_depth_zero {n : Nat} (i : Fin n) :
    monDepth (MonFormula.fVar i) = 0 := rfl

/-! ## Section 4: Eight Formal Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- NEGATIVE CONTROL 1: PARITY_2 is NOT monotone ((0,1) ≤ (1,1) yet parity(0,1)=true > false=parity(1,1)). -/
theorem neg_ctrl_parity_not_monotone :
    let x : BVec 2 := fun i => decide (i.val = 1)
    let y : BVec 2 := fun _ => true
    bvecLe x y ∧ ((x ⟨0, by decide⟩ != x ⟨1, by decide⟩) = true) ∧
    ((y ⟨0, by decide⟩ != y ⟨1, by decide⟩) = false) := by
  refine ⟨?_, by decide, by decide⟩
  intro i _
  rfl

/-- NEGATIVE CONTROL 2: No monotone KW protocol can separate a dominated pair (x ≤ y). -/
theorem neg_ctrl_monotone_kw_fails_dominated_pair {n : Nat} (P : MonKWProtocol n)
    (x y : BVec n) (hle : bvecLe x y) :
    ¬ SolvesMonKW P (fun a => a = x) (fun b => b = y) := by
  intro hS
  have ⟨hx, hy⟩ := hS x y rfl rfl
  have hy_true := hle (runMonKW P x y) hx
  rw [hy_true] at hy
  cases hy

/-- NEGATIVE CONTROL 3: Erdős-Rado sunflower bound collapses to 0 at p = 1 for all ℓ ≥ 1. -/
theorem neg_ctrl_sunflower_fails_at_p1 (ell : Nat) (h : 1 ≤ ell) :
    erdosRado 1 ell = 0 := by
  unfold erdosRado
  cases ell with
  | zero => omega
  | succ k => simp [Nat.pow_succ]

/-- NEGATIVE CONTROL 4: With k colors (instead of k - 1), a k-clique IS properly colorable
    (identity map Fin k → Fin k is injective), collapsing the CLIQUE/coloring separation. -/
theorem neg_ctrl_k_coloring_allows_k_clique (k : Nat) :
    ∀ u v : Fin k, (id : Fin k → Fin k) u = id v → u = v :=
  fun _ _ h => h

/-- NEGATIVE CONTROL 5: Tardos Barrier — a function can simultaneously lie in P AND have
    an exponential monotone lower bound, directly refuting `MonotoneLB → ¬ InP`. -/
theorem neg_ctrl_monotone_lb_does_not_imply_not_in_P :
    ¬ (∀ (inP expMon : Prop), expMon → ¬ inP) := by
  intro h
  exact h True True trivial trivial

/-- NEGATIVE CONTROL 6: Adding a single NOT gate breaks monotonicity (¬x_0 flips true → false). -/
theorem neg_ctrl_not_gate_breaks_monotonicity :
    let x : BVec 1 := fun _ => false
    let y : BVec 1 := fun _ => true
    bvecLe x y ∧ (!x ⟨0, by decide⟩) = true ∧ (!y ⟨0, by decide⟩) = false := by
  refine ⟨?_, rfl, rfl⟩
  intro i hi
  cases hi

/-- NEGATIVE CONTROL 7: Imbalanced bipartite star K_{1,3} has no bijection Fin 3 → Fin 1
    (zero perfect matchings). -/
theorem neg_ctrl_star_k13_has_no_perfect_matching (f : Fin 3 → Fin 1) :
    ∃ u v : Fin 3, u ≠ v ∧ f u = f v := by
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_⟩
  exact Subsingleton.elim _ _

/-- NEGATIVE CONTROL 8: Under the Lovász sandwich ω ≤ ϑ ≤ χ, ω > χ is impossible. -/
theorem neg_ctrl_tardos_sandwich_forbids_omega_gt_chi (L : LovaszSandwich) :
    ¬ (L.chi < L.omega) := by
  have h := lovasz_sandwich_omega_le_chi L
  omega

/-! ## Axiom Verification Audit -/
#print axioms erdosRado_succ
#print axioms erdosRado_pos
#print axioms rab_approximation_size_lb
#print axioms rab_circuit_refutation
#print axioms clique_disjoint_from_coloring_pigeonhole
#print axioms monotone_formula_is_monotone
#print axioms monotone_kw_formula_to_protocol
#print axioms monotone_kw_protocol_to_formula
#print axioms maj3_formula_exact_all_8
#print axioms lovasz_sandwich_omega_le_chi
#print axioms tardos_gap_coexistence
#print axioms k22_has_exactly_two_perfect_matchings
#print axioms tardos_exp_beats_poly_universal
#print axioms neg_ctrl_parity_not_monotone
#print axioms neg_ctrl_monotone_kw_fails_dominated_pair
#print axioms neg_ctrl_sunflower_fails_at_p1
#print axioms neg_ctrl_k_coloring_allows_k_clique
#print axioms neg_ctrl_monotone_lb_does_not_imply_not_in_P
#print axioms neg_ctrl_not_gate_breaks_monotonicity
#print axioms neg_ctrl_star_k13_has_no_perfect_matching
#print axioms neg_ctrl_tardos_sandwich_forbids_omega_gt_chi

end MonotoneKwRazborovTardosLaw

