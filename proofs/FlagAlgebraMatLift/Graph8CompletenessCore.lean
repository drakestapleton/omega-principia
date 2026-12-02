/-
  Graph8CompletenessCore.lean
  Zero-Mathlib, Zero-sorry, Zero-native_decide, Standard-Axioms-Only Lean 4.36.0
  Inductive Canonicalization Completeness Engine for All 2^28 8-Vertex Graphs -> 6,178 Classes.

  Proves unconditionally:
    1. `edgeBit n a b`: exact bit index matching flag8_build.om: `(n*(n-1)/2 - 1) - (b*(b-1)/2 + a)`.
    2. `graphOfMask n m`: constructs `TwoColoring n` from `m : Nat`.
    3. `checkPermPacked_sound`: pure bitwise bijection + edge-preservation checker implies `IsoN n`.
    4. `level_complete`: lifts completeness from order `n` to order `n + 1` via verified witness array.
    5. `level8_complete_colorSwap`: lifts completeness from order `7` (`1,044` reps) to the
       `6,178` color-swap classes on order `8`!
-/
import FlagAlgebraCore
import FlagAlgebraBridge
import FlagAlgebraLifting

namespace FlagAlgebra

/-! ### 0. O(log N) Balanced Binary Tree (`NatTree`) for Fast Kernel Lookup (Zero maxRecDepth!) -/

inductive NatTree where
  | leaf (v : Nat) : NatTree
  | node (l r : NatTree) : NatTree

def NatTree.get : NatTree → Nat → Nat → Nat
  | .leaf v, _, _ => v
  | .node l r, bit, idx =>
    match Nat.beq (Nat.land idx bit) 0 with
    | true => l.get (Nat.shiftRight bit 1) idx
    | false => r.get (Nat.shiftRight bit 1) idx

/-! ### 1. Triangular Index Lemmas & Bitmask Representation of `TwoColoring n` -/

theorem tri_succ (n : Nat) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  have heq : (n + 1) * n = n * (n - 1) + 2 * n := by
    cases n with
    | zero => rfl
    | succ n' =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
  rw [heq, Nat.add_mul_div_left _ _ (by omega)]

theorem tri_mono (a b : Nat) (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem tri_bound (n a b : Nat) (hab : a < b) (hbn : b < n) :
    b * (b - 1) / 2 + a < n * (n - 1) / 2 := by
  cases n with
  | zero => omega
  | succ n' =>
    simp only [Nat.add_sub_cancel]
    rw [tri_succ n']
    have hb_le : b ≤ n' := by omega
    have h1 := tri_mono b n' hb_le
    omega

/-- Exact edge bit index matching flag8_build.om for `0 ≤ a < b < n`. -/
@[inline] def edgeBit (n a b : Nat) : Nat :=
  (n * (n - 1) / 2 - 1) - (b * (b - 1) / 2 + a)

/-- Construct an `n`-vertex 2-edge-coloring from its integer bitmask `m`. -/
def graphOfMask (n m : Nat) : TwoColoring n where
  adj u v :=
    if u.val < v.val then m.testBit (edgeBit n u.val v.val)
    else if v.val < u.val then m.testBit (edgeBit n v.val u.val)
    else false
  symm u v := by
    by_cases h1 : u.val < v.val
    · have h2 : ¬(v.val < u.val) := by omega
      simp [h1, h2]
    · by_cases h2 : v.val < u.val
      · simp [h1, h2]
      · simp [h1, h2]
  irrefl u := by simp

/-- Graph isomorphism on `TwoColoring n` for arbitrary `n`. -/
def IsoN (n : Nat) (H1 H2 : TwoColoring n) : Prop :=
  ∃ (p pinv : Fin n → Fin n),
    (∀ i, pinv (p i) = i) ∧ (∀ i, p (pinv i) = i) ∧
    (∀ i j, H1.adj i j = H2.adj (p i) (p j))

theorem isoN_8_iff_iso8 (H1 H2 : TwoColoring 8) : IsoN 8 H1 H2 ↔ Iso8 H1 H2 := Iff.rfl

theorem isoN_refl (n : Nat) (H : TwoColoring n) : IsoN n H H :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem isoN_symm (n : Nat) {H1 H2 : TwoColoring n} (h : IsoN n H1 H2) : IsoN n H2 H1 := by
  rcases h with ⟨p, pinv, hli, hri, hadj⟩
  refine ⟨pinv, p, hri, hli, fun i j => ?_⟩
  have := hadj (pinv i) (pinv j)
  rw [hri, hri] at this
  exact this.symm

theorem isoN_trans (n : Nat) {H1 H2 H3 : TwoColoring n}
    (h12 : IsoN n H1 H2) (h23 : IsoN n H2 H3) : IsoN n H1 H3 := by
  rcases h12 with ⟨p, pinv, hli1, hri1, hadj1⟩
  rcases h23 with ⟨q, qinv, hli2, hri2, hadj2⟩
  refine ⟨fun i => q (p i), fun j => pinv (qinv j),
    fun i => by simp [hli2, hli1],
    fun j => by simp [hri1, hri2],
    fun i j => by rw [hadj1, hadj2]⟩

theorem graphOfMask_comp_eq (n m : Nat) :
    (graphOfMask n m).comp = graphOfMask n (((1 <<< (n * (n - 1) / 2)) - 1) ^^^ m) := by
  dsimp only [TwoColoring.comp, graphOfMask]
  congr 1; funext u v
  by_cases huv : u = v
  · subst huv; simp
  · have hne : (u == v) = false := beq_false_of_ne huv
    have hval_ne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have hbit : ∀ a b : Nat, a < b → b < n →
        (((1 <<< (n * (n - 1) / 2)) - 1) ^^^ m).testBit (edgeBit n a b) =
        !(m.testBit (edgeBit n a b)) := by
      intro a b hab hbn
      have htri := tri_bound n a b hab hbn
      have hlt : edgeBit n a b < n * (n - 1) / 2 := by unfold edgeBit; omega
      rw [Nat.testBit_xor]
      have hones : ((1 <<< (n * (n - 1) / 2)) - 1).testBit (edgeBit n a b) = true := by
        rw [Nat.one_shiftLeft]
        have := Nat.testBit_two_pow_sub_one (n * (n - 1) / 2) (edgeBit n a b)
        simp [this, hlt]
      rw [hones]
      cases m.testBit (edgeBit n a b) <;> rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : u.val < v.val
    · simp only [hlt, ↓reduceIte]
      exact (hbit u.val v.val hlt v.isLt).symm
    · have hgt : v.val < u.val := by omega
      simp only [hlt, hgt, ↓reduceIte]
      exact (hbit v.val u.val hgt u.isLt).symm

/-! ### 2. Restriction & Lifting `n → n + 1` -/

def restrictGraph {n : Nat} (H : TwoColoring (n + 1)) : TwoColoring n where
  adj i j := H.adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  symm i j := H.symm _ _
  irrefl i := H.irrefl _

def liftMaskAddExt (n extMask : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := if extMask.testBit k then acc ||| (1 <<< (n - 1 - k)) else acc
    liftMaskAddExt n extMask k acc'

/-- Exact `(n+1)`-vertex bitmask obtained by lifting `prevMask` (`n` verts) and adding
    edges `(u, n)` where bit `u` of `extMask` is 1 (matching `flag8_build.om`!). -/
def liftMask (n prevMask extMask : Nat) : Nat :=
  liftMaskAddExt n extMask n (prevMask <<< n)

theorem testBit_one_of_ne_zero (d : Nat) (hd : d ≠ 0) : (1 : Nat).testBit d = false := by
  cases d with
  | zero => contradiction
  | succ m =>
    have hlt : (1 : Nat) < 2 ^ (m + 1) := by
      have h1 : 2 ^ 0 < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have h0 : (2 ^ 0 : Nat) = 1 := rfl
      omega
    exact Nat.testBit_lt_two_pow hlt

theorem testBit_liftMaskAddExt (n extMask : Nat) :
    ∀ (k : Nat) (acc : Nat) (pos : Nat), k ≤ n →
    (liftMaskAddExt n extMask k acc).testBit pos =
      if n - k ≤ pos ∧ pos < n then
        acc.testBit pos || extMask.testBit (n - 1 - pos)
      else acc.testBit pos
  | 0, acc, pos, _ => by
    unfold liftMaskAddExt
    have h : ¬(n - 0 ≤ pos ∧ pos < n) := by omega
    rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]
  | k + 1, acc, pos, hkn => by
    unfold liftMaskAddExt
    rw [testBit_liftMaskAddExt n extMask k _ pos (by omega)]
    by_cases hp : pos = n - 1 - k
    · subst hp
      have h1 : ¬(n - k ≤ n - 1 - k ∧ n - 1 - k < n) := by omega
      have h2 : n - (k + 1) ≤ n - 1 - k ∧ n - 1 - k < n := by omega
      have h3 : n - 1 - (n - 1 - k) = k := by omega
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1), ite_eq_left_iff.mpr (fun hc => absurd h2 hc), h3]
      cases hex : extMask.testBit k with
      | false => simp
      | true =>
        simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.le_refl, decide_true,
          Nat.sub_self, Nat.testBit_one_zero, Bool.and_true, Bool.or_true]
    · have hiff : (n - k ≤ pos ∧ pos < n) ↔ (n - (k + 1) ≤ pos ∧ pos < n) := by omega
      have hacc : (if extMask.testBit k = true then acc ||| (1 <<< (n - 1 - k)) else acc).testBit pos =
          acc.testBit pos := by
        cases extMask.testBit k with
        | false => rfl
        | true =>
          simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases hge : n - 1 - k ≤ pos
          · have hgt : pos - (n - 1 - k) ≠ 0 := by omega
            simp [hge, testBit_one_of_ne_zero _ hgt]
          · simp [hge]
      rw [hacc]
      by_cases hc : n - k ≤ pos ∧ pos < n
      · rw [ite_eq_left_iff.mpr (fun h => absurd hc h), ite_eq_left_iff.mpr (fun h => absurd (hiff.mp hc) h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hc), ite_eq_right_iff.mpr (fun h => absurd (hiff.mpr h) hc)]

theorem edgeBit_succ_lt (n a b : Nat) (hab : a < b) (hbn : b < n) :
    edgeBit (n + 1) a b = edgeBit n a b + n := by
  unfold edgeBit
  simp only [Nat.add_sub_cancel]
  rw [tri_succ n]
  have htri := tri_bound n a b hab hbn
  omega

theorem edgeBit_succ_last (n a : Nat) (han : a < n) :
    edgeBit (n + 1) a n = n - 1 - a := by
  unfold edgeBit
  simp only [Nat.add_sub_cancel]
  rw [tri_succ n]
  omega

theorem testBit_liftMask_lt (n prevMask extMask a b : Nat) (hab : a < b) (hbn : b < n) :
    (liftMask n prevMask extMask).testBit (edgeBit (n + 1) a b) =
    prevMask.testBit (edgeBit n a b) := by
  unfold liftMask
  rw [testBit_liftMaskAddExt n extMask n _ _ (Nat.le_refl n)]
  rw [edgeBit_succ_lt n a b hab hbn]
  have hnot : ¬(n - n ≤ edgeBit n a b + n ∧ edgeBit n a b + n < n) := by omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), Nat.testBit_shiftLeft]
  have hge : n ≤ edgeBit n a b + n := by omega
  have hsub : edgeBit n a b + n - n = edgeBit n a b := by omega
  simp [hge, hsub]

theorem testBit_liftMask_last (n prevMask extMask a : Nat) (han : a < n) :
    (liftMask n prevMask extMask).testBit (edgeBit (n + 1) a n) =
    extMask.testBit a := by
  unfold liftMask
  rw [testBit_liftMaskAddExt n extMask n _ _ (Nat.le_refl n)]
  rw [edgeBit_succ_last n a han]
  have hcond : n - n ≤ n - 1 - a ∧ n - 1 - a < n := by omega
  have hrev : n - 1 - (n - 1 - a) = a := by omega
  rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), hrev]
  have hlow : (prevMask <<< n).testBit (n - 1 - a) = false := by
    rw [Nat.testBit_shiftLeft]
    have : ¬(n ≤ n - 1 - a) := by omega
    simp [this]
  simp [hlow]

/-- Read off the `n`-bit extension mask from vertex `n` of `H` pulled back by `pinv`. -/
def buildExtMaskGo {n : Nat} (H : TwoColoring (n + 1)) (pinv : Fin n → Fin n) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := buildExtMaskGo H pinv k
    if h : k < n then
      if H.adj ⟨(pinv ⟨k, h⟩).val, by omega⟩ ⟨n, by omega⟩ then rest ||| (1 <<< k) else rest
    else rest

def buildExtMask {n : Nat} (H : TwoColoring (n + 1)) (pinv : Fin n → Fin n) : Nat :=
  buildExtMaskGo H pinv n

theorem buildExtMaskGo_lt (n : Nat) (H : TwoColoring (n + 1)) (pinv : Fin n → Fin n) :
    ∀ k, k ≤ n → buildExtMaskGo H pinv k < 2 ^ k
  | 0, _ => by simp [buildExtMaskGo]
  | k + 1, hkn => by
    unfold buildExtMaskGo
    have ih := buildExtMaskGo_lt n H pinv k (by omega)
    have hlt : k < n := by omega
    simp only [hlt, ↓reduceDIte]
    cases H.adj ⟨(pinv ⟨k, hlt⟩).val, by omega⟩ ⟨n, by omega⟩ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    | true =>
      simp only [↓reduceIte]
      rw [Nat.one_shiftLeft]
      have hlt2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      exact Nat.or_lt_two_pow (by omega) hlt2

theorem testBit_buildExtMaskGo (n : Nat) (H : TwoColoring (n + 1)) (pinv : Fin n → Fin n) :
    ∀ (k u : Nat) (hkn : k ≤ n) (huk : u < k),
    (buildExtMaskGo H pinv k).testBit u =
      H.adj ⟨(pinv ⟨u, by omega⟩).val, by omega⟩ ⟨n, by omega⟩
  | 0, _, _, huk => absurd huk (by omega)
  | k + 1, u, hkn, huk => by
    unfold buildExtMaskGo
    have hlt : k < n := by omega
    simp only [hlt, ↓reduceDIte]
    by_cases hku : u = k
    · subst hku
      have hrest : (buildExtMaskGo H pinv u).testBit u = false :=
        Nat.testBit_lt_two_pow (buildExtMaskGo_lt n H pinv u (by omega))
      cases hadj : H.adj ⟨(pinv ⟨u, hlt⟩).val, by omega⟩ ⟨n, by omega⟩ with
      | false => simp [hrest]
      | true =>
        simp [Nat.testBit_or, Nat.testBit_shiftLeft]
    · have huk' : u < k := by omega
      have ih := testBit_buildExtMaskGo n H pinv k u (by omega) huk'
      cases H.adj ⟨(pinv ⟨k, hlt⟩).val, by omega⟩ ⟨n, by omega⟩ with
      | false => exact ih
      | true =>
        simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hnot : ¬(k ≤ u) := by omega
        simp [hnot, ih]

/-- Key Inductive Lifting Lemma: if `restrictGraph H ≅ graphOfMask n prevMask`, then
    `H ≅ graphOfMask (n+1) (liftMask n prevMask ext)` for an explicit `ext < 2^n`! -/
theorem isoN_extend_of_restrict (n prevMask : Nat) (H : TwoColoring (n + 1))
    (hres : IsoN n (restrictGraph H) (graphOfMask n prevMask)) :
    ∃ ext : Nat, ext < 2 ^ n ∧
      IsoN (n + 1) H (graphOfMask (n + 1) (liftMask n prevMask ext)) := by
  rcases hres with ⟨p, pinv, hli, hri, hadj⟩
  let ext := buildExtMask H pinv
  have hext_lt : ext < 2 ^ n := buildExtMaskGo_lt n H pinv n (Nat.le_refl n)
  let p' : Fin (n + 1) → Fin (n + 1) := fun i =>
    if hi : i.val < n then ⟨(p ⟨i.val, hi⟩).val, by omega⟩ else ⟨n, by omega⟩
  let pinv' : Fin (n + 1) → Fin (n + 1) := fun j =>
    if hj : j.val < n then ⟨(pinv ⟨j.val, hj⟩).val, by omega⟩ else ⟨n, by omega⟩
  have hli' : ∀ i : Fin (n + 1), pinv' (p' i) = i := by
    intro i
    by_cases hi : i.val < n
    · have hp_lt : (p ⟨i.val, hi⟩).val < n := (p ⟨i.val, hi⟩).isLt
      simp only [p', pinv', hi, ↓reduceDIte, hp_lt]
      apply Fin.ext; dsimp
      exact congrArg Fin.val (hli ⟨i.val, hi⟩)
    · have hi_eq : i.val = n := by omega
      have hnl : ¬(n < n) := Nat.lt_irrefl n
      simp only [p', pinv', hi, hnl, ↓reduceDIte]
      exact Fin.ext hi_eq.symm
  have hri' : ∀ j : Fin (n + 1), p' (pinv' j) = j := by
    intro j
    by_cases hj : j.val < n
    · have hp_lt : (pinv ⟨j.val, hj⟩).val < n := (pinv ⟨j.val, hj⟩).isLt
      simp only [p', pinv', hj, ↓reduceDIte, hp_lt]
      apply Fin.ext; dsimp
      exact congrArg Fin.val (hri ⟨j.val, hj⟩)
    · have hj_eq : j.val = n := by omega
      have hnl : ¬(n < n) := Nat.lt_irrefl n
      simp only [p', pinv', hj, hnl, ↓reduceDIte]
      exact Fin.ext hj_eq.symm
  have hadj' : ∀ i j : Fin (n + 1), H.adj i j = (graphOfMask (n + 1) (liftMask n prevMask ext)).adj (p' i) (p' j) := by
    intro i j
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · have h1 := hadj ⟨i.val, hi⟩ ⟨j.val, hj⟩
      dsimp only [restrictGraph, graphOfMask] at h1 ⊢
      have hpi : p' i = ⟨(p ⟨i.val, hi⟩).val, by omega⟩ := by simp [p', hi]
      have hpj : p' j = ⟨(p ⟨j.val, hj⟩).val, by omega⟩ := by simp [p', hj]
      rw [hpi, hpj]
      have hi_eq : (⟨i.val, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
      have hj_eq : (⟨j.val, by omega⟩ : Fin (n + 1)) = j := Fin.ext rfl
      rw [hi_eq, hj_eq] at h1
      rw [h1]
      dsimp only
      by_cases hlt : (p ⟨i.val, hi⟩).val < (p ⟨j.val, hj⟩).val
      · simp only [hlt, ↓reduceIte]
        exact (testBit_liftMask_lt n prevMask ext _ _ hlt (p ⟨j.val, hj⟩).isLt).symm
      · by_cases hgt : (p ⟨j.val, hj⟩).val < (p ⟨i.val, hi⟩).val
        · simp only [hlt, hgt, ↓reduceIte]
          exact (testBit_liftMask_lt n prevMask ext _ _ hgt (p ⟨i.val, hi⟩).isLt).symm
        · simp [hlt, hgt]
    · have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
      rw [hj_eq]
      have hpi : p' i = ⟨(p ⟨i.val, hi⟩).val, by omega⟩ := by simp [p', hi]
      have hpj : p' ⟨n, Nat.lt_succ_self n⟩ = ⟨n, Nat.lt_succ_self n⟩ := by simp [p']
      rw [hpi, hpj]
      dsimp only [graphOfMask]
      have hlt : (p ⟨i.val, hi⟩).val < n := (p ⟨i.val, hi⟩).isLt
      simp only [hlt, ↓reduceIte]
      rw [testBit_liftMask_last n prevMask ext _ hlt]
      have hb := testBit_buildExtMaskGo n H pinv n (p ⟨i.val, hi⟩).val (Nat.le_refl n) hlt
      have harg_eq : (⟨(pinv ⟨(p ⟨i.val, hi⟩).val, by omega⟩).val, by omega⟩ : Fin (n + 1)) = i := by
        apply Fin.ext; dsimp
        rw [hli]
      rw [harg_eq] at hb
      exact hb.symm
    · have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq]
      have hpi : p' ⟨n, Nat.lt_succ_self n⟩ = ⟨n, Nat.lt_succ_self n⟩ := by simp [p']
      have hpj : p' j = ⟨(p ⟨j.val, hj⟩).val, by omega⟩ := by simp [p', hj]
      rw [hpi, hpj, H.symm]
      dsimp only [graphOfMask]
      have hlt : (p ⟨j.val, hj⟩).val < n := (p ⟨j.val, hj⟩).isLt
      have hnl : ¬(n < (p ⟨j.val, hj⟩).val) := by omega
      simp only [hnl, hlt, ↓reduceIte]
      rw [testBit_liftMask_last n prevMask ext _ hlt]
      have hb := testBit_buildExtMaskGo n H pinv n (p ⟨j.val, hj⟩).val (Nat.le_refl n) hlt
      have harg_eq : (⟨(pinv ⟨(p ⟨j.val, hj⟩).val, by omega⟩).val, by omega⟩ : Fin (n + 1)) = j := by
        apply Fin.ext; dsimp
        rw [hli]
      rw [harg_eq] at hb
      exact hb.symm
    · have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
      have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq, hj_eq, H.irrefl]
      simp [p', graphOfMask]
  exact ⟨ext, hext_lt, ⟨p', pinv', hli', hri', hadj'⟩⟩

/-! ### 3. Pure Kernel Bitwise Permutation Witness Checker (`checkPermPacked`) -/

@[inline] def permAt (permPacked i : Nat) : Nat :=
  Nat.land (Nat.shiftRight permPacked (Nat.mul 3 i)) 7

def checkPermPacked (n m1 m2 permPacked : Nat) : Bool :=
  let okDom := (List.finRange n).all (fun i => permAt permPacked i.val < n)
  let okInj := (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      if i.val == j.val then true else permAt permPacked i.val != permAt permPacked j.val))
  let okEdge := (List.finRange n).all (fun a =>
    (List.finRange n).all (fun b =>
      if a.val < b.val then
        let pa := permAt permPacked a.val
        let pb := permAt permPacked b.val
        let e1 := m1.testBit (edgeBit n a.val b.val)
        let e2 := if pa < pb then m2.testBit (edgeBit n pa pb) else m2.testBit (edgeBit n pb pa)
        e1 == e2
      else true))
  okDom && okInj && okEdge

theorem checkPermPacked_sound (n m1 m2 permPacked : Nat)
    (hok : checkPermPacked n m1 m2 permPacked = true) :
    IsoN n (graphOfMask n m1) (graphOfMask n m2) := by
  unfold checkPermPacked at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  rcases hok with ⟨⟨hDom, hInj⟩, hEdge⟩
  have hDom' : ∀ i : Fin n, permAt permPacked i.val < n := fun i =>
    by simpa using hDom i (List.mem_finRange i)
  let p : Fin n → Fin n := fun i => ⟨permAt permPacked i.val, hDom' i⟩
  have hinj : ∀ i j : Fin n, p i = p j → i = j := by
    intro i j hij
    by_cases hval : i.val = j.val
    · exact Fin.ext hval
    · exfalso
      have hne := hInj i (List.mem_finRange i) j (List.mem_finRange j)
      have hb : (i.val == j.val) = false := beq_false_of_ne hval
      simp only [hb, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hne
      exact hne (congrArg Fin.val hij)
  rcases inj_fin_exists_inv n p hinj with ⟨pinv, hli, hri⟩
  refine ⟨p, pinv, hli, hri, fun i j => ?_⟩
  have hpair : ∀ a b : Fin n, a.val < b.val →
      (graphOfMask n m1).adj a b = (graphOfMask n m2).adj (p a) (p b) := by
    intro a b hab
    have he := hEdge a (List.mem_finRange a) b (List.mem_finRange b)
    simp only [hab, ↓reduceIte, beq_iff_eq] at he
    have hpne : (p a).val ≠ (p b).val := fun h => by
      have := hinj a b (Fin.ext h); omega
    dsimp only [graphOfMask, p] at he ⊢
    simp only [hab, ↓reduceIte]
    by_cases hlt : permAt permPacked a.val < permAt permPacked b.val
    · simp only [hlt, ↓reduceIte] at he ⊢; exact he
    · have hgt : permAt permPacked b.val < permAt permPacked a.val := by
        dsimp only [p] at hpne; omega
      simp only [hlt, hgt, ↓reduceIte] at he ⊢; exact he
  by_cases hlt : i.val < j.val
  · exact hpair i j hlt
  · by_cases hgt : j.val < i.val
    · rw [(graphOfMask n m1).symm, (graphOfMask n m2).symm]
      exact hpair j i hgt
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      rw [(graphOfMask n m1).irrefl, (graphOfMask n m2).irrefl]

/-! ### 4. Inductive Level Checkers & Base Case `n = 1` -/

theorem complete_n1 (H : TwoColoring 1) : IsoN 1 H (graphOfMask 1 0) := by
  refine ⟨id, id, fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
  have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
  rw [hi, hj, H.irrefl, (graphOfMask 1 0).irrefl]

def checkLevelExt (n : Nat) (repsNext wits : Array Nat) (nexts pi prevMask : Nat) : Nat → Bool
  | 0 => true
  | e + 1 =>
    let w := wits.getD (pi * nexts + e) 0
    let cid := w >>> 24
    let perm := w &&& 0xFFFFFF
    if cid < repsNext.size &&
       checkPermPacked (n + 1) (liftMask n prevMask e) (repsNext.getD cid 0) perm then
      checkLevelExt n repsNext wits nexts pi prevMask e
    else false

def checkLevelPi (n : Nat) (repsPrev repsNext wits : Array Nat) (lo nexts : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let pi := lo + rem
    if checkLevelExt n repsNext wits nexts pi (repsPrev.getD pi 0) nexts then
      checkLevelPi n repsPrev repsNext wits lo nexts rem
    else false

def checkLevelSlice (n : Nat) (repsPrev repsNext wits : Array Nat) (lo hi : Nat) : Bool :=
  checkLevelPi n repsPrev repsNext wits lo (1 <<< n) (hi - lo)

theorem checkLevelExt_sound (n : Nat) (repsNext wits : Array Nat) (nexts pi prevMask : Nat) :
    ∀ k, checkLevelExt n repsNext wits nexts pi prevMask k = true →
    ∀ e, e < k →
      let w := wits.getD (pi * nexts + e) 0
      (w >>> 24) < repsNext.size ∧
      checkPermPacked (n + 1) (liftMask n prevMask e)
        (repsNext.getD (w >>> 24) 0) (w &&& 0xFFFFFF) = true
  | 0, _, _, he => absurd he (by omega)
  | k + 1, hok, e, he => by
    unfold checkLevelExt at hok
    dsimp only at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      by_cases hek : e = k
      · subst hek; exact hcond
      · exact checkLevelExt_sound n repsNext wits nexts pi prevMask k hok e (by omega)
    · cases hok

theorem checkLevelPi_sound (n : Nat) (repsPrev repsNext wits : Array Nat) (lo nexts : Nat) :
    ∀ m, checkLevelPi n repsPrev repsNext wits lo nexts m = true →
    ∀ r, r < m →
      checkLevelExt n repsNext wits nexts (lo + r) (repsPrev.getD (lo + r) 0) nexts = true
  | 0, _, _, hr => absurd hr (by omega)
  | m + 1, hok, r, hr => by
    unfold checkLevelPi at hok
    dsimp only at hok
    split at hok
    · rename_i hcur
      by_cases hrm : r = m
      · subst hrm; exact hcur
      · exact checkLevelPi_sound n repsPrev repsNext wits lo nexts m hok r (by omega)
    · cases hok

theorem checkLevelSlice_sound (n : Nat) (repsPrev repsNext wits : Array Nat) (lo hi : Nat)
    (hok : checkLevelSlice n repsPrev repsNext wits lo hi = true)
    (pi : Nat) (hlo : lo ≤ pi) (hhi : pi < hi) (ext : Nat) (hext : ext < 2 ^ n) :
    let w := wits.getD (pi * (1 <<< n) + ext) 0
    let cid := w >>> 24
    cid < repsNext.size ∧
      IsoN (n + 1) (graphOfMask (n + 1) (liftMask n (repsPrev.getD pi 0) ext))
        (graphOfMask (n + 1) (repsNext.getD cid 0)) := by
  have h1s : (1 <<< n) = 2 ^ n := Nat.one_shiftLeft n
  have hpi := checkLevelPi_sound n repsPrev repsNext wits lo (1 <<< n) (hi - lo) hok (pi - lo) (by omega)
  have hadd : lo + (pi - lo) = pi := by omega
  rw [hadd] at hpi
  have he := checkLevelExt_sound n repsNext wits (1 <<< n) pi (repsPrev.getD pi 0) (1 <<< n) hpi ext (by rw [h1s]; exact hext)
  exact ⟨he.1, checkPermPacked_sound _ _ _ _ he.2⟩

theorem level_complete (n : Nat) (repsPrev repsNext wits : Array Nat)
    (hPrev : ∀ H : TwoColoring n, ∃ pi : Nat, pi < repsPrev.size ∧ IsoN n H (graphOfMask n (repsPrev.getD pi 0)))
    (hSlice : ∀ pi : Nat, pi < repsPrev.size → ∀ ext : Nat, ext < 2 ^ n →
      let w := wits.getD (pi * (1 <<< n) + ext) 0
      let cid := w >>> 24
      cid < repsNext.size ∧
        IsoN (n + 1) (graphOfMask (n + 1) (liftMask n (repsPrev.getD pi 0) ext))
          (graphOfMask (n + 1) (repsNext.getD cid 0)))
    (H : TwoColoring (n + 1)) :
    ∃ ci : Nat, ci < repsNext.size ∧ IsoN (n + 1) H (graphOfMask (n + 1) (repsNext.getD ci 0)) := by
  rcases hPrev (restrictGraph H) with ⟨pi, hpi_lt, hpi_iso⟩
  rcases isoN_extend_of_restrict n (repsPrev.getD pi 0) H hpi_iso with ⟨ext, hext_lt, hext_iso⟩
  rcases hSlice pi hpi_lt ext hext_lt with ⟨hcid_lt, hcid_iso⟩
  exact ⟨_, hcid_lt, isoN_trans (n + 1) hext_iso hcid_iso⟩

/-! ### 5. Final Level `7 → 8` with Color-Swap (`IsoOrComp8`) -/

@[inline] def applyFlip8 (raw flip : Nat) : Nat :=
  if flip == 1 then (0xFFFFFFF ^^^ raw) else raw

def checkLevel8Ext (reps8Cls wits : Array Nat) (pi prevMask : Nat) : Nat → Bool
  | 0 => true
  | e + 1 =>
    let w := wits.getD (pi * 128 + e) 0
    let cls := w >>> 25
    let flip := (w >>> 24) &&& 1
    let perm := w &&& 0xFFFFFF
    let target := applyFlip8 (reps8Cls.getD cls 0) flip
    if cls < 6178 &&
       checkPermPacked 8 (liftMask 7 prevMask e) target perm then
      checkLevel8Ext reps8Cls wits pi prevMask e
    else false

def checkLevel8Pi (reps7 reps8Cls wits : Array Nat) (lo : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let pi := lo + rem
    if checkLevel8Ext reps8Cls wits pi (reps7.getD pi 0) 128 then
      checkLevel8Pi reps7 reps8Cls wits lo rem
    else false

def checkLevel8Slice (reps7 reps8Cls wits : Array Nat) (lo hi : Nat) : Bool :=
  checkLevel8Pi reps7 reps8Cls wits lo (hi - lo)

theorem checkLevel8Ext_sound (reps8Cls wits : Array Nat) (pi prevMask : Nat) :
    ∀ k, checkLevel8Ext reps8Cls wits pi prevMask k = true →
    ∀ e, e < k →
      let w := wits.getD (pi * 128 + e) 0
      let cls := w >>> 25
      let flip := (w >>> 24) &&& 1
      cls < 6178 ∧
        checkPermPacked 8 (liftMask 7 prevMask e)
          (applyFlip8 (reps8Cls.getD cls 0) flip) (w &&& 0xFFFFFF) = true
  | 0, _, _, he => absurd he (by omega)
  | k + 1, hok, e, he => by
    unfold checkLevel8Ext at hok
    dsimp only at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      by_cases hek : e = k
      · subst hek; exact hcond
      · exact checkLevel8Ext_sound reps8Cls wits pi prevMask k hok e (by omega)
    · cases hok

theorem checkLevel8Pi_sound (reps7 reps8Cls wits : Array Nat) (lo : Nat) :
    ∀ m, checkLevel8Pi reps7 reps8Cls wits lo m = true →
    ∀ r, r < m →
      checkLevel8Ext reps8Cls wits (lo + r) (reps7.getD (lo + r) 0) 128 = true
  | 0, _, _, hr => absurd hr (by omega)
  | m + 1, hok, r, hr => by
    unfold checkLevel8Pi at hok
    dsimp only at hok
    split at hok
    · rename_i hcur
      by_cases hrm : r = m
      · subst hrm; exact hcur
      · exact checkLevel8Pi_sound reps7 reps8Cls wits lo m hok r (by omega)
    · cases hok

theorem checkLevel8Slice_sound (reps7 reps8Cls wits : Array Nat) (lo hi : Nat)
    (hok : checkLevel8Slice reps7 reps8Cls wits lo hi = true)
    (pi : Nat) (hlo : lo ≤ pi) (hhi : pi < hi) (ext : Nat) (hext : ext < 128) :
    ∃ c : Fin 6178, IsoOrComp8 (graphOfMask 8 (liftMask 7 (reps7.getD pi 0) ext))
      (graphOfMask 8 (reps8Cls.getD c.val 0)) := by
  have hpi := checkLevel8Pi_sound reps7 reps8Cls wits lo (hi - lo) hok (pi - lo) (by omega)
  have hadd : lo + (pi - lo) = pi := by omega
  rw [hadd] at hpi
  have he := checkLevel8Ext_sound reps8Cls wits pi (reps7.getD pi 0) 128 hpi ext hext
  let w := wits.getD (pi * 128 + ext) 0
  let cls := w >>> 25
  let flip := (w >>> 24) &&& 1
  have hiso := checkPermPacked_sound 8 _ _ _ he.2
  refine ⟨⟨cls, he.1⟩, ?_⟩
  by_cases hf : flip = 1
  · right
    have hfb : applyFlip8 (reps8Cls.getD cls 0) flip = (0xFFFFFFF ^^^ reps8Cls.getD cls 0) := by
      simp [applyFlip8, hf]
    dsimp only [flip, cls, w] at hfb hiso
    rw [hfb] at hiso
    have hcomp : (graphOfMask 8 (reps8Cls.getD (w >>> 25) 0)).comp =
        graphOfMask 8 (0xFFFFFFF ^^^ reps8Cls.getD (w >>> 25) 0) :=
      graphOfMask_comp_eq 8 _
    rw [hcomp]
    exact hiso
  · left
    have hfb : applyFlip8 (reps8Cls.getD cls 0) flip = reps8Cls.getD cls 0 := by
      simp [applyFlip8, beq_false_of_ne hf]
    dsimp only [flip, cls, w] at hfb hiso
    rw [hfb] at hiso
    exact hiso

def checkLevel8LocalSlice (reps7 reps8Cls wits : Array Nat) (lo hi : Nat) : Bool :=
  let rec goPi : Nat → Bool
    | 0 => true
    | rem + 1 =>
      let pi := lo + rem
      let prevMask := reps7.getD pi 0
      if checkLevel8Ext reps8Cls wits rem prevMask 128 then goPi rem else false
  goPi (hi - lo)

theorem checkLevel8LocalSlice_sound (reps7 reps8Cls wits : Array Nat) (lo hi : Nat)
    (hok : checkLevel8LocalSlice reps7 reps8Cls wits lo hi = true)
    (pi : Nat) (hlo : lo ≤ pi) (hhi : pi < hi) (ext : Nat) (hext : ext < 128) :
    ∃ c : Fin 6178, IsoOrComp8 (graphOfMask 8 (liftMask 7 (reps7.getD pi 0) ext))
      (graphOfMask 8 (reps8Cls.getD c.val 0)) := by
  have hgo : ∀ m, checkLevel8LocalSlice.goPi reps7 reps8Cls wits lo m = true →
      ∀ r, r < m → checkLevel8Ext reps8Cls wits r (reps7.getD (lo + r) 0) 128 = true := by
    intro m
    induction m with
    | zero => intro _ _ hr; omega
    | succ m ih =>
      intro hokP r hr
      unfold checkLevel8LocalSlice.goPi at hokP
      dsimp only at hokP
      split at hokP
      · rename_i hcur
        by_cases hrm : r = m
        · subst hrm; exact hcur
        · exact ih hokP r (by omega)
      · cases hokP
  have hpi := hgo (hi - lo) hok (pi - lo) (by omega)
  have hadd : lo + (pi - lo) = pi := by omega
  rw [hadd] at hpi
  have he := checkLevel8Ext_sound reps8Cls wits (pi - lo) (reps7.getD pi 0) 128 hpi ext hext
  let w := wits.getD ((pi - lo) * 128 + ext) 0
  let cls := w >>> 25
  let flip := (w >>> 24) &&& 1
  have hiso := checkPermPacked_sound 8 _ _ _ he.2
  refine ⟨⟨cls, he.1⟩, ?_⟩
  by_cases hf : flip = 1
  · right
    have hfb : applyFlip8 (reps8Cls.getD cls 0) flip = (0xFFFFFFF ^^^ reps8Cls.getD cls 0) := by
      simp [applyFlip8, hf]
    dsimp only [flip, cls, w] at hfb hiso
    rw [hfb] at hiso
    have hcomp : (graphOfMask 8 (reps8Cls.getD (w >>> 25) 0)).comp =
        graphOfMask 8 (0xFFFFFFF ^^^ reps8Cls.getD (w >>> 25) 0) :=
      graphOfMask_comp_eq 8 _
    rw [hcomp]
    exact hiso
  · left
    have hfb : applyFlip8 (reps8Cls.getD cls 0) flip = reps8Cls.getD cls 0 := by
      simp [applyFlip8, beq_false_of_ne hf]
    dsimp only [flip, cls, w] at hfb hiso
    rw [hfb] at hiso
    exact hiso

theorem level8_complete_colorSwap (reps7 reps8Cls : Array Nat)
    (hPrev : ∀ H : TwoColoring 7, ∃ pi : Nat, pi < reps7.size ∧ IsoN 7 H (graphOfMask 7 (reps7.getD pi 0)))
    (hAll : ∀ pi : Nat, pi < reps7.size → ∀ ext : Nat, ext < 128 →
      ∃ c : Fin 6178, IsoOrComp8 (graphOfMask 8 (liftMask 7 (reps7.getD pi 0) ext))
        (graphOfMask 8 (reps8Cls.getD c.val 0)))
    (H : TwoColoring 8) :
    ∃ c : Fin 6178, IsoOrComp8 H (graphOfMask 8 (reps8Cls.getD c.val 0)) := by
  rcases hPrev (restrictGraph H) with ⟨pi, hpi_lt, hpi_iso⟩
  rcases isoN_extend_of_restrict 7 (reps7.getD pi 0) H hpi_iso with ⟨ext, hext_lt, hext_iso⟩
  rcases hAll pi hpi_lt ext (by simpa using hext_lt) with ⟨c, hc_iso⟩
  refine ⟨c, ?_⟩
  rcases hc_iso with h1 | h2
  · left; exact isoN_trans 8 hext_iso h1
  · right; exact isoN_trans 8 hext_iso h2

def checkLevelExtT (n : Nat) (repsNext wits : NatTree) (bNext bWits nexts pi prevMask : Nat) : Nat → Bool
  | 0 => true
  | e + 1 =>
    let w := wits.get bWits (pi * nexts + e)
    let cid := w >>> 24
    let perm := w &&& 0xFFFFFF
    if checkPermPacked (n + 1) (liftMask n prevMask e) (repsNext.get bNext cid) perm then
      checkLevelExtT n repsNext wits bNext bWits nexts pi prevMask e
    else false

def checkLevelPiT (n : Nat) (repsPrev repsNext wits : NatTree) (bPrev bNext bWits nexts lo : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let pi := lo + rem
    if checkLevelExtT n repsNext wits bNext bWits nexts pi (repsPrev.get bPrev pi) nexts then
      checkLevelPiT n repsPrev repsNext wits bPrev bNext bWits nexts lo rem
    else false

def checkLevelSliceT (n : Nat) (repsPrev repsNext wits : NatTree) (bPrev bNext bWits lo hi : Nat) : Bool :=
  checkLevelPiT n repsPrev repsNext wits bPrev bNext bWits (1 <<< n) lo (hi - lo)

def checkLevelExtBoundT (n maxNext : Nat) (repsNext wits : NatTree) (bNext bWits nexts pi prevMask : Nat) : Nat → Bool
  | 0 => true
  | e + 1 =>
    let w := wits.get bWits (pi * nexts + e)
    let cid := w >>> 24
    let perm := w &&& 0xFFFFFF
    if cid < maxNext &&
       checkPermPacked (n + 1) (liftMask n prevMask e) (repsNext.get bNext cid) perm then
      checkLevelExtBoundT n maxNext repsNext wits bNext bWits nexts pi prevMask e
    else false

def checkLevelPiBoundT (n maxNext : Nat) (repsPrev repsNext wits : NatTree) (bPrev bNext bWits nexts lo : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let pi := lo + rem
    if checkLevelExtBoundT n maxNext repsNext wits bNext bWits nexts pi (repsPrev.get bPrev pi) nexts then
      checkLevelPiBoundT n maxNext repsPrev repsNext wits bPrev bNext bWits nexts lo rem
    else false

def checkLevelSliceBoundT (n maxNext : Nat) (repsPrev repsNext wits : NatTree) (bPrev bNext bWits lo hi : Nat) : Bool :=
  checkLevelPiBoundT n maxNext repsPrev repsNext wits bPrev bNext bWits (1 <<< n) lo (hi - lo)

theorem checkLevelExtBoundT_sound (n maxNext : Nat) (repsNext wits : NatTree) (bNext bWits nexts pi prevMask : Nat) :
    ∀ k, checkLevelExtBoundT n maxNext repsNext wits bNext bWits nexts pi prevMask k = true →
    ∀ e, e < k →
      let w := wits.get bWits (pi * nexts + e)
      (w >>> 24) < maxNext ∧
      checkPermPacked (n + 1) (liftMask n prevMask e)
        (repsNext.get bNext (w >>> 24)) (w &&& 0xFFFFFF) = true
  | 0, _, _, he => absurd he (by omega)
  | k + 1, hok, e, he => by
    unfold checkLevelExtBoundT at hok
    dsimp only at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      by_cases hek : e = k
      · subst hek; exact hcond
      · exact checkLevelExtBoundT_sound n maxNext repsNext wits bNext bWits nexts pi prevMask k hok e (by omega)
    · cases hok

theorem checkLevelPiBoundT_sound (n maxNext : Nat) (repsPrev repsNext wits : NatTree) (bPrev bNext bWits nexts lo : Nat) :
    ∀ m, checkLevelPiBoundT n maxNext repsPrev repsNext wits bPrev bNext bWits nexts lo m = true →
    ∀ r, r < m →
      checkLevelExtBoundT n maxNext repsNext wits bNext bWits nexts (lo + r) (repsPrev.get bPrev (lo + r)) nexts = true
  | 0, _, _, hr => absurd hr (by omega)
  | m + 1, hok, r, hr => by
    unfold checkLevelPiBoundT at hok
    dsimp only at hok
    split at hok
    · rename_i hcur
      by_cases hrm : r = m
      · subst hrm; exact hcur
      · exact checkLevelPiBoundT_sound n maxNext repsPrev repsNext wits bPrev bNext bWits nexts lo m hok r (by omega)
    · cases hok

theorem checkLevelSliceBoundT_sound (n maxNext : Nat) (repsPrev repsNext wits : NatTree) (bPrev bNext bWits lo hi : Nat)
    (hok : checkLevelSliceBoundT n maxNext repsPrev repsNext wits bPrev bNext bWits lo hi = true)
    (pi : Nat) (hlo : lo ≤ pi) (hhi : pi < hi) (ext : Nat) (hext : ext < 2 ^ n) :
    let w := wits.get bWits (pi * (1 <<< n) + ext)
    let cid := w >>> 24
    cid < maxNext ∧
      IsoN (n + 1) (graphOfMask (n + 1) (liftMask n (repsPrev.get bPrev pi) ext))
        (graphOfMask (n + 1) (repsNext.get bNext cid)) := by
  have h1s : (1 <<< n) = 2 ^ n := Nat.one_shiftLeft n
  have hpi := checkLevelPiBoundT_sound n maxNext repsPrev repsNext wits bPrev bNext bWits (1 <<< n) lo (hi - lo) hok (pi - lo) (by omega)
  have hadd : lo + (pi - lo) = pi := by omega
  rw [hadd] at hpi
  have he := checkLevelExtBoundT_sound n maxNext repsNext wits bNext bWits (1 <<< n) pi (repsPrev.get bPrev pi) (1 <<< n) hpi ext (by rw [h1s]; exact hext)
  exact ⟨he.1, checkPermPacked_sound _ _ _ _ he.2⟩

theorem level_completeT (n maxPrev maxNext : Nat) (repsPrev repsNext wits : NatTree) (bPrev bNext bWits : Nat)
    (hPrev : ∀ H : TwoColoring n, ∃ pi : Nat, pi < maxPrev ∧ IsoN n H (graphOfMask n (repsPrev.get bPrev pi)))
    (hSlice : ∀ pi : Nat, pi < maxPrev → ∀ ext : Nat, ext < 2 ^ n →
      let w := wits.get bWits (pi * (1 <<< n) + ext)
      let cid := w >>> 24
      cid < maxNext ∧
        IsoN (n + 1) (graphOfMask (n + 1) (liftMask n (repsPrev.get bPrev pi) ext))
          (graphOfMask (n + 1) (repsNext.get bNext cid)))
    (H : TwoColoring (n + 1)) :
    ∃ ci : Nat, ci < maxNext ∧ IsoN (n + 1) H (graphOfMask (n + 1) (repsNext.get bNext ci)) := by
  rcases hPrev (restrictGraph H) with ⟨pi, hpi_lt, hpi_iso⟩
  rcases isoN_extend_of_restrict n (repsPrev.get bPrev pi) H hpi_iso with ⟨ext, hext_lt, hext_iso⟩
  rcases hSlice pi hpi_lt ext hext_lt with ⟨hcid_lt, hcid_iso⟩
  exact ⟨_, hcid_lt, isoN_trans (n + 1) hext_iso hcid_iso⟩

def checkLevel8ExtT (reps8Cls wits : NatTree) (b8 bWits localPi prevMask : Nat) : Nat → Bool
  | 0 => true
  | e + 1 =>
    let w := wits.get bWits (localPi * 128 + e)
    let cls := w >>> 25
    let flip := (w >>> 24) &&& 1
    let perm := w &&& 0xFFFFFF
    let target := applyFlip8 (reps8Cls.get b8 cls) flip
    if cls < 6178 &&
       checkPermPacked 8 (liftMask 7 prevMask e) target perm then
      checkLevel8ExtT reps8Cls wits b8 bWits localPi prevMask e
    else false

def checkLevel8PiT (reps7 reps8Cls wits : NatTree) (b7 b8 bWits lo : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let pi := lo + rem
    if checkLevel8ExtT reps8Cls wits b8 bWits rem (reps7.get b7 pi) 128 then
      checkLevel8PiT reps7 reps8Cls wits b7 b8 bWits lo rem
    else false

def checkLevel8LocalSliceT (reps7 reps8Cls wits : NatTree) (b7 b8 bWits lo hi : Nat) : Bool :=
  checkLevel8PiT reps7 reps8Cls wits b7 b8 bWits lo (hi - lo)

theorem checkLevel8ExtT_sound (reps8Cls wits : NatTree) (b8 bWits localPi prevMask : Nat) :
    ∀ k, checkLevel8ExtT reps8Cls wits b8 bWits localPi prevMask k = true →
    ∀ e, e < k →
      let w := wits.get bWits (localPi * 128 + e)
      let cls := w >>> 25
      let flip := (w >>> 24) &&& 1
      cls < 6178 ∧
        checkPermPacked 8 (liftMask 7 prevMask e)
          (applyFlip8 (reps8Cls.get b8 cls) flip) (w &&& 0xFFFFFF) = true
  | 0, _, _, he => absurd he (by omega)
  | k + 1, hok, e, he => by
    unfold checkLevel8ExtT at hok
    dsimp only at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      by_cases hek : e = k
      · subst hek; exact hcond
      · exact checkLevel8ExtT_sound reps8Cls wits b8 bWits localPi prevMask k hok e (by omega)
    · cases hok

theorem checkLevel8PiT_sound (reps7 reps8Cls wits : NatTree) (b7 b8 bWits lo : Nat) :
    ∀ m, checkLevel8PiT reps7 reps8Cls wits b7 b8 bWits lo m = true →
    ∀ r, r < m →
      checkLevel8ExtT reps8Cls wits b8 bWits r (reps7.get b7 (lo + r)) 128 = true
  | 0, _, _, hr => absurd hr (by omega)
  | m + 1, hok, r, hr => by
    unfold checkLevel8PiT at hok
    dsimp only at hok
    split at hok
    · rename_i hcur
      by_cases hrm : r = m
      · subst hrm; exact hcur
      · exact checkLevel8PiT_sound reps7 reps8Cls wits b7 b8 bWits lo m hok r (by omega)
    · cases hok

theorem checkLevel8LocalSliceT_sound (reps7 reps8Cls wits : NatTree) (b7 b8 bWits lo hi : Nat)
    (hok : checkLevel8LocalSliceT reps7 reps8Cls wits b7 b8 bWits lo hi = true)
    (pi : Nat) (hlo : lo ≤ pi) (hhi : pi < hi) (ext : Nat) (hext : ext < 128) :
    ∃ c : Fin 6178, IsoOrComp8 (graphOfMask 8 (liftMask 7 (reps7.get b7 pi) ext))
      (graphOfMask 8 (reps8Cls.get b8 c.val)) := by
  have hpi := checkLevel8PiT_sound reps7 reps8Cls wits b7 b8 bWits lo (hi - lo) hok (pi - lo) (by omega)
  have hadd : lo + (pi - lo) = pi := by omega
  rw [hadd] at hpi
  have he := checkLevel8ExtT_sound reps8Cls wits b8 bWits (pi - lo) (reps7.get b7 pi) 128 hpi ext hext
  let w := wits.get bWits ((pi - lo) * 128 + ext)
  let cls := w >>> 25
  let flip := (w >>> 24) &&& 1
  have hiso := checkPermPacked_sound 8 _ _ _ he.2
  refine ⟨⟨cls, he.1⟩, ?_⟩
  by_cases hf : flip = 1
  · right
    have hfb : applyFlip8 (reps8Cls.get b8 cls) flip = (0xFFFFFFF ^^^ reps8Cls.get b8 cls) := by
      simp [applyFlip8, hf]
    dsimp only [flip, cls, w] at hfb hiso
    rw [hfb] at hiso
    have hcomp : (graphOfMask 8 (reps8Cls.get b8 (w >>> 25))).comp =
        graphOfMask 8 (0xFFFFFFF ^^^ reps8Cls.get b8 (w >>> 25)) :=
      graphOfMask_comp_eq 8 _
    rw [hcomp]
    exact hiso
  · left
    have hfb : applyFlip8 (reps8Cls.get b8 cls) flip = reps8Cls.get b8 cls := by
      simp [applyFlip8, beq_false_of_ne hf]
    dsimp only [flip, cls, w] at hfb hiso
    rw [hfb] at hiso
    exact hiso

theorem level8_complete_colorSwapT (reps7 reps8Cls : NatTree) (b7 b8 : Nat)
    (hPrev : ∀ H : TwoColoring 7, ∃ pi : Nat, pi < 1044 ∧ IsoN 7 H (graphOfMask 7 (reps7.get b7 pi)))
    (hAll : ∀ pi : Nat, pi < 1044 → ∀ ext : Nat, ext < 128 →
      ∃ c : Fin 6178, IsoOrComp8 (graphOfMask 8 (liftMask 7 (reps7.get b7 pi) ext))
        (graphOfMask 8 (reps8Cls.get b8 c.val)))
    (H : TwoColoring 8) :
    ∃ c : Fin 6178, IsoOrComp8 H (graphOfMask 8 (reps8Cls.get b8 c.val)) := by
  rcases hPrev (restrictGraph H) with ⟨pi, hpi_lt, hpi_iso⟩
  rcases isoN_extend_of_restrict 7 (reps7.get b7 pi) H hpi_iso with ⟨ext, hext_lt, hext_iso⟩
  rcases hAll pi hpi_lt ext (by simpa using hext_lt) with ⟨c, hc_iso⟩
  refine ⟨c, ?_⟩
  rcases hc_iso with h1 | h2
  · left; exact isoN_trans 8 hext_iso h1
  · right; exact isoN_trans 8 hext_iso h2

/-! ### 6. Ultra-Fast Kernel Bitwise Checker (`checkPermFast`: Zero List/Fin/Mul/Div!) -/

@[inline] def triSmall : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15 | 7 => 21 | _ => 28

theorem triSmall_eq (b : Nat) (hb : b ≤ 8) : triSmall b = b * (b - 1) / 2 := by
  cases b with
  | zero => rfl
  | succ b => cases b with
  | zero => rfl
  | succ b => cases b with
  | zero => rfl
  | succ b => cases b with
  | zero => rfl
  | succ b => cases b with
  | zero => rfl
  | succ b => cases b with
  | zero => rfl
  | succ b => cases b with
  | zero => rfl
  | succ b => cases b with
  | zero => rfl
  | succ b => cases b with
  | zero => rfl
  | succ b => omega

def permMask (perm : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.lor (permMask perm k) (Nat.shiftLeft 1 (permAt perm k))

theorem testBit_permMask_iff (perm : Nat) :
    ∀ k y, (permMask perm k).testBit y = true ↔ ∃ i, i < k ∧ permAt perm i = y
  | 0, y => by simp [permMask]
  | k + 1, y => by
    unfold permMask
    change (permMask perm k ||| (1 <<< permAt perm k)).testBit y = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_permMask_iff perm k y, Nat.testBit_shiftLeft]
    constructor
    · intro h
      rcases h with ⟨i, hik, hi⟩ | h2
      · exact ⟨i, by omega, hi⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        have heq : y - permAt perm k = 0 := by
          by_cases hz : y - permAt perm k = 0
          · exact hz
          · have hf := testBit_one_of_ne_zero (y - permAt perm k) hz
            rw [hf] at h2; cases h2.2
        exact ⟨k, by omega, by omega⟩
    · intro ⟨i, hik, hi⟩
      by_cases heq : i = k
      · right
        subst heq; subst hi
        simp
      · left
        exact ⟨i, by omega, hi⟩

theorem getBit_eq_iff_testBit (m1 p1 m2 p2 : Nat) :
    Nat.beq (Nat.land (Nat.shiftRight m1 p1) 1) (Nat.land (Nat.shiftRight m2 p2) 1) = true ↔
      m1.testBit p1 = m2.testBit p2 := by
  have hb : ∀ m p, Nat.land (Nat.shiftRight m p) 1 = if m.testBit p then 1 else 0 := by
    intro m p
    change (m >>> p) &&& 1 = _
    rw [Nat.testBit, Nat.and_one_is_mod]
    have hlt : (m >>> p) % 2 < 2 := Nat.mod_lt _ (by omega)
    cases h : (m >>> p) % 2 with
    | zero => simp [h]
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp [h]
  rw [hb m1 p1, hb m2 p2]
  cases m1.testBit p1 <;> cases m2.testBit p2 <;> simp

def liftMaskAddFast (n extMask : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := match Nat.beq (Nat.land (Nat.shiftRight extMask k) 1) 1 with
      | true => Nat.lor acc (Nat.shiftLeft 1 (Nat.sub (Nat.sub n 1) k))
      | false => acc
    liftMaskAddFast n extMask k acc'

def liftMaskFast (n prevMask extMask : Nat) : Nat :=
  liftMaskAddFast n extMask n (Nat.shiftLeft prevMask n)

theorem liftMaskAddFast_eq (n extMask : Nat) :
    ∀ k acc, liftMaskAddFast n extMask k acc = liftMaskAddExt n extMask k acc
  | 0, _ => rfl
  | k + 1, acc => by
    unfold liftMaskAddFast liftMaskAddExt
    have hbit : Nat.beq (Nat.land (Nat.shiftRight extMask k) 1) 1 = extMask.testBit k := by
      have hb : Nat.land (Nat.shiftRight extMask k) 1 = if extMask.testBit k then 1 else 0 := by
        change (extMask >>> k) &&& 1 = _
        rw [Nat.testBit, Nat.and_one_is_mod]
        have hlt : (extMask >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
        cases h : (extMask >>> k) % 2 with
        | zero => simp [h]
        | succ m =>
          have hm : m = 0 := by omega
          subst hm; simp [h]
      rw [hb]
      cases extMask.testBit k <;> rfl
    rw [hbit]
    cases extMask.testBit k
    · exact liftMaskAddFast_eq n extMask k acc
    · exact liftMaskAddFast_eq n extMask k _

theorem liftMaskFast_eq (n prevMask extMask : Nat) :
    liftMaskFast n prevMask extMask = liftMask n prevMask extMask :=
  liftMaskAddFast_eq n extMask n _

def checkEdgeRow (base m1 m2 perm b pb : Nat) : Nat → Bool
  | 0 => true
  | a + 1 =>
    let pa := permAt perm a
    let e1 := Nat.land (Nat.shiftRight m1 (Nat.sub base (Nat.add (triSmall b) a))) 1
    let pos2 := match Nat.blt pa pb with
      | true => Nat.sub base (Nat.add (triSmall pb) pa)
      | false => Nat.sub base (Nat.add (triSmall pa) pb)
    let e2 := Nat.land (Nat.shiftRight m2 pos2) 1
    match Nat.beq e1 e2 with
    | true => checkEdgeRow base m1 m2 perm b pb a
    | false => false

def checkEdgesFast (base m1 m2 perm : Nat) : Nat → Bool
  | 0 => true
  | b + 1 =>
    match checkEdgeRow base m1 m2 perm b (permAt perm b) b with
    | true => checkEdgesFast base m1 m2 perm b
    | false => false

def checkPermFast (n base maskN m1 m2 perm : Nat) : Bool :=
  match Nat.beq (permMask perm n) maskN with
  | true => checkEdgesFast base m1 m2 perm n
  | false => false

theorem checkEdgeRow_sound (base m1 m2 perm b pb : Nat) :
    ∀ k, checkEdgeRow base m1 m2 perm b pb k = true →
    ∀ a, a < k →
      let pa := permAt perm a
      m1.testBit (base - (triSmall b + a)) =
      m2.testBit (if pa < pb then base - (triSmall pb + pa) else base - (triSmall pa + pb))
  | 0, _, _, ha => absurd ha (by omega)
  | k + 1, hok, a, ha => by
    unfold checkEdgeRow at hok
    have hpos :
        (match Nat.blt (permAt perm k) pb with
         | true => Nat.sub base (Nat.add (triSmall pb) (permAt perm k))
         | false => Nat.sub base (Nat.add (triSmall (permAt perm k)) pb)) =
        (if permAt perm k < pb then base - (triSmall pb + permAt perm k)
         else base - (triSmall (permAt perm k) + pb)) := by
      cases hb : Nat.blt (permAt perm k) pb with
      | true =>
        have hlt : permAt perm k < pb := by rw [← Nat.blt_eq]; exact hb
        simp [hlt]
      | false =>
        have hnl : ¬(permAt perm k < pb) := by
          intro h; rw [← Nat.blt_eq] at h; rw [hb] at h; cases h
        simp [hnl]
    dsimp only at hok
    rw [hpos] at hok
    cases heq : Nat.beq (Nat.land (Nat.shiftRight m1 (Nat.sub base (Nat.add (triSmall b) k))) 1)
        (Nat.land (Nat.shiftRight m2 (if permAt perm k < pb then base - (triSmall pb + permAt perm k)
          else base - (triSmall (permAt perm k) + pb))) 1) with
    | false => rw [heq] at hok; cases hok
    | true =>
      rw [heq] at hok
      by_cases hak : a = k
      · subst hak
        exact (getBit_eq_iff_testBit _ _ _ _).mp heq
      · exact checkEdgeRow_sound base m1 m2 perm b pb k hok a (by omega)

theorem checkEdgesFast_sound (base m1 m2 perm : Nat) :
    ∀ m, checkEdgesFast base m1 m2 perm m = true →
    ∀ b, b < m → ∀ a, a < b →
      let pa := permAt perm a
      let pb := permAt perm b
      m1.testBit (base - (triSmall b + a)) =
      m2.testBit (if pa < pb then base - (triSmall pb + pa) else base - (triSmall pa + pb))
  | 0, _, _, hb, _, _ => absurd hb (by omega)
  | m + 1, hok, b, hb, a, hab => by
    unfold checkEdgesFast at hok
    cases hrow : checkEdgeRow base m1 m2 perm m (permAt perm m) m with
    | false => rw [hrow] at hok; cases hok
    | true =>
      rw [hrow] at hok
      by_cases hbm : b = m
      · subst hbm
        exact checkEdgeRow_sound base m1 m2 perm b (permAt perm b) b hrow a hab
      · exact checkEdgesFast_sound base m1 m2 perm m hok b (by omega) a hab

theorem checkPermFast_sound (n m1 m2 perm : Nat) (hn : n ≤ 8)
    (hok : checkPermFast n (n * (n - 1) / 2 - 1) ((1 <<< n) - 1) m1 m2 perm = true) :
    IsoN n (graphOfMask n m1) (graphOfMask n m2) := by
  unfold checkPermFast at hok
  cases hm : Nat.beq (permMask perm n) ((1 <<< n) - 1) with
  | false => rw [hm] at hok; cases hok
  | true =>
    rw [hm] at hok
    have hmask : permMask perm n = (1 <<< n) - 1 := Nat.eq_of_beq_eq_true hm
    have hedges : checkEdgesFast (n * (n - 1) / 2 - 1) m1 m2 perm n = true := hok
    have hDom : ∀ i, i < n → permAt perm i < n := by
      intro i hi
      have htb : (permMask perm n).testBit (permAt perm i) = true :=
        (testBit_permMask_iff perm n (permAt perm i)).mpr ⟨i, hi, rfl⟩
      rw [hmask, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one] at htb
      simpa using htb
    let p : Fin n → Fin n := fun i => ⟨permAt perm i.val, hDom i.val i.isLt⟩
    have hSurj : ∀ y : Fin n, ∃ x : Fin n, p x = y := by
      intro y
      have htb : ((1 <<< n) - 1).testBit y.val = true := by
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
        simp [y.isLt]
      rw [← hmask] at htb
      rcases (testBit_permMask_iff perm n y.val).mp htb with ⟨i, hin, hi⟩
      exact ⟨⟨i, hin⟩, Fin.ext hi⟩
    let pinv : Fin n → Fin n := fun y => Classical.choose (hSurj y)
    have hri : ∀ y : Fin n, p (pinv y) = y := fun y => Classical.choose_spec (hSurj y)
    have hpinv_inj : ∀ y1 y2 : Fin n, pinv y1 = pinv y2 → y1 = y2 := by
      intro y1 y2 heq
      have := congrArg p heq
      rw [hri, hri] at this
      exact this
    rcases inj_fin_exists_inv n pinv hpinv_inj with ⟨q, hql, hqr⟩
    have hli : ∀ x : Fin n, pinv (p x) = x := by
      intro x
      have hpx : p x = q x := by
        have := hqr x
        calc p x = p (pinv (q x)) := by rw [this]
          _ = q x := hri (q x)
      rw [hpx, hqr]
    refine ⟨p, pinv, hli, hri, fun i j => ?_⟩
    have hpair : ∀ a b : Fin n, a.val < b.val →
        (graphOfMask n m1).adj a b = (graphOfMask n m2).adj (p a) (p b) := by
      intro a b hab
      have he := checkEdgesFast_sound (n * (n - 1) / 2 - 1) m1 m2 perm n hedges b.val b.isLt a.val hab
      have hpne : (p a).val ≠ (p b).val := fun h => by
        have : a = b := by
          have := congrArg pinv (Fin.ext h : p a = p b)
          rwa [hli, hli] at this
        omega
      have htb_b : triSmall b.val = b.val * (b.val - 1) / 2 := triSmall_eq b.val (by omega)
      have htb_pa : triSmall (permAt perm a.val) = (permAt perm a.val) * ((permAt perm a.val) - 1) / 2 :=
        triSmall_eq _ (by have := hDom a.val a.isLt; omega)
      have htb_pb : triSmall (permAt perm b.val) = (permAt perm b.val) * ((permAt perm b.val) - 1) / 2 :=
        triSmall_eq _ (by have := hDom b.val b.isLt; omega)
      dsimp only [graphOfMask, p] at he ⊢
      simp only [hab, ↓reduceIte]
      unfold edgeBit
      rw [← htb_b]
      by_cases hlt : permAt perm a.val < permAt perm b.val
      · simp only [hlt, ↓reduceIte] at he ⊢
        rw [← htb_pb]; exact he
      · have hgt : permAt perm b.val < permAt perm a.val := by
          dsimp only [p] at hpne; omega
        simp only [hlt, hgt, ↓reduceIte] at he ⊢
        rw [← htb_pa]; exact he
    by_cases hlt : i.val < j.val
    · exact hpair i j hlt
    · by_cases hgt : j.val < i.val
      · rw [(graphOfMask n m1).symm, (graphOfMask n m2).symm]
        exact hpair j i hgt
      · have hij : i = j := Fin.ext (by omega)
        subst hij
        rw [(graphOfMask n m1).irrefl, (graphOfMask n m2).irrefl]

def checkLevelExtFastT (n base maskN maxNext : Nat) (repsNext wits : NatTree) (bNext bWits nexts pi prevMask : Nat) : Nat → Bool
  | 0 => true
  | e + 1 =>
    let w := wits.get bWits (Nat.add (Nat.mul pi nexts) e)
    let cid := Nat.shiftRight w 24
    let perm := Nat.land w 0xFFFFFF
    match Nat.blt cid maxNext with
    | true =>
      match checkPermFast (Nat.add n 1) base maskN (liftMaskFast n prevMask e) (repsNext.get bNext cid) perm with
      | true => checkLevelExtFastT n base maskN maxNext repsNext wits bNext bWits nexts pi prevMask e
      | false => false
    | false => false

def checkLevelPiFastT (n base maskN maxNext : Nat) (repsPrev repsNext wits : NatTree) (bPrev bNext bWits nexts lo : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let pi := Nat.add lo rem
    match checkLevelExtFastT n base maskN maxNext repsNext wits bNext bWits nexts pi (repsPrev.get bPrev pi) nexts with
    | true => checkLevelPiFastT n base maskN maxNext repsPrev repsNext wits bPrev bNext bWits nexts lo rem
    | false => false

def checkLevelSliceFastT (n maxNext : Nat) (repsPrev repsNext wits : NatTree) (bPrev bNext bWits lo hi : Nat) : Bool :=
  checkLevelPiFastT n ((n + 1) * n / 2 - 1) ((1 <<< (n + 1)) - 1) maxNext repsPrev repsNext wits bPrev bNext bWits (1 <<< n) lo (hi - lo)

theorem checkLevelExtFastT_sound (n base maskN maxNext : Nat) (repsNext wits : NatTree) (bNext bWits nexts pi prevMask : Nat) :
    ∀ k, checkLevelExtFastT n base maskN maxNext repsNext wits bNext bWits nexts pi prevMask k = true →
    ∀ e, e < k →
      let w := wits.get bWits (pi * nexts + e)
      (w >>> 24) < maxNext ∧
      checkPermFast (n + 1) base maskN (liftMask n prevMask e)
        (repsNext.get bNext (w >>> 24)) (w &&& 0xFFFFFF) = true
  | 0, _, _, he => absurd he (by omega)
  | k + 1, hok, e, he => by
    unfold checkLevelExtFastT at hok
    dsimp only at hok
    cases hlt : Nat.blt (Nat.shiftRight (wits.get bWits (Nat.add (Nat.mul pi nexts) k)) 24) maxNext with
    | false => rw [hlt] at hok; cases hok
    | true =>
      rw [hlt] at hok
      cases hpm : checkPermFast (Nat.add n 1) base maskN (liftMaskFast n prevMask k)
          (repsNext.get bNext (Nat.shiftRight (wits.get bWits (Nat.add (Nat.mul pi nexts) k)) 24))
          (Nat.land (wits.get bWits (Nat.add (Nat.mul pi nexts) k)) 0xFFFFFF) with
      | false => rw [hpm] at hok; cases hok
      | true =>
        rw [hpm] at hok
        by_cases hek : e = k
        · subst hek
          rw [liftMaskFast_eq] at hpm
          exact ⟨by rw [← Nat.blt_eq]; exact hlt, hpm⟩
        · exact checkLevelExtFastT_sound n base maskN maxNext repsNext wits bNext bWits nexts pi prevMask k hok e (by omega)

theorem checkLevelPiFastT_sound (n base maskN maxNext : Nat) (repsPrev repsNext wits : NatTree) (bPrev bNext bWits nexts lo : Nat) :
    ∀ m, checkLevelPiFastT n base maskN maxNext repsPrev repsNext wits bPrev bNext bWits nexts lo m = true →
    ∀ r, r < m →
      checkLevelExtFastT n base maskN maxNext repsNext wits bNext bWits nexts (lo + r) (repsPrev.get bPrev (lo + r)) nexts = true
  | 0, _, _, hr => absurd hr (by omega)
  | m + 1, hok, r, hr => by
    unfold checkLevelPiFastT at hok
    dsimp only at hok
    cases hcur : checkLevelExtFastT n base maskN maxNext repsNext wits bNext bWits nexts (Nat.add lo m) (repsPrev.get bPrev (Nat.add lo m)) nexts with
    | false => rw [hcur] at hok; cases hok
    | true =>
      rw [hcur] at hok
      by_cases hrm : r = m
      · subst hrm; exact hcur
      · exact checkLevelPiFastT_sound n base maskN maxNext repsPrev repsNext wits bPrev bNext bWits nexts lo m hok r (by omega)

theorem checkLevelSliceFastT_sound (n maxNext : Nat) (hn : n + 1 ≤ 8) (repsPrev repsNext wits : NatTree) (bPrev bNext bWits lo hi : Nat)
    (hok : checkLevelSliceFastT n maxNext repsPrev repsNext wits bPrev bNext bWits lo hi = true)
    (pi : Nat) (hlo : lo ≤ pi) (hhi : pi < hi) (ext : Nat) (hext : ext < 2 ^ n) :
    let w := wits.get bWits (pi * (1 <<< n) + ext)
    let cid := w >>> 24
    cid < maxNext ∧
      IsoN (n + 1) (graphOfMask (n + 1) (liftMask n (repsPrev.get bPrev pi) ext))
        (graphOfMask (n + 1) (repsNext.get bNext cid)) := by
  have h1s : (1 <<< n) = 2 ^ n := Nat.one_shiftLeft n
  have hpi := checkLevelPiFastT_sound n ((n + 1) * n / 2 - 1) ((1 <<< (n + 1)) - 1) maxNext repsPrev repsNext wits bPrev bNext bWits (1 <<< n) lo (hi - lo) hok (pi - lo) (by omega)
  have hadd : lo + (pi - lo) = pi := by omega
  rw [hadd] at hpi
  have he := checkLevelExtFastT_sound n ((n + 1) * n / 2 - 1) ((1 <<< (n + 1)) - 1) maxNext repsNext wits bNext bWits (1 <<< n) pi (repsPrev.get bPrev pi) (1 <<< n) hpi ext (by rw [h1s]; exact hext)
  exact ⟨he.1, checkPermFast_sound (n + 1) _ _ _ hn (by simpa [Nat.add_sub_cancel] using he.2)⟩

@[inline] def applyFlip8Fast (raw flip : Nat) : Nat :=
  match Nat.beq flip 1 with
  | true => Nat.xor 0xFFFFFFF raw
  | false => raw

def checkLevel8ExtFastT (reps8Cls wits : NatTree) (b8 bWits localPi prevMask : Nat) : Nat → Bool
  | 0 => true
  | e + 1 =>
    let w := wits.get bWits (Nat.add (Nat.mul localPi 128) e)
    let cls := Nat.shiftRight w 25
    let flip := Nat.land (Nat.shiftRight w 24) 1
    let perm := Nat.land w 0xFFFFFF
    let target := applyFlip8Fast (reps8Cls.get b8 cls) flip
    match Nat.blt cls 6178 with
    | true =>
      match checkPermFast 8 27 255 (liftMaskFast 7 prevMask e) target perm with
      | true => checkLevel8ExtFastT reps8Cls wits b8 bWits localPi prevMask e
      | false => false
    | false => false

def checkLevel8PiFastT (reps7 reps8Cls wits : NatTree) (b7 b8 bWits lo : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let pi := Nat.add lo rem
    match checkLevel8ExtFastT reps8Cls wits b8 bWits rem (reps7.get b7 pi) 128 with
    | true => checkLevel8PiFastT reps7 reps8Cls wits b7 b8 bWits lo rem
    | false => false

def checkLevel8LocalSliceFastT (reps7 reps8Cls wits : NatTree) (b7 b8 bWits lo hi : Nat) : Bool :=
  checkLevel8PiFastT reps7 reps8Cls wits b7 b8 bWits lo (hi - lo)

theorem checkLevel8ExtFastT_sound (reps8Cls wits : NatTree) (b8 bWits localPi prevMask : Nat) :
    ∀ k, checkLevel8ExtFastT reps8Cls wits b8 bWits localPi prevMask k = true →
    ∀ e, e < k →
      let w := wits.get bWits (localPi * 128 + e)
      let cls := w >>> 25
      let flip := (w >>> 24) &&& 1
      cls < 6178 ∧
        checkPermFast 8 27 255 (liftMask 7 prevMask e)
          (applyFlip8Fast (reps8Cls.get b8 cls) flip) (w &&& 0xFFFFFF) = true
  | 0, _, _, he => absurd he (by omega)
  | k + 1, hok, e, he => by
    unfold checkLevel8ExtFastT at hok
    dsimp only at hok
    cases hlt : Nat.blt (Nat.shiftRight (wits.get bWits (Nat.add (Nat.mul localPi 128) k)) 25) 6178 with
    | false => rw [hlt] at hok; cases hok
    | true =>
      rw [hlt] at hok
      cases hpm : checkPermFast 8 27 255 (liftMaskFast 7 prevMask k)
          (applyFlip8Fast (reps8Cls.get b8 (Nat.shiftRight (wits.get bWits (Nat.add (Nat.mul localPi 128) k)) 25))
            (Nat.land (Nat.shiftRight (wits.get bWits (Nat.add (Nat.mul localPi 128) k)) 24) 1))
          (Nat.land (wits.get bWits (Nat.add (Nat.mul localPi 128) k)) 0xFFFFFF) with
      | false => rw [hpm] at hok; cases hok
      | true =>
        rw [hpm] at hok
        by_cases hek : e = k
        · subst hek
          rw [liftMaskFast_eq] at hpm
          exact ⟨by rw [← Nat.blt_eq]; exact hlt, hpm⟩
        · exact checkLevel8ExtFastT_sound reps8Cls wits b8 bWits localPi prevMask k hok e (by omega)

theorem checkLevel8PiFastT_sound (reps7 reps8Cls wits : NatTree) (b7 b8 bWits lo : Nat) :
    ∀ m, checkLevel8PiFastT reps7 reps8Cls wits b7 b8 bWits lo m = true →
    ∀ r, r < m →
      checkLevel8ExtFastT reps8Cls wits b8 bWits r (reps7.get b7 (lo + r)) 128 = true
  | 0, _, _, hr => absurd hr (by omega)
  | m + 1, hok, r, hr => by
    unfold checkLevel8PiFastT at hok
    dsimp only at hok
    cases hcur : checkLevel8ExtFastT reps8Cls wits b8 bWits m (reps7.get b7 (Nat.add lo m)) 128 with
    | false => rw [hcur] at hok; cases hok
    | true =>
      rw [hcur] at hok
      by_cases hrm : r = m
      · subst hrm; exact hcur
      · exact checkLevel8PiFastT_sound reps7 reps8Cls wits b7 b8 bWits lo m hok r (by omega)

theorem checkLevel8LocalSliceFastT_sound (reps7 reps8Cls wits : NatTree) (b7 b8 bWits lo hi : Nat)
    (hok : checkLevel8LocalSliceFastT reps7 reps8Cls wits b7 b8 bWits lo hi = true)
    (pi : Nat) (hlo : lo ≤ pi) (hhi : pi < hi) (ext : Nat) (hext : ext < 128) :
    ∃ c : Fin 6178, IsoOrComp8 (graphOfMask 8 (liftMask 7 (reps7.get b7 pi) ext))
      (graphOfMask 8 (reps8Cls.get b8 c.val)) := by
  have hpi := checkLevel8PiFastT_sound reps7 reps8Cls wits b7 b8 bWits lo (hi - lo) hok (pi - lo) (by omega)
  have hadd : lo + (pi - lo) = pi := by omega
  rw [hadd] at hpi
  have he := checkLevel8ExtFastT_sound reps8Cls wits b8 bWits (pi - lo) (reps7.get b7 pi) 128 hpi ext hext
  let w := wits.get bWits ((pi - lo) * 128 + ext)
  let cls := w >>> 25
  let flip := (w >>> 24) &&& 1
  have hiso := checkPermFast_sound 8 _ _ _ (by omega) he.2
  refine ⟨⟨cls, he.1⟩, ?_⟩
  by_cases hf : flip = 1
  · right
    have hfb : applyFlip8Fast (reps8Cls.get b8 cls) flip = (0xFFFFFFF ^^^ reps8Cls.get b8 cls) := by
      unfold applyFlip8Fast; rw [hf]; rfl
    dsimp only [flip, cls, w] at hfb hiso
    rw [hfb] at hiso
    have hcomp : (graphOfMask 8 (reps8Cls.get b8 (w >>> 25))).comp =
        graphOfMask 8 (0xFFFFFFF ^^^ reps8Cls.get b8 (w >>> 25)) :=
      graphOfMask_comp_eq 8 _
    rw [hcomp]
    exact hiso
  · left
    have hfb : applyFlip8Fast (reps8Cls.get b8 cls) flip = reps8Cls.get b8 cls := by
      unfold applyFlip8Fast
      have hb : Nat.beq flip 1 = false := beq_false_of_ne hf
      rw [hb]
    dsimp only [flip, cls, w] at hfb hiso
    rw [hfb] at hiso
    exact hiso

/-! ### 7. Fully Unrolled `checkPerm7U`/`checkPerm8U` + Half-Extension (`pop7 ≤ 3`) 10x Kernel Engine -/

@[inline] def eqB (base m1 m2 k pa ta pb tb : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight m1 k) 1)
    (Nat.land (Nat.shiftRight m2
      (match Nat.blt pa pb with
       | true => Nat.sub base (Nat.add tb pa)
       | false => Nat.sub base (Nat.add ta pb))) 1)

def checkPerm7U (m1 m2 perm : Nat) : Bool :=
  let p0 := Nat.land (Nat.shiftRight perm 0) 7
  let p1 := Nat.land (Nat.shiftRight perm 3) 7
  let p2 := Nat.land (Nat.shiftRight perm 6) 7
  let p3 := Nat.land (Nat.shiftRight perm 9) 7
  let p4 := Nat.land (Nat.shiftRight perm 12) 7
  let p5 := Nat.land (Nat.shiftRight perm 15) 7
  let p6 := Nat.land (Nat.shiftRight perm 18) 7
  let msk :=
    Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor
      (Nat.lor 0 (Nat.shiftLeft 1 p0))
      (Nat.shiftLeft 1 p1)) (Nat.shiftLeft 1 p2)) (Nat.shiftLeft 1 p3))
      (Nat.shiftLeft 1 p4)) (Nat.shiftLeft 1 p5)) (Nat.shiftLeft 1 p6)
  match Nat.beq msk 127 with
  | true =>
    let t0 := triSmall p0; let t1 := triSmall p1; let t2 := triSmall p2; let t3 := triSmall p3
    let t4 := triSmall p4; let t5 := triSmall p5; let t6 := triSmall p6
    let r6 :=
      match eqB 20 m1 m2 0 p5 t5 p6 t6 with | true => (
      match eqB 20 m1 m2 1 p4 t4 p6 t6 with | true => (
      match eqB 20 m1 m2 2 p3 t3 p6 t6 with | true => (
      match eqB 20 m1 m2 3 p2 t2 p6 t6 with | true => (
      match eqB 20 m1 m2 4 p1 t1 p6 t6 with | true => (
      match eqB 20 m1 m2 5 p0 t0 p6 t6 with | true => true | false => false) | false => false) | false => false) | false => false) | false => false) | false => false
    let r5 :=
      match eqB 20 m1 m2 6 p4 t4 p5 t5 with | true => (
      match eqB 20 m1 m2 7 p3 t3 p5 t5 with | true => (
      match eqB 20 m1 m2 8 p2 t2 p5 t5 with | true => (
      match eqB 20 m1 m2 9 p1 t1 p5 t5 with | true => (
      match eqB 20 m1 m2 10 p0 t0 p5 t5 with | true => true | false => false) | false => false) | false => false) | false => false) | false => false
    let r4 :=
      match eqB 20 m1 m2 11 p3 t3 p4 t4 with | true => (
      match eqB 20 m1 m2 12 p2 t2 p4 t4 with | true => (
      match eqB 20 m1 m2 13 p1 t1 p4 t4 with | true => (
      match eqB 20 m1 m2 14 p0 t0 p4 t4 with | true => true | false => false) | false => false) | false => false) | false => false
    let r3 :=
      match eqB 20 m1 m2 15 p2 t2 p3 t3 with | true => (
      match eqB 20 m1 m2 16 p1 t1 p3 t3 with | true => (
      match eqB 20 m1 m2 17 p0 t0 p3 t3 with | true => true | false => false) | false => false) | false => false
    let r2 :=
      match eqB 20 m1 m2 18 p1 t1 p2 t2 with | true => (
      match eqB 20 m1 m2 19 p0 t0 p2 t2 with | true => true | false => false) | false => false
    let r1 :=
      match eqB 20 m1 m2 20 p0 t0 p1 t1 with | true => true | false => false
    match r6 with | true => (
    match r5 with | true => (
    match r4 with | true => (
    match r3 with | true => (
    match r2 with | true => (
    match r1 with | true => true | false => false) | false => false) | false => false) | false => false) | false => false) | false => false
  | false => false

theorem checkPerm7U_eq (m1 m2 perm : Nat) :
    checkPerm7U m1 m2 perm = checkPermFast 7 20 127 m1 m2 perm := rfl

def checkPerm8U (m1 m2 perm : Nat) : Bool :=
  let p0 := Nat.land (Nat.shiftRight perm 0) 7
  let p1 := Nat.land (Nat.shiftRight perm 3) 7
  let p2 := Nat.land (Nat.shiftRight perm 6) 7
  let p3 := Nat.land (Nat.shiftRight perm 9) 7
  let p4 := Nat.land (Nat.shiftRight perm 12) 7
  let p5 := Nat.land (Nat.shiftRight perm 15) 7
  let p6 := Nat.land (Nat.shiftRight perm 18) 7
  let p7 := Nat.land (Nat.shiftRight perm 21) 7
  let msk :=
    Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor
      (Nat.lor 0 (Nat.shiftLeft 1 p0))
      (Nat.shiftLeft 1 p1)) (Nat.shiftLeft 1 p2)) (Nat.shiftLeft 1 p3))
      (Nat.shiftLeft 1 p4)) (Nat.shiftLeft 1 p5)) (Nat.shiftLeft 1 p6))
      (Nat.shiftLeft 1 p7)
  match Nat.beq msk 255 with
  | true =>
    let t0 := triSmall p0; let t1 := triSmall p1; let t2 := triSmall p2; let t3 := triSmall p3
    let t4 := triSmall p4; let t5 := triSmall p5; let t6 := triSmall p6; let t7 := triSmall p7
    let r7 :=
      match eqB 27 m1 m2 0 p6 t6 p7 t7 with | true => (
      match eqB 27 m1 m2 1 p5 t5 p7 t7 with | true => (
      match eqB 27 m1 m2 2 p4 t4 p7 t7 with | true => (
      match eqB 27 m1 m2 3 p3 t3 p7 t7 with | true => (
      match eqB 27 m1 m2 4 p2 t2 p7 t7 with | true => (
      match eqB 27 m1 m2 5 p1 t1 p7 t7 with | true => (
      match eqB 27 m1 m2 6 p0 t0 p7 t7 with | true => true | false => false) | false => false) | false => false) | false => false) | false => false) | false => false) | false => false
    let r6 :=
      match eqB 27 m1 m2 7 p5 t5 p6 t6 with | true => (
      match eqB 27 m1 m2 8 p4 t4 p6 t6 with | true => (
      match eqB 27 m1 m2 9 p3 t3 p6 t6 with | true => (
      match eqB 27 m1 m2 10 p2 t2 p6 t6 with | true => (
      match eqB 27 m1 m2 11 p1 t1 p6 t6 with | true => (
      match eqB 27 m1 m2 12 p0 t0 p6 t6 with | true => true | false => false) | false => false) | false => false) | false => false) | false => false) | false => false
    let r5 :=
      match eqB 27 m1 m2 13 p4 t4 p5 t5 with | true => (
      match eqB 27 m1 m2 14 p3 t3 p5 t5 with | true => (
      match eqB 27 m1 m2 15 p2 t2 p5 t5 with | true => (
      match eqB 27 m1 m2 16 p1 t1 p5 t5 with | true => (
      match eqB 27 m1 m2 17 p0 t0 p5 t5 with | true => true | false => false) | false => false) | false => false) | false => false) | false => false
    let r4 :=
      match eqB 27 m1 m2 18 p3 t3 p4 t4 with | true => (
      match eqB 27 m1 m2 19 p2 t2 p4 t4 with | true => (
      match eqB 27 m1 m2 20 p1 t1 p4 t4 with | true => (
      match eqB 27 m1 m2 21 p0 t0 p4 t4 with | true => true | false => false) | false => false) | false => false) | false => false
    let r3 :=
      match eqB 27 m1 m2 22 p2 t2 p3 t3 with | true => (
      match eqB 27 m1 m2 23 p1 t1 p3 t3 with | true => (
      match eqB 27 m1 m2 24 p0 t0 p3 t3 with | true => true | false => false) | false => false) | false => false
    let r2 :=
      match eqB 27 m1 m2 25 p1 t1 p2 t2 with | true => (
      match eqB 27 m1 m2 26 p0 t0 p2 t2 with | true => true | false => false) | false => false
    let r1 :=
      match eqB 27 m1 m2 27 p0 t0 p1 t1 with | true => true | false => false
    match r7 with | true => (
    match r6 with | true => (
    match r5 with | true => (
    match r4 with | true => (
    match r3 with | true => (
    match r2 with | true => (
    match r1 with | true => true | false => false) | false => false) | false => false) | false => false) | false => false) | false => false) | false => false
  | false => false

theorem checkPerm8U_eq (m1 m2 perm : Nat) :
    checkPerm8U m1 m2 perm = checkPermFast 8 27 255 m1 m2 perm := rfl

def checkLevel7ExtU (reps7 wits : NatTree) (b7 bWits pi prevMask : Nat) : Nat → Bool
  | 0 => true
  | e + 1 =>
    let w := wits.get bWits (Nat.add (Nat.mul pi 64) e)
    let cid := Nat.shiftRight w 24
    let perm := Nat.land w 0xFFFFFF
    match Nat.blt cid 1044 with
    | true =>
      match checkPerm7U (liftMaskFast 6 prevMask e) (reps7.get b7 cid) perm with
      | true => checkLevel7ExtU reps7 wits b7 bWits pi prevMask e
      | false => false
    | false => false

def checkLevel7PiU (reps6 reps7 wits : NatTree) (b6 b7 bWits lo : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let pi := Nat.add lo rem
    match checkLevel7ExtU reps7 wits b7 bWits pi (reps6.get b6 pi) 64 with
    | true => checkLevel7PiU reps6 reps7 wits b6 b7 bWits lo rem
    | false => false

def checkLevel7SliceU (reps6 reps7 wits : NatTree) (b6 b7 bWits lo hi : Nat) : Bool :=
  checkLevel7PiU reps6 reps7 wits b6 b7 bWits lo (hi - lo)

theorem checkLevel7SliceU_eq (reps6 reps7 wits : NatTree) (b6 b7 bWits lo hi : Nat) :
    checkLevel7SliceU reps6 reps7 wits b6 b7 bWits lo hi =
    checkLevelSliceFastT 6 1044 reps6 reps7 wits b6 b7 bWits lo hi := by
  have hext : ∀ pi prev k,
      checkLevel7ExtU reps7 wits b7 bWits pi prev k =
      checkLevelExtFastT 6 20 127 1044 reps7 wits b7 bWits 64 pi prev k := by
    intro pi prev k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold checkLevel7ExtU checkLevelExtFastT
      dsimp only
      rw [checkPerm7U_eq, ih]
  have hpi : ∀ m,
      checkLevel7PiU reps6 reps7 wits b6 b7 bWits lo m =
      checkLevelPiFastT 6 20 127 1044 reps6 reps7 wits b6 b7 bWits 64 lo m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold checkLevel7PiU checkLevelPiFastT
      dsimp only
      rw [hext, ih]
  exact hpi (hi - lo)

/-! ### Half-Extension (`pop7 ≤ 3`) Color-Swap Completeness for Level `7 → 8` -/

@[inline] def pop7 (e : Nat) : Nat :=
  Nat.add (Nat.land e 1)
  (Nat.add (Nat.land (Nat.shiftRight e 1) 1)
  (Nat.add (Nat.land (Nat.shiftRight e 2) 1)
  (Nat.add (Nat.land (Nat.shiftRight e 3) 1)
  (Nat.add (Nat.land (Nat.shiftRight e 4) 1)
  (Nat.add (Nat.land (Nat.shiftRight e 5) 1)
           (Nat.land (Nat.shiftRight e 6) 1))))))

def deg7 (H : TwoColoring 8) : Int :=
  listSum (List.finRange 7) (fun u => if H.adj ⟨u.val, by omega⟩ ⟨7, by omega⟩ then 1 else 0)

theorem deg7_add_comp (H : TwoColoring 8) : deg7 H + deg7 H.comp = 7 := by
  unfold deg7
  rw [← listSum_add]
  have h1 : ∀ u ∈ List.finRange 7,
      ((if H.adj ⟨u.val, by omega⟩ ⟨7, by omega⟩ then (1 : Int) else 0) +
       (if H.comp.adj ⟨u.val, by omega⟩ ⟨7, by omega⟩ then 1 else 0)) = 1 := by
    intro u _
    have hne : ((⟨u.val, by omega⟩ : Fin 8) == ⟨7, by omega⟩) = false :=
      beq_false_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    dsimp only [TwoColoring.comp]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    cases H.adj ⟨u.val, by omega⟩ ⟨7, by omega⟩ <;> rfl
  rw [listSum_congr _ _ _ h1]
  rfl

theorem pop7_eq_sum_testBit (e : Nat) :
    (pop7 e : Int) = listSum (List.finRange 7) (fun u => if e.testBit u.val then (1 : Int) else 0) := by
  have hb : ∀ k : Nat, (Nat.land (Nat.shiftRight e k) 1 : Int) = if e.testBit k then 1 else 0 := by
    intro k
    have h := getBit_eq_iff_testBit e k 1 0
    have hm : Nat.land (Nat.shiftRight e k) 1 = if e.testBit k then 1 else 0 := by
      change (e >>> k) &&& 1 = _
      rw [Nat.testBit, Nat.and_one_is_mod]
      have hlt : (e >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
      cases hq : (e >>> k) % 2 with
      | zero => simp [hq]
      | succ m =>
        have hm0 : m = 0 := by omega
        subst hm0; simp [hq]
    rw [hm]
    cases e.testBit k <;> rfl
  have h0 : (Nat.land e 1 : Int) = if e.testBit 0 then 1 else 0 := by simpa using hb 0
  unfold pop7
  have hfin : List.finRange 7 =
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
       ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] := rfl
  rw [hfin]
  have hadd : ∀ x y : Nat, ((x + y : Nat) : Int) = (x : Int) + (y : Int) := fun _ _ => by omega
  change ((Nat.land e 1 + (Nat.land (Nat.shiftRight e 1) 1 +
          (Nat.land (Nat.shiftRight e 2) 1 + (Nat.land (Nat.shiftRight e 3) 1 +
          (Nat.land (Nat.shiftRight e 4) 1 + (Nat.land (Nat.shiftRight e 5) 1 +
           Nat.land (Nat.shiftRight e 6) 1))))) : Nat) : Int) = _
  simp only [listSum, hadd, h0, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6]
  omega

theorem pop7_buildExtMask (H : TwoColoring 8) (p pinv : Fin 7 → Fin 7)
    (hli : ∀ x, pinv (p x) = x) (hri : ∀ y, p (pinv y) = y) :
    (pop7 (buildExtMask H pinv) : Int) = deg7 H := by
  rw [pop7_eq_sum_testBit]
  have hcongr : listSum (List.finRange 7) (fun u => if (buildExtMask H pinv).testBit u.val then (1 : Int) else 0) =
      listSum (List.finRange 7) (fun u => if H.adj ⟨(pinv u).val, by omega⟩ ⟨7, by omega⟩ then (1 : Int) else 0) := by
    refine listSum_congr _ _ _ (fun u _ => ?_)
    rw [buildExtMask, testBit_buildExtMaskGo 7 H pinv 7 u.val (Nat.le_refl 7) u.isLt]
  rw [hcongr]
  exact listSum_finRange_bij 7 pinv p hri hli (fun u => if H.adj ⟨u.val, by omega⟩ ⟨7, by omega⟩ then 1 else 0)

theorem isoN_comp_comp (n : Nat) (H : TwoColoring n) : H.comp.comp = H := by
  cases H with
  | mk adj symm irrefl =>
    dsimp only [TwoColoring.comp]
    congr 1; funext u v
    by_cases huv : u = v
    · subst huv; simp [irrefl]
    · have hne : (u == v) = false := beq_false_of_ne huv
      simp [hne]

theorem isoN_comp_preserve (n : Nat) {H1 H2 : TwoColoring n} (h : IsoN n H1 H2) :
    IsoN n H1.comp H2.comp := by
  rcases h with ⟨p, pinv, hli, hri, hadj⟩
  refine ⟨p, pinv, hli, hri, fun i j => ?_⟩
  dsimp only [TwoColoring.comp]
  by_cases hij : i = j
  · subst hij; simp
  · have hne1 : (i == j) = false := beq_false_of_ne hij
    have hne2 : (p i == p j) = false := beq_false_of_ne (fun hp => hij (by
      have := congrArg pinv hp; rwa [hli, hli] at this))
    simp [hne1, hne2, hadj i j]

theorem isoOrComp8_of_comp (H R : TwoColoring 8) (h : IsoOrComp8 H.comp R) : IsoOrComp8 H R := by
  rcases h with h1 | h2
  · right
    have := isoN_comp_preserve 8 h1
    rwa [isoN_comp_comp 8 H] at this
  · left
    have := isoN_comp_preserve 8 h2
    rwa [isoN_comp_comp 8 H, isoN_comp_comp 8 R] at this

def checkLevel8ExtHalfU (reps8Cls wits : NatTree) (b8 bWits localPi prevMask : Nat) : Nat → Bool
  | 0 => true
  | e + 1 =>
    match Nat.ble (pop7 e) 3 with
    | false => checkLevel8ExtHalfU reps8Cls wits b8 bWits localPi prevMask e
    | true =>
      let w := wits.get bWits (Nat.add (Nat.mul localPi 128) e)
      let cls := Nat.shiftRight w 25
      let flip := Nat.land (Nat.shiftRight w 24) 1
      let perm := Nat.land w 0xFFFFFF
      let target := applyFlip8Fast (reps8Cls.get b8 cls) flip
      match Nat.blt cls 6178 with
      | true =>
        match checkPerm8U (liftMaskFast 7 prevMask e) target perm with
        | true => checkLevel8ExtHalfU reps8Cls wits b8 bWits localPi prevMask e
        | false => false
      | false => false

def checkLevel8PiHalfU (reps7 reps8Cls wits : NatTree) (b7 b8 bWits lo : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let pi := Nat.add lo rem
    match checkLevel8ExtHalfU reps8Cls wits b8 bWits rem (reps7.get b7 pi) 128 with
    | true => checkLevel8PiHalfU reps7 reps8Cls wits b7 b8 bWits lo rem
    | false => false

def checkLevel8LocalSliceHalfU (reps7 reps8Cls wits : NatTree) (b7 b8 bWits lo hi : Nat) : Bool :=
  checkLevel8PiHalfU reps7 reps8Cls wits b7 b8 bWits lo (hi - lo)

theorem checkLevel8ExtHalfU_sound (reps8Cls wits : NatTree) (b8 bWits localPi prevMask : Nat) :
    ∀ k, checkLevel8ExtHalfU reps8Cls wits b8 bWits localPi prevMask k = true →
    ∀ e, e < k → pop7 e ≤ 3 →
      let w := wits.get bWits (localPi * 128 + e)
      let cls := w >>> 25
      let flip := (w >>> 24) &&& 1
      cls < 6178 ∧
        checkPermFast 8 27 255 (liftMask 7 prevMask e)
          (applyFlip8Fast (reps8Cls.get b8 cls) flip) (w &&& 0xFFFFFF) = true
  | 0, _, _, he, _ => absurd he (by omega)
  | k + 1, hok, e, he, hpop => by
    unfold checkLevel8ExtHalfU at hok
    dsimp only at hok
    cases hle : Nat.ble (pop7 k) 3 with
    | false =>
      rw [hle] at hok
      by_cases hek : e = k
      · subst hek
        have htr : Nat.ble (pop7 e) 3 = true := by rw [Nat.ble_eq]; exact hpop
        rw [htr] at hle; cases hle
      · exact checkLevel8ExtHalfU_sound reps8Cls wits b8 bWits localPi prevMask k hok e (by omega) hpop
    | true =>
      rw [hle] at hok
      cases hlt : Nat.blt (Nat.shiftRight (wits.get bWits (Nat.add (Nat.mul localPi 128) k)) 25) 6178 with
      | false => rw [hlt] at hok; cases hok
      | true =>
        rw [hlt] at hok
        cases hpm : checkPerm8U (liftMaskFast 7 prevMask k)
            (applyFlip8Fast (reps8Cls.get b8 (Nat.shiftRight (wits.get bWits (Nat.add (Nat.mul localPi 128) k)) 25))
              (Nat.land (Nat.shiftRight (wits.get bWits (Nat.add (Nat.mul localPi 128) k)) 24) 1))
            (Nat.land (wits.get bWits (Nat.add (Nat.mul localPi 128) k)) 0xFFFFFF) with
        | false => rw [hpm] at hok; cases hok
        | true =>
          rw [hpm] at hok
          by_cases hek : e = k
          · subst hek
            rw [checkPerm8U_eq, liftMaskFast_eq] at hpm
            exact ⟨by rw [← Nat.blt_eq]; exact hlt, hpm⟩
          · exact checkLevel8ExtHalfU_sound reps8Cls wits b8 bWits localPi prevMask k hok e (by omega) hpop

theorem checkLevel8PiHalfU_sound (reps7 reps8Cls wits : NatTree) (b7 b8 bWits lo : Nat) :
    ∀ m, checkLevel8PiHalfU reps7 reps8Cls wits b7 b8 bWits lo m = true →
    ∀ r, r < m →
      checkLevel8ExtHalfU reps8Cls wits b8 bWits r (reps7.get b7 (lo + r)) 128 = true
  | 0, _, _, hr => absurd hr (by omega)
  | m + 1, hok, r, hr => by
    unfold checkLevel8PiHalfU at hok
    dsimp only at hok
    cases hcur : checkLevel8ExtHalfU reps8Cls wits b8 bWits m (reps7.get b7 (Nat.add lo m)) 128 with
    | false => rw [hcur] at hok; cases hok
    | true =>
      rw [hcur] at hok
      by_cases hrm : r = m
      · subst hrm; exact hcur
      · exact checkLevel8PiHalfU_sound reps7 reps8Cls wits b7 b8 bWits lo m hok r (by omega)

theorem checkLevel8LocalSliceHalfU_sound (reps7 reps8Cls wits : NatTree) (b7 b8 bWits lo hi : Nat)
    (hok : checkLevel8LocalSliceHalfU reps7 reps8Cls wits b7 b8 bWits lo hi = true)
    (pi : Nat) (hlo : lo ≤ pi) (hhi : pi < hi) (ext : Nat) (hext : ext < 128) (hpop : pop7 ext ≤ 3) :
    ∃ c : Fin 6178, IsoOrComp8 (graphOfMask 8 (liftMask 7 (reps7.get b7 pi) ext))
      (graphOfMask 8 (reps8Cls.get b8 c.val)) := by
  have hpi := checkLevel8PiHalfU_sound reps7 reps8Cls wits b7 b8 bWits lo (hi - lo) hok (pi - lo) (by omega)
  have hadd : lo + (pi - lo) = pi := by omega
  rw [hadd] at hpi
  have he := checkLevel8ExtHalfU_sound reps8Cls wits b8 bWits (pi - lo) (reps7.get b7 pi) 128 hpi ext hext hpop
  let w := wits.get bWits ((pi - lo) * 128 + ext)
  let cls := w >>> 25
  let flip := (w >>> 24) &&& 1
  have hiso := checkPermFast_sound 8 _ _ _ (by omega) he.2
  refine ⟨⟨cls, he.1⟩, ?_⟩
  by_cases hf : flip = 1
  · right
    have hfb : applyFlip8Fast (reps8Cls.get b8 cls) flip = (0xFFFFFFF ^^^ reps8Cls.get b8 cls) := by
      unfold applyFlip8Fast; rw [hf]; rfl
    dsimp only [flip, cls, w] at hfb hiso
    rw [hfb] at hiso
    have hcomp : (graphOfMask 8 (reps8Cls.get b8 (w >>> 25))).comp =
        graphOfMask 8 (0xFFFFFFF ^^^ reps8Cls.get b8 (w >>> 25)) :=
      graphOfMask_comp_eq 8 _
    rw [hcomp]
    exact hiso
  · left
    have hfb : applyFlip8Fast (reps8Cls.get b8 cls) flip = reps8Cls.get b8 cls := by
      unfold applyFlip8Fast
      have hb : Nat.beq flip 1 = false := beq_false_of_ne hf
      rw [hb]
    dsimp only [flip, cls, w] at hfb hiso
    rw [hfb] at hiso
    exact hiso

theorem isoN_extend_of_restrict_deg7 (prevMask : Nat) (H : TwoColoring 8)
    (hres : IsoN 7 (restrictGraph H) (graphOfMask 7 prevMask)) :
    ∃ ext : Nat, ext < 128 ∧ (pop7 ext : Int) = deg7 H ∧
      IsoN 8 H (graphOfMask 8 (liftMask 7 prevMask ext)) := by
  rcases hres with ⟨p, pinv, hli, hri, hadj⟩
  have hpop := pop7_buildExtMask H p pinv hli hri
  rcases isoN_extend_of_restrict 7 prevMask H ⟨p, pinv, hli, hri, hadj⟩ with ⟨ext, hext_lt, hext_iso⟩
  -- Wait: isoN_extend_of_restrict uses the exact same `buildExtMask H pinv`, let's witness it directly:
  have hmain : ∃ ext : Nat, ext < 128 ∧ (pop7 ext : Int) = deg7 H ∧
      IsoN 8 H (graphOfMask 8 (liftMask 7 prevMask ext)) := by
    let ext := buildExtMask H pinv
    have hext_lt' : ext < 128 := buildExtMaskGo_lt 7 H pinv 7 (Nat.le_refl 7)
    -- Reuse the exact construction from isoN_extend_of_restrict
    let p' : Fin 8 → Fin 8 := fun i =>
      if hi : i.val < 7 then ⟨(p ⟨i.val, hi⟩).val, by omega⟩ else ⟨7, by omega⟩
    let pinv' : Fin 8 → Fin 8 := fun j =>
      if hj : j.val < 7 then ⟨(pinv ⟨j.val, hj⟩).val, by omega⟩ else ⟨7, by omega⟩
    have hli' : ∀ i : Fin 8, pinv' (p' i) = i := by
      intro i; by_cases hi : i.val < 7
      · have hp_lt : (p ⟨i.val, hi⟩).val < 7 := (p ⟨i.val, hi⟩).isLt
        simp only [p', pinv', hi, ↓reduceDIte, hp_lt]; apply Fin.ext; dsimp
        exact congrArg Fin.val (hli ⟨i.val, hi⟩)
      · have hi_eq : i.val = 7 := by omega
        have hnl : ¬(7 < 7) := Nat.lt_irrefl 7
        simp only [p', pinv', hi, hnl, ↓reduceDIte]; exact Fin.ext hi_eq.symm
    have hri' : ∀ j : Fin 8, p' (pinv' j) = j := by
      intro j; by_cases hj : j.val < 7
      · have hp_lt : (pinv ⟨j.val, hj⟩).val < 7 := (pinv ⟨j.val, hj⟩).isLt
        simp only [p', pinv', hj, ↓reduceDIte, hp_lt]; apply Fin.ext; dsimp
        exact congrArg Fin.val (hri ⟨j.val, hj⟩)
      · have hj_eq : j.val = 7 := by omega
        have hnl : ¬(7 < 7) := Nat.lt_irrefl 7
        simp only [p', pinv', hj, hnl, ↓reduceDIte]; exact Fin.ext hj_eq.symm
    have hadj' : ∀ i j : Fin 8, H.adj i j = (graphOfMask 8 (liftMask 7 prevMask ext)).adj (p' i) (p' j) := by
      intro i j; by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
      · have h1 := hadj ⟨i.val, hi⟩ ⟨j.val, hj⟩
        dsimp only [restrictGraph, graphOfMask] at h1 ⊢
        have hpi : p' i = ⟨(p ⟨i.val, hi⟩).val, by omega⟩ := by simp [p', hi]
        have hpj : p' j = ⟨(p ⟨j.val, hj⟩).val, by omega⟩ := by simp [p', hj]
        rw [hpi, hpj]
        have hi_eq : (⟨i.val, by omega⟩ : Fin 8) = i := Fin.ext rfl
        have hj_eq : (⟨j.val, by omega⟩ : Fin 8) = j := Fin.ext rfl
        rw [hi_eq, hj_eq] at h1; rw [h1]; dsimp only
        by_cases hlt : (p ⟨i.val, hi⟩).val < (p ⟨j.val, hj⟩).val
        · simp only [hlt, ↓reduceIte]
          exact (testBit_liftMask_lt 7 prevMask ext _ _ hlt (p ⟨j.val, hj⟩).isLt).symm
        · by_cases hgt : (p ⟨j.val, hj⟩).val < (p ⟨i.val, hi⟩).val
          · simp only [hlt, hgt, ↓reduceIte]
            exact (testBit_liftMask_lt 7 prevMask ext _ _ hgt (p ⟨i.val, hi⟩).isLt).symm
          · simp [hlt, hgt]
      · have hj_eq : j = ⟨7, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj_eq]
        have hpi : p' i = ⟨(p ⟨i.val, hi⟩).val, by omega⟩ := by simp [p', hi]
        have hpj : p' ⟨7, by omega⟩ = ⟨7, by omega⟩ := by
          apply Fin.ext; dsimp [p']; rw [dite_eq_right (fun h => absurd h (by omega))]
        rw [hpi, hpj]; dsimp only [graphOfMask]
        have hlt : (p ⟨i.val, hi⟩).val < 7 := (p ⟨i.val, hi⟩).isLt
        simp only [hlt, ↓reduceIte]; rw [testBit_liftMask_last 7 prevMask ext _ hlt]
        have hb := testBit_buildExtMaskGo 7 H pinv 7 (p ⟨i.val, hi⟩).val (Nat.le_refl 7) hlt
        have harg_eq : (⟨(pinv ⟨(p ⟨i.val, hi⟩).val, by omega⟩).val, by omega⟩ : Fin 8) = i := by
          apply Fin.ext; dsimp; rw [hli]
        rw [harg_eq] at hb; exact hb.symm
      · have hi_eq : i = ⟨7, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq]
        have hpi : p' ⟨7, by omega⟩ = ⟨7, by omega⟩ := by
          apply Fin.ext; dsimp [p']; rw [dite_eq_right (fun h => absurd h (by omega))]
        have hpj : p' j = ⟨(p ⟨j.val, hj⟩).val, by omega⟩ := by simp [p', hj]
        rw [hpi, hpj, H.symm]; dsimp only [graphOfMask]
        have hlt : (p ⟨j.val, hj⟩).val < 7 := (p ⟨j.val, hj⟩).isLt
        have hnl : ¬(7 < (p ⟨j.val, hj⟩).val) := by omega
        simp only [hnl, hlt, ↓reduceIte]; rw [testBit_liftMask_last 7 prevMask ext _ hlt]
        have hb := testBit_buildExtMaskGo 7 H pinv 7 (p ⟨j.val, hj⟩).val (Nat.le_refl 7) hlt
        have harg_eq : (⟨(pinv ⟨(p ⟨j.val, hj⟩).val, by omega⟩).val, by omega⟩ : Fin 8) = j := by
          apply Fin.ext; dsimp; rw [hli]
        rw [harg_eq] at hb; exact hb.symm
      · have hi_eq : i = ⟨7, by omega⟩ := Fin.ext (by dsimp; omega)
        have hj_eq : j = ⟨7, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq, hj_eq, H.irrefl]; simp [p', graphOfMask]
    exact ⟨ext, hext_lt', hpop, ⟨p', pinv', hli', hri', hadj'⟩⟩
  exact hmain

theorem level8_complete_colorSwap_halfU (reps7 reps8Cls : NatTree) (b7 b8 : Nat)
    (hPrev : ∀ H : TwoColoring 7, ∃ pi : Nat, pi < 1044 ∧ IsoN 7 H (graphOfMask 7 (reps7.get b7 pi)))
    (hHalf : ∀ pi : Nat, pi < 1044 → ∀ ext : Nat, ext < 128 → pop7 ext ≤ 3 →
      ∃ c : Fin 6178, IsoOrComp8 (graphOfMask 8 (liftMask 7 (reps7.get b7 pi) ext))
        (graphOfMask 8 (reps8Cls.get b8 c.val)))
    (H : TwoColoring 8) :
    ∃ c : Fin 6178, IsoOrComp8 H (graphOfMask 8 (reps8Cls.get b8 c.val)) := by
  have hOfLe3 : ∀ G : TwoColoring 8, deg7 G ≤ 3 →
      ∃ c : Fin 6178, IsoOrComp8 G (graphOfMask 8 (reps8Cls.get b8 c.val)) := by
    intro G hdeg
    rcases hPrev (restrictGraph G) with ⟨pi, hpi_lt, hpi_iso⟩
    rcases isoN_extend_of_restrict_deg7 (reps7.get b7 pi) G hpi_iso with ⟨ext, hext_lt, hpop_eq, hext_iso⟩
    have hpop : pop7 ext ≤ 3 := by omega
    rcases hHalf pi hpi_lt ext hext_lt hpop with ⟨c, hc_iso⟩
    refine ⟨c, ?_⟩
    rcases hc_iso with h1 | h2
    · left; exact isoN_trans 8 hext_iso h1
    · right; exact isoN_trans 8 hext_iso h2
  by_cases hd : deg7 H ≤ 3
  · exact hOfLe3 H hd
  · have hsum := deg7_add_comp H
    have hdc : deg7 H.comp ≤ 3 := by omega
    rcases hOfLe3 H.comp hdc with ⟨c, hc⟩
    exact ⟨c, isoOrComp8_of_comp H _ hc⟩

#print axioms level_completeT
#print axioms level8_complete_colorSwapT
#print axioms level8_complete_colorSwap_halfU
#print axioms checkLevel7SliceU_eq
#print axioms checkLevel8LocalSliceHalfU_sound

end FlagAlgebra
