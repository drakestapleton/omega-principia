/-
  FlagAlgebraK5.lean
  Zero-Mathlib, Zero-sorry, Zero-native_decide, Standard-Axioms-Only Lean 4.36.0
  Universal Finite-n Lifting Theorem & Fast Bitmask Evaluator for K_5 Ramsey Multiplicity (C_{89b}).

  Proves unconditionally for EVERY `n : Nat` and EVERY 2-edge-coloring `G : TwoColoring n`:
    1. `isMonoK5Bool_iff`: zero-gap equivalence with textbook monochromatic K_5 predicate.
    2. `double_count_K5_ordered`:
         `6720 * (fallingFact (n - 5) 3 : Int) * monoK5Ordered G = sumInj n 8 (k5Ordered8 ∘ induced8 G)`.
    3. `k5Ordered8_isoOrComp`: exact invariance under `IsoOrComp8`.
    4. `k5Ordered8_eq_120_fast`: exact zero-gap equality `k5Ordered8 (graphOfMask 8 m) = 120 * k5Count8Fast m`
       over the 56 unordered 5-subsets of `{0..7}`.
    5. `master_ramsey_k5_lower_bound`: lifts ANY verified integer-SOS inequality on the 6,178
       canonical 8-vertex color-swap classes + completeness over `TwoColoring 8` directly to an
       unconditional universal finite-n lower bound for ALL `n : Nat` and ALL `G : TwoColoring n`!
-/
import FlagAlgebraFastEval67

namespace FlagAlgebra

/-! ### 1. Textbook Monochromatic K_5 Predicate & Ordered Count -/

def isRedK5Bool {n : Nat} (G : TwoColoring n) (f : Fin 5 → Fin n) : Bool :=
  (List.finRange 5).all (fun i =>
    (List.finRange 5).all (fun j => if i == j then true else G.adj (f i) (f j)))

def isBlueK5Bool {n : Nat} (G : TwoColoring n) (f : Fin 5 → Fin n) : Bool :=
  (List.finRange 5).all (fun i =>
    (List.finRange 5).all (fun j => if i == j then true else !G.adj (f i) (f j)))

def isMonoK5Bool {n : Nat} (G : TwoColoring n) (f : Fin 5 → Fin n) : Bool :=
  isRedK5Bool G f || isBlueK5Bool G f

def isMonoK5Int {n : Nat} (G : TwoColoring n) (f : Fin 5 → Fin n) : Int :=
  if isMonoK5Bool G f then 1 else 0

/-- Exact zero-gap semantic equivalence with the textbook monochromatic K_5 predicate. -/
theorem isMonoK5Bool_iff {n : Nat} (G : TwoColoring n) (f : Fin 5 → Fin n) :
    isMonoK5Bool G f = true ↔
    (∀ i j : Fin 5, i ≠ j → G.adj (f i) (f j) = true) ∨
    (∀ i j : Fin 5, i ≠ j → G.adj (f i) (f j) = false) := by
  simp only [isMonoK5Bool, isRedK5Bool, isBlueK5Bool, Bool.or_eq_true, List.all_eq_true]
  constructor
  · intro h
    rcases h with hr | hb
    · left
      intro i j hij
      have := hr i (List.mem_finRange i) j (List.mem_finRange j)
      have hne : (i == j) = false := beq_false_of_ne hij
      simpa [hne] using this
    · right
      intro i j hij
      have := hb i (List.mem_finRange i) j (List.mem_finRange j)
      have hne : (i == j) = false := beq_false_of_ne hij
      simpa [hne] using this
  · intro h
    rcases h with hr | hb
    · left
      intro i _ j _
      by_cases hij : i = j
      · simp [hij]
      · have hne : (i == j) = false := beq_false_of_ne hij
        simp [hne, hr i j hij]
    · right
      intro i _ j _
      by_cases hij : i = j
      · simp [hij]
      · have hne : (i == j) = false := beq_false_of_ne hij
        simp [hne, hb i j hij]

/-- Ordered injective monochromatic K_5 tuple count in `G`.
    Note: `monoK5Ordered G / P(n, 5) = k_5(G) / C(n, 5)` identically! -/
def monoK5Ordered {n : Nat} (G : TwoColoring n) : Int :=
  sumInj n 5 (fun f => isMonoK5Int G f)

/-- Ordered injective monochromatic K_5 tuple count inside an 8-vertex graph `H` (`= 120 * k_5(H)`). -/
def k5Ordered8 (H : TwoColoring 8) : Int :=
  sumInj 8 5 (fun f => isMonoK5Int H f)

/-! ### 2. Exact Double-Counting `double_count_K5_ordered` & `IsoOrComp8` Invariance -/

private theorem nodup_filter_k5 {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    have ha : a ∉ as := (List.nodup_cons.mp hnd).1
    have has : as.Nodup := (List.nodup_cons.mp hnd).2
    cases hp : p a with
    | false => simp only [List.filter, hp]; exact nodup_filter_k5 p as has
    | true =>
      simp only [List.filter, hp]
      exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, nodup_filter_k5 p as has⟩

private theorem nodup_getElem_inj {α : Type} :
    ∀ (l : List α), l.Nodup →
    ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
    l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => absurd hi (by simp)
  | a :: as, hnd, 0, 0, _, _, _ => rfl
  | a :: as, hnd, 0, j + 1, _, hj, heq => by
    have ha : a ∉ as := (List.nodup_cons.mp hnd).1
    have hmem : as[j]'(Nat.lt_of_succ_lt_succ hj) ∈ as := List.getElem_mem ..
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact False.elim (ha (heq ▸ hmem))
  | a :: as, hnd, i + 1, 0, hi, _, heq => by
    have ha : a ∉ as := (List.nodup_cons.mp hnd).1
    have hmem : as[i]'(Nat.lt_of_succ_lt_succ hi) ∈ as := List.getElem_mem ..
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact False.elim (ha (heq.symm ▸ hmem))
  | a :: as, hnd, i + 1, j + 1, hi, hj, heq => by
    have has : as.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_inj as has i j _ _ heq)

private theorem mem_tupleToList_of_index {n : Nat} :
    ∀ {k : Nat} (f : Fin k → Fin n) (i : Fin k), f i ∈ tupleToList f
  | 0, _, i => Fin.elim0 i
  | k + 1, f, ⟨0, _⟩ => by rw [tupleToList]; exact List.mem_cons_self ..
  | k + 1, f, ⟨j + 1, hj⟩ => by
    rw [tupleToList]
    exact List.mem_cons_of_mem _ (mem_tupleToList_of_index (fun r : Fin k => f ⟨r.val + 1, by omega⟩) ⟨j, by omega⟩)

/-- Every injective `σ : Fin 5 → Fin 8` extends to a bijection `σext : Fin 8 → Fin 8`. -/
private theorem exists_bij_extend5 (σ : Fin 5 → Fin 8) (hinj : ∀ i j : Fin 5, σ i = σ j → i = j) :
    ∃ (p pinv : Fin 8 → Fin 8),
      (∀ i, pinv (p i) = i) ∧ (∀ j, p (pinv j) = j) ∧
      (∀ i : Fin 5, p ⟨i.val, by omega⟩ = σ i) := by
  let used := tupleToList σ
  have hnd_u : used.Nodup := tupleToList_nodup_of_inj σ hinj
  have hlen_u : used.length = 5 := tupleToList_length σ
  let rem := (List.finRange 8).filter (fun v => !used.contains v)
  have hnd_r : rem.Nodup := nodup_filter_k5 _ (List.finRange 8) (List.nodup_finRange 8)
  have hlen_r : rem.length = 3 := by
    have h := filter_not_contains_length (List.finRange 8) used (List.nodup_finRange 8) hnd_u
      (fun x _ => List.mem_finRange x)
    rw [List.length_finRange, hlen_u] at h
    exact h
  let p : Fin 8 → Fin 8 := fun i =>
    if h : i.val < 5 then σ ⟨i.val, h⟩
    else rem[i.val - 5]'(by omega)
  have hp_inj : ∀ i j : Fin 8, p i = p j → i = j := by
    intro i j hij
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · simp only [p, hi, hj, ↓reduceDIte] at hij
      have h1 := hinj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      exact Fin.ext (congrArg (fun x : Fin 5 => x.val) h1)
    · simp only [p, hi, hj, ↓reduceDIte] at hij
      have hmem_r : rem[j.val - 5]'(by omega) ∈ rem := List.getElem_mem ..
      have hnot_u : !used.contains (rem[j.val - 5]'(by omega)) = true := (List.mem_filter.mp hmem_r).2
      have hmem_u : σ ⟨i.val, hi⟩ ∈ used := mem_tupleToList_of_index σ ⟨i.val, hi⟩
      rw [hij] at hmem_u
      have hc := List.contains_iff_mem.mpr hmem_u
      rw [hc] at hnot_u; cases hnot_u
    · simp only [p, hi, hj, ↓reduceDIte] at hij
      have hmem_r : rem[i.val - 5]'(by omega) ∈ rem := List.getElem_mem ..
      have hnot_u : !used.contains (rem[i.val - 5]'(by omega)) = true := (List.mem_filter.mp hmem_r).2
      have hmem_u : σ ⟨j.val, hj⟩ ∈ used := mem_tupleToList_of_index σ ⟨j.val, hj⟩
      rw [← hij] at hmem_u
      have hc := List.contains_iff_mem.mpr hmem_u
      rw [hc] at hnot_u; cases hnot_u
    · simp only [p, hi, hj, ↓reduceDIte] at hij
      have hsub := nodup_getElem_inj rem hnd_r (i.val - 5) (j.val - 5) (by omega) (by omega) hij
      exact Fin.ext (by omega)
  rcases inj_fin_exists_inv 8 p hp_inj with ⟨pinv, hli, hri⟩
  refine ⟨p, pinv, hli, hri, fun i => ?_⟩
  simp only [p, i.isLt, ↓reduceDIte]

theorem sumInj_fin8_prefix5 (n : Nat) (F : (Fin 5 → Fin n) → Int) :
    sumInj n 8 (fun h => F (fun i : Fin 5 => h ⟨i.val, by omega⟩)) =
    (fallingFact (n - 5) 3 : Int) * sumInj n 5 F := by
  have hsplit := sumInjFrom_split n 5 3 [] (fun h => F (fun i : Fin 5 => h ⟨i.val, by omega⟩))
  change sumInjFrom n (5 + 3) [] _ = _
  rw [hsplit]
  have hinner : ∀ f : Fin 5 → Fin n, TupleValid [] f →
      sumInjFrom n 3 (tupleToList f ++ [])
        (fun g => F (fun i : Fin 5 => finAppend f g ⟨i.val, by omega⟩)) =
      (fallingFact (n - 5) 3 : Int) * F f := by
    intro f hf
    have hconst : (fun g : Fin 3 → Fin n => F (fun i : Fin 5 => finAppend f g ⟨i.val, by omega⟩)) =
                  (fun _ => F f) := by
      funext g; congr 1; funext i
      simp [finAppend, i.isLt]
    rw [hconst]
    have hnd : (tupleToList f ++ []).Nodup := by
      rw [List.append_nil]; exact tupleToList_nodup_of_inj f hf.1
    have hlen : (tupleToList f ++ []).length = 5 := by
      rw [List.append_nil, tupleToList_length]
    rw [sumInjFrom_const n 3 _ _ hnd, hlen]
  rw [sumInjFrom_congr_valid n 5 [] _ _ hinner, sumInjFrom_mul_left]
  rfl

/-- Exact Finite-n Double-Counting Theorem for K_5 via 8-Tuples! -/
theorem double_count_K5_ordered (n : Nat) (G : TwoColoring n) :
    6720 * (fallingFact (n - 5) 3 : Int) * monoK5Ordered G =
    sumInj n 8 (fun h => k5Ordered8 (induced8 G h)) := by
  unfold k5Ordered8 sumInj
  rw [sumInjFrom_comm]
  have heach : ∀ σ : Fin 5 → Fin 8, TupleValid [] σ →
      sumInjFrom n 8 [] (fun h => isMonoK5Int (induced8 G h) σ) =
      (fallingFact (n - 5) 3 : Int) * monoK5Ordered G := by
    intro σ hσ
    rcases exists_bij_extend5 σ hσ.1 with ⟨p, pinv, hli, hri, hp⟩
    have hperm := sumInj_perm n 8 p pinv hli hri
      (fun h => isMonoK5Int G (fun i : Fin 5 => h ⟨i.val, by omega⟩))
    have heq : (fun h : Fin 8 → Fin n => isMonoK5Int (induced8 G h) σ) =
               (fun h => isMonoK5Int G (fun i : Fin 5 => h (p ⟨i.val, by omega⟩))) := by
      funext h
      have hfn : (fun i : Fin 5 => h (p ⟨i.val, by omega⟩)) = (fun i => h (σ i)) := by
        funext i; rw [hp i]
      rw [hfn]; rfl
    unfold sumInj at hperm
    rw [heq, hperm]
    exact sumInj_fin8_prefix5 n (fun f => isMonoK5Int G f)
  rw [sumInjFrom_congr_valid 8 5 [] _ _ heach, sumInjFrom_const 8 5 [] _ List.nodup_nil]
  simp only [List.length_nil, Nat.sub_zero]
  have h6720 : (fallingFact 8 5 : Int) = 6720 := rfl
  rw [h6720, Int.mul_assoc]

theorem k5Ordered8_iso {H1 H2 : TwoColoring 8} (hiso : Iso8 H1 H2) :
    k5Ordered8 H1 = k5Ordered8 H2 := by
  rcases hiso with ⟨p, pinv, hli, hri, hadj⟩
  have hpg : H1 = permGraph8 H2 p := iso8_implies_permGraph8 p hadj
  rw [hpg]
  unfold k5Ordered8
  have heq : (fun f : Fin 5 → Fin 8 => isMonoK5Int (permGraph8 H2 p) f) =
             (fun f => isMonoK5Int H2 (fun i => p (f i))) := by
    funext f; rfl
  rw [heq]
  exact sumInj_bij_codomain 8 5 p pinv hli hri (fun f => isMonoK5Int H2 f)

theorem k5Ordered8_comp (H : TwoColoring 8) : k5Ordered8 H.comp = k5Ordered8 H := by
  unfold k5Ordered8
  refine sumInj_congr_inj 8 5 _ _ (fun f hinj => ?_)
  simp only [isMonoK5Int]
  have hb : isMonoK5Bool H.comp f = isMonoK5Bool H f := by
    apply Bool.eq_iff_iff.mpr
    rw [isMonoK5Bool_iff, isMonoK5Bool_iff]
    constructor
    · intro h; rcases h with hr | hb
      · right; intro i j hij
        have h1 := hr i j hij
        have hfne : f i ≠ f j := fun heq => hij (hinj i j heq)
        simp [TwoColoring.comp, hfne] at h1; exact h1
      · left; intro i j hij
        have h1 := hb i j hij
        have hfne : f i ≠ f j := fun heq => hij (hinj i j heq)
        simp [TwoColoring.comp, hfne] at h1; exact h1
    · intro h; rcases h with hr | hb
      · right; intro i j hij
        have hfne : f i ≠ f j := fun heq => hij (hinj i j heq)
        simp [TwoColoring.comp, hfne, hr i j hij]
      · left; intro i j hij
        have hfne : f i ≠ f j := fun heq => hij (hinj i j heq)
        simp [TwoColoring.comp, hfne, hb i j hij]
  rw [hb]

theorem k5Ordered8_isoOrComp {H1 H2 : TwoColoring 8} (h : IsoOrComp8 H1 H2) :
    k5Ordered8 H1 = k5Ordered8 H2 := by
  rcases h with hiso | hcomp
  · exact k5Ordered8_iso hiso
  · rw [k5Ordered8_iso hcomp, k5Ordered8_comp]

/-! ### 3. Pure-GMP 56-Subset Bitwise Evaluator `k5Count8Fast` & Exact Equality `k5Ordered8 = 120 * k5Count8Fast` -/

/-- All 56 strictly increasing 5-subsets `(a, b, c, d, e)` of `{0..7}`. -/
def subsets56 : List (Nat × Nat × Nat × Nat × Nat) :=
  [ (0,1,2,3,4), (0,1,2,3,5), (0,1,2,3,6), (0,1,2,3,7),
    (0,1,2,4,5), (0,1,2,4,6), (0,1,2,4,7), (0,1,2,5,6), (0,1,2,5,7), (0,1,2,6,7),
    (0,1,3,4,5), (0,1,3,4,6), (0,1,3,4,7), (0,1,3,5,6), (0,1,3,5,7), (0,1,3,6,7),
    (0,1,4,5,6), (0,1,4,5,7), (0,1,4,6,7), (0,1,5,6,7),
    (0,2,3,4,5), (0,2,3,4,6), (0,2,3,4,7), (0,2,3,5,6), (0,2,3,5,7), (0,2,3,6,7),
    (0,2,4,5,6), (0,2,4,5,7), (0,2,4,6,7), (0,2,5,6,7),
    (0,3,4,5,6), (0,3,4,5,7), (0,3,4,6,7), (0,3,5,6,7), (0,4,5,6,7),
    (1,2,3,4,5), (1,2,3,4,6), (1,2,3,4,7), (1,2,3,5,6), (1,2,3,5,7), (1,2,3,6,7),
    (1,2,4,5,6), (1,2,4,5,7), (1,2,4,6,7), (1,2,5,6,7),
    (1,3,4,5,6), (1,3,4,5,7), (1,3,4,6,7), (1,3,5,6,7), (1,4,5,6,7),
    (2,3,4,5,6), (2,3,4,5,7), (2,3,4,6,7), (2,3,5,6,7), (2,4,5,6,7), (3,4,5,6,7) ]

@[inline] def isMono5Rows (r0 r1 r2 r3 r4 r5 r6 r7 a b c d e : Nat) : Int :=
  let ra := getRow8 r0 r1 r2 r3 r4 r5 r6 r7 a
  let rb := getRow8 r0 r1 r2 r3 r4 r5 r6 r7 b
  let rc := getRow8 r0 r1 r2 r3 r4 r5 r6 r7 c
  let rd := getRow8 r0 r1 r2 r3 r4 r5 r6 r7 d
  let mde := Nat.lor (Nat.shiftLeft 1 d) (Nat.shiftLeft 1 e)
  let mcde := Nat.lor (Nat.shiftLeft 1 c) mde
  let mbcde := Nat.lor (Nat.shiftLeft 1 b) mcde
  let me := Nat.shiftLeft 1 e
  let red := Nat.beq (Nat.land ra mbcde) mbcde &&
             Nat.beq (Nat.land rb mcde) mcde &&
             Nat.beq (Nat.land rc mde) mde &&
             Nat.beq (Nat.land rd me) me
  if red then 1
  else
    let blue := Nat.beq (Nat.land ra mbcde) 0 &&
                Nat.beq (Nat.land rb mcde) 0 &&
                Nat.beq (Nat.land rc mde) 0 &&
                Nat.beq (Nat.land rd me) 0
    if blue then 1 else 0

def k5Count8Rows (r0 r1 r2 r3 r4 r5 r6 r7 : Nat) : Int :=
  listSum subsets56 (fun (a, b, c, d, e) => isMono5Rows r0 r1 r2 r3 r4 r5 r6 r7 a b c d e)

def k5Count8Fast (m : Nat) : Int :=
  k5Count8Rows (adjRow8 m 0) (adjRow8 m 1) (adjRow8 m 2) (adjRow8 m 3)
               (adjRow8 m 4) (adjRow8 m 5) (adjRow8 m 6) (adjRow8 m 7)

@[inline] def bit5 (a b c d e : Fin 8) : Nat :=
  (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) ||| (1 <<< d.val) ||| (1 <<< e.val)

private theorem testBit_one_shl_eq (v k : Nat) :
    (1 <<< v).testBit k = decide (k = v) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : v ≤ k
  · by_cases heq : k = v
    · subst heq; simp
    · have hne : k - v ≠ 0 := by omega
      have ht : (1 : Nat).testBit (k - v) = false := by
        cases hq : k - v with
        | zero => exact absurd hq hne
        | succ m =>
          rw [Nat.testBit]
          have : (1 : Nat) >>> (m + 1) = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by
            have : 2 ^ (m + 1) ≥ 2 := by
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ m + 1)
              simpa using this
            omega)
          rw [this]; rfl
      simp [hle, heq, ht]
  · have hne : k ≠ v := by omega
    simp [hle, hne]

private theorem bit5_testBit (a b c d e : Fin 8) (k : Nat) :
    (bit5 a b c d e).testBit k =
    (decide (k = a.val) || decide (k = b.val) || decide (k = c.val) || decide (k = d.val) || decide (k = e.val)) := by
  unfold bit5
  simp only [Nat.testBit_or, testBit_one_shl_eq]

private theorem land_eq_mask_iff_all (row mask : Nat) :
    (Nat.beq (Nat.land row mask) mask = true ↔ ∀ k : Nat, mask.testBit k = true → row.testBit k = true) := by
  change ((row &&& mask) == mask) = true ↔ _
  rw [beq_iff_eq]
  constructor
  · intro heq k hk
    have := congrArg (fun x => x.testBit k) heq
    rw [Nat.testBit_and, hk, Bool.and_true] at this
    exact this
  · intro hall
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    cases hm : mask.testBit k with
    | false => simp
    | true => simp [hall k hm]

private theorem land_eq_zero_iff_all (row mask : Nat) :
    (Nat.beq (Nat.land row mask) 0 = true ↔ ∀ k : Nat, mask.testBit k = true → row.testBit k = false) := by
  change ((row &&& mask) == 0) = true ↔ _
  rw [beq_iff_eq]
  constructor
  · intro heq k hk
    have := congrArg (fun x => x.testBit k) heq
    rw [Nat.testBit_and, hk, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · intro hall
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hm : mask.testBit k with
    | false => simp
    | true => simp [hall k hm]

private def tup5 {n : Nat} (a b c d e : Fin n) : Fin 5 → Fin n
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e

private theorem all_pairs5_of_upper {n : Nat} (G : TwoColoring n) (a b c d e : Fin n) (col : Bool)
    (hab : G.adj a b = col) (hac : G.adj a c = col) (had : G.adj a d = col) (hae : G.adj a e = col)
    (hbc : G.adj b c = col) (hbd : G.adj b d = col) (hbe : G.adj b e = col)
    (hcd : G.adj c d = col) (hce : G.adj c e = col) (hde : G.adj d e = col) :
    ∀ i j : Fin 5, i ≠ j → G.adj (tup5 a b c d e i) (tup5 a b c d e j) = col := by
  have hlt : ∀ i j : Fin 5, i.val < j.val → G.adj (tup5 a b c d e i) (tup5 a b c d e j) = col := by
    intro ⟨iv, hiv⟩ ⟨jv, hjv⟩ h
    dsimp at h
    rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4) with rfl | rfl | rfl | rfl | rfl <;>
    first | omega | exact hab | exact hac | exact had | exact hae
          | exact hbc | exact hbd | exact hbe | exact hcd | exact hce | exact hde
  intro i j hij
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h1 | h2
  · exact hlt i j h1
  · rw [G.symm]; exact hlt j i h2

private theorem isMono5Rows_eq (m : Nat) (a b c d e : Fin 8) :
    isMono5Rows (adjRow8 m 0) (adjRow8 m 1) (adjRow8 m 2) (adjRow8 m 3)
                (adjRow8 m 4) (adjRow8 m 5) (adjRow8 m 6) (adjRow8 m 7)
                a.val b.val c.val d.val e.val =
    isMonoK5Int (graphOfMask 8 m) (tup5 a b c d e) := by
  let G := graphOfMask 8 m
  let mde := Nat.lor (Nat.shiftLeft 1 d.val) (Nat.shiftLeft 1 e.val)
  let mcde := Nat.lor (Nat.shiftLeft 1 c.val) mde
  let mbcde := Nat.lor (Nat.shiftLeft 1 b.val) mcde
  let me := Nat.shiftLeft 1 e.val
  have hm_de : ∀ k, mde.testBit k = true ↔ k = d.val ∨ k = e.val := by
    intro k; change ((1 <<< d.val) ||| (1 <<< e.val)).testBit k = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shl_eq, testBit_one_shl_eq, decide_eq_true_eq, decide_eq_true_eq]
  have hm_cde : ∀ k, mcde.testBit k = true ↔ k = c.val ∨ k = d.val ∨ k = e.val := by
    intro k; change ((1 <<< c.val) ||| mde).testBit k = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shl_eq, decide_eq_true_eq, hm_de]
  have hm_bcde : ∀ k, mbcde.testBit k = true ↔ k = b.val ∨ k = c.val ∨ k = d.val ∨ k = e.val := by
    intro k; change ((1 <<< b.val) ||| mcde).testBit k = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shl_eq, decide_eq_true_eq, hm_cde]
  have hm_e : ∀ k, me.testBit k = true ↔ k = e.val := by
    intro k; change (1 <<< e.val).testBit k = true ↔ _
    rw [testBit_one_shl_eq, decide_eq_true_eq]
  unfold isMono5Rows
  dsimp only
  rw [getRow8_adjRow8, getRow8_adjRow8, getRow8_adjRow8, getRow8_adjRow8]
  let red : Bool :=
    Nat.beq (Nat.land (adjRow8 m a.val) mbcde) mbcde &&
    Nat.beq (Nat.land (adjRow8 m b.val) mcde) mcde &&
    Nat.beq (Nat.land (adjRow8 m c.val) mde) mde &&
    Nat.beq (Nat.land (adjRow8 m d.val) me) me
  let blue : Bool :=
    Nat.beq (Nat.land (adjRow8 m a.val) mbcde) 0 &&
    Nat.beq (Nat.land (adjRow8 m b.val) mcde) 0 &&
    Nat.beq (Nat.land (adjRow8 m c.val) mde) 0 &&
    Nat.beq (Nat.land (adjRow8 m d.val) me) 0
  change (if red = true then (1 : Int) else if blue = true then 1 else 0) = isMonoK5Int G (tup5 a b c d e)
  have hsh : ∀ (u v : Fin 8), (adjRow8 m u.val).testBit v.val = G.adj u v := fun u v => adjRow8_testBit m u v
  have hred_iff : red = true ↔ (∀ i j : Fin 5, i ≠ j → G.adj (tup5 a b c d e i) (tup5 a b c d e j) = true) := by
    dsimp only [red]
    simp only [Bool.and_eq_true, land_eq_mask_iff_all]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
      exact all_pairs5_of_upper G a b c d e true
        (by rw [← hsh]; exact ha b.val ((hm_bcde _).mpr (Or.inl rfl)))
        (by rw [← hsh]; exact ha c.val ((hm_bcde _).mpr (Or.inr (Or.inl rfl))))
        (by rw [← hsh]; exact ha d.val ((hm_bcde _).mpr (Or.inr (Or.inr (Or.inl rfl)))))
        (by rw [← hsh]; exact ha e.val ((hm_bcde _).mpr (Or.inr (Or.inr (Or.inr rfl)))))
        (by rw [← hsh]; exact hb c.val ((hm_cde _).mpr (Or.inl rfl)))
        (by rw [← hsh]; exact hb d.val ((hm_cde _).mpr (Or.inr (Or.inl rfl))))
        (by rw [← hsh]; exact hb e.val ((hm_cde _).mpr (Or.inr (Or.inr rfl))))
        (by rw [← hsh]; exact hc d.val ((hm_de _).mpr (Or.inl rfl)))
        (by rw [← hsh]; exact hc e.val ((hm_de _).mpr (Or.inr rfl)))
        (by rw [← hsh]; exact hd e.val ((hm_e _).mpr rfl))
    · intro hall
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro k hk
        rcases (hm_bcde k).mp hk with rfl | rfl | rfl | rfl
        · rw [hsh]; exact hall ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by cases h)
        · rw [hsh]; exact hall ⟨0, by omega⟩ ⟨2, by omega⟩ (fun h => by cases h)
        · rw [hsh]; exact hall ⟨0, by omega⟩ ⟨3, by omega⟩ (fun h => by cases h)
        · rw [hsh]; exact hall ⟨0, by omega⟩ ⟨4, by omega⟩ (fun h => by cases h)
      · intro k hk
        rcases (hm_cde k).mp hk with rfl | rfl | rfl
        · rw [hsh]; exact hall ⟨1, by omega⟩ ⟨2, by omega⟩ (fun h => by cases h)
        · rw [hsh]; exact hall ⟨1, by omega⟩ ⟨3, by omega⟩ (fun h => by cases h)
        · rw [hsh]; exact hall ⟨1, by omega⟩ ⟨4, by omega⟩ (fun h => by cases h)
      · intro k hk
        rcases (hm_de k).mp hk with rfl | rfl
        · rw [hsh]; exact hall ⟨2, by omega⟩ ⟨3, by omega⟩ (fun h => by cases h)
        · rw [hsh]; exact hall ⟨2, by omega⟩ ⟨4, by omega⟩ (fun h => by cases h)
      · intro k hk
        rw [(hm_e k).mp hk, hsh]
        exact hall ⟨3, by omega⟩ ⟨4, by omega⟩ (fun h => by cases h)
  have hblue_iff : blue = true ↔ (∀ i j : Fin 5, i ≠ j → G.adj (tup5 a b c d e i) (tup5 a b c d e j) = false) := by
    dsimp only [blue]
    simp only [Bool.and_eq_true, land_eq_zero_iff_all]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
      exact all_pairs5_of_upper G a b c d e false
        (by rw [← hsh]; exact ha b.val ((hm_bcde _).mpr (Or.inl rfl)))
        (by rw [← hsh]; exact ha c.val ((hm_bcde _).mpr (Or.inr (Or.inl rfl))))
        (by rw [← hsh]; exact ha d.val ((hm_bcde _).mpr (Or.inr (Or.inr (Or.inl rfl)))))
        (by rw [← hsh]; exact ha e.val ((hm_bcde _).mpr (Or.inr (Or.inr (Or.inr rfl)))))
        (by rw [← hsh]; exact hb c.val ((hm_cde _).mpr (Or.inl rfl)))
        (by rw [← hsh]; exact hb d.val ((hm_cde _).mpr (Or.inr (Or.inl rfl))))
        (by rw [← hsh]; exact hb e.val ((hm_cde _).mpr (Or.inr (Or.inr rfl))))
        (by rw [← hsh]; exact hc d.val ((hm_de _).mpr (Or.inl rfl)))
        (by rw [← hsh]; exact hc e.val ((hm_de _).mpr (Or.inr rfl)))
        (by rw [← hsh]; exact hd e.val ((hm_e _).mpr rfl))
    · intro hall
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro k hk
        rcases (hm_bcde k).mp hk with rfl | rfl | rfl | rfl
        · rw [hsh]; exact hall ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by cases h)
        · rw [hsh]; exact hall ⟨0, by omega⟩ ⟨2, by omega⟩ (fun h => by cases h)
        · rw [hsh]; exact hall ⟨0, by omega⟩ ⟨3, by omega⟩ (fun h => by cases h)
        · rw [hsh]; exact hall ⟨0, by omega⟩ ⟨4, by omega⟩ (fun h => by cases h)
      · intro k hk
        rcases (hm_cde k).mp hk with rfl | rfl | rfl
        · rw [hsh]; exact hall ⟨1, by omega⟩ ⟨2, by omega⟩ (fun h => by cases h)
        · rw [hsh]; exact hall ⟨1, by omega⟩ ⟨3, by omega⟩ (fun h => by cases h)
        · rw [hsh]; exact hall ⟨1, by omega⟩ ⟨4, by omega⟩ (fun h => by cases h)
      · intro k hk
        rcases (hm_de k).mp hk with rfl | rfl
        · rw [hsh]; exact hall ⟨2, by omega⟩ ⟨3, by omega⟩ (fun h => by cases h)
        · rw [hsh]; exact hall ⟨2, by omega⟩ ⟨4, by omega⟩ (fun h => by cases h)
      · intro k hk
        rw [(hm_e k).mp hk, hsh]
        exact hall ⟨3, by omega⟩ ⟨4, by omega⟩ (fun h => by cases h)
  unfold isMonoK5Int
  cases hr : red with
  | true =>
    have hm : isMonoK5Bool G (tup5 a b c d e) = true := (isMonoK5Bool_iff G (tup5 a b c d e)).mpr (Or.inl (hred_iff.mp hr))
    rw [hm]; rfl
  | false =>
    cases hb : blue with
    | true =>
      have hm : isMonoK5Bool G (tup5 a b c d e) = true := (isMonoK5Bool_iff G (tup5 a b c d e)).mpr (Or.inr (hblue_iff.mp hb))
      rw [hm]; rfl
    | false =>
      have hm : isMonoK5Bool G (tup5 a b c d e) = false := by
        cases hm' : isMonoK5Bool G (tup5 a b c d e) with
        | false => rfl
        | true =>
          rcases (isMonoK5Bool_iff G (tup5 a b c d e)).mp hm' with h1 | h2
          · have := hred_iff.mpr h1; rw [hr] at this; cases this
          · have := hblue_iff.mpr h2; rw [hb] at this; cases this
      rw [hm]; rfl

private theorem sumInj_count_subset5 (S : Nat) (hS_lt : S < 256)
    (hcard : ((List.finRange 8).filter (fun v : Fin 8 => S.testBit v.val)).length = 5) :
    sumInj 8 5 (fun f => if bit5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) == S then (1 : Int) else 0) = 120 := by
  have hcount_S : ∀ (k : Nat) (used : List (Fin 8)),
      used.Nodup → (∀ x ∈ used, S.testBit x.val = true) → used.length + k = 5 →
      sumInjFrom 8 k used (fun g =>
        if (∀ i : Fin k, S.testBit (g i).val = true) then (1 : Int) else 0) =
      ((fallingFact k k : Nat) : Int) := by
    intro k
    induction k with
    | zero =>
      intro used _ _ _
      simp only [sumInjFrom, fallingFact]
      have : ∀ i : Fin 0, S.testBit (Fin.elim0 i : Fin 8).val = true := fun i => Fin.elim0 i
      simp [this]
    | succ k ih =>
      intro used hnd hsub hlen
      rw [sumInjFrom_succ, listSum_filter]
      have hterm : ∀ v : Fin 8,
          (if !used.contains v then
            sumInjFrom 8 k (v :: used) (fun g =>
              if ∀ i : Fin (k + 1), S.testBit (finCons v g i).val = true then (1 : Int) else 0)
           else 0) =
          if !used.contains v && S.testBit v.val then ((fallingFact k k : Nat) : Int) else 0 := by
        intro v
        cases hu : used.contains v with
        | true => simp
        | false =>
          simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
          cases hSv : S.testBit v.val with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            apply sumInjFrom_zero; intro g
            apply ite_eq_right_iff.mpr; intro hall
            have := hall ⟨0, by omega⟩; dsimp only [finCons] at this; rw [hSv] at this; cases this
          | true =>
            simp only [↓reduceIte]
            have hv_not : v ∉ used := fun hm => by
              have := List.contains_iff_mem.mpr hm; rw [hu] at this; cases this
            have hnd' : (v :: used).Nodup := List.nodup_cons.mpr ⟨hv_not, hnd⟩
            have hsub' : ∀ x ∈ v :: used, S.testBit x.val = true := by
              intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
              · exact hSv
              · exact hsub x hx'
            have heq_f : ∀ g : Fin k → Fin 8,
                (if ∀ i : Fin (k + 1), S.testBit (finCons v g i).val = true then (1 : Int) else 0) =
                (if ∀ i : Fin k, S.testBit (g i).val = true then (1 : Int) else 0) := by
              intro g
              have hiff : (∀ i : Fin (k + 1), S.testBit (finCons v g i).val = true) ↔
                          (∀ i : Fin k, S.testBit (g i).val = true) := by
                constructor
                · intro h i; exact h ⟨i.val + 1, by omega⟩
                · intro h ⟨iv, hiv⟩; cases iv with
                  | zero => exact hSv
                  | succ j => exact h ⟨j, by omega⟩
              by_cases hp : ∀ i : Fin k, S.testBit (g i).val = true
              · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr hp) hn),
                    ite_eq_left_iff.mpr (fun hn => absurd hp hn)]
              · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hp),
                    ite_eq_right_iff.mpr (fun h => absurd h hp)]
            rw [sumInjFrom_congr_eq 8 k (v :: used) _ _ heq_f]
            exact ih (v :: used) hnd' hsub' (by simp; omega)
      rw [listSum_congr _ _ _ (fun v _ => hterm v), ← listSum_filter, listSum_const]
      have hlen_filt : ((List.finRange 8).filter (fun v : Fin 8 => !used.contains v && S.testBit v.val)).length = k + 1 := by
        have hfl : (List.finRange 8).filter (fun v : Fin 8 => !used.contains v && S.testBit v.val) =
            ((List.finRange 8).filter (fun v : Fin 8 => S.testBit v.val)).filter (fun v : Fin 8 => !used.contains v) := by
          rw [List.filter_filter]
        rw [hfl]
        have hnd_S : ((List.finRange 8).filter (fun v : Fin 8 => S.testBit v.val)).Nodup :=
          nodup_filter_k5 _ (List.finRange 8) (List.nodup_finRange 8)
        have hsub_S : ∀ x ∈ used, x ∈ (List.finRange 8).filter (fun v : Fin 8 => S.testBit v.val) := by
          intro x hx; rw [List.mem_filter]; exact ⟨List.mem_finRange x, hsub x hx⟩
        rw [filter_not_contains_length _ used hnd_S hnd hsub_S, hcard]; omega
      rw [hlen_filt]
      have hff : fallingFact (k + 1) (k + 1) = (k + 1) * fallingFact k k := by
        show (k + 1) * fallingFact (k + 1 - 1) k = (k + 1) * fallingFact k k; simp
      rw [hff]; simp [Int.natCast_mul]
  have hbit5_iff : ∀ f : Fin 5 → Fin 8, (∀ i j : Fin 5, f i = f j → i = j) →
      ((bit5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) == S) = true ↔
       (∀ i : Fin 5, S.testBit (f i).val = true)) := by
    intro f hinj
    rw [beq_iff_eq]
    constructor
    · intro heq i
      rw [← heq, bit5_testBit]
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | 3 => simp
      | 4 => simp
    · intro hall
      let lS := (List.finRange 8).filter (fun v : Fin 8 => S.testBit v.val)
      let lf := tupleToList f
      have hnd_lS : lS.Nodup := nodup_filter_k5 _ (List.finRange 8) (List.nodup_finRange 8)
      have hnd_lf : lf.Nodup := tupleToList_nodup_of_inj f hinj
      have hsub : ∀ x ∈ lf, x ∈ lS := by
        intro x hx
        have hex : ∃ i : Fin 5, f i = x := by
          have : ∀ {k : Nat} (g : Fin k → Fin 8) (x : Fin 8), x ∈ tupleToList g → ∃ i : Fin k, g i = x := by
            intro k; induction k with
            | zero => intro _ _ h; cases h
            | succ k ihk =>
              intro g x h; rw [tupleToList] at h
              rcases List.mem_cons.mp h with rfl | hr
              · exact ⟨⟨0, by omega⟩, rfl⟩
              · rcases ihk _ _ hr with ⟨j, hj⟩; exact ⟨⟨j.val + 1, by omega⟩, hj⟩
          exact this f x hx
        rcases hex with ⟨i, rfl⟩
        exact List.mem_filter.mpr ⟨List.mem_finRange _, hall i⟩
      have hlen_rem : (lS.filter (fun v => !lf.contains v)).length = 0 := by
        rw [filter_not_contains_length lS lf hnd_lS hnd_lf hsub, hcard, tupleToList_length]
      have hnil := List.eq_nil_of_length_eq_zero hlen_rem
      apply Nat.eq_of_testBit_eq; intro k
      rw [bit5_testBit]
      by_cases hk8 : k < 8
      · let vk : Fin 8 := ⟨k, hk8⟩
        cases hSk : S.testBit k with
        | false =>
          apply Bool.eq_false_iff.mpr; intro ht
          simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
          have htrue : S.testBit k = true := by
            rcases ht with (((h | h) | h) | h) | h <;> rw [h]
            · exact hall ⟨0, by omega⟩
            · exact hall ⟨1, by omega⟩
            · exact hall ⟨2, by omega⟩
            · exact hall ⟨3, by omega⟩
            · exact hall ⟨4, by omega⟩
          rw [hSk] at htrue; cases htrue
        | true =>
          have hmem_lS : vk ∈ lS := List.mem_filter.mpr ⟨List.mem_finRange vk, hSk⟩
          have hnot_rem : vk ∉ lS.filter (fun v => !lf.contains v) := by rw [hnil]; intro h; cases h
          have hc : lf.contains vk = true := by
            cases hc' : lf.contains vk with
            | true => rfl
            | false =>
              exfalso; apply hnot_rem
              exact List.mem_filter.mpr ⟨hmem_lS, by rw [hc']; rfl⟩
          have hmem_lf : vk ∈ lf := List.contains_iff_mem.mp hc
          have hmem5 : vk = f ⟨0, by omega⟩ ∨ vk = f ⟨1, by omega⟩ ∨ vk = f ⟨2, by omega⟩ ∨ vk = f ⟨3, by omega⟩ ∨ vk = f ⟨4, by omega⟩ := by
            have hlf_eq : lf = [f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩, f ⟨4, by omega⟩] := rfl
            rw [hlf_eq] at hmem_lf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_lf
            exact hmem_lf
          rcases hmem5 with h | h | h | h | h <;> (have hv := congrArg Fin.val h; dsimp [vk] at hv; simp [hv])
      · have hSk : S.testBit k = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 256 ≤ 2 ^ k := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 8 ≤ k)
            simpa using this
          have hdiv : S / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
          rw [hdiv]; rfl
        rw [hSk]
        have h0 : decide (k = (f ⟨0, by omega⟩).val) = false := decide_eq_false (by have := (f ⟨0, by omega⟩).isLt; omega)
        have h1 : decide (k = (f ⟨1, by omega⟩).val) = false := decide_eq_false (by have := (f ⟨1, by omega⟩).isLt; omega)
        have h2 : decide (k = (f ⟨2, by omega⟩).val) = false := decide_eq_false (by have := (f ⟨2, by omega⟩).isLt; omega)
        have h3 : decide (k = (f ⟨3, by omega⟩).val) = false := decide_eq_false (by have := (f ⟨3, by omega⟩).isLt; omega)
        have h4 : decide (k = (f ⟨4, by omega⟩).val) = false := decide_eq_false (by have := (f ⟨4, by omega⟩).isLt; omega)
        rw [h0, h1, h2, h3, h4]; rfl
  have hcongr : sumInj 8 5 (fun f => if bit5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) == S then (1 : Int) else 0) =
                sumInj 8 5 (fun f => if (∀ i : Fin 5, S.testBit (f i).val = true) then (1 : Int) else 0) := by
    refine sumInj_congr_inj 8 5 _ _ (fun f hinj => ?_)
    have hiff := hbit5_iff f hinj
    by_cases hp : ∀ i : Fin 5, S.testBit (f i).val = true
    · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr hp) hn),
          ite_eq_left_iff.mpr (fun hn => absurd hp hn)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hp),
          ite_eq_right_iff.mpr (fun h => absurd h hp)]
  rw [hcongr]
  exact hcount_S 5 [] List.nodup_nil (fun _ h => by cases h) rfl

private theorem isMonoK5Int_eq_of_bit5 (H : TwoColoring 8) (f : Fin 5 → Fin 8)
    (hinj : ∀ i j : Fin 5, f i = f j → i = j)
    (a b c d e : Fin 8) (hord : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧ d.val < e.val)
    (hmask : bit5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) = bit5 a b c d e) :
    isMonoK5Int H f = isMonoK5Int H (tup5 a b c d e) := by
  have hginj : ∀ i j : Fin 5, tup5 a b c d e i = tup5 a b c d e j → i = j := by
    intro ⟨iv, hiv⟩ ⟨jv, hjv⟩ heq
    have hv := congrArg Fin.val heq
    match iv, jv with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 2 | 1, 3 | 1, 4
    | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 4
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 => dsimp [tup5] at hv; omega
  have hmem : ∀ x : Fin 8, (∃ i : Fin 5, f i = x) ↔ (∃ j : Fin 5, tup5 a b c d e j = x) := by
    intro x
    have htb := congrArg (fun n => n.testBit x.val) hmask
    rw [bit5_testBit, bit5_testBit] at htb
    constructor
    · rintro ⟨i, rfl⟩
      have ht : (decide ((f i).val = (f ⟨0, by omega⟩).val) || decide ((f i).val = (f ⟨1, by omega⟩).val) ||
                 decide ((f i).val = (f ⟨2, by omega⟩).val) || decide ((f i).val = (f ⟨3, by omega⟩).val) ||
                 decide ((f i).val = (f ⟨4, by omega⟩).val)) = true := by
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp
      rw [htb] at ht
      simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
      rcases ht with (((h | h) | h) | h) | h
      · exact ⟨⟨0, by omega⟩, Fin.ext h.symm⟩
      · exact ⟨⟨1, by omega⟩, Fin.ext h.symm⟩
      · exact ⟨⟨2, by omega⟩, Fin.ext h.symm⟩
      · exact ⟨⟨3, by omega⟩, Fin.ext h.symm⟩
      · exact ⟨⟨4, by omega⟩, Fin.ext h.symm⟩
    · rintro ⟨j, rfl⟩
      have ht : (decide ((tup5 a b c d e j).val = a.val) || decide ((tup5 a b c d e j).val = b.val) ||
                 decide ((tup5 a b c d e j).val = c.val) || decide ((tup5 a b c d e j).val = d.val) ||
                 decide ((tup5 a b c d e j).val = e.val)) = true := by
        rcases j with ⟨jv, hjv⟩
        match jv with
        | 0 => simp [tup5] | 1 => simp [tup5] | 2 => simp [tup5] | 3 => simp [tup5] | 4 => simp [tup5]
      rw [← htb] at ht
      simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
      rcases ht with (((h | h) | h) | h) | h
      · exact ⟨⟨0, by omega⟩, Fin.ext h.symm⟩
      · exact ⟨⟨1, by omega⟩, Fin.ext h.symm⟩
      · exact ⟨⟨2, by omega⟩, Fin.ext h.symm⟩
      · exact ⟨⟨3, by omega⟩, Fin.ext h.symm⟩
      · exact ⟨⟨4, by omega⟩, Fin.ext h.symm⟩
  unfold isMonoK5Int
  have hb : isMonoK5Bool H f = isMonoK5Bool H (tup5 a b c d e) := by
    apply Bool.eq_iff_iff.mpr
    rw [isMonoK5Bool_iff, isMonoK5Bool_iff]
    constructor
    · intro h; rcases h with hr | hb
      · left; intro i j hij
        rcases (hmem (tup5 a b c d e i)).mpr ⟨i, rfl⟩ with ⟨i', hi'⟩
        rcases (hmem (tup5 a b c d e j)).mpr ⟨j, rfl⟩ with ⟨j', hj'⟩
        have hne' : i' ≠ j' := fun heq => hij (hginj i j (by rw [← hi', ← hj', heq]))
        rw [← hi', ← hj']; exact hr i' j' hne'
      · right; intro i j hij
        rcases (hmem (tup5 a b c d e i)).mpr ⟨i, rfl⟩ with ⟨i', hi'⟩
        rcases (hmem (tup5 a b c d e j)).mpr ⟨j, rfl⟩ with ⟨j', hj'⟩
        have hne' : i' ≠ j' := fun heq => hij (hginj i j (by rw [← hi', ← hj', heq]))
        rw [← hi', ← hj']; exact hb i' j' hne'
    · intro h; rcases h with hr | hb
      · left; intro i j hij
        rcases (hmem (f i)).mp ⟨i, rfl⟩ with ⟨i', hi'⟩
        rcases (hmem (f j)).mp ⟨j, rfl⟩ with ⟨j', hj'⟩
        have hne' : i' ≠ j' := fun heq => hij (hinj i j (by rw [← hi', ← hj', heq]))
        rw [← hi', ← hj']; exact hr i' j' hne'
      · right; intro i j hij
        rcases (hmem (f i)).mp ⟨i, rfl⟩ with ⟨i', hi'⟩
        rcases (hmem (f j)).mp ⟨j, rfl⟩ with ⟨j', hj'⟩
        have hne' : i' ≠ j' := fun heq => hij (hinj i j (by rw [← hi', ← hj', heq]))
        rw [← hi', ← hj']; exact hb i' j' hne'
  rw [hb]

/-- Pure-kernel check that every 5-bit mask in `0..255` of popcount 5 appears in `subsets56` exactly once. -/
private def checkPop5 (S : Nat) : Bool :=
  ((List.finRange 8).filter (fun v : Fin 8 => S.testBit v.val)).length == 5

private def bit5Nat (t : Nat × Nat × Nat × Nat × Nat) : Nat :=
  (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2.1) ||| (1 <<< t.2.2.2.1) ||| (1 <<< t.2.2.2.2)

private def checkSubsets56Elems : Bool :=
  subsets56.all (fun (a, b, c, d, e) =>
    a < b && b < c && c < d && d < e && e < 8 &&
    bit5Nat (a, b, c, d, e) < 256 &&
    checkPop5 (bit5Nat (a, b, c, d, e)))

private def checkPop5Range (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let S := lo + k
    let ok := if checkPop5 S then (subsets56.filter (fun t => bit5Nat t == S)).length == 1 else true
    if ok then checkPop5Range lo k else false

private theorem checkPop5Range_sound (lo : Nat) :
    ∀ cnt, checkPop5Range lo cnt = true →
    ∀ S, lo ≤ S → S < lo + cnt → checkPop5 S = true →
    (subsets56.filter (fun t => bit5Nat t == S)).length = 1
  | 0, _, _, h1, h2, _ => by omega
  | k + 1, hok, S, h1, h2, hpop => by
    unfold checkPop5Range at hok; dsimp only at hok
    cases hc : (if checkPop5 (lo + k) = true then (subsets56.filter (fun t => bit5Nat t == lo + k)).length == 1 else true) with
    | false => rw [hc] at hok; cases hok
    | true =>
      rw [hc] at hok; simp only [↓reduceIte] at hok
      by_cases hS : S = lo + k
      · subst hS; simp only [hpop, ↓reduceIte, beq_iff_eq] at hc; exact hc
      · exact checkPop5Range_sound lo k hok S h1 (by omega) hpop

private theorem subsets56_elems_ok : checkSubsets56Elems = true := by rfl
private theorem pop5_c0 : checkPop5Range 0 32 = true := by rfl
private theorem pop5_c1 : checkPop5Range 32 32 = true := by rfl
private theorem pop5_c2 : checkPop5Range 64 32 = true := by rfl
private theorem pop5_c3 : checkPop5Range 96 32 = true := by rfl
private theorem pop5_c4 : checkPop5Range 128 32 = true := by rfl
private theorem pop5_c5 : checkPop5Range 160 32 = true := by rfl
private theorem pop5_c6 : checkPop5Range 192 32 = true := by rfl
private theorem pop5_c7 : checkPop5Range 224 32 = true := by rfl

private theorem subsets56_uniq (S : Nat) (hS : S < 256) (hpop : checkPop5 S = true) :
    (subsets56.filter (fun t => bit5Nat t == S)).length = 1 := by
  by_cases h0 : S < 32
  · exact checkPop5Range_sound 0 32 pop5_c0 S (by omega) (by omega) hpop
  · by_cases h1 : S < 64
    · exact checkPop5Range_sound 32 32 pop5_c1 S (by omega) (by omega) hpop
    · by_cases h2 : S < 96
      · exact checkPop5Range_sound 64 32 pop5_c2 S (by omega) (by omega) hpop
      · by_cases h3 : S < 128
        · exact checkPop5Range_sound 96 32 pop5_c3 S (by omega) (by omega) hpop
        · by_cases h4 : S < 160
          · exact checkPop5Range_sound 128 32 pop5_c4 S (by omega) (by omega) hpop
          · by_cases h5 : S < 192
            · exact checkPop5Range_sound 160 32 pop5_c5 S (by omega) (by omega) hpop
            · by_cases h6 : S < 224
              · exact checkPop5Range_sound 192 32 pop5_c6 S (by omega) (by omega) hpop
              · exact checkPop5Range_sound 224 32 pop5_c7 S (by omega) (by omega) hpop

private theorem listSum_ind_eq_one {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = 1 →
    listSum l (fun x => if p x then (1 : Int) else 0) = 1
  | [], h => by simp at h
  | a :: as, h => by
    cases hpa : p a with
    | false =>
      simp only [List.filter, hpa] at h
      simp only [listSum, hpa, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      exact listSum_ind_eq_one p as h
    | true =>
      simp only [List.filter, hpa, List.length_cons] at h
      have h0 : (as.filter p).length = 0 := by omega
      have hnil := List.eq_nil_of_length_eq_zero h0
      have hrest : listSum as (fun x => if p x then (1 : Int) else 0) = 0 := by
        have hfalse : ∀ x ∈ as, p x = false := by
          intro x hx
          cases hpx : p x with
          | false => rfl
          | true =>
            have : x ∈ as.filter p := List.mem_filter.mpr ⟨hx, hpx⟩
            rw [hnil] at this; cases this
        rw [listSum_congr as _ (fun _ => 0) (fun x hx => by simp [hfalse x hx])]
        exact listSum_zero as
      simp only [listSum, hpa, ↓reduceIte, hrest, Int.add_zero]

private theorem bit5_lt_256 (v0 v1 v2 v3 v4 : Fin 8) : bit5 v0 v1 v2 v3 v4 < 256 := by
  unfold bit5
  have hsh : ∀ v : Fin 8, (1 <<< v.val) < 256 := by
    intro v; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have := Nat.pow_lt_pow_right (by omega : 1 < 2) v.isLt; simpa using this
  have h1 : ∀ {x y : Nat}, x < 256 → y < 256 → (x ||| y) < 256 := fun hx hy => Nat.or_lt_two_pow (n := 8) hx hy
  exact h1 (h1 (h1 (h1 (hsh v0) (hsh v1)) (hsh v2)) (hsh v3)) (hsh v4)

private theorem bit5_pop5 (f : Fin 5 → Fin 8) (hinj : ∀ i j : Fin 5, f i = f j → i = j) :
    checkPop5 (bit5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩)) = true := by
  unfold checkPop5
  rw [beq_iff_eq]
  let S := bit5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩)
  let lf := tupleToList f
  have hnd_lf : lf.Nodup := tupleToList_nodup_of_inj f hinj
  have heq_f : ∀ v : Fin 8, S.testBit v.val = lf.contains v := by
    intro v
    have hlf_eq : lf = [f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩, f ⟨4, by omega⟩] := rfl
    rw [hlf_eq]
    simp only [S, bit5_testBit, List.contains_cons, List.contains_nil, Bool.or_false]
    have hdec : ∀ u : Fin 8, decide (v.val = u.val) = (v == u) := by
      intro u
      by_cases h : v = u
      · subst h; simp
      · have hv : v.val ≠ u.val := fun he => h (Fin.ext he)
        simp [hv, beq_false_of_ne h]
    simp only [hdec]
    cases (v == f ⟨0, by omega⟩) <;> cases (v == f ⟨1, by omega⟩) <;>
    cases (v == f ⟨2, by omega⟩) <;> cases (v == f ⟨3, by omega⟩) <;>
    cases (v == f ⟨4, by omega⟩) <;> rfl
  have hfilt_eq : (List.finRange 8).filter (fun v : Fin 8 => S.testBit v.val) =
                  (List.finRange 8).filter (fun v : Fin 8 => lf.contains v) := by
    congr 1; funext v; exact heq_f v
  rw [hfilt_eq]
  have hcomp := filter_not_contains_length (List.finRange 8) lf (List.nodup_finRange 8) hnd_lf
    (fun x _ => List.mem_finRange x)
  have hpart : ∀ (l : List (Fin 8)) (p : Fin 8 → Bool),
      (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
    intro l p; induction l with
    | nil => rfl
    | cons a as iha => cases hp : p a <;> simp [List.filter, hp] <;> omega
  have hp := hpart (List.finRange 8) (fun v => lf.contains v)
  rw [List.length_finRange, tupleToList_length] at hcomp
  rw [List.length_finRange] at hp
  omega

/-- Exact zero-gap equivalence: `k5Ordered8 (graphOfMask 8 m) = 120 * k5Count8Fast m`! -/
theorem k5Ordered8_eq_120_fast (m : Nat) :
    k5Ordered8 (graphOfMask 8 m) = 120 * k5Count8Fast m := by
  let H := graphOfMask 8 m
  have helems := subsets56_elems_ok
  unfold checkSubsets56Elems at helems
  rw [List.all_eq_true] at helems
  have hpart : ∀ f : Fin 5 → Fin 8, (∀ i j : Fin 5, f i = f j → i = j) →
      isMonoK5Int H f =
      listSum subsets56 (fun t =>
        if bit5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) == bit5Nat t
        then isMonoK5Int H f else 0) := by
    intro f hinj
    let S := bit5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩)
    have hSlt : S < 256 := bit5_lt_256 ..
    have hpop : checkPop5 S = true := bit5_pop5 f hinj
    have huniq := subsets56_uniq S hSlt hpop
    have h1 := listSum_ind_eq_one (fun t => bit5Nat t == S) subsets56 huniq
    calc isMonoK5Int H f
        = isMonoK5Int H f * listSum subsets56 (fun t => if bit5Nat t == S then (1 : Int) else 0) := by
          rw [h1, Int.mul_one]
      _ = listSum subsets56 (fun t => isMonoK5Int H f * (if bit5Nat t == S then (1 : Int) else 0)) :=
          (listSum_mul_left subsets56 (isMonoK5Int H f) _).symm
      _ = listSum subsets56 (fun t => if S == bit5Nat t then isMonoK5Int H f else 0) := by
          refine listSum_congr subsets56 _ _ (fun t _ => ?_)
          have hcomm : (S == bit5Nat t) = (bit5Nat t == S) := by
            by_cases h : S = bit5Nat t
            · rw [h]
            · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
          rw [hcomm]
          cases (bit5Nat t == S) <;> simp
  have hswap : ∀ l : List (Nat × Nat × Nat × Nat × Nat),
      sumInj 8 5 (fun f => listSum l (fun t =>
        if bit5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) == bit5Nat t
        then isMonoK5Int H f else 0)) =
      listSum l (fun t => sumInj 8 5 (fun f =>
        if bit5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) == bit5Nat t
        then isMonoK5Int H f else 0)) := by
    intro l; induction l with
    | nil =>
      simp only [listSum]; unfold sumInj; rw [sumInjFrom_const 8 5 [] 0 List.nodup_nil]; omega
    | cons t ts iht =>
      simp only [listSum]; unfold sumInj at iht ⊢; rw [sumInjFrom_add]; exact congrArg (_ + ·) iht
  unfold k5Ordered8 k5Count8Fast k5Count8Rows
  rw [sumInj_congr_inj 8 5 _ _ hpart, hswap, ← listSum_mul_left]
  refine listSum_congr subsets56 _ _ (fun t ht => ?_)
  rcases t with ⟨a, b, c, d, e⟩
  have hok := helems (a, b, c, d, e) ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, he8⟩, hlt256⟩, hpop⟩
  let fa : Fin 8 := ⟨a, by omega⟩; let fb : Fin 8 := ⟨b, by omega⟩; let fc : Fin 8 := ⟨c, by omega⟩
  let fd : Fin 8 := ⟨d, by omega⟩; let fe : Fin 8 := ⟨e, by omega⟩
  have hbit_eq : bit5Nat (a, b, c, d, e) = bit5 fa fb fc fd fe := rfl
  have hconst : sumInj 8 5 (fun f =>
      if bit5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) == bit5 fa fb fc fd fe
      then isMonoK5Int H f else 0) =
      sumInj 8 5 (fun f =>
      isMonoK5Int H (tup5 fa fb fc fd fe) *
      (if bit5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) == bit5 fa fb fc fd fe
       then (1 : Int) else 0)) := by
    refine sumInj_congr_inj 8 5 _ _ (fun f hinj => ?_)
    cases hc' : (bit5 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) == bit5 fa fb fc fd fe) with
    | false => simp
    | true =>
      simp only [↓reduceIte, Int.mul_one]
      exact isMonoK5Int_eq_of_bit5 H f hinj fa fb fc fd fe ⟨hab, hbc, hcd, hde⟩ (beq_iff_eq.mp hc')
  rw [hbit_eq, hconst]
  unfold sumInj
  rw [sumInjFrom_mul_left]
  have hcnt := sumInj_count_subset5 (bit5 fa fb fc fd fe) hlt256 (beq_iff_eq.mp hpop)
  unfold sumInj at hcnt
  rw [hcnt, Int.mul_comm, ← isMono5Rows_eq m fa fb fc fd fe]

/-! ### 4. Master Unconditional Finite-n Universal Theorem for K_5 Ramsey Multiplicity (C_{89b}) -/

/-- MASTER UNIVERSAL FINITE-n THEOREM FOR RAMSEY MULTIPLICITY OF K_5 (C_{89b}):
    For EVERY `n : Nat` and EVERY 2-edge-coloring `G : TwoColoring n`, given:
      (1) completeness of the 6,178 canonical 8-vertex color-swap representatives `Rep8`, and
      (2) exact integer-SOS inequality on all 6,178 representatives:
            `C_DEN * 6 * k5Ordered8 (Rep8 c) - evalTermsSymColor terms (Rep8 c) ≥ C_NUM`,
    we unconditionally obtain:
      `40320 * C_DEN * (fallingFact (n - 5) 3 : Int) * monoK5Ordered G + 80640 * totalOverlapErr terms n ≥ C_NUM * (fallingFact n 8 : Int)`.
    Since `P(n, 8) = P(n, 5) * P(n - 5, 3)`, dividing by `40320 * C_DEN * P(n, 8)` yields
      `k_5(G) / C(n, 5) ≥ C_NUM / (40320 * C_DEN) - O(1 / n)` for ALL `n → ∞`! -/
theorem master_ramsey_k5_lower_bound
    (terms : List FlagTerm)
    (C_DEN C_NUM : Int)
    (Rep8 : Fin 6178 → TwoColoring 8)
    (hComp : ∀ H : TwoColoring 8, ∃ c : Fin 6178, IsoOrComp8 H (Rep8 c))
    (hCert : ∀ c : Fin 6178,
      C_DEN * 6 * k5Ordered8 (Rep8 c) - evalTermsSymColor terms (Rep8 c) ≥ C_NUM)
    (n : Nat) (G : TwoColoring n) :
    40320 * C_DEN * (fallingFact (n - 5) 3 : Int) * monoK5Ordered G +
      80640 * totalOverlapErr terms n ≥ C_NUM * (fallingFact n 8 : Int) := by
  have hpt : ∀ h : Fin 8 → Fin n,
      C_NUM ≤ C_DEN * 6 * k5Ordered8 (induced8 G h) - evalTermsSymColor terms (induced8 G h) := by
    intro h
    rcases hComp (induced8 G h) with ⟨c, hc⟩
    rw [k5Ordered8_isoOrComp hc, evalTermsSymColor_isoOrComp terms hc]
    exact hCert c
  have hsum := sumInjFrom_le n 8 [] (fun _ => C_NUM)
    (fun h => C_DEN * 6 * k5Ordered8 (induced8 G h) - evalTermsSymColor terms (induced8 G h)) hpt
  rw [sumInjFrom_const n 8 [] C_NUM List.nodup_nil] at hsum
  simp only [List.length_nil, Nat.sub_zero] at hsum
  rw [sumInjFrom_sub, sumInjFrom_mul_left] at hsum
  have hdc := double_count_K5_ordered n G
  have hsq := sumInj_evalTermsSymColor_ge n G terms
  unfold sumInj at hdc hsq
  have hk5_scale : (C_DEN * 6) * sumInjFrom n 8 [] (fun h => k5Ordered8 (induced8 G h)) =
      40320 * C_DEN * (fallingFact (n - 5) 3 : Int) * monoK5Ordered G := by
    rw [← hdc]
    have h1 : C_DEN * 6 * (6720 * (fallingFact (n - 5) 3 : Int) * monoK5Ordered G) =
              C_DEN * (6 * 6720) * (fallingFact (n - 5) 3 : Int) * monoK5Ordered G := by
      simp only [Int.mul_assoc]
    have h2 : (6 : Int) * 6720 = 40320 := rfl
    have h3 : C_DEN * 40320 = 40320 * C_DEN := Int.mul_comm ..
    rw [h1, h2, h3]
  have hcomm_c : (fallingFact n 8 : Int) * C_NUM = C_NUM * (fallingFact n 8 : Int) := Int.mul_comm ..
  omega

/-- Exact scaling bridge for `k5Count8Fast`: `C_DEN * 6 * k5Ordered8 (graphOfMask 8 m) = C_DEN * 720 * k5Count8Fast m`. -/
theorem k5_fast_lhs_eq (C_DEN : Int) (m : Nat) :
    C_DEN * 6 * k5Ordered8 (graphOfMask 8 m) = C_DEN * 720 * k5Count8Fast m := by
  rw [k5Ordered8_eq_120_fast m]
  have h1 : C_DEN * 6 * (120 * k5Count8Fast m) = C_DEN * (6 * 120) * k5Count8Fast m := by
    simp only [Int.mul_assoc]
  rw [h1]; rfl

#print axioms isMonoK5Bool_iff
#print axioms double_count_K5_ordered
#print axioms k5Ordered8_eq_120_fast
#print axioms master_ramsey_k5_lower_bound

end FlagAlgebra
