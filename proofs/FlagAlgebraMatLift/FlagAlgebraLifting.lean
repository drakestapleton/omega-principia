/-
  FlagAlgebraLifting.lean
  Zero-Mathlib, Zero-sorry, Zero-native_decide, Standard-Axioms-Only Lean 4.36.0
  Master Finite-n Universal Lifting Theorem for K_7 Ramsey Multiplicity (C_{89d}).

  Connects `cauchy_schwarz_flag_sq` (FlagAlgebraCore) and `double_count_K7` / `sumInj_perm`
  (FlagAlgebraBridge) to any list of integer-weighted flag-square terms across all four N=8
  families `(0,4)`, `(2,5)`, `(4,6)`, `(6,7)`, lifting a verified inequality on the 6,178
  canonical 8-vertex color-swap classes directly to an UNCONDITIONAL universal lower bound
  for EVERY `n ≥ 8` and EVERY 2-edge-coloring `G : TwoColoring n`!
-/
import FlagAlgebraCore
import FlagAlgebraBridge

namespace FlagAlgebra

/-! ### 1. Codomain Bijection Invariance, Commutation, and Fin 8 Surjectivity -/

theorem listSum_finRange_bij (n : Nat) (p pinv : Fin n → Fin n)
    (hli : ∀ i, pinv (p i) = i) (hri : ∀ i, p (pinv i) = i) (f : Fin n → Int) :
    listSum (List.finRange n) (fun x => f (p x)) = listSum (List.finRange n) f := by
  have hind : ∀ x : Fin n,
      f x = listSum (List.finRange n) (fun r => if p r == x then f (p r) else 0) := by
    intro x
    have huniq : ∀ l : List (Fin n), l.Nodup →
        listSum l (fun r => if p r == x then f (p r) else 0) =
        if pinv x ∈ l then f x else 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a as iha =>
        intro hnd
        have ha_not : a ∉ as := (List.nodup_cons.mp hnd).1
        have has_nd : as.Nodup := (List.nodup_cons.mp hnd).2
        simp only [listSum, iha has_nd]
        by_cases hpa : a = pinv x
        · subst hpa; simp [hri, ha_not]
        · have hne : (p a == x) = false := beq_false_of_ne (fun heq => by
            apply hpa; have := congrArg pinv heq; simpa [hli] using this)
          have hmem : (pinv x ∈ a :: as) ↔ (pinv x ∈ as) := by
            simp [List.mem_cons, Ne.symm hpa]
          simp [hne, hmem]
    rw [huniq (List.finRange n) (List.nodup_finRange n)]
    simp [List.mem_finRange]
  symm
  calc listSum (List.finRange n) f
      = listSum (List.finRange n) (fun x =>
          listSum (List.finRange n) (fun r => if p r == x then f (p r) else 0)) :=
        listSum_congr _ _ _ (fun x _ => hind x)
    _ = listSum (List.finRange n) (fun r =>
          listSum (List.finRange n) (fun x => if p r == x then f (p r) else 0)) :=
        listSum_comm _ _ _
    _ = listSum (List.finRange n) (fun r => f (p r)) := by
        refine listSum_congr _ _ _ (fun r _ => ?_)
        have huniq2 : ∀ l : List (Fin n), l.Nodup →
            listSum l (fun x => if p r == x then f (p r) else 0) =
            if p r ∈ l then f (p r) else 0 := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a as iha =>
            intro hnd
            have ha_not : a ∉ as := (List.nodup_cons.mp hnd).1
            have has_nd : as.Nodup := (List.nodup_cons.mp hnd).2
            simp only [listSum, iha has_nd]
            by_cases hpa : p r = a
            · subst hpa; simp [ha_not]
            · have hne : (p r == a) = false := beq_false_of_ne hpa
              simp [hne, List.mem_cons, hpa]
        rw [huniq2 (List.finRange n) (List.nodup_finRange n)]
        simp [List.mem_finRange]

theorem contains_map_bij {n : Nat} (p pinv : Fin n → Fin n)
    (hli : ∀ i, pinv (p i) = i) (l : List (Fin n)) (v : Fin n) :
    (l.map p).contains (p v) = l.contains v := by
  induction l with
  | nil => rfl
  | cons a as iha =>
    simp only [List.map_cons, List.contains_cons, iha]
    by_cases hva : v = a
    · subst hva; simp
    · have h1 : (v == a) = false := beq_false_of_ne hva
      have h2 : (p v == p a) = false := beq_false_of_ne (fun heq => by
        apply hva; have := congrArg pinv heq; simpa [hli] using this)
      simp [h1, h2]

theorem sumInjFrom_bij_codomain (n : Nat) (p pinv : Fin n → Fin n)
    (hli : ∀ i, pinv (p i) = i) (hri : ∀ i, p (pinv i) = i) :
    ∀ (k : Nat) (used : List (Fin n)) (F : (Fin k → Fin n) → Int),
    sumInjFrom n k used (fun f => F (fun i => p (f i))) =
    sumInjFrom n k (used.map p) F
  | 0, used, F => by
    simp only [sumInjFrom]
    congr 1; funext i; exact Fin.elim0 i
  | k + 1, used, F => by
    rw [sumInjFrom_succ, sumInjFrom_succ, listSum_filter, listSum_filter]
    rw [← listSum_finRange_bij n p pinv hli hri (fun v =>
      if !(used.map p).contains v then sumInjFrom n k (v :: used.map p) (fun g => F (finCons v g)) else 0)]
    refine listSum_congr _ _ _ (fun v _ => ?_)
    rw [contains_map_bij p pinv hli used v]
    cases hc : !used.contains v with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      have h1 : (fun g : Fin k → Fin n => F (fun i => p (finCons v g i))) =
                (fun g => F (finCons (p v) (fun j => p (g j)))) := by
        funext g; congr 1; funext i
        cases i with
        | mk iv hiv =>
          cases iv with
          | zero => rfl
          | succ j => rfl
      rw [h1]
      exact sumInjFrom_bij_codomain n p pinv hli hri k (v :: used) (fun g => F (finCons (p v) g))

theorem sumInj_bij_codomain (n k : Nat) (p pinv : Fin n → Fin n)
    (hli : ∀ i, pinv (p i) = i) (hri : ∀ i, p (pinv i) = i)
    (F : (Fin k → Fin n) → Int) :
    sumInj n k (fun f => F (fun i => p (f i))) = sumInj n k F :=
  sumInjFrom_bij_codomain n p pinv hli hri k [] F

theorem sumInjFrom_comm (n1 : Nat) :
    ∀ (k1 : Nat) (u1 : List (Fin n1)) (n2 k2 : Nat) (u2 : List (Fin n2))
      (F : (Fin k1 → Fin n1) → (Fin k2 → Fin n2) → Int),
    sumInjFrom n1 k1 u1 (fun f => sumInjFrom n2 k2 u2 (fun g => F f g)) =
    sumInjFrom n2 k2 u2 (fun g => sumInjFrom n1 k1 u1 (fun f => F f g))
  | 0, _, _, _, _, _ => rfl
  | k1 + 1, u1, n2, k2, u2, F => by
    rw [sumInjFrom_succ]
    have ih : ∀ v ∈ (List.finRange n1).filter (fun v => !u1.contains v),
        sumInjFrom n1 k1 (v :: u1) (fun f => sumInjFrom n2 k2 u2 (fun g => F (finCons v f) g)) =
        sumInjFrom n2 k2 u2 (fun g => sumInjFrom n1 k1 (v :: u1) (fun f => F (finCons v f) g)) :=
      fun v _ => sumInjFrom_comm n1 k1 (v :: u1) n2 k2 u2 (fun f g => F (finCons v f) g)
    rw [listSum_congr _ _ _ ih]
    -- Commute outer listSum over l1 with sumInjFrom n2 k2 u2!
    have hcomm_list : ∀ (l : List (Fin n1)) (G : Fin n1 → (Fin k2 → Fin n2) → Int),
        listSum l (fun v => sumInjFrom n2 k2 u2 (fun g => G v g)) =
        sumInjFrom n2 k2 u2 (fun g => listSum l (fun v => G v g)) := by
      intro l G
      induction l with
      | nil =>
        simp only [listSum]
        have hz : ∀ (m : Nat) (um : List (Fin n2)), sumInjFrom n2 m um (fun _ => (0 : Int)) = 0 := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro um
            rw [sumInjFrom_succ, listSum_congr _ _ _ (fun w _ => ihm (w :: um)), listSum_const]
            omega
        exact (hz k2 u2).symm
      | cons a as iha =>
        simp only [listSum, iha, sumInjFrom_add]
    rw [hcomm_list]
    rfl

theorem nodup_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    have ha : a ∉ as := (List.nodup_cons.mp hnd).1
    have has : as.Nodup := (List.nodup_cons.mp hnd).2
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj f hinj as has⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    exact ha (hinj x a hfx ▸ hx)

/-- Pigeonhole on `Fin n`: every injective map `Fin n → Fin n` is surjective and hence has a 2-sided inverse! -/
theorem inj_fin_exists_inv (n : Nat) (σ : Fin n → Fin n)
    (hinj : ∀ i j : Fin n, σ i = σ j → i = j) :
    ∃ σinv : Fin n → Fin n, (∀ i, σinv (σ i) = i) ∧ (∀ j, σ (σinv j) = j) := by
  have hsurj : ∀ j : Fin n, ∃ i : Fin n, σ i = j := by
    intro j
    let img := (List.finRange n).map σ
    have hnd_img : img.Nodup := nodup_map_of_inj σ hinj (List.finRange n) (List.nodup_finRange n)
    have hlen_filt := filter_not_contains_length (List.finRange n) img
      (List.nodup_finRange n) hnd_img (fun x _ => List.mem_finRange x)
    have hlen0 : ((List.finRange n).filter (fun v => !img.contains v)).length = 0 := by
      rw [hlen_filt, List.length_finRange, List.length_map, List.length_finRange]
      omega
    have hnil : (List.finRange n).filter (fun v => !img.contains v) = [] :=
      List.eq_nil_of_length_eq_zero hlen0
    have hnot_filt : j ∉ (List.finRange n).filter (fun v => !img.contains v) := by
      rw [hnil]; intro h; cases h
    have hcontains : img.contains j = true := by
      cases hc : img.contains j with
      | true => rfl
      | false =>
        exfalso; apply hnot_filt
        rw [List.mem_filter]
        refine ⟨List.mem_finRange j, ?_⟩
        rw [hc]; rfl
    have hmem : j ∈ img := List.contains_iff_mem.mp hcontains
    rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let σinv : Fin n → Fin n := fun j => Classical.choose (hsurj j)
  have hri : ∀ j, σ (σinv j) = j := fun j => Classical.choose_spec (hsurj j)
  have hli : ∀ i, σinv (σ i) = i := fun i => hinj _ _ (hri (σ i))
  exact ⟨σinv, hli, hri⟩

/-! ### 2. Exact Bitmask Flag Evaluators for All Four N=8 Families -/

inductive FlagFam where
  | fam04  -- t = 0, s = 4 (typeMask = 0, weights len 64)
  | fam25  -- t = 2, s = 3 (typeMask = 1 i.e. red edge, weights len 512)
  | fam46  -- t = 4, s = 2 (typeMask = 6-bit mask, weights len 512)
  | fam67  -- t = 6, s = 1 (typeMask = 15-bit mask, weights len 64)

def FlagFam.t : FlagFam → Nat
  | .fam04 => 0
  | .fam25 => 2
  | .fam46 => 4
  | .fam67 => 6

def FlagFam.s : FlagFam → Nat
  | .fam04 => 4
  | .fam25 => 3
  | .fam46 => 2
  | .fam67 => 1

theorem FlagFam.t_add_2s (fam : FlagFam) : fam.t + (fam.s + fam.s) = 8 := by
  cases fam <;> rfl

/-- Integer-weighted flag-square term with certified uniform weight bound `W`. -/
structure FlagTerm where
  fam : FlagFam
  typeMask : Nat
  weights : Array Int
  W : Int
  hW_nonneg : 0 ≤ W
  hW_bound : ∀ m : Nat, -W ≤ weights.getD m 0 ∧ weights.getD m 0 ≤ W

/-- Canonical bit helpers matching flag8_build.om's exact edge encoding. -/
@[inline] def bbit (b : Bool) (shift : Nat) : Nat := if b then (1 <<< shift) else 0

/-- 6-bit graph mask on 4 vertices (u0, u1, u2, u3): bit order (0,1),(0,2),(1,2),(0,3),(1,3),(2,3). -/
def mask4 {n : Nat} (G : TwoColoring n) (u : Fin 4 → Fin n) : Nat :=
  bbit (G.adj (u ⟨0, by omega⟩) (u ⟨1, by omega⟩)) 5 |||
  bbit (G.adj (u ⟨0, by omega⟩) (u ⟨2, by omega⟩)) 4 |||
  bbit (G.adj (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) 3 |||
  bbit (G.adj (u ⟨0, by omega⟩) (u ⟨3, by omega⟩)) 2 |||
  bbit (G.adj (u ⟨1, by omega⟩) (u ⟨3, by omega⟩)) 1 |||
  bbit (G.adj (u ⟨2, by omega⟩) (u ⟨3, by omega⟩)) 0

/-- 15-bit graph mask on 6 vertices matching flag8_build.om's bit layout:
    edge (a, b) (a < b < 6) has bit position `14 - (b*(b-1)/2 + a)`. -/
def mask6 {n : Nat} (G : TwoColoring n) (r : Fin 6 → Fin n) : Nat :=
  bbit (G.adj (r ⟨0, by omega⟩) (r ⟨1, by omega⟩)) 14 |||
  bbit (G.adj (r ⟨0, by omega⟩) (r ⟨2, by omega⟩)) 13 |||
  bbit (G.adj (r ⟨1, by omega⟩) (r ⟨2, by omega⟩)) 12 |||
  bbit (G.adj (r ⟨0, by omega⟩) (r ⟨3, by omega⟩)) 11 |||
  bbit (G.adj (r ⟨1, by omega⟩) (r ⟨3, by omega⟩)) 10 |||
  bbit (G.adj (r ⟨2, by omega⟩) (r ⟨3, by omega⟩))  9 |||
  bbit (G.adj (r ⟨0, by omega⟩) (r ⟨4, by omega⟩))  8 |||
  bbit (G.adj (r ⟨1, by omega⟩) (r ⟨4, by omega⟩))  7 |||
  bbit (G.adj (r ⟨2, by omega⟩) (r ⟨4, by omega⟩))  6 |||
  bbit (G.adj (r ⟨3, by omega⟩) (r ⟨4, by omega⟩))  5 |||
  bbit (G.adj (r ⟨0, by omega⟩) (r ⟨5, by omega⟩))  4 |||
  bbit (G.adj (r ⟨1, by omega⟩) (r ⟨5, by omega⟩))  3 |||
  bbit (G.adj (r ⟨2, by omega⟩) (r ⟨5, by omega⟩))  2 |||
  bbit (G.adj (r ⟨3, by omega⟩) (r ⟨5, by omega⟩))  1 |||
  bbit (G.adj (r ⟨4, by omega⟩) (r ⟨5, by omega⟩))  0

/-- 9-bit extension mask for (2, 5): 6 cross edges (u0,u1,u2 -> r0,r1) + 3 internal edges (u0,u1,u2). -/
def extMask25 {n : Nat} (G : TwoColoring n) (r : Fin 2 → Fin n) (u : Fin 3 → Fin n) : Nat :=
  bbit (G.adj (r ⟨0, by omega⟩) (u ⟨0, by omega⟩)) 8 |||
  bbit (G.adj (r ⟨1, by omega⟩) (u ⟨0, by omega⟩)) 7 |||
  bbit (G.adj (r ⟨0, by omega⟩) (u ⟨1, by omega⟩)) 6 |||
  bbit (G.adj (r ⟨1, by omega⟩) (u ⟨1, by omega⟩)) 5 |||
  bbit (G.adj (r ⟨0, by omega⟩) (u ⟨2, by omega⟩)) 4 |||
  bbit (G.adj (r ⟨1, by omega⟩) (u ⟨2, by omega⟩)) 3 |||
  bbit (G.adj (u ⟨0, by omega⟩) (u ⟨1, by omega⟩)) 2 |||
  bbit (G.adj (u ⟨0, by omega⟩) (u ⟨2, by omega⟩)) 1 |||
  bbit (G.adj (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) 0

/-- 9-bit extension mask for (4, 6): 4 bits u0->r, 4 bits u1->r, 1 bit u0-u1. -/
def extMask46 {n : Nat} (G : TwoColoring n) (r : Fin 4 → Fin n) (u : Fin 2 → Fin n) : Nat :=
  bbit (G.adj (r ⟨0, by omega⟩) (u ⟨0, by omega⟩)) 8 |||
  bbit (G.adj (r ⟨1, by omega⟩) (u ⟨0, by omega⟩)) 7 |||
  bbit (G.adj (r ⟨2, by omega⟩) (u ⟨0, by omega⟩)) 6 |||
  bbit (G.adj (r ⟨3, by omega⟩) (u ⟨0, by omega⟩)) 5 |||
  bbit (G.adj (r ⟨0, by omega⟩) (u ⟨1, by omega⟩)) 4 |||
  bbit (G.adj (r ⟨1, by omega⟩) (u ⟨1, by omega⟩)) 3 |||
  bbit (G.adj (r ⟨2, by omega⟩) (u ⟨1, by omega⟩)) 2 |||
  bbit (G.adj (r ⟨3, by omega⟩) (u ⟨1, by omega⟩)) 1 |||
  bbit (G.adj (u ⟨0, by omega⟩) (u ⟨1, by omega⟩)) 0

/-- 6-bit extension mask for (6, 7): 6 bits u0 -> r0..r5. -/
def extMask67 {n : Nat} (G : TwoColoring n) (r : Fin 6 → Fin n) (u : Fin 1 → Fin n) : Nat :=
  bbit (G.adj (r ⟨0, by omega⟩) (u ⟨0, by omega⟩)) 5 |||
  bbit (G.adj (r ⟨1, by omega⟩) (u ⟨0, by omega⟩)) 4 |||
  bbit (G.adj (r ⟨2, by omega⟩) (u ⟨0, by omega⟩)) 3 |||
  bbit (G.adj (r ⟨3, by omega⟩) (u ⟨0, by omega⟩)) 2 |||
  bbit (G.adj (r ⟨4, by omega⟩) (u ⟨0, by omega⟩)) 1 |||
  bbit (G.adj (r ⟨5, by omega⟩) (u ⟨0, by omega⟩)) 0

/-- Exact flag evaluation for any `FlagTerm` on any `G : TwoColoring n`. -/
def evalFlag {n : Nat} (G : TwoColoring n) (term : FlagTerm) :
    (Fin term.fam.t → Fin n) → (Fin term.fam.s → Fin n) → Int :=
  match hf : term.fam with
  | .fam04 => fun _ u => term.weights.getD (mask4 G u) 0
  | .fam25 => fun r u =>
      if G.adj (r ⟨0, by decide⟩) (r ⟨1, by decide⟩) == (term.typeMask == 1) then
        term.weights.getD (extMask25 G r u) 0
      else 0
  | .fam46 => fun r u =>
      if mask4 G r == term.typeMask then
        term.weights.getD (extMask46 G r u) 0
      else 0
  | .fam67 => fun r u =>
      if mask6 G r == term.typeMask then
        term.weights.getD (extMask67 G r u) 0
      else 0

theorem evalFlag_bound {n : Nat} (G : TwoColoring n) (term : FlagTerm)
    (r : Fin term.fam.t → Fin n) (u : Fin term.fam.s → Fin n) :
    -term.W ≤ evalFlag G term r u ∧ evalFlag G term r u ≤ term.W := by
  cases term with | mk fam tm wts W hWnn hWb =>
  have h0 : -W ≤ 0 ∧ 0 ≤ W := ⟨by omega, hWnn⟩
  cases fam with
  | fam04 => exact hWb _
  | fam25 =>
    dsimp only [evalFlag]
    split
    · exact hWb _
    · exact h0
  | fam46 =>
    dsimp only [evalFlag]
    split
    · exact hWb _
    · exact h0
  | fam67 =>
    dsimp only [evalFlag]
    split
    · exact hWb _
    · exact h0

/-- Exact quadratic product on an 8-vertex graph `H : TwoColoring 8`. -/
def quadTerm8 (term : FlagTerm) (H : TwoColoring 8) : Int :=
  let t := term.fam.t
  let s := term.fam.s
  have hts : t + (s + s) = 8 := term.fam.t_add_2s
  let r : Fin t → Fin 8 := fun i => ⟨i.val, by omega⟩
  let u1 : Fin s → Fin 8 := fun i => ⟨t + i.val, by omega⟩
  let u2 : Fin s → Fin 8 := fun i => ⟨t + s + i.val, by omega⟩
  evalFlag H term r u1 * evalFlag H term r u2

/-- Exact S_8-symmetrized quadratic form on `H : TwoColoring 8` (sum over all 40,320 permutations). -/
def quadSym8 (term : FlagTerm) (H : TwoColoring 8) : Int :=
  sumInj 8 8 (fun σ => quadTerm8 term (permGraph8 H σ))

/-- Exact color-symmetrized S_8 quadratic form (`H` + `H.comp`). -/
def quadSym8Color (term : FlagTerm) (H : TwoColoring 8) : Int :=
  quadSym8 term H + quadSym8 term H.comp

theorem quadSym8_iso (term : FlagTerm) {H1 H2 : TwoColoring 8} (hiso : Iso8 H1 H2) :
    quadSym8 term H1 = quadSym8 term H2 := by
  rcases hiso with ⟨p, pinv, hli, hri, hadj⟩
  have hpg : H1 = permGraph8 H2 p := iso8_implies_permGraph8 p hadj
  rw [hpg]
  unfold quadSym8
  have hcomp : ∀ σ : Fin 8 → Fin 8,
      permGraph8 (permGraph8 H2 p) σ = permGraph8 H2 (fun i => p (σ i)) := fun _ => rfl
  simp only [hcomp]
  exact sumInj_bij_codomain 8 8 p pinv hli hri (fun σ => quadTerm8 term (permGraph8 H2 σ))

theorem comp_comp_eq (H : TwoColoring 8) : H.comp.comp = H := by
  cases H with | mk adj symm irrefl =>
  dsimp only [TwoColoring.comp]
  congr 1; funext u v
  by_cases huv : u = v
  · subst huv; simp [irrefl]
  · simp [beq_false_of_ne huv]

theorem iso8_comp_of_iso8 {H1 H2 : TwoColoring 8} (hiso : Iso8 H1 H2) :
    Iso8 H1.comp H2.comp := by
  rcases hiso with ⟨p, pinv, hli, hri, hadj⟩
  refine ⟨p, pinv, hli, hri, fun i j => ?_⟩
  simp only [TwoColoring.comp]
  by_cases hij : i = j
  · subst hij; simp
  · have hpij : p i ≠ p j := fun heq => by
      apply hij; have := congrArg pinv heq; simpa [hli] using this
    simp [beq_false_of_ne hij, beq_false_of_ne hpij, hadj i j]

theorem quadSym8Color_isoOrComp (term : FlagTerm) {H1 H2 : TwoColoring 8}
    (h : IsoOrComp8 H1 H2) :
    quadSym8Color term H1 = quadSym8Color term H2 := by
  unfold quadSym8Color
  rcases h with hiso | hcomp
  · rw [quadSym8_iso term hiso, quadSym8_iso term (iso8_comp_of_iso8 hiso)]
  · have hc2 : Iso8 H1.comp H2 := by
      have := iso8_comp_of_iso8 hcomp
      rwa [comp_comp_eq] at this
    rw [quadSym8_iso term hcomp, quadSym8_iso term hc2]
    omega

/-- Exact overlap error for one `FlagTerm` at order `n`. -/
def termOverlapErr (term : FlagTerm) (n : Nat) : Int :=
  term.W * term.W * (fallingFact n term.fam.t : Int) *
    ((fallingFact (n - term.fam.t) term.fam.s : Int) * (fallingFact (n - term.fam.t) term.fam.s : Int) -
     (fallingFact (n - term.fam.t) (term.fam.s + term.fam.s) : Int))

/-- Exact bridge connecting `quadTerm8` on `induced8 G h` to `cauchy_schwarz_flag_sq`! -/
theorem quadTerm8_induced8_eq {n : Nat} (G : TwoColoring n) (term : FlagTerm)
    (r : Fin term.fam.t → Fin n) (u1 u2 : Fin term.fam.s → Fin n) :
    let hts : term.fam.t + (term.fam.s + term.fam.s) = 8 := term.fam.t_add_2s
    quadTerm8 term (induced8 G (fun i => finAppend r (finAppend u1 u2) (i.cast hts.symm))) =
    evalFlag G term r u1 * evalFlag G term r u2 := by
  cases term with | mk fam tm wts W hWn hWb =>
  cases fam <;> rfl

theorem int_mul_le_sq_bound (a b W : Int) (ha : -W ≤ a ∧ a ≤ W) (hb : -W ≤ b ∧ b ≤ W) :
    a * b ≤ W * W := by
  have h1 : 0 ≤ (W - a) * (W - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (W + a) * (W + b) := Int.mul_nonneg (by omega) (by omega)
  have he1 : (W - a) * (W - b) = W * W - W * b - a * W + a * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have he2 : (W + a) * (W + b) = W * W + W * b + a * W + a * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h3 : 0 ≤ (W - a) * (W + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (W + a) * (W - b) := Int.mul_nonneg (by omega) (by omega)
  have he3 : (W - a) * (W + b) = W * W + W * b - a * W - a * b := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
  have he4 : (W + a) * (W - b) = W * W - W * b + a * W - a * b := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
  omega

theorem sumInj_quadTerm8_ge (n : Nat) (G : TwoColoring n) (term : FlagTerm) :
    sumInj n 8 (fun h => quadTerm8 term (induced8 G h)) ≥ -termOverlapErr term n := by
  have hts : term.fam.t + (term.fam.s + term.fam.s) = 8 := term.fam.t_add_2s
  have hcs := cauchy_schwarz_flag_sq n term.fam.t term.fam.s (fun _ => true) (evalFlag G term) term.W
    (fun r u1 u2 => int_mul_le_sq_bound _ _ _ (evalFlag_bound G term r u1) (evalFlag_bound G term r u2))
  simp only [↓reduceIte] at hcs
  have hcast := sumInjFrom_cast n hts [] (fun h => quadTerm8 term (induced8 G h))
  unfold sumInj at hcs ⊢
  rw [← hcast]
  have hfun : (fun h : Fin (term.fam.t + (term.fam.s + term.fam.s)) → Fin n =>
        quadTerm8 term (induced8 G (fun i => h (i.cast hts.symm)))) =
      (fun π =>
        evalFlag G term (fun i => π ⟨i.val, by omega⟩) (fun i => π ⟨term.fam.t + i.val, by omega⟩) *
        evalFlag G term (fun i => π ⟨i.val, by omega⟩) (fun i => π ⟨term.fam.t + term.fam.s + i.val, by omega⟩)) := by
    funext π
    cases term with | mk fam tm wts W hWn hWb =>
    cases fam <;> rfl
  rw [hfun]
  have hW2 : 0 ≤ term.W * term.W := int_sq_nonneg term.W
  have hcs' := hcs hW2
  have herr_eq : (fallingFact n term.fam.t : Int) *
      ((fallingFact (n - term.fam.t) term.fam.s : Int) * (fallingFact (n - term.fam.t) term.fam.s : Int) -
       (fallingFact (n - term.fam.t) (term.fam.s + term.fam.s) : Int)) * (term.W * term.W) =
      termOverlapErr term n := by
    unfold termOverlapErr
    rw [Int.mul_comm _ (term.W * term.W), ← Int.mul_assoc]
  rw [herr_eq] at hcs'
  omega

theorem sumInj_quadTerm8_color_ge (n : Nat) (G : TwoColoring n) (term : FlagTerm) :
    sumInj n 8 (fun h => quadTerm8 term (induced8 G h) + quadTerm8 term (induced8 G h).comp) ≥
    -2 * termOverlapErr term n := by
  have h1 := sumInj_quadTerm8_ge n G term
  have h2 := sumInj_quadTerm8_ge n G.comp term
  have hc : sumInj n 8 (fun h => quadTerm8 term (induced8 G.comp h)) =
            sumInj n 8 (fun h => quadTerm8 term (induced8 G h).comp) := by
    refine sumInj_congr_inj n 8 _ _ (fun h hinj => ?_)
    rw [induced8_comp_eq G h hinj]
  rw [hc] at h2
  unfold sumInj at h1 h2 ⊢
  rw [sumInjFrom_add]
  omega

/-- Exact S_8 lifting: `40320 * sumInj n 8 (quadTerm8 + comp) = sumInj n 8 (quadSym8Color)`. -/
theorem quadSym8Color_lift (n : Nat) (G : TwoColoring n) (term : FlagTerm) :
    40320 * sumInj n 8 (fun h => quadTerm8 term (induced8 G h) + quadTerm8 term (induced8 G h).comp) =
    sumInj n 8 (fun h => quadSym8Color term (induced8 G h)) := by
  unfold quadSym8Color quadSym8 sumInj
  have hsplit_sum :
      sumInjFrom n 8 [] (fun h =>
        sumInjFrom 8 8 [] (fun σ => quadTerm8 term (permGraph8 (induced8 G h) σ)) +
        sumInjFrom 8 8 [] (fun σ => quadTerm8 term (permGraph8 (induced8 G h).comp σ))) =
      sumInjFrom n 8 [] (fun h =>
        sumInjFrom 8 8 [] (fun σ =>
          quadTerm8 term (permGraph8 (induced8 G h) σ) +
          quadTerm8 term (permGraph8 (induced8 G h).comp σ))) := by
    refine sumInjFrom_congr_fun n 8 [] _ _ (fun h => ?_)
    exact (sumInjFrom_add 8 8 [] _ _).symm
  rw [hsplit_sum, sumInjFrom_comm]
  have heach : ∀ σ : Fin 8 → Fin 8, TupleValid [] σ →
      sumInjFrom n 8 [] (fun h =>
        quadTerm8 term (permGraph8 (induced8 G h) σ) +
        quadTerm8 term (permGraph8 (induced8 G h).comp σ)) =
      sumInjFrom n 8 [] (fun h =>
        quadTerm8 term (induced8 G h) +
        quadTerm8 term (induced8 G h).comp) := by
    intro σ hσ
    rcases inj_fin_exists_inv 8 σ hσ.1 with ⟨σinv, hli, hri⟩
    have hperm := sumInjFrom_perm n 8 σ σinv hli hri [] (fun h =>
      quadTerm8 term (induced8 G h) + quadTerm8 term (induced8 G h).comp)
    have heq_f : ∀ h : Fin 8 → Fin n,
        (permGraph8 (induced8 G h) σ = induced8 G (fun i => h (σ i))) ∧
        (permGraph8 (induced8 G h).comp σ = (induced8 G (fun i => h (σ i))).comp) := by
      intro h
      constructor
      · rfl
      · dsimp only [permGraph8, induced8, TwoColoring.comp]
        congr 1; funext i j
        by_cases hij : i = j
        · subst hij; simp
        · have hσne : σ i ≠ σ j := fun heq => hij (hσ.1 i j heq)
          simp [beq_false_of_ne hij, beq_false_of_ne hσne]
    rw [sumInjFrom_congr_fun n 8 [] _ _ (fun h => by rw [(heq_f h).1, (heq_f h).2])]
    exact hperm
  rw [sumInjFrom_congr_valid 8 8 [] _ _ heach, sumInjFrom_const 8 8 [] _ List.nodup_nil]
  rfl

/-! ### 3. Master Finite-n Universal Theorem for K_7 Ramsey Multiplicity (C_{89d}) -/

def evalTermsSymColor (terms : List FlagTerm) (H : TwoColoring 8) : Int :=
  listSum terms (fun term => quadSym8Color term H)

def totalOverlapErr (terms : List FlagTerm) (n : Nat) : Int :=
  listSum terms (fun term => termOverlapErr term n)

theorem evalTermsSymColor_isoOrComp (terms : List FlagTerm) {H1 H2 : TwoColoring 8}
    (h : IsoOrComp8 H1 H2) :
    evalTermsSymColor terms H1 = evalTermsSymColor terms H2 := by
  unfold evalTermsSymColor
  exact listSum_congr _ _ _ (fun term _ => quadSym8Color_isoOrComp term h)

theorem sumInj_evalTermsSymColor_ge (n : Nat) (G : TwoColoring n) (terms : List FlagTerm) :
    sumInj n 8 (fun h => evalTermsSymColor terms (induced8 G h)) ≥
    -80640 * totalOverlapErr terms n := by
  induction terms with
  | nil =>
    simp only [evalTermsSymColor, totalOverlapErr, listSum, Int.mul_zero]
    have hz := sumInjFrom_const n 8 [] 0 List.nodup_nil
    unfold sumInj; rw [hz]; omega
  | cons term rest ih =>
    simp only [evalTermsSymColor, totalOverlapErr, listSum]
    unfold sumInj at ih ⊢
    rw [sumInjFrom_add]
    have h1 := sumInj_quadTerm8_color_ge n G term
    have h2 := quadSym8Color_lift n G term
    unfold sumInj at h1 h2
    have h3 : sumInjFrom n 8 [] (fun h => quadSym8Color term (induced8 G h)) ≥
              -80640 * termOverlapErr term n := by
      have : 40320 * (-2 * termOverlapErr term n) = -80640 * termOverlapErr term n := by omega
      have hmul : 40320 * sumInjFrom n 8 []
            (fun h => quadTerm8 term (induced8 G h) + quadTerm8 term (induced8 G h).comp) ≥
            40320 * (-2 * termOverlapErr term n) := by
        have hdiff : 0 ≤ sumInjFrom n 8 []
            (fun h => quadTerm8 term (induced8 G h) + quadTerm8 term (induced8 G h).comp) -
            (-2 * termOverlapErr term n) := by omega
        have := Int.mul_nonneg (show (0 : Int) ≤ 40320 by omega) hdiff
        rw [Int.mul_sub] at this; omega
      omega
    have hmul_add : -80640 * (termOverlapErr term n + listSum rest (fun t => termOverlapErr t n)) =
        -80640 * termOverlapErr term n + -80640 * listSum rest (fun t => termOverlapErr t n) :=
      Int.mul_add ..
    change sumInjFrom n 8 [] (fun h => evalTermsSymColor rest (induced8 G h)) ≥
      -80640 * listSum rest (fun t => termOverlapErr t n) at ih
    unfold evalTermsSymColor at ih
    omega

/-- MASTER UNIVERSAL FINITE-n THEOREM FOR RAMSEY MULTIPLICITY OF K_7 (C_{89d}):
    For EVERY n ≥ 8 and EVERY 2-edge-coloring G of K_n, given:
      (1) completeness of the 6,178 canonical 8-vertex color-swap representatives `Rep8`, and
      (2) exact integer-SOS inequality on all 6,178 representatives:
            `C_DEN * 5040 * k7Count8 (Rep8 c) - evalTermsSymColor terms (Rep8 c) ≥ C_NUM`,
    we unconditionally obtain:
      `40320 * C_DEN * (n - 7) * monoK7Ordered G + 80640 * totalOverlapErr terms n ≥ C_NUM * P(n, 8)`.
    Dividing by `40320 * C_DEN * P(n, 8) = 40320 * C_DEN * (n - 7) * P(n, 7)` yields
      `k_7(G) / C(n, 7) ≥ C_NUM / (40320 * C_DEN) - O(1 / (n - 7))` for ALL n → ∞! -/
theorem master_ramsey_k7_lower_bound
    (terms : List FlagTerm)
    (C_DEN C_NUM : Int)
    (Rep8 : Fin 6178 → TwoColoring 8)
    (hComp : ∀ H : TwoColoring 8, ∃ c : Fin 6178, IsoOrComp8 H (Rep8 c))
    (hCert : ∀ c : Fin 6178,
      C_DEN * 5040 * k7Count8 (Rep8 c) - evalTermsSymColor terms (Rep8 c) ≥ C_NUM)
    (n : Nat) (G : TwoColoring n) :
    40320 * C_DEN * ((n - 7 : Nat) : Int) * monoK7Ordered G +
      80640 * totalOverlapErr terms n ≥ C_NUM * (fallingFact n 8 : Int) := by
  -- Step 1: Pointwise bound for EVERY 8-vertex graph H via completeness + IsoOrComp8 invariance
  have hpt : ∀ h : Fin 8 → Fin n,
      C_NUM ≤ C_DEN * 5040 * k7Count8 (induced8 G h) - evalTermsSymColor terms (induced8 G h) := by
    intro h
    rcases hComp (induced8 G h) with ⟨c, hc⟩
    rw [k7Count8_isoOrComp hc, evalTermsSymColor_isoOrComp terms hc]
    exact hCert c
  -- Step 2: Sum over all injective 8-tuples h in K_n
  have hsum := sumInjFrom_le n 8 [] (fun _ => C_NUM)
    (fun h => C_DEN * 5040 * k7Count8 (induced8 G h) - evalTermsSymColor terms (induced8 G h)) hpt
  rw [sumInjFrom_const n 8 [] C_NUM List.nodup_nil] at hsum
  simp only [List.length_nil, Nat.sub_zero] at hsum
  rw [sumInjFrom_sub, sumInjFrom_mul_left] at hsum
  -- Step 3: Apply double_count_K7 and sumInj_evalTermsSymColor_ge!
  have hdc := double_count_K7 n G
  have hsq := sumInj_evalTermsSymColor_ge n G terms
  unfold sumInj at hdc hsq
  have hk7_scale : (C_DEN * 5040) * sumInjFrom n 8 [] (fun h => k7Count8 (induced8 G h)) =
      40320 * C_DEN * ((n - 7 : Nat) : Int) * monoK7Ordered G := by
    rw [← hdc]
    have h1 : C_DEN * 5040 * (8 * ((n - 7 : Nat) : Int) * monoK7Ordered G) =
              C_DEN * (5040 * 8) * ((n - 7 : Nat) : Int) * monoK7Ordered G := by
      simp only [Int.mul_assoc]
    have h2 : (5040 : Int) * 8 = 40320 := rfl
    have h3 : C_DEN * 40320 = 40320 * C_DEN := Int.mul_comm ..
    rw [h1, h2, h3]
  have hcomm_c : (fallingFact n 8 : Int) * C_NUM = C_NUM * (fallingFact n 8 : Int) := Int.mul_comm ..
  omega

#print axioms quadSym8Color_lift
#print axioms master_ramsey_k7_lower_bound

end FlagAlgebra
