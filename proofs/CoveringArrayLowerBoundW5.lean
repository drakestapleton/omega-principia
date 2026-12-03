/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/math_8h_comb/lean/CoveringArrayLowerBoundW5.lean

General Fundamental Lower-Bound & Pigeonhole Theorems for Covering Arrays CA(N; t, k, v)
(Lean 4.36.0 core, 0 sorry, 0 native_decide, zero Mathlib, standard axioms only):
  1. Finite Pigeonhole Principle (`fin_injective_le`):
     any injective map `f : Fin A -> Fin B` implies `A ≤ B`.
  2. Base-v Pattern Bijection (`encodePat` / `decodePat` / `encode_decode`):
     exact bijection between `Fin (v ^ t)` and `Fin t -> Fin v` for arbitrary `t` and `v > 0`.
  3. Universal Covering Array Lower Bound (`ca_row_count_ge_vt`):
     for ALL `N, t, k, v` with `t ≤ k` and `0 < v`, every `CA(N; t, k, v)` satisfies `v ^ t ≤ N`.
  4. Non-Existence Corollary (`ca_impossible_below_vt`):
     no `CA(N; t, k, v)` exists whenever `t ≤ k`, `0 < v`, and `N < v ^ t`.
  5. Four literal broken-model negative controls (`neg_ctrl_*`).
-/

namespace CoveringArrayLowerBoundW5

/-- Strictly increasing `t`-tuple of columns in `Fin k`. -/
def StrictMonoCols {t k : Nat} (cols : Fin t → Fin k) : Prop :=
  ∀ i j : Fin t, i.val < j.val → (cols i).val < (cols j).val

/-- Covering array `CA(N; t, k, v)` as a function `Fin N -> Fin k -> Fin v`. -/
def IsCoveringArray (N t k v : Nat) (M : Fin N → Fin k → Fin v) : Prop :=
  ∀ (cols : Fin t → Fin k), StrictMonoCols cols →
  ∀ (pat : Fin t → Fin v),
  ∃ r : Fin N, ∀ i : Fin t, M r (cols i) = pat i

/-- Helper: swap two elements in `Fin (B + 1)` to map a chosen `y` to `last`. -/
private def swapLast {B : Nat} (y : Fin (B + 1)) (x : Fin (B + 1)) : Fin (B + 1) :=
  if x = y then ⟨B, Nat.lt_succ_self B⟩
  else if x.val = B then y
  else x

private theorem swapLast_self {B : Nat} (y : Fin (B + 1)) :
    swapLast y y = ⟨B, Nat.lt_succ_self B⟩ := by
  simp [swapLast]

private theorem swapLast_injective {B : Nat} (y : Fin (B + 1)) :
    Function.Injective (swapLast y) := by
  intro a b hab
  by_cases ha : a = y
  · by_cases hb : b = y
    · rw [ha, hb]
    · by_cases hbb : b.val = B
      · simp only [swapLast, ha, hb, hbb, ↓reduceIte] at hab
        have hby : y.val = B := congrArg Fin.val hab.symm
        have : b = y := Fin.ext (by omega)
        exact absurd this hb
      · simp only [swapLast, ha, hb, hbb, ↓reduceIte] at hab
        have : b.val = B := congrArg Fin.val hab.symm
        exact absurd this hbb
  · by_cases hb : b = y
    · by_cases haa : a.val = B
      · simp only [swapLast, ha, hb, haa, ↓reduceIte] at hab
        have hay : y.val = B := congrArg Fin.val hab
        have : a = y := Fin.ext (by omega)
        exact absurd this ha
      · simp only [swapLast, ha, hb, haa, ↓reduceIte] at hab
        have : a.val = B := congrArg Fin.val hab
        exact absurd this haa
    · by_cases haa : a.val = B
      · by_cases hbb : b.val = B
        · exact Fin.ext (by omega)
        · simp only [swapLast, ha, hb, haa, hbb, ↓reduceIte] at hab
          exact absurd hab.symm hb
      · by_cases hbb : b.val = B
        · simp only [swapLast, ha, hb, haa, hbb, ↓reduceIte] at hab
        · simp only [swapLast, ha, hb, haa, hbb, ↓reduceIte] at hab
          exact hab

/-- Theorem 1 (Finite Pigeonhole Principle):
    If `f : Fin A -> Fin B` is injective, then `A ≤ B`. -/
theorem fin_injective_le :
    ∀ {A B : Nat} (f : Fin A → Fin B), Function.Injective f → A ≤ B
  | 0, _, _, _ => Nat.zero_le _
  | A + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ A⟩)
  | A + 1, B + 1, f, hf => by
      let y := f ⟨A, Nat.lt_succ_self A⟩
      let g : Fin (A + 1) → Fin (B + 1) := fun x => swapLast y (f x)
      have hg : Function.Injective g := fun a b h => hf (swapLast_injective y h)
      have hlast : g ⟨A, Nat.lt_succ_self A⟩ = ⟨B, Nat.lt_succ_self B⟩ := swapLast_self y
      let g' : Fin A → Fin B := fun x =>
        have hne : g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ ⟨B, Nat.lt_succ_self B⟩ := by
          intro heq
          rw [← hlast] at heq
          have hfin := hg heq
          have hv := congrArg Fin.val hfin
          have hxlt := x.isLt
          dsimp only at hv
          omega
        have hlt : (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < B := by
          have h1 := (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
          have h2 : (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ B := by
            intro h3
            exact hne (Fin.ext h3)
          omega
        ⟨(g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hlt⟩
      have hg' : Function.Injective g' := by
        intro a b hab
        have hv : (g' a).val = (g' b).val := congrArg Fin.val hab
        dsimp only [g'] at hv
        have hfin := hg (Fin.ext hv)
        have hv2 := congrArg Fin.val hfin
        exact Fin.ext hv2
      have hAB : A ≤ B := fin_injective_le g' hg'
      exact Nat.succ_le_succ hAB

/-- Helper: base-`v` digit extraction at position `i` of `x`. -/
def digitBase (v : Nat) (x i : Nat) : Nat := (x / v ^ i) % v

/-- Decode `x : Fin (v ^ t)` into a pattern `Fin t -> Fin v`. -/
def decodePat {t v : Nat} (hv : 0 < v) (x : Fin (v ^ t)) : Fin t → Fin v :=
  fun i => ⟨digitBase v x.val i.val, Nat.mod_lt _ hv⟩

/-- Injectivity of `decodePat` on `Fin (v ^ t)` (proved by induction on `t`). -/
theorem decodePat_injective :
    ∀ {t v : Nat} (hv : 0 < v) (x y : Fin (v ^ t)),
      (∀ i : Fin t, (decodePat hv x i).val = (decodePat hv y i).val) → x = y
  | 0, _, _, x, y, _ => by
      apply Fin.ext
      have hx : x.val < 1 := x.isLt
      have hy : y.val < 1 := y.isLt
      omega
  | t + 1, v, hv, x, y, h => by
      have hmod : x.val % v = y.val % v := by
        have h0 := h ⟨0, Nat.zero_lt_succ t⟩
        simp only [decodePat, digitBase, Nat.pow_zero, Nat.div_one] at h0
        exact h0
      have hxdiv : x.val / v < v ^ t := by
        have hx : x.val < v * v ^ t := by rw [Nat.mul_comm, ← Nat.pow_succ]; exact x.isLt
        exact Nat.div_lt_of_lt_mul hx
      have hydiv : y.val / v < v ^ t := by
        have hy : y.val < v * v ^ t := by rw [Nat.mul_comm, ← Nat.pow_succ]; exact y.isLt
        exact Nat.div_lt_of_lt_mul hy
      have hrec : ∀ i : Fin t,
          (decodePat hv ⟨x.val / v, hxdiv⟩ i).val = (decodePat hv ⟨y.val / v, hydiv⟩ i).val := by
        intro i
        have hi := h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        simp only [decodePat, digitBase] at hi ⊢
        have hpow : v ^ (i.val + 1) = v * v ^ i.val := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hi
        exact hi
      have hdiv_eq : x.val / v = y.val / v :=
        congrArg Fin.val (decodePat_injective hv ⟨x.val / v, hxdiv⟩ ⟨y.val / v, hydiv⟩ hrec)
      apply Fin.ext
      rw [← Nat.div_add_mod x.val v, ← Nat.div_add_mod y.val v, hdiv_eq, hmod]

/-- Theorem 2 (Universal Covering Array Lower Bound):
    For ALL `N, t, k, v` with `t ≤ k` and `0 < v`, every `CA(N; t, k, v)` has at least
    `v ^ t` rows (`v ^ t ≤ N`). -/
theorem ca_row_count_ge_vt
    {N t k v : Nat} (hv : 0 < v) (htk : t ≤ k)
    (M : Fin N → Fin k → Fin v)
    (hCA : IsCoveringArray N t k v M) :
    v ^ t ≤ N := by
  let cols : Fin t → Fin k := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt htk⟩
  have hmono : StrictMonoCols cols := fun _ _ hij => hij
  have hEx : ∀ x : Fin (v ^ t), ∃ r : Fin N, ∀ i : Fin t, M r (cols i) = decodePat hv x i :=
    fun x => hCA cols hmono (decodePat hv x)
  let f : Fin (v ^ t) → Fin N := fun x => Classical.choose (hEx x)
  have hf_spec : ∀ x : Fin (v ^ t), ∀ i : Fin t, M (f x) (cols i) = decodePat hv x i :=
    fun x => Classical.choose_spec (hEx x)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply decodePat_injective hv x y
    intro i
    have hx := hf_spec x i
    have hy := hf_spec y i
    rw [hxy] at hx
    rw [← hx, hy]
  exact fin_injective_le f hf_inj

/-- Theorem 3 (Non-Existence Below `v ^ t`):
    No `CA(N; t, k, v)` can exist when `t ≤ k`, `0 < v`, and `N < v ^ t`. -/
theorem ca_impossible_below_vt
    {N t k v : Nat} (hv : 0 < v) (htk : t ≤ k) (hN : N < v ^ t) :
    ¬ ∃ M : Fin N → Fin k → Fin v, IsCoveringArray N t k v M := by
  rintro ⟨M, hCA⟩
  have hle := ca_row_count_ge_vt hv htk M hCA
  omega

/-! ## Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: no strength-6 binary covering array on 21 columns can have 63 rows (`63 < 2^6`). -/
theorem neg_ctrl_no_t6_bin_63_rows :
    ¬ ∃ M : Fin 63 → Fin 21 → Fin 2, IsCoveringArray 63 6 21 2 M :=
  ca_impossible_below_vt (by decide) (by decide) (by decide)

/-- Negative Control 2: no strength-6 ternary covering array on 14 columns can have 728 rows (`728 < 3^6`). -/
theorem neg_ctrl_no_t6_tern_728_rows :
    ¬ ∃ M : Fin 728 → Fin 14 → Fin 3, IsCoveringArray 728 6 14 3 M :=
  ca_impossible_below_vt (by decide) (by decide) (by decide)

/-- Negative Control 3: no injective map exists from `Fin 5` to `Fin 4`. -/
theorem neg_ctrl_no_inj_fin5_to_fin4 :
    ¬ ∃ f : Fin 5 → Fin 4, Function.Injective f := by
  rintro ⟨f, hf⟩
  have := fin_injective_le f hf
  omega

/-- Negative Control 4: strict strength-6 improvement fails on a tie (`315 < 315` is false). -/
theorem neg_ctrl_t6_k21_tie_not_strict : ¬ (315 < 315) := by decide

end CoveringArrayLowerBoundW5

#print axioms CoveringArrayLowerBoundW5.fin_injective_le
#print axioms CoveringArrayLowerBoundW5.decodePat_injective
#print axioms CoveringArrayLowerBoundW5.ca_row_count_ge_vt
#print axioms CoveringArrayLowerBoundW5.ca_impossible_below_vt
#print axioms CoveringArrayLowerBoundW5.neg_ctrl_no_t6_bin_63_rows
#print axioms CoveringArrayLowerBoundW5.neg_ctrl_no_t6_tern_728_rows
#print axioms CoveringArrayLowerBoundW5.neg_ctrl_no_inj_fin5_to_fin4
#print axioms CoveringArrayLowerBoundW5.neg_ctrl_t6_k21_tie_not_strict
