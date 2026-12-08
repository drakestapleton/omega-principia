/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Standalone Zero-Mathlib Lean 4 Formalization:
  Exact Zero-Float Matrix Analysis:
    1. Finite Sums over `Fin n`, `absInt`, Argmax, Min/Max Rational Ratios
    2. Universal 2x2 & 3x3 Matrix Algebra, Adjugate Identity, Determinant
       Multiplicativity, Universal Cayley-Hamilton (2x2 & 3x3), Faddeev-LeVerrier
       Exactness (3x3), & Universal Newton's Trace Identities (n = 2, 3, 4)
    3. Universal Gershgorin Circle Theorem (Row & Column), Levy-Desplanques
       Strict Diagonal-Dominance Injectivity, & Stochastic Spectral Bound (∀ n ≥ 1)
    4. Universal Collatz-Wielandt Perron-Frobenius Sandwich (Rational & Integer),
       Power-Iteration Monotonicity, & Frobenius Row-Sum Bounds (∀ n ≥ 1)
    5. Universal n-Dimensional LDL^T Cholesky Positive-Definiteness (∀ n ≥ 1),
       Gram Matrix PSD, & Universal 2x2 / 3x3 Sylvester's Criterion (↔)
    6. Kernel-Verified Concrete Matrix Certificates
    7. 18 Formal Broken-Model Negative Controls (neg_ctrl_*)

  Audit guarantees:
    * Zero Mathlib imports (pure Lean 4 core only)
    * Zero sorry, zero native_decide, zero custom axioms
    * Standard core axioms [propext, Classical.choice, Quot.sound] only
    * No deprecated if_pos/if_neg (uses private ite_t/ite_f), no recursive unfold
    * Syntactically disjoint pattern-match arms (Lean 4.32.2 and 4.36.0 compatible)
    * Clean under `lean -DwarningAsError=true`
-/

namespace LinearAlgebraCayleyPerronLaw

private theorem dite_t {α : Sort u} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (h : c) : dite c t e = t h := by simp only [h, dite_true]


/-! ## Section 0: Core Helpers, `absInt`, Finite Sums over `Fin n` & Argmax -/

private theorem ite_t {α : Sort u} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_f {α : Sort u} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · contradiction
  · rfl

/-- Exact integer absolute value. -/
def absInt (x : Int) : Int :=
  if x < 0 then -x else x

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  unfold absInt; split <;> omega

theorem absInt_zero : absInt 0 = 0 := rfl

theorem absInt_neg (x : Int) : absInt (-x) = absInt x := by
  unfold absInt; split <;> split <;> omega

theorem absInt_eq_zero_iff (x : Int) : absInt x = 0 ↔ x = 0 := by
  unfold absInt; split <;> omega

theorem absInt_pos_iff (x : Int) : 0 < absInt x ↔ x ≠ 0 := by
  unfold absInt; split <;> omega

theorem absInt_of_nonneg {x : Int} (h : 0 ≤ x) : absInt x = x := by
  unfold absInt; split <;> omega

theorem absInt_add_le (x y : Int) : absInt (x + y) ≤ absInt x + absInt y := by
  unfold absInt; split <;> split <;> split <;> omega

theorem absInt_mul (x y : Int) : absInt (x * y) = absInt x * absInt y := by
  unfold absInt
  by_cases hx : x < 0 <;> by_cases hy : y < 0
  · have hxy : ¬ (x * y < 0) := by
      have : 0 < (-x) * (-y) := Int.mul_pos (by omega) (by omega)
      have h2 : (-x) * (-y) = x * y := by grind
      omega
    rw [ite_f hxy, ite_t hx, ite_t hy]; grind
  · by_cases hye : y = 0
    · subst hye; rw [Int.mul_zero, ite_f (by omega), Int.mul_zero]
    · have hypos : 0 < y := by omega
      have hxy : x * y < 0 := by
        have : 0 < (-x) * y := Int.mul_pos (by omega) hypos
        have h2 : (-x) * y = -(x * y) := by grind
        omega
      rw [ite_t hxy, ite_t hx, ite_f hy]; grind
  · by_cases hxe : x = 0
    · subst hxe; rw [Int.zero_mul, ite_f (by omega), Int.zero_mul]
    · have hxpos : 0 < x := by omega
      have hxy : x * y < 0 := by
        have : 0 < x * (-y) := Int.mul_pos hxpos (by omega)
        have h2 : x * (-y) = -(x * y) := by grind
        omega
      rw [ite_t hxy, ite_f hx, ite_t hy]; grind
  · have hxy : ¬ (x * y < 0) := by
      have : 0 ≤ x * y := Int.mul_nonneg (by omega) (by omega)
      omega
    rw [ite_f hxy, ite_f hx, ite_f hy]

/-- Finite sum `∑_{k=0}^{n-1} f k` over `Int`. -/
def sumRangeInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumRangeInt k f + f k

theorem sumRangeInt_zero (f : Nat → Int) : sumRangeInt 0 f = 0 := rfl

theorem sumRangeInt_succ (k : Nat) (f : Nat → Int) :
    sumRangeInt (k + 1) f = sumRangeInt k f + f k := rfl

theorem sumRangeInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k = g k) :
    sumRangeInt n f = sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeInt]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

theorem sumRangeInt_add (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun k => f k + g k) = sumRangeInt n f + sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRangeInt]; rw [ih]; omega

theorem sumRangeInt_sub (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun k => f k - g k) = sumRangeInt n f - sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRangeInt]; rw [ih]; omega

theorem sumRangeInt_const_mul (n : Nat) (c : Int) (f : Nat → Int) :
    sumRangeInt n (fun k => c * f k) = c * sumRangeInt n f := by
  induction n with
  | zero => simp only [sumRangeInt, Int.mul_zero]
  | succ k ih => simp only [sumRangeInt]; rw [ih]; grind

theorem sumRangeInt_mul_const (n : Nat) (c : Int) (f : Nat → Int) :
    sumRangeInt n (fun k => f k * c) = sumRangeInt n f * c := by
  induction n with
  | zero => simp only [sumRangeInt, Int.zero_mul]
  | succ k ih => simp only [sumRangeInt]; rw [ih]; grind

theorem sumRangeInt_zero_all {n : Nat} {f : Nat → Int} (h : ∀ k, k < n → f k = 0) :
    sumRangeInt n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRangeInt]; rw [ih (fun j hj => h j (by omega)), h k (by omega)]; omega

theorem sumRangeInt_nonneg {n : Nat} {f : Nat → Int} (h : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ sumRangeInt n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumRangeInt]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h k (by omega)
    omega

theorem sumRangeInt_le {n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k ≤ g k) :
    sumRangeInt n f ≤ sumRangeInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumRangeInt]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h k (by omega)
    omega

theorem sumRangeInt_abs_le (n : Nat) (f : Nat → Int) :
    absInt (sumRangeInt n f) ≤ sumRangeInt n (fun k => absInt (f k)) := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumRangeInt]
    have htri := absInt_add_le (sumRangeInt k f) (f k)
    omega

theorem sumRangeInt_swap (m n : Nat) (F : Nat → Nat → Int) :
    sumRangeInt m (fun i => sumRangeInt n (fun j => F i j)) =
    sumRangeInt n (fun j => sumRangeInt m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [sumRangeInt]
    symm
    exact sumRangeInt_zero_all (fun _ _ => rfl)
  | succ k ih =>
    simp only [sumRangeInt]
    rw [ih, ← sumRangeInt_add]

theorem sumRangeInt_eq_zero_of_nonneg {n : Nat} {f : Nat → Int}
    (hnn : ∀ k, k < n → 0 ≤ f k) (hsum : sumRangeInt n f = 0) :
    ∀ k, k < n → f k = 0 := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [sumRangeInt] at hsum
    have h1 : 0 ≤ sumRangeInt m f := sumRangeInt_nonneg (fun j hj => hnn j (by omega))
    have h2 : 0 ≤ f m := hnn m (by omega)
    have hsm : sumRangeInt m f = 0 := by omega
    have hfm : f m = 0 := by omega
    intro k hk
    by_cases hkm : k < m
    · exact ih (fun j hj => hnn j (by omega)) hsm k hkm
    · have : k = m := by omega
      subst this; exact hfm

theorem sumRangeInt_pos_of_pos {n : Nat} {f : Nat → Int} (hn : 0 < n)
    (hpos : ∀ k, k < n → 0 < f k) : 0 < sumRangeInt n f := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [sumRangeInt]
    have h1 : 0 ≤ sumRangeInt m f := sumRangeInt_nonneg (fun j hj => by have := hpos j (by omega); omega)
    have h2 : 0 < f m := hpos m (by omega)
    omega

theorem sumRangeInt_split_at {n : Nat} (f : Nat → Int) (idx : Nat) (hidx : idx < n) :
    sumRangeInt n f = f idx + sumRangeInt n (fun k => if k = idx then 0 else f k) := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRangeInt]
    by_cases h : idx < m
    · have hne : ¬ (m = idx) := by omega
      rw [ite_f hne, ih h]; omega
    · have heq : idx = m := by omega
      subst heq
      have hrest : sumRangeInt idx (fun k => if k = idx then 0 else f k) = sumRangeInt idx f :=
        sumRangeInt_congr (fun k hk => ite_f (by omega))
      rw [ite_t rfl, hrest]; omega

/-- Finite sum `∑_{i : Fin n} f i` over `Int`. -/
def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  sumRangeInt n (fun k => if h : k < n then f ⟨k, h⟩ else 0)

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i : Fin n, f i = g i) :
    sumFin f = sumFin g := by
  unfold sumFin
  apply sumRangeInt_congr
  intro k hk
  simp only [dite_t hk]
  exact h ⟨k, hk⟩

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  unfold sumFin
  rw [← sumRangeInt_add]
  apply sumRangeInt_congr
  intro k hk
  simp only [dite_t hk]

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  unfold sumFin
  rw [← sumRangeInt_sub]
  apply sumRangeInt_congr
  intro k hk
  simp only [dite_t hk]

theorem sumFin_const_mul {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  unfold sumFin
  rw [← sumRangeInt_const_mul]
  apply sumRangeInt_congr
  intro k hk
  simp only [dite_t hk]

theorem sumFin_mul_const {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  unfold sumFin
  rw [← sumRangeInt_mul_const]
  apply sumRangeInt_congr
  intro k hk
  simp only [dite_t hk]

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i : Fin n, 0 ≤ f i) :
    0 ≤ sumFin f := by
  unfold sumFin
  apply sumRangeInt_nonneg
  intro k hk
  simp only [dite_t hk]
  exact h ⟨k, hk⟩

theorem sumFin_le {n : Nat} {f g : Fin n → Int} (h : ∀ i : Fin n, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  unfold sumFin
  apply sumRangeInt_le
  intro k hk
  simp only [dite_t hk]
  exact h ⟨k, hk⟩

theorem sumFin_abs_le {n : Nat} (f : Fin n → Int) :
    absInt (sumFin f) ≤ sumFin (fun i => absInt (f i)) := by
  unfold sumFin
  have h1 := sumRangeInt_abs_le n (fun k => if h : k < n then f ⟨k, h⟩ else 0)
  have h2 : sumRangeInt n (fun k => absInt (if h : k < n then f ⟨k, h⟩ else 0)) =
            sumRangeInt n (fun k => if h : k < n then absInt (f ⟨k, h⟩) else 0) :=
    sumRangeInt_congr (fun k hk => by simp only [dite_t hk])
  dsimp only
  omega

theorem sumFin_swap {m n : Nat} (F : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => F i j)) =
    sumFin (fun j => sumFin (fun i => F i j)) := by
  unfold sumFin
  let G : Nat → Nat → Int := fun i j =>
    if hi : i < m then (if hj : j < n then F ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0
  have hL : sumRangeInt m (fun k => if hi : k < m then sumRangeInt n (fun j => if hj : j < n then F ⟨k, hi⟩ ⟨j, hj⟩ else 0) else 0) =
            sumRangeInt m (fun i => sumRangeInt n (fun j => G i j)) := by
    apply sumRangeInt_congr; intro i hi
    simp only [dite_t hi, G]
  have hR : sumRangeInt n (fun k => if hj : k < n then sumRangeInt m (fun i => if hi : i < m then F ⟨i, hi⟩ ⟨k, hj⟩ else 0) else 0) =
            sumRangeInt n (fun j => sumRangeInt m (fun i => G i j)) := by
    apply sumRangeInt_congr; intro j hj
    simp only [dite_t hj]
    apply sumRangeInt_congr; intro i hi
    simp only [dite_t hi, dite_t hj, G]
  rw [hL, hR, sumRangeInt_swap]

theorem sumFin_eq_zero_of_nonneg {n : Nat} {f : Fin n → Int}
    (hnn : ∀ i : Fin n, 0 ≤ f i) (hsum : sumFin f = 0) :
    ∀ i : Fin n, f i = 0 := by
  unfold sumFin at hsum
  have h0 := sumRangeInt_eq_zero_of_nonneg
    (fun k hk => by simp only [dite_t hk]; exact hnn ⟨k, hk⟩) hsum
  intro i
  have hi := h0 i.val i.isLt
  simp only [dite_t i.isLt] at hi
  exact hi

theorem sumFin_pos_of_pos {n : Nat} {f : Fin n → Int} (hn : 0 < n)
    (hpos : ∀ i : Fin n, 0 < f i) : 0 < sumFin f := by
  unfold sumFin
  apply sumRangeInt_pos_of_pos hn
  intro k hk
  simp only [dite_t hk]
  exact hpos ⟨k, hk⟩

theorem sumFin_split_at {n : Nat} (f : Fin n → Int) (i : Fin n) :
    sumFin f = f i + sumFin (fun j => if j = i then 0 else f j) := by
  unfold sumFin
  have h1 := sumRangeInt_split_at (fun k => if h : k < n then f ⟨k, h⟩ else 0) i.val i.isLt
  simp only [dite_t i.isLt] at h1
  rw [h1]
  congr 1
  apply sumRangeInt_congr
  intro k hk
  simp only [dite_t hk]
  by_cases hki : k = i.val
  · have hfeq : (⟨k, hk⟩ : Fin n) = i := Fin.ext hki
    rw [ite_t hki, ite_t hfeq]
  · have hfne : (⟨k, hk⟩ : Fin n) ≠ i := fun h => hki (congrArg Fin.val h)
    rw [ite_f hki, ite_f hfne]

/-- Every non-empty `Fin n` vector achieves its maximum absolute entry. -/
theorem exists_argmax_abs {n : Nat} (hn : 0 < n) (v : Fin n → Int) :
    ∃ i : Fin n, ∀ j : Fin n, absInt (v j) ≤ absInt (v i) := by
  have aux : ∀ m, (hm : 0 < m) → (hmle : m ≤ n) →
      ∃ idx : Nat, ∃ hidx : idx < m, ∀ k, (hk : k < m) →
        absInt (v ⟨k, by omega⟩) ≤ absInt (v ⟨idx, by omega⟩) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ r ih =>
      intro _ hrle
      cases r with
      | zero =>
        refine ⟨0, by omega, fun k hk => ?_⟩
        have : k = 0 := by omega
        subst this; exact Int.le_refl _
      | succ s =>
        obtain ⟨idx, hidx, hmax⟩ := ih (by omega) (by omega)
        by_cases hcmp : absInt (v ⟨s + 1, by omega⟩) ≤ absInt (v ⟨idx, by omega⟩)
        · refine ⟨idx, by omega, fun k hk => ?_⟩
          by_cases hklt : k < s + 1
          · exact hmax k hklt
          · have : k = s + 1 := by omega
            subst this; exact hcmp
        · refine ⟨s + 1, by omega, fun k hk => ?_⟩
          by_cases hklt : k < s + 1
          · have hprev := hmax k hklt
            omega
          · have : k = s + 1 := by omega
            subst this; exact Int.le_refl _
  obtain ⟨idx, hidx, hmax⟩ := aux n hn (Nat.le_refl n)
  exact ⟨⟨idx, hidx⟩, fun j => hmax j.val j.isLt⟩

/-- Cross-multiplied transitivity for rational ordering with positive denominators. -/
private theorem rat_le_trans {a b c d e f : Int}
    (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h1 : a * d ≤ c * b) (h2 : c * f ≤ e * d) : a * f ≤ e * b := by
  have m1 : (a * d) * f ≤ (c * b) * f := Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : (c * f) * b ≤ (e * d) * b := Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have eq1 : (a * f) * d = (a * d) * f := by grind
  have eq2 : (c * b) * f = (c * f) * b := by grind
  have eq3 : (e * d) * b = (e * b) * d := by grind
  have hcomb : (a * f) * d ≤ (e * b) * d := by omega
  by_cases hle : a * f ≤ e * b
  · exact hle
  · have hp : 0 < (a * f - e * b) * d := Int.mul_pos (by omega) hd
    have hdiff : (a * f - e * b) * d = (a * f) * d - (e * b) * d := by grind
    omega

/-- Every non-empty list of positive-denominator rationals achieves its exact minimum. -/
theorem exists_min_ratio {n : Nat} (hn : 0 < n) (num den : Fin n → Int)
    (hden : ∀ i, 0 < den i) :
    ∃ i : Fin n, ∀ j : Fin n, num i * den j ≤ num j * den i := by
  have aux : ∀ m, (hm : 0 < m) → (hmle : m ≤ n) →
      ∃ idx : Nat, ∃ hidx : idx < m, ∀ k, (hk : k < m) →
        num ⟨idx, by omega⟩ * den ⟨k, by omega⟩ ≤ num ⟨k, by omega⟩ * den ⟨idx, by omega⟩ := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ r ih =>
      intro _ hrle
      cases r with
      | zero =>
        refine ⟨0, by omega, fun k hk => ?_⟩
        have : k = 0 := by omega
        subst this; exact Int.le_refl _
      | succ s =>
        obtain ⟨idx, hidx, hmin⟩ := ih (by omega) (by omega)
        by_cases hcmp : num ⟨idx, by omega⟩ * den ⟨s + 1, by omega⟩ ≤
                        num ⟨s + 1, by omega⟩ * den ⟨idx, by omega⟩
        · refine ⟨idx, by omega, fun k hk => ?_⟩
          by_cases hklt : k < s + 1
          · exact hmin k hklt
          · have : k = s + 1 := by omega
            subst this; exact hcmp
        · refine ⟨s + 1, by omega, fun k hk => ?_⟩
          by_cases hklt : k < s + 1
          · exact rat_le_trans (hden ⟨s + 1, by omega⟩) (hden ⟨idx, by omega⟩) (hden ⟨k, by omega⟩)
              (by omega) (hmin k hklt)
          · have : k = s + 1 := by omega
            subst this; exact Int.le_refl _
  obtain ⟨idx, hidx, hmin⟩ := aux n hn (Nat.le_refl n)
  exact ⟨⟨idx, hidx⟩, fun j => hmin j.val j.isLt⟩

/-- Every non-empty list of positive-denominator rationals achieves its exact maximum. -/
theorem exists_max_ratio {n : Nat} (hn : 0 < n) (num den : Fin n → Int)
    (hden : ∀ i, 0 < den i) :
    ∃ i : Fin n, ∀ j : Fin n, num j * den i ≤ num i * den j := by
  obtain ⟨i, hmin⟩ := exists_min_ratio hn (fun k => -num k) den hden
  refine ⟨i, fun j => ?_⟩
  have hj := hmin j
  have e1 : (-num i) * den j = -(num i * den j) := by grind
  have e2 : (-num j) * den i = -(num j * den i) := by grind
  omega


/-! ## Section 1: Universal 2x2 & 3x3 Cayley-Hamilton, Adjugate, Det & Newton's Identities -/

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def eye2 : Mat2 := ⟨1, 0, 0, 1⟩
def zero2 : Mat2 := ⟨0, 0, 0, 0⟩

def add2 (X Y : Mat2) : Mat2 :=
  ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩

def sub2 (X Y : Mat2) : Mat2 :=
  ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩

def smul2 (s : Int) (X : Mat2) : Mat2 :=
  ⟨s * X.a, s * X.b, s * X.c, s * X.d⟩

def mul2 (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def transpose2 (X : Mat2) : Mat2 := ⟨X.a, X.c, X.b, X.d⟩
def tr2 (X : Mat2) : Int := X.a + X.d
def det2 (X : Mat2) : Int := X.a * X.d - X.b * X.c
def adj2 (X : Mat2) : Mat2 := ⟨X.d, -X.b, -X.c, X.a⟩

theorem mul2_assoc (A B C : Mat2) : mul2 (mul2 A B) C = mul2 A (mul2 B C) := by
  cases A; cases B; cases C
  simp only [mul2, Mat2.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem tr2_mul_comm (A B : Mat2) : tr2 (mul2 A B) = tr2 (mul2 B A) := by
  cases A; cases B; simp only [tr2, mul2]; grind

theorem det2_transpose (A : Mat2) : det2 (transpose2 A) = det2 A := by
  cases A; simp only [det2, transpose2]; grind

theorem det2_mul (A B : Mat2) : det2 (mul2 A B) = det2 A * det2 B := by
  cases A; cases B; simp only [det2, mul2]; grind

theorem mul_adj2_eq_det_eye (A : Mat2) : mul2 A (adj2 A) = smul2 (det2 A) eye2 := by
  cases A; simp only [mul2, adj2, smul2, det2, eye2, Mat2.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem adj2_mul_eq_det_eye (A : Mat2) : mul2 (adj2 A) A = smul2 (det2 A) eye2 := by
  cases A; simp only [mul2, adj2, smul2, det2, eye2, Mat2.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem det2_adj2 (A : Mat2) : det2 (adj2 A) = det2 A := by
  cases A; simp only [det2, adj2]; grind

/-- Universal 2x2 Cayley-Hamilton Theorem: `A^2 - tr(A) A + det(A) I = 0`. -/
theorem cayley_hamilton_2x2 (A : Mat2) :
    add2 (sub2 (mul2 A A) (smul2 (tr2 A) A)) (smul2 (det2 A) eye2) = zero2 := by
  cases A
  simp only [add2, sub2, mul2, smul2, tr2, det2, eye2, zero2, Mat2.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Universal 2x2 Newton's Trace Identity (k = 2): `2 det(A) = tr(A)^2 - tr(A^2)`. -/
theorem newton_2x2_k2 (A : Mat2) :
    2 * det2 A = tr2 A * tr2 A - tr2 (mul2 A A) := by
  cases A; simp only [det2, tr2, mul2]; grind

/-- Universal 2x2 similarity invariance of trace & determinant for invertible `U, V`. -/
theorem tr2_conj (U V A : Mat2) (hUV : mul2 U V = eye2) :
    tr2 (mul2 (mul2 U A) V) = tr2 A := by
  cases U; cases V; cases A
  simp only [mul2, eye2, Mat2.mk.injEq] at hUV
  simp only [tr2, mul2]
  grind

theorem det2_conj (U V A : Mat2) (hUV : mul2 U V = eye2) :
    det2 (mul2 (mul2 U A) V) = det2 A := by
  have hdet : det2 U * det2 V = 1 := by
    have := congrArg det2 hUV
    rw [det2_mul] at this
    exact this
  rw [det2_mul, det2_mul]
  have : det2 U * det2 A * det2 V = (det2 U * det2 V) * det2 A := by grind
  rw [this, hdet]; omega

structure Mat3 where
  a00 : Int
  a01 : Int
  a02 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a20 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq, Repr

def eye3 : Mat3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩
def zero3 : Mat3 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def add3 (X Y : Mat3) : Mat3 :=
  ⟨X.a00 + Y.a00, X.a01 + Y.a01, X.a02 + Y.a02,
   X.a10 + Y.a10, X.a11 + Y.a11, X.a12 + Y.a12,
   X.a20 + Y.a20, X.a21 + Y.a21, X.a22 + Y.a22⟩

def sub3 (X Y : Mat3) : Mat3 :=
  ⟨X.a00 - Y.a00, X.a01 - Y.a01, X.a02 - Y.a02,
   X.a10 - Y.a10, X.a11 - Y.a11, X.a12 - Y.a12,
   X.a20 - Y.a20, X.a21 - Y.a21, X.a22 - Y.a22⟩

def smul3 (s : Int) (X : Mat3) : Mat3 :=
  ⟨s * X.a00, s * X.a01, s * X.a02,
   s * X.a10, s * X.a11, s * X.a12,
   s * X.a20, s * X.a21, s * X.a22⟩

def mul3 (X Y : Mat3) : Mat3 :=
  ⟨X.a00 * Y.a00 + X.a01 * Y.a10 + X.a02 * Y.a20,
   X.a00 * Y.a01 + X.a01 * Y.a11 + X.a02 * Y.a21,
   X.a00 * Y.a02 + X.a01 * Y.a12 + X.a02 * Y.a22,
   X.a10 * Y.a00 + X.a11 * Y.a10 + X.a12 * Y.a20,
   X.a10 * Y.a01 + X.a11 * Y.a11 + X.a12 * Y.a21,
   X.a10 * Y.a02 + X.a11 * Y.a12 + X.a12 * Y.a22,
   X.a20 * Y.a00 + X.a21 * Y.a10 + X.a22 * Y.a20,
   X.a20 * Y.a01 + X.a21 * Y.a11 + X.a22 * Y.a21,
   X.a20 * Y.a02 + X.a21 * Y.a12 + X.a22 * Y.a22⟩

def transpose3 (X : Mat3) : Mat3 :=
  ⟨X.a00, X.a10, X.a20,
   X.a01, X.a11, X.a21,
   X.a02, X.a12, X.a22⟩

def tr3 (X : Mat3) : Int := X.a00 + X.a11 + X.a22

/-- Sum of 2x2 principal minors `e_2(X)` of a 3x3 matrix. -/
def e2_3 (X : Mat3) : Int :=
  (X.a00 * X.a11 - X.a01 * X.a10) +
  (X.a00 * X.a22 - X.a02 * X.a20) +
  (X.a11 * X.a22 - X.a12 * X.a21)

def det3 (X : Mat3) : Int :=
  X.a00 * (X.a11 * X.a22 - X.a12 * X.a21) -
  X.a01 * (X.a10 * X.a22 - X.a12 * X.a20) +
  X.a02 * (X.a10 * X.a21 - X.a11 * X.a20)

def adj3 (X : Mat3) : Mat3 :=
  ⟨  (X.a11 * X.a22 - X.a12 * X.a21), -(X.a01 * X.a22 - X.a02 * X.a21),  (X.a01 * X.a12 - X.a02 * X.a11),
   -(X.a10 * X.a22 - X.a12 * X.a20),  (X.a00 * X.a22 - X.a02 * X.a20), -(X.a00 * X.a12 - X.a02 * X.a10),
    (X.a10 * X.a21 - X.a11 * X.a20), -(X.a00 * X.a21 - X.a01 * X.a20),  (X.a00 * X.a11 - X.a01 * X.a10)⟩

theorem tr3_mul_comm (A B : Mat3) : tr3 (mul3 A B) = tr3 (mul3 B A) := by
  cases A; cases B; simp only [tr3, mul3]; grind

theorem det3_transpose (A : Mat3) : det3 (transpose3 A) = det3 A := by
  cases A; simp only [det3, transpose3]; grind

/-- Universal 3x3 Determinant Multiplicativity: `det(A B) = det(A) det(B)`. -/
theorem det3_mul (A B : Mat3) : det3 (mul3 A B) = det3 A * det3 B := by
  cases A; cases B; simp only [det3, mul3]; grind

/-- Universal 3x3 Adjugate Identity (Right): `A * adj(A) = det(A) * I`. -/
theorem mul_adj3_eq_det_eye (A : Mat3) : mul3 A (adj3 A) = smul3 (det3 A) eye3 := by
  cases A; simp only [mul3, adj3, smul3, det3, eye3, Mat3.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Universal 3x3 Adjugate Identity (Left): `adj(A) * A = det(A) * I`. -/
theorem adj3_mul_eq_det_eye (A : Mat3) : mul3 (adj3 A) A = smul3 (det3 A) eye3 := by
  cases A; simp only [mul3, adj3, smul3, det3, eye3, Mat3.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Universal 3x3 Adjugate Determinant: `det(adj(A)) = det(A)^2`. -/
theorem det3_adj3 (A : Mat3) : det3 (adj3 A) = det3 A * det3 A := by
  cases A; simp only [det3, adj3]; grind

/-- Universal 3x3 Faddeev-LeVerrier Step 3 produces `adj(A)` exactly:
    `M_3 = A^2 - tr(A) A + e_2(A) I = adj(A)`. -/
theorem faddeev_3x3_M3_eq_adj (A : Mat3) :
    add3 (sub3 (mul3 A A) (smul3 (tr3 A) A)) (smul3 (e2_3 A) eye3) = adj3 A := by
  cases A
  simp only [add3, sub3, mul3, smul3, tr3, e2_3, eye3, adj3, Mat3.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Universal 3x3 Cayley-Hamilton Theorem:
    `A^3 - tr(A) A^2 + e_2(A) A - det(A) I = 0`. -/
theorem cayley_hamilton_3x3 (A : Mat3) :
    sub3 (add3 (sub3 (mul3 A (mul3 A A)) (smul3 (tr3 A) (mul3 A A)))
               (smul3 (e2_3 A) A))
         (smul3 (det3 A) eye3) = zero3 := by
  cases A
  simp only [add3, sub3, mul3, smul3, tr3, e2_3, det3, eye3, zero3, Mat3.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Universal 3x3 Newton's Trace Identity (k = 2): `2 e_2(A) = tr(A)^2 - tr(A^2)`. -/
theorem newton_3x3_k2 (A : Mat3) :
    2 * e2_3 A = tr3 A * tr3 A - tr3 (mul3 A A) := by
  cases A; simp only [e2_3, tr3, mul3]; grind

/-- Universal 3x3 Newton's Trace Identity (k = 3):
    `3 det(A) = e_2(A) tr(A) - tr(A) tr(A^2) + tr(A^3)`. -/
theorem newton_3x3_k3 (A : Mat3) :
    3 * det3 A = e2_3 A * tr3 A - tr3 A * tr3 (mul3 A A) + tr3 (mul3 A (mul3 A A)) := by
  cases A; simp only [det3, e2_3, tr3, mul3]; grind

/-- Universal 3x3 Faddeev-LeVerrier Trace Formula for `c_1 = e_2(A)` and `c_0 = -det(A)`. -/
theorem faddeev_3x3_traces (A : Mat3) :
    let M2 := sub3 A (smul3 (tr3 A) eye3)
    let M3 := add3 (mul3 A M2) (smul3 (e2_3 A) eye3)
    (-tr3 (mul3 A M2) = 2 * e2_3 A) ∧ (tr3 (mul3 A M3) = 3 * det3 A) := by
  cases A
  simp only [sub3, add3, mul3, smul3, tr3, e2_3, det3, eye3]
  exact ⟨by grind, by grind⟩

/-- Universal 3x3 similarity invariance of determinant. -/
theorem det3_conj (U V A : Mat3) (hUV : mul3 U V = eye3) :
    det3 (mul3 (mul3 U A) V) = det3 A := by
  have hdet : det3 U * det3 V = 1 := by
    have := congrArg det3 hUV
    rw [det3_mul] at this
    exact this
  rw [det3_mul, det3_mul]
  have : det3 U * det3 A * det3 V = (det3 U * det3 V) * det3 A := by grind
  rw [this, hdet]; omega

/-- Universal Newton's Trace Identities for Degree 4 (`n = 4`, arbitrary roots `r1..r4`). -/
def e1_4 (r1 r2 r3 r4 : Int) : Int := r1 + r2 + r3 + r4
def e2_4 (r1 r2 r3 r4 : Int) : Int := r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4
def e3_4 (r1 r2 r3 r4 : Int) : Int := r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4
def e4_4 (r1 r2 r3 r4 : Int) : Int := r1 * r2 * r3 * r4
def p1_4 (r1 r2 r3 r4 : Int) : Int := r1 + r2 + r3 + r4
def p2_4 (r1 r2 r3 r4 : Int) : Int := r1^2 + r2^2 + r3^2 + r4^2
def p3_4 (r1 r2 r3 r4 : Int) : Int := r1^3 + r2^3 + r3^3 + r4^3
def p4_4 (r1 r2 r3 r4 : Int) : Int := r1^4 + r2^4 + r3^4 + r4^4

theorem newton_4_k1 (r1 r2 r3 r4 : Int) :
    e1_4 r1 r2 r3 r4 = p1_4 r1 r2 r3 r4 := rfl

theorem newton_4_k2 (r1 r2 r3 r4 : Int) :
    2 * e2_4 r1 r2 r3 r4 = e1_4 r1 r2 r3 r4 * p1_4 r1 r2 r3 r4 - p2_4 r1 r2 r3 r4 := by
  simp only [e1_4, e2_4, p1_4, p2_4]; grind

theorem newton_4_k3 (r1 r2 r3 r4 : Int) :
    3 * e3_4 r1 r2 r3 r4 =
      e2_4 r1 r2 r3 r4 * p1_4 r1 r2 r3 r4 -
      e1_4 r1 r2 r3 r4 * p2_4 r1 r2 r3 r4 +
      p3_4 r1 r2 r3 r4 := by
  simp only [e1_4, e2_4, e3_4, p1_4, p2_4, p3_4]; grind

theorem newton_4_k4 (r1 r2 r3 r4 : Int) :
    4 * e4_4 r1 r2 r3 r4 =
      e3_4 r1 r2 r3 r4 * p1_4 r1 r2 r3 r4 -
      e2_4 r1 r2 r3 r4 * p2_4 r1 r2 r3 r4 +
      e1_4 r1 r2 r3 r4 * p3_4 r1 r2 r3 r4 -
      p4_4 r1 r2 r3 r4 := by
  simp only [e1_4, e2_4, e3_4, e4_4, p1_4, p2_4, p3_4, p4_4]; grind

theorem vieta_charpoly_4 (x r1 r2 r3 r4 : Int) :
    (x - r1) * (x - r2) * (x - r3) * (x - r4) =
    x^4 - e1_4 r1 r2 r3 r4 * x^3 + e2_4 r1 r2 r3 r4 * x^2 -
    e3_4 r1 r2 r3 r4 * x + e4_4 r1 r2 r3 r4 := by
  simp only [e1_4, e2_4, e3_4, e4_4]; grind


/-! ## Section 2: Universal Gershgorin Circle & Levy-Desplanques Theorems (`∀ n ≥ 1`) -/

/-- Exact matrix-vector product `(A v)_i = ∑_j A i j * v j`. -/
def matVecMul {n : Nat} (A : Fin n → Fin n → Int) (v : Fin n → Int) (i : Fin n) : Int :=
  sumFin (fun j => A i j * v j)

/-- Exact transpose matrix-vector product `(A^T w)_j = ∑_i A i j * w i`. -/
def matTVecMul {n : Nat} (A : Fin n → Fin n → Int) (w : Fin n → Int) (j : Fin n) : Int :=
  sumFin (fun i => A i j * w i)

/-- Gershgorin row radius `R_i(A) = ∑_{j ≠ i} |A_{ij}|`. -/
def rowRadius {n : Nat} (A : Fin n → Fin n → Int) (i : Fin n) : Int :=
  sumFin (fun j => if j = i then 0 else absInt (A i j))

/-- Gershgorin column radius `C_j(A) = ∑_{i ≠ j} |A_{ij}|`. -/
def colRadius {n : Nat} (A : Fin n → Fin n → Int) (j : Fin n) : Int :=
  rowRadius (fun r c => A c r) j

/-- Strict row diagonal dominance: `∀ i, ∑_{j ≠ i} |A_{ij}| < |A_{ii}|`. -/
def strictlyDiagDom {n : Nat} (A : Fin n → Fin n → Int) : Prop :=
  ∀ i : Fin n, rowRadius A i < absInt (A i i)

/-- Strict column diagonal dominance. -/
def strictlyColDiagDom {n : Nat} (A : Fin n → Fin n → Int) : Prop :=
  ∀ j : Fin n, colRadius A j < absInt (A j j)

theorem rowRadius_nonneg {n : Nat} (A : Fin n → Fin n → Int) (i : Fin n) :
    0 ≤ rowRadius A i := by
  unfold rowRadius
  apply sumFin_nonneg
  intro j
  by_cases hji : j = i
  · rw [ite_t hji]; exact Int.le_refl 0
  · rw [ite_f hji]; exact absInt_nonneg _

theorem matVecMul_sub {n : Nat} (A : Fin n → Fin n → Int) (x y : Fin n → Int) (i : Fin n) :
    matVecMul A (fun j => x j - y j) i = matVecMul A x i - matVecMul A y i := by
  unfold matVecMul
  rw [← sumFin_sub]
  apply sumFin_congr
  intro j; grind

/-- Key Gershgorin inequality at a max-magnitude coordinate `i`. -/
theorem gershgorin_row_bound {n : Nat} (A : Fin n → Fin n → Int) (lam : Int)
    (v : Fin n → Int) (i : Fin n)
    (hmax : ∀ j : Fin n, absInt (v j) ≤ absInt (v i))
    (heig : matVecMul A v i = lam * v i) :
    absInt (lam - A i i) * absInt (v i) ≤ rowRadius A i * absInt (v i) := by
  have hsplit := sumFin_split_at (fun j => A i j * v j) i
  unfold matVecMul at heig
  have hdiff : (lam - A i i) * v i = sumFin (fun j => if j = i then 0 else A i j * v j) := by
    have : (lam - A i i) * v i = lam * v i - A i i * v i := by grind
    rw [this, ← heig, hsplit]; omega
  rw [← absInt_mul, hdiff]
  have htri := sumFin_abs_le (fun j => if j = i then 0 else A i j * v j)
  have hterm : sumFin (fun j => absInt (if j = i then 0 else A i j * v j)) ≤
               sumFin (fun j => (if j = i then 0 else absInt (A i j)) * absInt (v i)) := by
    apply sumFin_le
    intro j
    by_cases hji : j = i
    · rw [ite_t hji, ite_t hji, absInt_zero, Int.zero_mul]; exact Int.le_refl 0
    · rw [ite_f hji, ite_f hji, absInt_mul]
      exact Int.mul_le_mul_of_nonneg_left (hmax j) (absInt_nonneg _)
  rw [sumFin_mul_const] at hterm
  unfold rowRadius
  omega

/-- Universal Gershgorin Circle Theorem (arbitrary dimension `n`):
    If `A v = λ v` with `v ≠ 0`, then `∃ i : Fin n, |λ - A i i| ≤ ∑_{j ≠ i} |A i j|`. -/
theorem gershgorin_circle_theorem {n : Nat} (A : Fin n → Fin n → Int) (lam : Int)
    (v : Fin n → Int) (hnz : ∃ k : Fin n, v k ≠ 0)
    (heig : ∀ i : Fin n, matVecMul A v i = lam * v i) :
    ∃ i : Fin n, absInt (lam - A i i) ≤ rowRadius A i := by
  obtain ⟨k0, hk0⟩ := hnz
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k0.val) k0.isLt
  obtain ⟨i, hmax⟩ := exists_argmax_abs hn v
  have hvi_pos : 0 < absInt (v i) := by
    have h1 : 0 < absInt (v k0) := (absInt_pos_iff _).mpr hk0
    have h2 := hmax k0
    omega
  have hbd := gershgorin_row_bound A lam v i hmax (heig i)
  refine ⟨i, ?_⟩
  by_cases hle : absInt (lam - A i i) ≤ rowRadius A i
  · exact hle
  · have hstrict : 0 < (absInt (lam - A i i) - rowRadius A i) * absInt (v i) :=
      Int.mul_pos (by omega) hvi_pos
    have hexp : (absInt (lam - A i i) - rowRadius A i) * absInt (v i) =
                absInt (lam - A i i) * absInt (v i) - rowRadius A i * absInt (v i) := by grind
    omega

/-- Universal Column Gershgorin Circle Theorem (via `A^T`). -/
theorem gershgorin_col_circle_theorem {n : Nat} (A : Fin n → Fin n → Int) (lam : Int)
    (w : Fin n → Int) (hnz : ∃ k : Fin n, w k ≠ 0)
    (heig : ∀ j : Fin n, matTVecMul A w j = lam * w j) :
    ∃ j : Fin n, absInt (lam - A j j) ≤ colRadius A j :=
  gershgorin_circle_theorem (fun r c => A c r) lam w hnz heig

/-- Strict diagonal dominance excludes `0` from every Gershgorin disk. -/
theorem gershgorin_zero_excluded {n : Nat} (A : Fin n → Fin n → Int)
    (hsdd : strictlyDiagDom A) (i : Fin n) :
    ¬ (absInt (0 - A i i) ≤ rowRadius A i) := by
  have h0 : absInt (0 - A i i) = absInt (A i i) := by
    have : 0 - A i i = -A i i := by omega
    rw [this, absInt_neg]
  rw [h0]
  have hi := hsdd i
  omega

/-- Universal Levy-Desplanques Theorem (arbitrary dimension `n`):
    Strictly diagonally dominant matrices have trivial kernel (`A v = 0 → v = 0`). -/
theorem levy_desplanques_injective {n : Nat} (A : Fin n → Fin n → Int)
    (hsdd : strictlyDiagDom A) (v : Fin n → Int)
    (hker : ∀ i : Fin n, matVecMul A v i = 0) :
    ∀ k : Fin n, v k = 0 := by
  intro k
  by_cases hk : v k = 0
  · exact hk
  · have heig : ∀ i : Fin n, matVecMul A v i = 0 * v i := by
      intro i; rw [Int.zero_mul]; exact hker i
    obtain ⟨i, hi⟩ := gershgorin_circle_theorem A 0 v ⟨k, hk⟩ heig
    exact False.elim (gershgorin_zero_excluded A hsdd i hi)

/-- Universal Levy-Desplanques Uniqueness of Linear Systems (`A x = A y → x = y`). -/
theorem levy_desplanques_unique_solution {n : Nat} (A : Fin n → Fin n → Int)
    (hsdd : strictlyDiagDom A) (x y : Fin n → Int)
    (heq : ∀ i : Fin n, matVecMul A x i = matVecMul A y i) :
    ∀ k : Fin n, x k = y k := by
  have hker : ∀ i : Fin n, matVecMul A (fun j => x j - y j) i = 0 := by
    intro i; rw [matVecMul_sub, heq i]; omega
  intro k
  have hk := levy_desplanques_injective A hsdd (fun j => x j - y j) hker k
  omega

/-- Universal Column Levy-Desplanques Theorem. -/
theorem levy_desplanques_col_injective {n : Nat} (A : Fin n → Fin n → Int)
    (hsdd : strictlyColDiagDom A) (w : Fin n → Int)
    (hker : ∀ j : Fin n, matTVecMul A w j = 0) :
    ∀ k : Fin n, w k = 0 :=
  levy_desplanques_injective (fun r c => A c r) hsdd w hker

/-- Universal Spectral Radius `∞`-Norm Bound: `|λ| ≤ max_i ∑_j |A_{ij}|`. -/
theorem gershgorin_eigenvalue_inf_norm_bound {n : Nat} (A : Fin n → Fin n → Int)
    (lam : Int) (v : Fin n → Int) (hnz : ∃ k : Fin n, v k ≠ 0)
    (heig : ∀ i : Fin n, matVecMul A v i = lam * v i) :
    ∃ i : Fin n, absInt lam ≤ sumFin (fun j => absInt (A i j)) := by
  obtain ⟨i, hi⟩ := gershgorin_circle_theorem A lam v hnz heig
  refine ⟨i, ?_⟩
  have hsp := sumFin_split_at (fun j => absInt (A i j)) i
  have htri : absInt lam ≤ absInt (lam - A i i) + absInt (A i i) := by
    have h := absInt_add_le (lam - A i i) (A i i)
    have : (lam - A i i) + A i i = lam := by omega
    rw [this] at h; exact h
  unfold rowRadius at hi
  omega

/-- Universal Scaled Stochastic Matrix Eigenvalue Bound:
    If `A ≥ 0` has constant row sum `S`, every eigenvalue satisfies `|λ| ≤ S`. -/
theorem stochastic_scaled_eigenvalue_bound {n : Nat} (S : Int)
    (A : Fin n → Fin n → Int) (lam : Int) (v : Fin n → Int)
    (hnn : ∀ i j : Fin n, 0 ≤ A i j)
    (hrow : ∀ i : Fin n, sumFin (fun j => A i j) = S)
    (hnz : ∃ k : Fin n, v k ≠ 0)
    (heig : ∀ i : Fin n, matVecMul A v i = lam * v i) :
    absInt lam ≤ S := by
  obtain ⟨i, hi⟩ := gershgorin_eigenvalue_inf_norm_bound A lam v hnz heig
  have habs : sumFin (fun j => absInt (A i j)) = sumFin (fun j => A i j) :=
    sumFin_congr (fun j => absInt_of_nonneg (hnn i j))
  rw [habs, hrow i] at hi
  exact hi

/-- Universal Unit Stochastic Matrix Eigenvalue Bound: `|λ| ≤ 1`. -/
theorem stochastic_unit_eigenvalue_le_one {n : Nat}
    (A : Fin n → Fin n → Int) (lam : Int) (v : Fin n → Int)
    (hnn : ∀ i j : Fin n, 0 ≤ A i j)
    (hrow : ∀ i : Fin n, sumFin (fun j => A i j) = 1)
    (hnz : ∃ k : Fin n, v k ≠ 0)
    (heig : ∀ i : Fin n, matVecMul A v i = lam * v i) :
    absInt lam ≤ 1 :=
  stochastic_scaled_eigenvalue_bound 1 A lam v hnn hrow hnz heig

/-- Strict diagonal dominance with positive diagonal forces all eigenvalues `> 0`. -/
theorem gershgorin_pos_diag_sdd_eigenvalues_pos {n : Nat} (A : Fin n → Fin n → Int)
    (lam : Int) (v : Fin n → Int)
    (hpos : ∀ i : Fin n, rowRadius A i < A i i)
    (hnz : ∃ k : Fin n, v k ≠ 0)
    (heig : ∀ i : Fin n, matVecMul A v i = lam * v i) :
    0 < lam := by
  obtain ⟨i, hi⟩ := gershgorin_circle_theorem A lam v hnz heig
  have hpi := hpos i
  unfold absInt at hi
  split at hi <;> omega


/-! ## Section 3: Universal Collatz-Wielandt Perron-Frobenius Sandwich (`∀ n ≥ 1`) -/

/-- Exact adjoint inner-product identity: `v^T (A x) = (A^T v)^T x`. -/
theorem dot_matVec_eq_dot_matTVec {n : Nat} (A : Fin n → Fin n → Int)
    (v x : Fin n → Int) :
    sumFin (fun i => v i * matVecMul A x i) =
    sumFin (fun j => matTVecMul A v j * x j) := by
  unfold matVecMul matTVecMul
  have hL : sumFin (fun i => v i * sumFin (fun j => A i j * x j)) =
            sumFin (fun i => sumFin (fun j => A i j * v i * x j)) := by
    apply sumFin_congr; intro i
    rw [← sumFin_const_mul]
    apply sumFin_congr; intro j; grind
  have hR : sumFin (fun j => sumFin (fun i => A i j * v i) * x j) =
            sumFin (fun j => sumFin (fun i => A i j * v i * x j)) := by
    apply sumFin_congr; intro j
    rw [← sumFin_mul_const]
  rw [hL, hR, sumFin_swap]

/-- Helper: cancel a strictly positive right multiplier in `a * s ≤ b * s`. -/
private theorem le_of_mul_le_mul_pos_right {a b s : Int} (hs : 0 < s)
    (h : a * s ≤ b * s) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hp : 0 < (a - b) * s := Int.mul_pos (by omega) hs
    have heq : (a - b) * s = a * s - b * s := by grind
    omega

/-- Universal Collatz-Wielandt Lower Bound (rational eigenvalue `p/q`, arbitrary `n ≥ 1`):
    If `q * (A^T v)_j = p * v_j` (`q > 0, v > 0`) and `x > 0`, and `i_min` minimizes
    `(A x)_i / x_i`, then `q * (A x)_{i_min} ≤ p * x_{i_min}` (i.e. `(A x)_{i_min}/x_{i_min} ≤ p/q`). -/
theorem collatz_wielandt_lower_bound {n : Nat} (hn : 0 < n)
    (A : Fin n → Fin n → Int) (v x : Fin n → Int) (p q : Int)
    (hq : 0 < q) (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 < x i)
    (heig : ∀ j, q * matTVecMul A v j = p * v j)
    (i_min : Fin n)
    (hmin : ∀ j, matVecMul A x i_min * x j ≤ matVecMul A x j * x i_min) :
    q * matVecMul A x i_min ≤ p * x i_min := by
  let S := sumFin (fun j => v j * x j)
  have hS_pos : 0 < S := sumFin_pos_of_pos hn (fun j => Int.mul_pos (hv j) (hx j))
  have hsum_le : sumFin (fun j => (q * v j) * (matVecMul A x i_min * x j)) ≤
                 sumFin (fun j => (q * v j) * (matVecMul A x j * x i_min)) := by
    apply sumFin_le; intro j
    have hvj := hv j
    have hqv : 0 ≤ q * v j := Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_le_mul_of_nonneg_left (hmin j) hqv
  have hLHS : sumFin (fun j => (q * v j) * (matVecMul A x i_min * x j)) =
              (q * matVecMul A x i_min) * S := by
    dsimp only [S]
    rw [← sumFin_const_mul]
    apply sumFin_congr; intro j; grind
  have hRHS : sumFin (fun j => (q * v j) * (matVecMul A x j * x i_min)) =
              (p * x i_min) * S := by
    have h1 : sumFin (fun j => (q * v j) * (matVecMul A x j * x i_min)) =
              (q * x i_min) * sumFin (fun j => v j * matVecMul A x j) := by
      rw [← sumFin_const_mul]
      apply sumFin_congr; intro j; grind
    rw [h1, dot_matVec_eq_dot_matTVec]
    have h2 : (q * x i_min) * sumFin (fun j => matTVecMul A v j * x j) =
              x i_min * sumFin (fun j => (q * matTVecMul A v j) * x j) := by
      rw [← sumFin_const_mul, ← sumFin_const_mul]
      apply sumFin_congr; intro j; grind
    rw [h2]
    have h3 : sumFin (fun j => (q * matTVecMul A v j) * x j) =
              sumFin (fun j => (p * v j) * x j) :=
      sumFin_congr (fun j => by rw [heig j])
    rw [h3]
    dsimp only [S]
    rw [← sumFin_const_mul, ← sumFin_const_mul]
    apply sumFin_congr; intro j; grind
  rw [hLHS, hRHS] at hsum_le
  exact le_of_mul_le_mul_pos_right hS_pos hsum_le

/-- Universal Collatz-Wielandt Upper Bound (rational eigenvalue `p/q`, arbitrary `n ≥ 1`):
    If `i_max` maximizes `(A x)_i / x_i`, then `p * x_{i_max} ≤ q * (A x)_{i_max}`. -/
theorem collatz_wielandt_upper_bound {n : Nat} (hn : 0 < n)
    (A : Fin n → Fin n → Int) (v x : Fin n → Int) (p q : Int)
    (hq : 0 < q) (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 < x i)
    (heig : ∀ j, q * matTVecMul A v j = p * v j)
    (i_max : Fin n)
    (hmax : ∀ j, matVecMul A x j * x i_max ≤ matVecMul A x i_max * x j) :
    p * x i_max ≤ q * matVecMul A x i_max := by
  let S := sumFin (fun j => v j * x j)
  have hS_pos : 0 < S := sumFin_pos_of_pos hn (fun j => Int.mul_pos (hv j) (hx j))
  have hsum_le : sumFin (fun j => (q * v j) * (matVecMul A x j * x i_max)) ≤
                 sumFin (fun j => (q * v j) * (matVecMul A x i_max * x j)) := by
    apply sumFin_le; intro j
    have hvj := hv j
    have hqv : 0 ≤ q * v j := Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_le_mul_of_nonneg_left (hmax j) hqv
  have hRHS : sumFin (fun j => (q * v j) * (matVecMul A x i_max * x j)) =
              (q * matVecMul A x i_max) * S := by
    dsimp only [S]
    rw [← sumFin_const_mul]
    apply sumFin_congr; intro j; grind
  have hLHS : sumFin (fun j => (q * v j) * (matVecMul A x j * x i_max)) =
              (p * x i_max) * S := by
    have h1 : sumFin (fun j => (q * v j) * (matVecMul A x j * x i_max)) =
              (q * x i_max) * sumFin (fun j => v j * matVecMul A x j) := by
      rw [← sumFin_const_mul]
      apply sumFin_congr; intro j; grind
    rw [h1, dot_matVec_eq_dot_matTVec]
    have h2 : (q * x i_max) * sumFin (fun j => matTVecMul A v j * x j) =
              x i_max * sumFin (fun j => (q * matTVecMul A v j) * x j) := by
      rw [← sumFin_const_mul, ← sumFin_const_mul]
      apply sumFin_congr; intro j; grind
    rw [h2]
    have h3 : sumFin (fun j => (q * matTVecMul A v j) * x j) =
              sumFin (fun j => (p * v j) * x j) :=
      sumFin_congr (fun j => by rw [heig j])
    rw [h3]
    dsimp only [S]
    rw [← sumFin_const_mul, ← sumFin_const_mul]
    apply sumFin_congr; intro j; grind
  rw [hLHS, hRHS] at hsum_le
  exact le_of_mul_le_mul_pos_right hS_pos hsum_le

/-- Universal Collatz-Wielandt Perron-Frobenius Sandwich Theorem (arbitrary `n ≥ 1`, rational `p/q`):
    For EVERY positive test vector `x > 0`, there exist indices `i_min, i_max` achieving
    the exact min/max ratios such that `(A x)_{i_min}/x_{i_min} ≤ p/q ≤ (A x)_{i_max}/x_{i_max}`. -/
theorem collatz_wielandt_sandwich {n : Nat} (hn : 0 < n)
    (A : Fin n → Fin n → Int) (v x : Fin n → Int) (p q : Int)
    (hq : 0 < q) (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 < x i)
    (heig : ∀ j, q * matTVecMul A v j = p * v j) :
    ∃ i_min i_max : Fin n,
      (∀ j, matVecMul A x i_min * x j ≤ matVecMul A x j * x i_min) ∧
      (∀ j, matVecMul A x j * x i_max ≤ matVecMul A x i_max * x j) ∧
      (q * matVecMul A x i_min ≤ p * x i_min) ∧
      (p * x i_max ≤ q * matVecMul A x i_max) := by
  obtain ⟨i_min, hmin⟩ := exists_min_ratio hn (matVecMul A x) x hx
  obtain ⟨i_max, hmax⟩ := exists_max_ratio hn (matVecMul A x) x hx
  exact ⟨i_min, i_max, hmin, hmax,
    collatz_wielandt_lower_bound hn A v x p q hq hv hx heig i_min hmin,
    collatz_wielandt_upper_bound hn A v x p q hq hv hx heig i_max hmax⟩

/-- Universal Integer Collatz-Wielandt Sandwich (`q = 1`):
    `min_i (Ax)_i/x_i ≤ λ ≤ max_i (Ax)_i/x_i`. -/
theorem collatz_wielandt_int_sandwich {n : Nat} (hn : 0 < n)
    (A : Fin n → Fin n → Int) (v x : Fin n → Int) (lam : Int)
    (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 < x i)
    (heig : ∀ j, matTVecMul A v j = lam * v j) :
    ∃ i_min i_max : Fin n,
      (matVecMul A x i_min ≤ lam * x i_min) ∧
      (lam * x i_max ≤ matVecMul A x i_max) := by
  have heig1 : ∀ j, 1 * matTVecMul A v j = lam * v j := fun j => by
    rw [Int.one_mul]; exact heig j
  obtain ⟨i_min, i_max, _, _, hlo, hhi⟩ :=
    collatz_wielandt_sandwich hn A v x lam 1 (by omega) hv hx heig1
  rw [Int.one_mul] at hlo hhi
  exact ⟨i_min, i_max, hlo, hhi⟩

/-- Universal Power-Iteration Monotonicity (Lower Bound):
    If `A ≥ 0` and `p * x_j ≤ q * (Ax)_j` for all `j`, then `p * (Ax)_i ≤ q * (A(Ax))_i` for all `i`. -/
theorem collatz_wielandt_step_mono_lower {n : Nat}
    (A : Fin n → Fin n → Int) (x : Fin n → Int) (p q : Int)
    (hA : ∀ i j, 0 ≤ A i j)
    (hlo : ∀ j, p * x j ≤ q * matVecMul A x j) :
    ∀ i, p * matVecMul A x i ≤ q * matVecMul A (matVecMul A x) i := by
  intro i
  unfold matVecMul
  rw [← sumFin_const_mul, ← sumFin_const_mul]
  apply sumFin_le; intro j
  have h1 : A i j * (p * x j) ≤ A i j * (q * sumFin (fun k => A j k * x k)) :=
    Int.mul_le_mul_of_nonneg_left (hlo j) (hA i j)
  have e1 : p * (A i j * x j) = A i j * (p * x j) := by grind
  have e2 : q * (A i j * sumFin (fun k => A j k * x k)) =
            A i j * (q * sumFin (fun k => A j k * x k)) := by grind
  omega

/-- Universal Power-Iteration Monotonicity (Upper Bound):
    If `A ≥ 0` and `q * (Ax)_j ≤ p * x_j` for all `j`, then `q * (A(Ax))_i ≤ p * (Ax)_i` for all `i`. -/
theorem collatz_wielandt_step_mono_upper {n : Nat}
    (A : Fin n → Fin n → Int) (x : Fin n → Int) (p q : Int)
    (hA : ∀ i j, 0 ≤ A i j)
    (hhi : ∀ j, q * matVecMul A x j ≤ p * x j) :
    ∀ i, q * matVecMul A (matVecMul A x) i ≤ p * matVecMul A x i := by
  intro i
  unfold matVecMul
  rw [← sumFin_const_mul, ← sumFin_const_mul]
  apply sumFin_le; intro j
  have h1 : A i j * (q * sumFin (fun k => A j k * x k)) ≤ A i j * (p * x j) :=
    Int.mul_le_mul_of_nonneg_left (hhi j) (hA i j)
  have e1 : q * (A i j * sumFin (fun k => A j k * x k)) =
            A i j * (q * sumFin (fun k => A j k * x k)) := by grind
  have e2 : p * (A i j * x j) = A i j * (p * x j) := by grind
  omega

/-- Strictly positive matrices have strictly positive Perron eigenvalue. -/
theorem perron_strictly_positive_eigenvalue_pos {n : Nat} (hn : 0 < n)
    (A : Fin n → Fin n → Int) (v : Fin n → Int) (lam : Int)
    (hA : ∀ i j, 0 < A i j) (hv : ∀ i, 0 < v i)
    (heig : ∀ j, matTVecMul A v j = lam * v j) :
    0 < lam := by
  let j0 : Fin n := ⟨0, hn⟩
  have hpos : 0 < matTVecMul A v j0 :=
    sumFin_pos_of_pos hn (fun i => Int.mul_pos (hA i j0) (hv i))
  rw [heig j0] at hpos
  have hv0 : 0 < v j0 := hv j0
  by_cases hgt : 0 < lam
  · exact hgt
  · have hnp : lam * v j0 ≤ 0 := by
      have : 0 ≤ (-lam) * v j0 := Int.mul_nonneg (by omega) (by omega)
      have : (-lam) * v j0 = -(lam * v j0) := by grind
      omega
    omega

/-- Universal Frobenius Row-Sum Sandwich (`x = (1,...,1)`):
    `min_i (rowSum_i) ≤ λ ≤ max_i (rowSum_i)`. -/
theorem perron_frobenius_rowsum_sandwich {n : Nat} (hn : 0 < n)
    (A : Fin n → Fin n → Int) (v : Fin n → Int) (lam : Int)
    (hv : ∀ i, 0 < v i) (heig : ∀ j, matTVecMul A v j = lam * v j) :
    ∃ i_min i_max : Fin n,
      sumFin (fun j => A i_min j) ≤ lam ∧ lam ≤ sumFin (fun j => A i_max j) := by
  obtain ⟨i_min, i_max, hlo, hhi⟩ :=
    collatz_wielandt_int_sandwich hn A v (fun _ => 1) lam hv (fun _ => by omega) heig
  have h1 : ∀ i, matVecMul A (fun _ => 1) i = sumFin (fun j => A i j) := fun i =>
    sumFin_congr (fun j => Int.mul_one _)
  rw [h1 i_min, Int.mul_one] at hlo
  rw [h1 i_max, Int.mul_one] at hhi
  exact ⟨i_min, i_max, hlo, hhi⟩

/-- Constant row-sum matrix with positive left eigenvector has exact eigenvalue `S`. -/
theorem perron_constant_rowsum_exact {n : Nat} (hn : 0 < n) (S : Int)
    (A : Fin n → Fin n → Int) (v : Fin n → Int) (lam : Int)
    (hrow : ∀ i, sumFin (fun j => A i j) = S)
    (hv : ∀ i, 0 < v i) (heig : ∀ j, matTVecMul A v j = lam * v j) :
    lam = S := by
  obtain ⟨i_min, i_max, hlo, hhi⟩ := perron_frobenius_rowsum_sandwich hn A v lam hv heig
  rw [hrow i_min] at hlo
  rw [hrow i_max] at hhi
  omega


/-! ## Section 4: Universal `LDL^T` Positive-Definiteness (`∀ n ≥ 1`) & Sylvester's Criterion -/

/-- Exact quadratic form `x^T A x`. -/
def quadForm {n : Nat} (A : Fin n → Fin n → Int) (x : Fin n → Int) : Int :=
  sumFin (fun i => x i * matVecMul A x i)

/-- Exact matrix product `(L D L^T)_{ij} = ∑_k L_{ik} D_k L_{jk}`. -/
def ldltMat {n : Nat} (L : Fin n → Fin n → Int) (D : Fin n → Int) (i j : Fin n) : Int :=
  sumFin (fun k => L i k * D k * L j k)

/-- Unit lower-triangular predicate: `L_{ii} = 1` and `L_{ij} = 0` for `i < j`. -/
def unitLowerTri {n : Nat} (L : Fin n → Fin n → Int) : Prop :=
  (∀ i : Fin n, L i i = 1) ∧ (∀ i j : Fin n, i.val < j.val → L i j = 0)

/-- Gram matrix `(B^T B)_{ij} = ∑_r B_{ri} B_{rj}`. -/
def gramMat {m n : Nat} (B : Fin m → Fin n → Int) (i j : Fin n) : Int :=
  sumFin (fun r => B r i * B r j)

theorem ldlt_symmetric {n : Nat} (L : Fin n → Fin n → Int) (D : Fin n → Int) (i j : Fin n) :
    ldltMat L D i j = ldltMat L D j i := by
  unfold ldltMat
  apply sumFin_congr; intro k; grind

/-- Universal `LDL^T` Quadratic Form Identity (`∀ n, ∀ L, D, x`):
    `x^T (L D L^T) x = ∑_k D_k * ((L^T x)_k)^2`. -/
theorem quadForm_ldlt_eq_weighted_squares {n : Nat} (L : Fin n → Fin n → Int)
    (D x : Fin n → Int) :
    quadForm (ldltMat L D) x =
    sumFin (fun k => D k * (matTVecMul L x k * matTVecMul L x k)) := by
  unfold quadForm matVecMul ldltMat matTVecMul
  have hstep1 :
      sumFin (fun i => x i * sumFin (fun j => sumFin (fun k => L i k * D k * L j k) * x j)) =
      sumFin (fun i => sumFin (fun j => sumFin (fun k => D k * (L i k * x i) * (L j k * x j)))) := by
    apply sumFin_congr; intro i
    rw [← sumFin_const_mul]
    apply sumFin_congr; intro j
    rw [← sumFin_mul_const, ← sumFin_const_mul]
    apply sumFin_congr; intro k; grind
  rw [hstep1]
  have hstep2 :
      sumFin (fun i => sumFin (fun j => sumFin (fun k => D k * (L i k * x i) * (L j k * x j)))) =
      sumFin (fun i => sumFin (fun k => sumFin (fun j => D k * (L i k * x i) * (L j k * x j)))) :=
    sumFin_congr (fun i => sumFin_swap _)
  rw [hstep2, sumFin_swap]
  apply sumFin_congr; intro k
  have hstep3 :
      sumFin (fun i => sumFin (fun j => D k * (L i k * x i) * (L j k * x j))) =
      sumFin (fun i => (D k * (L i k * x i)) * sumFin (fun j => L j k * x j)) := by
    apply sumFin_congr; intro i
    rw [← sumFin_const_mul]
  rw [hstep3, sumFin_mul_const, sumFin_const_mul]
  grind

/-- Universal `LDL^T` Positive Semidefiniteness (`∀ n`, `D ≥ 0 → x^T (L D L^T) x ≥ 0`). -/
theorem ldlt_positive_semidefinite {n : Nat} (L : Fin n → Fin n → Int)
    (D : Fin n → Int) (hD : ∀ k, 0 ≤ D k) (x : Fin n → Int) :
    0 ≤ quadForm (ldltMat L D) x := by
  rw [quadForm_ldlt_eq_weighted_squares]
  apply sumFin_nonneg; intro k
  have hsq : 0 ≤ matTVecMul L x k * matTVecMul L x k := by
    by_cases h : matTVecMul L x k < 0
    · have : 0 ≤ (-matTVecMul L x k) * (-matTVecMul L x k) := Int.mul_nonneg (by omega) (by omega)
      have : (-matTVecMul L x k) * (-matTVecMul L x k) = matTVecMul L x k * matTVecMul L x k := by grind
      omega
    · exact Int.mul_nonneg (by omega) (by omega)
  exact Int.mul_nonneg (hD k) hsq

/-- Universal Backward Substitution: For any unit lower-triangular `L`, `L^T x = 0 → x = 0`. -/
theorem unitLowerTri_transpose_injective {n : Nat} (L : Fin n → Fin n → Int)
    (hL : unitLowerTri L) (x : Fin n → Int)
    (hzero : ∀ k : Fin n, matTVecMul L x k = 0) :
    ∀ i : Fin n, x i = 0 := by
  have hback : ∀ d : Nat, ∀ i : Fin n, n - 1 - i.val ≤ d → x i = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hzk := hzero i
      unfold matTVecMul at hzk
      rw [sumFin_split_at (fun r => L r i * x r) i, hL.1 i, Int.one_mul] at hzk
      have hrest : sumFin (fun r => if r = i then 0 else L r i * x r) = 0 := by
        unfold sumFin
        apply sumRangeInt_zero_all
        intro r hr
        simp only [dite_t hr]
        by_cases hri : (⟨r, hr⟩ : Fin n) = i
        · rw [ite_t hri]
        · rw [ite_f hri]
          have hlt : r < i.val := by
            have hne : r ≠ i.val := fun h => hri (Fin.ext h)
            omega
          rw [hL.2 ⟨r, hr⟩ i hlt, Int.zero_mul]
      rw [hrest] at hzk; omega
    | succ d' ih =>
      intro i hi
      have hzk := hzero i
      unfold matTVecMul at hzk
      rw [sumFin_split_at (fun r => L r i * x r) i, hL.1 i, Int.one_mul] at hzk
      have hrest : sumFin (fun r => if r = i then 0 else L r i * x r) = 0 := by
        unfold sumFin
        apply sumRangeInt_zero_all
        intro r hr
        simp only [dite_t hr]
        by_cases hri : (⟨r, hr⟩ : Fin n) = i
        · rw [ite_t hri]
        · rw [ite_f hri]
          by_cases hlt : r < i.val
          · rw [hL.2 ⟨r, hr⟩ i hlt, Int.zero_mul]
          · have hgt : i.val < r := by
              have hne : r ≠ i.val := fun h => hri (Fin.ext h)
              omega
            have hle_d' : n - 1 - (⟨r, hr⟩ : Fin n).val ≤ d' := by
              change n - 1 - r ≤ d'; omega
            have hxr : x ⟨r, hr⟩ = 0 := ih ⟨r, hr⟩ hle_d'
            rw [hxr, Int.mul_zero]
      rw [hrest] at hzk; omega
  intro i
  exact hback (n - 1 - i.val) i (Nat.le_refl _)

/-- Universal `LDL^T` Positive-Definiteness Theorem (`∀ n ≥ 1`, `L` unit lower-triangular, `D > 0`):
    `x^T (L D L^T) x = 0 ↔ x = 0`. -/
theorem ldlt_positive_definite_zero_iff {n : Nat} (L : Fin n → Fin n → Int)
    (D : Fin n → Int) (hL : unitLowerTri L) (hD : ∀ k, 0 < D k) (x : Fin n → Int) :
    quadForm (ldltMat L D) x = 0 ↔ (∀ i : Fin n, x i = 0) := by
  constructor
  · intro hq
    rw [quadForm_ldlt_eq_weighted_squares] at hq
    have hnn : ∀ k, 0 ≤ D k * (matTVecMul L x k * matTVecMul L x k) := fun k => by
      have hsq : 0 ≤ matTVecMul L x k * matTVecMul L x k := by
        by_cases h : matTVecMul L x k < 0
        · have : 0 ≤ (-matTVecMul L x k) * (-matTVecMul L x k) := Int.mul_nonneg (by omega) (by omega)
          have : (-matTVecMul L x k) * (-matTVecMul L x k) = matTVecMul L x k * matTVecMul L x k := by grind
          omega
        · exact Int.mul_nonneg (by omega) (by omega)
      exact Int.mul_nonneg (by have := hD k; omega) hsq
    have hterms := sumFin_eq_zero_of_nonneg hnn hq
    have hLtx : ∀ k, matTVecMul L x k = 0 := by
      intro k
      have hk := hterms k
      have hDk := hD k
      by_cases h0 : matTVecMul L x k = 0
      · exact h0
      · have hsqpos : 0 < matTVecMul L x k * matTVecMul L x k := by
          by_cases h : matTVecMul L x k < 0
          · have : 0 < (-matTVecMul L x k) * (-matTVecMul L x k) := Int.mul_pos (by omega) (by omega)
            have : (-matTVecMul L x k) * (-matTVecMul L x k) = matTVecMul L x k * matTVecMul L x k := by grind
            omega
          · exact Int.mul_pos (by omega) (by omega)
        have hprod : 0 < D k * (matTVecMul L x k * matTVecMul L x k) := Int.mul_pos hDk hsqpos
        omega
    exact unitLowerTri_transpose_injective L hL x hLtx
  · intro hx0
    rw [quadForm_ldlt_eq_weighted_squares]
    have hzero : ∀ k, D k * (matTVecMul L x k * matTVecMul L x k) = 0 := by
      intro k
      have htx : matTVecMul L x k = 0 := by
        unfold matTVecMul sumFin
        apply sumRangeInt_zero_all; intro r hr
        simp only [dite_t hr, hx0 ⟨r, hr⟩, Int.mul_zero]
      rw [htx]; simp only [Int.mul_zero]
    unfold sumFin
    apply sumRangeInt_zero_all; intro k hk
    simp only [dite_t hk]; exact hzero ⟨k, hk⟩

/-- Strict form of Universal `LDL^T` Positive-Definiteness: `x ≠ 0 → x^T (L D L^T) x > 0`. -/
theorem ldlt_positive_definite_strict {n : Nat} (L : Fin n → Fin n → Int)
    (D : Fin n → Int) (hL : unitLowerTri L) (hD : ∀ k, 0 < D k)
    (x : Fin n → Int) (hnz : ∃ i : Fin n, x i ≠ 0) :
    0 < quadForm (ldltMat L D) x := by
  have hge := ldlt_positive_semidefinite L D (fun k => by have := hD k; omega) x
  have hne : quadForm (ldltMat L D) x ≠ 0 := by
    intro h0
    have hall := (ldlt_positive_definite_zero_iff L D hL hD x).mp h0
    obtain ⟨i, hi⟩ := hnz
    exact hi (hall i)
  omega

/-- Universal Gram Matrix Positive Semidefiniteness: `∀ m n B x, x^T (B^T B) x ≥ 0`. -/
theorem gram_matrix_psd {m n : Nat} (B : Fin m → Fin n → Int) (x : Fin n → Int) :
    0 ≤ quadForm (gramMat B) x := by
  let Bx : Fin m → Int := fun r => sumFin (fun j => B r j * x j)
  have heq : quadForm (gramMat B) x = sumFin (fun r : Fin m => Bx r * Bx r) := by
    unfold quadForm matVecMul gramMat
    dsimp only [Bx]
    have h1 :
        sumFin (fun i => x i * sumFin (fun j => sumFin (fun r => B r i * B r j) * x j)) =
        sumFin (fun i => sumFin (fun j => sumFin (fun r => (B r i * x i) * (B r j * x j)))) := by
      apply sumFin_congr; intro i
      rw [← sumFin_const_mul]
      apply sumFin_congr; intro j
      rw [← sumFin_mul_const, ← sumFin_const_mul]
      apply sumFin_congr; intro r; grind
    rw [h1]
    have h2 :
        sumFin (fun i => sumFin (fun j => sumFin (fun r => (B r i * x i) * (B r j * x j)))) =
        sumFin (fun i => sumFin (fun r => sumFin (fun j => (B r i * x i) * (B r j * x j)))) :=
      sumFin_congr (fun i => sumFin_swap _)
    rw [h2, sumFin_swap]
    apply sumFin_congr; intro r
    have h3 :
        sumFin (fun i => sumFin (fun j => (B r i * x i) * (B r j * x j))) =
        sumFin (fun i => (B r i * x i) * sumFin (fun j => B r j * x j)) := by
      apply sumFin_congr; intro i
      rw [← sumFin_const_mul]
    rw [h3, sumFin_mul_const]
  rw [heq]
  apply sumFin_nonneg; intro r
  by_cases h : Bx r < 0
  · have : 0 ≤ (-Bx r) * (-Bx r) := Int.mul_nonneg (by omega) (by omega)
    have : (-Bx r) * (-Bx r) = Bx r * Bx r := by grind
    omega
  · exact Int.mul_nonneg (by omega) (by omega)

/-- Symmetric 2x2 quadratic form `a x^2 + 2 b x y + c y^2`. -/
def quad2 (a b c x y : Int) : Int :=
  a * x * x + 2 * b * x * y + c * y * y

/-- Exact completing-the-square identity for 2x2 Sylvester's Criterion. -/
theorem sylvester_2x2_identity (a b c x y : Int) :
    a * quad2 a b c x y = (a * x + b * y) ^ 2 + (a * c - b * b) * y ^ 2 := by
  unfold quad2; grind

/-- Universal 2x2 Sylvester's Criterion (Sufficiency). -/
theorem sylvester_2x2_pos_def (a b c : Int) (hd1 : 0 < a) (hd2 : 0 < a * c - b * b)
    (x y : Int) (hnz : x ≠ 0 ∨ y ≠ 0) :
    0 < quad2 a b c x y := by
  have hid := sylvester_2x2_identity a b c x y
  have hsq1 : 0 ≤ (a * x + b * y) ^ 2 := by
    have : (a * x + b * y) ^ 2 = (a * x + b * y) * (a * x + b * y) := by grind
    rw [this]
    by_cases h : a * x + b * y < 0
    · have : 0 ≤ (-(a * x + b * y)) * (-(a * x + b * y)) := Int.mul_nonneg (by omega) (by omega)
      grind
    · exact Int.mul_nonneg (by omega) (by omega)
  have hpos : 0 < a * quad2 a b c x y := by
    rw [hid]
    cases hnz with
    | inl hx =>
      by_cases hy : y = 0
      · subst hy
        have hax : a * x ≠ 0 := fun h => by
          by_cases hxlt : x < 0
          · have : 0 < a * (-x) := Int.mul_pos hd1 (by omega); grind
          · have : 0 < a * x := Int.mul_pos hd1 (by omega); omega
        have h1 : 0 < (a * x) * (a * x) := by
          by_cases h : a * x < 0
          · have : 0 < (-(a * x)) * (-(a * x)) := Int.mul_pos (by omega) (by omega); grind
          · exact Int.mul_pos (by omega) (by omega)
        grind
      · have hy2 : 0 < y * y := by
          by_cases h : y < 0
          · have : 0 < (-y) * (-y) := Int.mul_pos (by omega) (by omega); grind
          · exact Int.mul_pos (by omega) (by omega)
        have h2 : 0 < (a * c - b * b) * (y * y) := Int.mul_pos hd2 hy2
        have hy2eq : (a * c - b * b) * y ^ 2 = (a * c - b * b) * (y * y) := by grind
        omega
    | inr hy =>
      have hy2 : 0 < y * y := by
        by_cases h : y < 0
        · have : 0 < (-y) * (-y) := Int.mul_pos (by omega) (by omega); grind
        · exact Int.mul_pos (by omega) (by omega)
      have h2 : 0 < (a * c - b * b) * (y * y) := Int.mul_pos hd2 hy2
      have hy2eq : (a * c - b * b) * y ^ 2 = (a * c - b * b) * (y * y) := by grind
      omega
  by_cases hq : 0 < quad2 a b c x y
  · exact hq
  · have : a * quad2 a b c x y ≤ 0 := by
      have : 0 ≤ a * (-quad2 a b c x y) := Int.mul_nonneg (by omega) (by omega)
      grind
    omega

/-- Universal 2x2 Sylvester's Criterion (Necessity & Full Equivalence). -/
theorem sylvester_2x2_iff (a b c : Int) :
    (0 < a ∧ 0 < a * c - b * b) ↔
    (∀ x y : Int, (x ≠ 0 ∨ y ≠ 0) → 0 < quad2 a b c x y) := by
  constructor
  · intro ⟨h1, h2⟩ x y hnz; exact sylvester_2x2_pos_def a b c h1 h2 x y hnz
  · intro hpd
    have ha : 0 < a := by
      have := hpd 1 0 (Or.inl (by omega))
      unfold quad2 at this; omega
    have hd2 : 0 < a * c - b * b := by
      have hq := hpd (-b) a (Or.inr (by omega))
      have hid := sylvester_2x2_identity a b c (-b) a
      have hmul : 0 < a * quad2 a b c (-b) a := Int.mul_pos ha hq
      have hsimp : (a * (-b) + b * a) ^ 2 + (a * c - b * b) * a ^ 2 =
                   (a * c - b * b) * (a * a) := by grind
      rw [hsimp] at hid
      have ha2 : 0 < a * a := Int.mul_pos ha ha
      by_cases hpos : 0 < a * c - b * b
      · exact hpos
      · have : (a * c - b * b) * (a * a) ≤ 0 := by
          have : 0 ≤ (-(a * c - b * b)) * (a * a) := Int.mul_nonneg (by omega) (by omega)
          grind
        omega
    exact ⟨ha, hd2⟩

/-- Symmetric 3x3 quadratic form `x^T A x`. -/
def quad3 (a b c d e f x y z : Int) : Int :=
  a * x * x + d * y * y + f * z * z + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z

def symDet3 (a b c d e f : Int) : Int :=
  det3 ⟨a, b, c, b, d, e, c, e, f⟩

/-- Exact Lagrange-Jacobi completing-the-squares identity for 3x3 Sylvester's Criterion. -/
theorem sylvester_3x3_identity (a b c d e f x y z : Int) :
    let d1 := a
    let d2 := a * d - b * b
    let d3 := symDet3 a b c d e f
    d1 * d2 * quad3 a b c d e f x y z =
      d2 * (a * x + b * y + c * z) ^ 2 +
      (d2 * y + (a * e - b * c) * z) ^ 2 +
      d1 * d3 * z ^ 2 := by
  simp only [quad3, symDet3, det3]; grind

private theorem sq_nonneg (t : Int) : 0 ≤ t ^ 2 := by
  have : t ^ 2 = t * t := by grind
  rw [this]
  by_cases h : t < 0
  · have : 0 ≤ (-t) * (-t) := Int.mul_nonneg (by omega) (by omega); grind
  · exact Int.mul_nonneg (by omega) (by omega)

private theorem sq_pos_of_ne_zero {t : Int} (ht : t ≠ 0) : 0 < t ^ 2 := by
  have : t ^ 2 = t * t := by grind
  rw [this]
  by_cases h : t < 0
  · have : 0 < (-t) * (-t) := Int.mul_pos (by omega) (by omega); grind
  · exact Int.mul_pos (by omega) (by omega)

/-- Universal 3x3 Sylvester's Criterion (Sufficiency):
    `d1 > 0 ∧ d2 > 0 ∧ d3 > 0 → ∀ (x,y,z) ≠ 0, x^T A x > 0`. -/
theorem sylvester_3x3_pos_def (a b c d e f : Int)
    (hd1 : 0 < a) (hd2 : 0 < a * d - b * b) (hd3 : 0 < symDet3 a b c d e f)
    (x y z : Int) (hnz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < quad3 a b c d e f x y z := by
  have hid := sylvester_3x3_identity a b c d e f x y z
  dsimp only at hid
  have h12pos : 0 < a * (a * d - b * b) := Int.mul_pos hd1 hd2
  have hT1 : 0 ≤ (a * d - b * b) * (a * x + b * y + c * z) ^ 2 :=
    Int.mul_nonneg (by omega) (sq_nonneg _)
  have hT2 : 0 ≤ ((a * d - b * b) * y + (a * e - b * c) * z) ^ 2 := sq_nonneg _
  have hT3 : 0 ≤ a * symDet3 a b c d e f * z ^ 2 :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (sq_nonneg _)
  have hprod_pos : 0 < a * (a * d - b * b) * quad3 a b c d e f x y z := by
    rw [hid]
    by_cases hz : z ≠ 0
    · have : 0 < a * symDet3 a b c d e f * z ^ 2 :=
        Int.mul_pos (Int.mul_pos hd1 hd3) (sq_pos_of_ne_zero hz)
      omega
    · have hz0 : z = 0 := by omega
      subst hz0
      by_cases hy : y ≠ 0
      · have hd2y : (a * d - b * b) * y ≠ 0 := fun h => by
          by_cases hylt : y < 0
          · have : 0 < (a * d - b * b) * (-y) := Int.mul_pos hd2 (by omega); grind
          · have : 0 < (a * d - b * b) * y := Int.mul_pos hd2 (by omega); omega
        have hpos2 : 0 < ((a * d - b * b) * y + (a * e - b * c) * 0) ^ 2 := by
          have : (a * d - b * b) * y + (a * e - b * c) * 0 = (a * d - b * b) * y := by omega
          rw [this]; exact sq_pos_of_ne_zero hd2y
        omega
      · have hy0 : y = 0 := by omega
        subst hy0
        have hx : x ≠ 0 := by
          cases hnz with
          | inl h => exact h
          | inr h => cases h with | inl h => contradiction | inr h => contradiction
        have hax : a * x ≠ 0 := fun h => by
          by_cases hxlt : x < 0
          · have : 0 < a * (-x) := Int.mul_pos hd1 (by omega); grind
          · have : 0 < a * x := Int.mul_pos hd1 (by omega); omega
        have hpos1 : 0 < (a * d - b * b) * (a * x + b * 0 + c * 0) ^ 2 := by
          have : a * x + b * 0 + c * 0 = a * x := by omega
          rw [this]; exact Int.mul_pos hd2 (sq_pos_of_ne_zero hax)
        omega
  by_cases hq : 0 < quad3 a b c d e f x y z
  · exact hq
  · have : a * (a * d - b * b) * quad3 a b c d e f x y z ≤ 0 := by
      have : 0 ≤ (a * (a * d - b * b)) * (-quad3 a b c d e f x y z) :=
        Int.mul_nonneg (by omega) (by omega)
      grind
    omega

/-- Universal 3x3 Sylvester's Criterion (Full `↔` Equivalence). -/
theorem sylvester_3x3_iff (a b c d e f : Int) :
    (0 < a ∧ 0 < a * d - b * b ∧ 0 < symDet3 a b c d e f) ↔
    (∀ x y z : Int, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 0 < quad3 a b c d e f x y z) := by
  constructor
  · intro ⟨h1, h2, h3⟩ x y z hnz; exact sylvester_3x3_pos_def a b c d e f h1 h2 h3 x y z hnz
  · intro hpd
    have h2x2 : ∀ x y : Int, (x ≠ 0 ∨ y ≠ 0) → 0 < quad2 a b d x y := by
      intro x y hxy
      have hq := hpd x y 0 (by cases hxy with | inl h => exact Or.inl h | inr h => exact Or.inr (Or.inl h))
      unfold quad3 at hq; unfold quad2; omega
    obtain ⟨hd1, hd2⟩ := (sylvester_2x2_iff a b d).mpr h2x2
    have hd3 : 0 < symDet3 a b c d e f := by
      let x0 := b * e - c * d
      let y0 := b * c - a * e
      let z0 := a * d - b * b
      have hq := hpd x0 y0 z0 (Or.inr (Or.inr (by dsimp only [z0]; omega)))
      have hid := sylvester_3x3_identity a b c d e f x0 y0 z0
      dsimp only at hid
      have hsimp1 : a * x0 + b * y0 + c * z0 = 0 := by dsimp only [x0, y0, z0]; grind
      have hsimp2 : (a * d - b * b) * y0 + (a * e - b * c) * z0 = 0 := by dsimp only [y0, z0]; grind
      rw [hsimp1, hsimp2] at hid
      have hpos : 0 < a * (a * d - b * b) * quad3 a b c d e f x0 y0 z0 :=
        Int.mul_pos (Int.mul_pos hd1 hd2) hq
      have hcoeff : 0 < a * z0 ^ 2 := Int.mul_pos hd1 (sq_pos_of_ne_zero (by dsimp only [z0]; omega))
      have heq : a * (a * d - b * b) * quad3 a b c d e f x0 y0 z0 =
                 symDet3 a b c d e f * (a * z0 ^ 2) := by grind
      rw [heq] at hpos
      by_cases h3 : 0 < symDet3 a b c d e f
      · exact h3
      · have : symDet3 a b c d e f * (a * z0 ^ 2) ≤ 0 := by
          have : 0 ≤ (-symDet3 a b c d e f) * (a * z0 ^ 2) := Int.mul_nonneg (by omega) (by omega)
          grind
        omega
    exact ⟨hd1, hd2, hd3⟩


/-! ## Section 5: Kernel-Verified Concrete Matrix Certificates -/

def pascal3Mat : Mat3 := ⟨1, 1, 1, 1, 2, 3, 1, 3, 6⟩
def hilbert60_3Mat : Mat3 := ⟨60, 30, 20, 30, 20, 15, 20, 15, 12⟩
def comp123Mat : Mat3 := ⟨0, 0, 6, 1, 0, -11, 0, 1, 6⟩
def circ412Mat : Mat3 := ⟨4, 1, 2, 2, 4, 1, 1, 2, 4⟩
def fib2SqMat : Mat2 := ⟨2, 1, 1, 1⟩

theorem cert_pascal3_det_one : det3 pascal3Mat = 1 := rfl
theorem cert_pascal3_tr_e2 : tr3 pascal3Mat = 9 ∧ e2_3 pascal3Mat = 9 := ⟨rfl, rfl⟩
theorem cert_hilbert60_3_det : det3 hilbert60_3Mat = 100 := rfl

theorem cert_hilbert60_3_spd :
    ∀ x y z : Int, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 0 < quad3 60 30 20 20 15 12 x y z :=
  sylvester_3x3_pos_def 60 30 20 20 15 12 (by omega) (by omega) (by decide)

theorem cert_comp123_charpoly :
    tr3 comp123Mat = 6 ∧ e2_3 comp123Mat = 11 ∧ det3 comp123Mat = 6 := ⟨rfl, rfl, rfl⟩

theorem cert_circ412_det : det3 circ412Mat = 49 := rfl

private theorem fin2_all {P : Fin 2 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) : ∀ i : Fin 2, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | _ + 2 => omega

private theorem fin3_all {P : Fin 3 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) : ∀ i : Fin 3, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

theorem cert_circ412_sdd_injective :
    let A : Fin 3 → Fin 3 → Int := fun i j =>
      if i = j then 4 else if (j.val + 3 - i.val) % 3 = 1 then 1 else 2
    ∀ v : Fin 3 → Int, (∀ i, matVecMul A v i = 0) → ∀ k, v k = 0 := by
  intro A
  apply levy_desplanques_injective A
  exact fin3_all (by decide) (by decide) (by decide)

theorem cert_fib2sq_charpoly_sign_change :
    let p (num den : Int) : Int := num ^ 2 - 3 * num * den + den ^ 2
    p 610 233 < 0 ∧ 0 < p 987 377 := by
  decide


/-! ## Section 6: 18 Formal Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- NC01: Flipping the sign on `det(A) I` breaks 2x2 Cayley-Hamilton. -/
theorem neg_ctrl_ch2_wrong_det_sign :
    ¬ (∀ A : Mat2, sub2 (sub2 (mul2 A A) (smul2 (tr2 A) A)) (smul2 (det2 A) eye2) = zero2) := by
  intro h
  have h1 := h eye2
  revert h1; decide

/-- NC02: Flipping `-tr(A)` to `+tr(A)` breaks 2x2 Cayley-Hamilton. -/
theorem neg_ctrl_ch2_wrong_tr_sign :
    ¬ (∀ A : Mat2, add2 (add2 (mul2 A A) (smul2 (tr2 A) A)) (smul2 (det2 A) eye2) = zero2) := by
  intro h
  have h1 := h eye2
  revert h1; decide

/-- NC03: Flipping `+e_2(A)` to `-e_2(A)` breaks 3x3 Cayley-Hamilton. -/
theorem neg_ctrl_ch3_wrong_e2_sign :
    ¬ (∀ A : Mat3,
      sub3 (sub3 (sub3 (mul3 A (mul3 A A)) (smul3 (tr3 A) (mul3 A A)))
                 (smul3 (e2_3 A) A))
           (smul3 (det3 A) eye3) = zero3) := by
  intro h
  have h1 := h eye3
  revert h1; decide

/-- NC04: Determinant is NOT additive (`det(A + B) ≠ det(A) + det(B)` in general). -/
theorem neg_ctrl_det2_not_additive :
    ¬ (∀ A B : Mat2, det2 (add2 A B) = det2 A + det2 B) := by
  intro h
  have h1 := h eye2 eye2
  revert h1; decide

/-- NC05: Matrix multiplication is NOT commutative. -/
theorem neg_ctrl_mul2_not_commutative :
    ¬ (∀ A B : Mat2, mul2 A B = mul2 B A) := by
  intro h
  have h1 := h ⟨1, 1, 0, 0⟩ ⟨0, 0, 1, 1⟩
  revert h1; decide

/-- NC06: Trace is NOT multiplicative (`tr(A B) ≠ tr(A) tr(B)` in general). -/
theorem neg_ctrl_tr2_not_multiplicative :
    ¬ (∀ A B : Mat2, tr2 (mul2 A B) = tr2 A * tr2 B) := by
  intro h
  have h1 := h eye2 eye2
  revert h1; decide

/-- NC07: Missing the factor of 2 in Newton's identity `2 e_2 = p_1^2 - p_2` is false. -/
theorem neg_ctrl_newton2_missing_factor2 :
    ¬ (∀ A : Mat2, det2 A = tr2 A * tr2 A - tr2 (mul2 A A)) := by
  intro h
  have h1 := h eye2
  revert h1; decide

/-- NC08: Without `v ≠ 0`, Gershgorin disk containment fails (zero vector satisfies `A 0 = 100 * 0`). -/
theorem neg_ctrl_gershgorin_needs_nonzero_eigvec :
    let A : Fin 2 → Fin 2 → Int := fun i j => if i = j then 1 else 0
    let v : Fin 2 → Int := fun _ => 0
    (∀ i, matVecMul A v i = 100 * v i) ∧ (∀ i, ¬ (absInt (100 - A i i) ≤ rowRadius A i)) :=
  ⟨fin2_all (by decide) (by decide), fin2_all (by decide) (by decide)⟩

/-- NC09: Strict Gershgorin inequality `|λ - A_{ii}| < R_i` fails (boundary eigenvalues exist). -/
theorem neg_ctrl_gershgorin_strict_ineq_false :
    let A : Fin 2 → Fin 2 → Int := fun _ _ => 1
    let v : Fin 2 → Int := fun _ => 1
    (∃ k, v k ≠ 0) ∧ (∀ i, matVecMul A v i = 2 * v i) ∧
    (∀ i, ¬ (absInt (2 - A i i) < rowRadius A i)) :=
  ⟨⟨⟨0, by omega⟩, by decide⟩,
   fin2_all (by decide) (by decide),
   fin2_all (by decide) (by decide)⟩

/-- NC10: Weak diagonal dominance (`R_i ≤ |A_{ii}|`) does NOT imply injectivity (3x3 Laplacian). -/
theorem neg_ctrl_levy_weak_sdd_singular :
    let A : Fin 3 → Fin 3 → Int := fun i j => if i = j then 2 else -1
    let v : Fin 3 → Int := fun _ => 1
    (∀ i, rowRadius A i ≤ absInt (A i i)) ∧
    (∀ i, matVecMul A v i = 0) ∧ (∃ k, v k ≠ 0) :=
  ⟨fin3_all (by decide) (by decide) (by decide),
   fin3_all (by decide) (by decide) (by decide),
   ⟨⟨0, by omega⟩, by decide⟩⟩

/-- NC11: Positive diagonal entries alone do NOT guarantee 2x2 positive definiteness. -/
theorem neg_ctrl_sylvester_pos_diag_insufficient :
    (0 < (1 : Int) ∧ 0 < (1 : Int)) ∧ ¬ (∀ x y : Int, (x ≠ 0 ∨ y ≠ 0) → 0 < quad2 1 2 1 x y) := by
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  intro h
  have h1 := h 1 (-1) (Or.inl (by omega))
  revert h1; decide

/-- NC12: `d1 > 0 ∧ d3 > 0` without `d2 > 0` does NOT imply 3x3 positive definiteness. -/
theorem neg_ctrl_sylvester_3x3_missing_d2_false :
    (0 < (1 : Int) ∧ 0 < symDet3 1 0 0 (-1) 0 (-1)) ∧
    ¬ (∀ x y z : Int, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 0 < quad3 1 0 0 (-1) 0 (-1) x y z) := by
  refine ⟨⟨by omega, by decide⟩, ?_⟩
  intro h
  have h1 := h 0 1 0 (Or.inr (Or.inl (by omega)))
  revert h1; decide

/-- NC13: `LDL^T` with a zero pivot `D_1 = 0` fails strict positive definiteness. -/
theorem neg_ctrl_ldlt_zero_pivot_not_strict_pd :
    let L : Fin 2 → Fin 2 → Int := fun i j => if i = j then 1 else 0
    let D : Fin 2 → Int := fun i => if i.val = 0 then 1 else 0
    let x : Fin 2 → Int := fun i => if i.val = 1 then 1 else 0
    unitLowerTri L ∧ (∀ k, 0 ≤ D k) ∧ (∃ i, x i ≠ 0) ∧ quadForm (ldltMat L D) x = 0 :=
  ⟨⟨fun i => ite_t rfl, fun i j hij => ite_f (fun h => by have := congrArg Fin.val h; omega)⟩,
   fin2_all (by decide) (by decide),
   ⟨⟨1, by omega⟩, by decide⟩,
   by decide⟩

/-- NC14: `LDL^T` with a negative pivot `D_1 = -1` fails positive semidefiniteness. -/
theorem neg_ctrl_ldlt_neg_pivot_not_psd :
    let L : Fin 2 → Fin 2 → Int := fun i j => if i = j then 1 else 0
    let D : Fin 2 → Int := fun i => if i.val = 0 then 1 else -1
    let x : Fin 2 → Int := fun i => if i.val = 1 then 1 else 0
    unitLowerTri L ∧ quadForm (ldltMat L D) x < 0 :=
  ⟨⟨fun i => ite_t rfl, fun i j hij => ite_f (fun h => by have := congrArg Fin.val h; omega)⟩,
   by decide⟩

/-- NC15: Allowing a negative component in test vector `x` breaks the Collatz-Wielandt upper bound
    (`x = (1, -2)` gives `Ax = (0, -3)` so both ratios `(Ax)_0/x_0 = 0 < 3` and `(Ax)_1/x_1 = 3/2 < 3`). -/
theorem neg_ctrl_collatz_wielandt_needs_pos_x :
    let A : Fin 2 → Fin 2 → Int := fun i j => if i = j then 2 else 1
    let v : Fin 2 → Int := fun _ => 1
    let x : Fin 2 → Int := fun i => if i.val = 0 then 1 else -2
    (∀ i, 0 < v i) ∧ (∀ j, matTVecMul A v j = 3 * v j) ∧
    (matVecMul A x ⟨0, by omega⟩ < 3 * x ⟨0, by omega⟩) ∧
    (x ⟨1, by omega⟩ < 0 ∧ 3 * x ⟨1, by omega⟩ < matVecMul A x ⟨1, by omega⟩) :=
  ⟨fin2_all (by decide) (by decide),
   fin2_all (by decide) (by decide),
   by decide,
   ⟨by decide, by decide⟩⟩

/-- NC16: Allowing negative entries in `A` breaks power-iteration monotonicity of Collatz-Wielandt bounds. -/
theorem neg_ctrl_cw_step_mono_needs_nonneg_A :
    let A : Fin 2 → Fin 2 → Int := fun i j => if i = j then 1 else -2
    let x : Fin 2 → Int := fun i => if i.val = 0 then 1 else 2
    (∀ j, (-3) * x j ≤ matVecMul A x j) ∧
    ¬ (∀ i, (-3) * matVecMul A x i ≤ matVecMul A (matVecMul A x) i) := by
  refine ⟨fin2_all (by decide) (by decide), ?_⟩
  intro h
  have h1 := h ⟨0, by omega⟩
  revert h1; decide

/-- NC17: A matrix with row sums `= 1` and negative entries can violate `|λ| ≤ 1`. -/
theorem neg_ctrl_stochastic_neg_entry_breaks_unit_bound :
    let A : Fin 2 → Fin 2 → Int := fun i j => if i = j then 2 else -1
    let v : Fin 2 → Int := fun i => if i.val = 0 then 1 else -1
    (∀ i, sumFin (fun j => A i j) = 1) ∧
    (∃ k, v k ≠ 0) ∧ (∀ i, matVecMul A v i = 3 * v i) ∧ ¬ (absInt 3 ≤ 1) :=
  ⟨fin2_all (by decide) (by decide),
   ⟨⟨0, by omega⟩, by decide⟩,
   fin2_all (by decide) (by decide),
   by decide⟩

/-- NC18: Nonnegative (not strictly positive) matrix permits `λ = 0` even with positive eigenvector. -/
theorem neg_ctrl_perron_nonneg_allows_zero_eig :
    let A : Fin 2 → Fin 2 → Int := fun _ _ => 0
    let v : Fin 2 → Int := fun _ => 1
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < v i) ∧
    (∀ j, matTVecMul A v j = 0 * v j) ∧ ¬ (0 < (0 : Int)) :=
  ⟨fun _ _ => Int.le_refl 0,
   fin2_all (by decide) (by decide),
   fin2_all (by decide) (by decide),
   by omega⟩

end LinearAlgebraCayleyPerronLaw
