/-
  Standalone Zero-Mathlib Lean 4 Formalization:
  Exact Discrete Sperner's Lemma, Universal Farkas / LP Strong Duality,
  von Neumann Minimax, Max-Flow / Min-Cut Duality, Nash Equilibria & Braess's Paradox.

  Audit guarantees:
    * Zero Mathlib imports (pure Lean 4 core only)
    * Complete kernel proofs, zero custom axioms
    * Standard core axioms `[propext, Classical.choice, Quot.sound]` only
    * Uses private `ite_t` / `ite_f` helpers (Lean 4.32–4.36 compatible)
    * Clean under `lean -DwarningAsError=true`
-/

namespace DualityFarkasSpernerLaw

/-! ## Section 0: Core Helpers & Finite Sums over `Nat` and `Int` (Zero Mathlib) -/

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

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Nat`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_zero (f : Nat → Nat) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_succ_shift (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp only [sumRange]; omega
  | succ k ih =>
    rw [sumRange_succ (k + 1) f, ih, sumRange_succ k (fun i => f (i + 1))]
    omega

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    omega

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_zero_all {n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_const_mul (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp only [sumRange, Nat.mul_zero]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, Nat.mul_add]

theorem sumRange_pos_exists {n : Nat} {f : Nat → Nat} (h : sumRange n f > 0) :
    ∃ i, i < n ∧ f i > 0 := by
  induction n with
  | zero => simp only [sumRange] at h; omega
  | succ k ih =>
    simp only [sumRange] at h
    by_cases hk : f k > 0
    · exact ⟨k, by omega, hk⟩
    · have hlt : sumRange k f > 0 := by omega
      obtain ⟨i, hi, hfi⟩ := ih hlt
      exact ⟨i, by omega, hfi⟩

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Int`. -/
def sumRangeInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRangeInt n f + f n

theorem sumRangeInt_zero (f : Nat → Int) : sumRangeInt 0 f = 0 := rfl

theorem sumRangeInt_succ (n : Nat) (f : Nat → Int) :
    sumRangeInt (n + 1) f = sumRangeInt n f + f n := rfl

theorem sumRangeInt_add (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun i => f i + g i) = sumRangeInt n f + sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeInt]
    rw [ih]
    omega

theorem sumRangeInt_sub (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun i => f i - g i) = sumRangeInt n f - sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeInt]
    rw [ih]
    omega

theorem sumRangeInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRangeInt n f = sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeInt]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRangeInt_zero_all {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) :
    sumRangeInt n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeInt]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]
    omega

theorem sumRangeInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRangeInt n (fun i => c * f i) = c * sumRangeInt n f := by
  induction n with
  | zero => simp only [sumRangeInt, Int.mul_zero]
  | succ k ih =>
    simp only [sumRangeInt]
    rw [ih, Int.mul_add]

theorem sumRangeInt_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumRangeInt n (fun i => f i * c) = sumRangeInt n f * c := by
  induction n with
  | zero => simp only [sumRangeInt, Int.zero_mul]
  | succ k ih =>
    simp only [sumRangeInt]
    rw [ih, Int.add_mul]

theorem sumRangeInt_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i ≥ 0) :
    sumRangeInt n f ≥ 0 := by
  induction n with
  | zero => simp only [sumRangeInt]; omega
  | succ k ih =>
    simp only [sumRangeInt]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem sumRangeInt_le_of_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumRangeInt n f ≤ sumRangeInt n g := by
  induction n with
  | zero => simp only [sumRangeInt]; omega
  | succ k ih =>
    simp only [sumRangeInt]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem sumRangeInt_eq_zero_of_nonneg {n : Nat} {f : Nat → Int}
    (hnn : ∀ i, i < n → f i ≥ 0) (hz : sumRangeInt n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [sumRangeInt] at hz
    have hsum : sumRangeInt k f ≥ 0 := sumRangeInt_nonneg (fun i hi => hnn i (by omega))
    have hfk : f k ≥ 0 := hnn k (by omega)
    have hsum0 : sumRangeInt k f = 0 := by omega
    have hfk0 : f k = 0 := by omega
    intro i hi
    by_cases hik : i = k
    · subst hik; exact hfk0
    · exact ih (fun j hj => hnn j (by omega)) hsum0 i (by omega)

theorem sumRangeInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRangeInt m (fun i => sumRangeInt n (fun j => f i j)) =
    sumRangeInt n (fun j => sumRangeInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRangeInt]
    symm
    exact sumRangeInt_zero_all (fun _ _ => rfl)
  | succ k ih =>
    simp only [sumRangeInt]
    rw [ih]
    symm
    exact sumRangeInt_add n (fun j => sumRangeInt k (fun i => f i j)) (fun j => f k j)

/-! ## Section 1: Universal 1D Sperner's Lemma -/

def flip01 (a b : Bool) : Nat := if a != b then 1 else 0

def flipCount1D (c : Nat → Bool) (n : Nat) : Nat :=
  sumRange n (fun i => flip01 (c i) (c (i + 1)))

theorem flip01_mod2 (a b : Bool) :
    flip01 a b % 2 = if a = b then 0 else 1 := by
  cases a <;> cases b <;> decide

/-- Exact universal 1D parity theorem: the number of color flips mod 2 depends ONLY on endpoints. -/
theorem flipCount1D_parity (c : Nat → Bool) (N : Nat) :
    flipCount1D c N % 2 = if c 0 = c N then 0 else 1 := by
  induction N with
  | zero =>
    simp only [flipCount1D, sumRange]
    simp
  | succ k ih =>
    simp only [flipCount1D, sumRange] at ih ⊢
    generalize sumRange k (fun i => flip01 (c i) (c (i + 1))) = s at ih ⊢
    have hstep : ∀ (a b d : Bool), (s % 2 = if a = b then 0 else 1) →
        (s + flip01 b d) % 2 = if a = d then 0 else 1 := by
      intro a b d h
      match a, b, d with
      | false, false, false => rw [ite_t rfl] at h; rw [ite_t rfl]; change (s + 0) % 2 = 0; omega
      | false, false, true  => rw [ite_t rfl] at h; rw [ite_f (by decide)]; change (s + 1) % 2 = 1; omega
      | false, true,  false => rw [ite_f (by decide)] at h; rw [ite_t rfl]; change (s + 1) % 2 = 0; omega
      | false, true,  true  => rw [ite_f (by decide)] at h; rw [ite_f (by decide)]; change (s + 0) % 2 = 1; omega
      | true,  false, false => rw [ite_f (by decide)] at h; rw [ite_f (by decide)]; change (s + 0) % 2 = 1; omega
      | true,  false, true  => rw [ite_f (by decide)] at h; rw [ite_t rfl]; change (s + 1) % 2 = 0; omega
      | true,  true,  false => rw [ite_t rfl] at h; rw [ite_f (by decide)]; change (s + 1) % 2 = 1; omega
      | true,  true,  true  => rw [ite_t rfl] at h; rw [ite_t rfl]; change (s + 0) % 2 = 0; omega
    exact hstep (c 0) (c k) (c (k + 1)) ih

/-- Universal 1D Sperner Parity: `c 0 = false ∧ c N = true` implies `#flips` is strictly ODD. -/
theorem sperner_1d_odd (N : Nat) (c : Nat → Bool) (h0 : c 0 = false) (hN : c N = true) :
    flipCount1D c N % 2 = 1 := by
  rw [flipCount1D_parity c N, h0, hN]
  decide

/-- Universal 1D Sperner Positivity: at least one flip edge exists for all `N`. -/
theorem sperner_1d_pos (N : Nat) (c : Nat → Bool) (h0 : c 0 = false) (hN : c N = true) :
    flipCount1D c N ≥ 1 := by
  have hodd := sperner_1d_odd N c h0 hN
  omega

/-- Universal 1D Sperner Existence: `∃ i < N` with `c i ≠ c (i + 1)`. -/
theorem sperner_1d_exists (N : Nat) (c : Nat → Bool) (h0 : c 0 = false) (hN : c N = true) :
    ∃ i, i < N ∧ c i ≠ c (i + 1) := by
  have hpos : sumRange N (fun i => flip01 (c i) (c (i + 1))) > 0 :=
    sperner_1d_pos N c h0 hN
  obtain ⟨i, hi, hfi⟩ := sumRange_pos_exists hpos
  refine ⟨i, hi, ?_⟩
  intro heq
  simp [flip01, heq] at hfi

/-- Strong Directed 1D Sperner: `c 0 = false ∧ c N = true` implies an exact `false → true` step. -/
theorem sperner_1d_exists_01 (N : Nat) (c : Nat → Bool) (h0 : c 0 = false) (hN : c N = true) :
    ∃ i, i < N ∧ c i = false ∧ c (i + 1) = true := by
  induction N with
  | zero => rw [h0] at hN; cases hN
  | succ k ih =>
    cases hk : c k with
    | false => exact ⟨k, by omega, hk, hN⟩
    | true =>
      obtain ⟨i, hi, hci, hci1⟩ := ih hk
      exact ⟨i, by omega, hci, hci1⟩

/-- Same endpoints always yield an EVEN number of flips. -/
theorem sperner_1d_same_endpoints_even (N : Nat) (c : Nat → Bool) (heq : c 0 = c N) :
    flipCount1D c N % 2 = 0 := by
  rw [flipCount1D_parity c N, ite_t heq]

/-! ## Section 2: Universal 2D Sperner's Lemma on the Kuhn Triangulation -/

def door01 (a b : Fin 3) : Nat :=
  if (a.val == 0 && b.val == 1) || (a.val == 1 && b.val == 0) then 1 else 0

def isRainbow (a b c : Fin 3) : Bool :=
  (a != b) && (b != c) && (a != c)

def isTwoCol01 (a b c : Fin 3) : Bool :=
  (door01 a b + door01 b c + door01 c a) == 2

def triDoors (a b c : Fin 3) : Nat :=
  door01 a b + door01 b c + door01 c a

theorem door01_symm (a b : Fin 3) : door01 a b = door01 b a := by
  revert a b; decide

theorem door01_zero_of_ne0 {a b : Fin 3} (ha : a ≠ ⟨0, by omega⟩) (hb : b ≠ ⟨0, by omega⟩) :
    door01 a b = 0 := by
  revert a b ha hb; decide

theorem door01_zero_of_ne1 {a b : Fin 3} (ha : a ≠ ⟨1, by omega⟩) (hb : b ≠ ⟨1, by omega⟩) :
    door01 a b = 0 := by
  revert a b ha hb; decide

theorem door01_eq_flip01_of_ne2 {a b : Fin 3}
    (ha : a ≠ ⟨2, by omega⟩) (hb : b ≠ ⟨2, by omega⟩) :
    door01 a b = flip01 (a.val == 1) (b.val == 1) := by
  revert a b ha hb; decide

/-- Exact triangle door-count classification across all 27 color triples in `(Fin 3)^3`. -/
theorem triDoors_decomposition (a b c : Fin 3) :
    triDoors a b c =
      2 * (if isTwoCol01 a b c then 1 else 0) + (if isRainbow a b c then 1 else 0) := by
  revert a b c; decide

theorem triDoors_mod2_iff_rainbow (a b c : Fin 3) :
    triDoors a b c % 2 = 1 ↔ isRainbow a b c = true := by
  revert a b c; decide

/-- Double sum over the discrete triangle `{(i, j) : i + j ≤ M}`. -/
def sumSimplex (M : Nat) (f : Nat → Nat → Nat) : Nat :=
  sumRange (M + 1) (fun j => sumRange (M + 1 - j) (fun i => f i j))

theorem sumSimplex_add (M : Nat) (f g : Nat → Nat → Nat) :
    sumSimplex M (fun i j => f i j + g i j) = sumSimplex M f + sumSimplex M g := by
  simp only [sumSimplex]
  rw [← sumRange_add]
  apply sumRange_congr
  intro j _
  exact sumRange_add (M + 1 - j) (fun i => f i j) (fun i => g i j)

theorem sumSimplex_congr {M : Nat} {f g : Nat → Nat → Nat}
    (h : ∀ i j, i + j ≤ M → f i j = g i j) :
    sumSimplex M f = sumSimplex M g := by
  simp only [sumSimplex]
  apply sumRange_congr
  intro j hj
  apply sumRange_congr
  intro i hi
  exact h i j (by omega)

theorem sumSimplex_const_mul (M c : Nat) (f : Nat → Nat → Nat) :
    sumSimplex M (fun i j => c * f i j) = c * sumSimplex M f := by
  simp only [sumSimplex]
  rw [← sumRange_const_mul]
  apply sumRange_congr
  intro j _
  exact sumRange_const_mul (M + 1 - j) c (fun i => f i j)

theorem sumSimplex_pos_exists {M : Nat} {f : Nat → Nat → Nat} (h : sumSimplex M f > 0) :
    ∃ i j, i + j ≤ M ∧ f i j > 0 := by
  simp only [sumSimplex] at h
  obtain ⟨j, hj, hrow⟩ := sumRange_pos_exists h
  obtain ⟨i, hi, hfij⟩ := sumRange_pos_exists hrow
  exact ⟨i, j, by omega, hfij⟩

/-- Horizontal edge-reindexing lemma: splits `j = 0` (bottom boundary) from `j ≥ 1` (interior). -/
theorem sumSimplex_split_horiz (M : Nat) (f : Nat → Nat → Nat) :
    sumSimplex (M + 1) f =
      sumRange (M + 2) (fun i => f i 0) + sumSimplex M (fun i j => f i (j + 1)) := by
  simp only [sumSimplex]
  rw [sumRange_succ_shift (M + 1)]
  congr 1
  apply sumRange_congr
  intro j _
  have hsub : M + 1 + 1 - (j + 1) = M + 1 - j := by omega
  rw [hsub]

/-- Vertical edge-reindexing lemma: splits `i = 0` (left boundary) from `i ≥ 1` (interior). -/
theorem sumSimplex_split_vert (M : Nat) (f : Nat → Nat → Nat) :
    sumSimplex (M + 1) f =
      sumRange (M + 2) (fun j => f 0 j) + sumSimplex M (fun i j => f (i + 1) j) := by
  simp only [sumSimplex]
  rw [sumRange_succ (M + 1)]
  have hlast : M + 1 + 1 - (M + 1) = 1 := by omega
  rw [hlast]
  have h1 : sumRange 1 (fun i => f i (M + 1)) = f 0 (M + 1) := by
    simp only [sumRange]; omega
  rw [h1]
  have hsplit : sumRange (M + 1) (fun j => sumRange (M + 1 + 1 - j) (fun i => f i j)) =
      sumRange (M + 1) (fun j => f 0 j) +
      sumRange (M + 1) (fun j => sumRange (M + 1 - j) (fun i => f (i + 1) j)) := by
    rw [← sumRange_add]
    apply sumRange_congr
    intro j hj
    have heq : M + 1 + 1 - j = (M + 1 - j) + 1 := by omega
    rw [heq]
    exact sumRange_succ_shift (M + 1 - j) (fun i => f i j)
  rw [hsplit, sumRange_succ (M + 1) (fun j => f 0 j)]
  omega

/-- Diagonal edge-reindexing lemma: splits `i + j = M + 1` (hypotenuse) from `i + j ≤ M` (interior). -/
theorem sumSimplex_split_diag (M : Nat) (f : Nat → Nat → Nat) :
    sumSimplex (M + 1) f =
      sumSimplex M f + sumRange (M + 2) (fun j => f (M + 1 - j) j) := by
  simp only [sumSimplex]
  rw [sumRange_succ (M + 1)]
  have hlast : M + 1 + 1 - (M + 1) = 1 := by omega
  rw [hlast]
  have h1 : sumRange 1 (fun i => f i (M + 1)) = f 0 (M + 1) := by
    simp only [sumRange]; omega
  rw [h1]
  have hsplit : sumRange (M + 1) (fun j => sumRange (M + 1 + 1 - j) (fun i => f i j)) =
      sumRange (M + 1) (fun j => sumRange (M + 1 - j) (fun i => f i j)) +
      sumRange (M + 1) (fun j => f (M + 1 - j) j) := by
    rw [← sumRange_add]
    apply sumRange_congr
    intro j hj
    have heq : M + 1 + 1 - j = (M + 1 - j) + 1 := by omega
    rw [heq]
    exact sumRange_succ (M + 1 - j) (fun i => f i j)
  rw [hsplit, sumRange_succ (M + 1) (fun j => f (M + 1 - j) j)]
  have hz : M + 1 - (M + 1) = 0 := by omega
  rw [hz]
  omega

/-- Exact count of elementary Kuhn triangles: `upTriCount N + downTriCount N = N * N`. -/
def upTriCount (N : Nat) : Nat :=
  match N with
  | 0 => 0
  | k + 1 => sumSimplex k (fun _ _ => 1)

def downTriCount (N : Nat) : Nat :=
  match N with
  | 0 | 1 => 0
  | k + 2 => sumSimplex k (fun _ _ => 1)

theorem sumSimplex_ones (M : Nat) : 2 * sumSimplex M (fun _ _ => 1) = (M + 1) * (M + 2) := by
  induction M with
  | zero => decide
  | succ k ih =>
    rw [sumSimplex_split_diag k (fun _ _ => 1)]
    have hconst : ∀ n, sumRange n (fun _ => 1) = n := by
      intro n
      induction n with
      | zero => rfl
      | succ t iht => simp only [sumRange]; omega
    rw [hconst (k + 2)]
    have h1 : (k + 1) * (k + 2) = k * k + 3 * k + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h2 : (k + 1 + 1) * (k + 1 + 2) = k * k + 5 * k + 6 := by
      have eq1 : k + 1 + 1 = k + 2 := by omega
      have eq2 : k + 1 + 2 = k + 3 := by omega
      rw [eq1, eq2, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega

theorem kuhn_total_triangles (N : Nat) : upTriCount N + downTriCount N = N * N := by
  match N with
  | 0 => rfl
  | 1 => decide
  | k + 2 =>
    simp only [upTriCount, downTriCount]
    have h1 := sumSimplex_ones (k + 1)
    have h2 := sumSimplex_ones k
    have ha : (k + 1) * (k + 2) = k * k + 3 * k + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hb : (k + 1 + 1) * (k + 1 + 2) = k * k + 5 * k + 6 := by
      have eq1 : k + 1 + 1 = k + 2 := by omega
      have eq2 : k + 1 + 2 = k + 3 := by omega
      rw [eq1, eq2, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hc : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega

/-- Edge-door functions on the Kuhn grid `c : Nat → Nat → Fin 3`. -/
def edgeH (c : Nat → Nat → Fin 3) (i j : Nat) : Nat := door01 (c i j) (c (i + 1) j)
def edgeV (c : Nat → Nat → Fin 3) (i j : Nat) : Nat := door01 (c i j) (c i (j + 1))
def edgeD (c : Nat → Nat → Fin 3) (i j : Nat) : Nat := door01 (c (i + 1) j) (c i (j + 1))

def upDoors (c : Nat → Nat → Fin 3) (i j : Nat) : Nat :=
  triDoors (c i j) (c (i + 1) j) (c i (j + 1))

def downDoors (c : Nat → Nat → Fin 3) (i j : Nat) : Nat :=
  triDoors (c (i + 1) (j + 1)) (c (i + 1) j) (c i (j + 1))

theorem upDoors_eq_edges (c : Nat → Nat → Fin 3) (i j : Nat) :
    upDoors c i j = edgeH c i j + edgeV c i j + edgeD c i j := by
  simp only [upDoors, triDoors, edgeH, edgeV, edgeD]
  rw [door01_symm (c i (j + 1)) (c i j)]
  omega

theorem downDoors_eq_edges (c : Nat → Nat → Fin 3) (i j : Nat) :
    downDoors c i j = edgeH c i (j + 1) + edgeV c (i + 1) j + edgeD c i j := by
  simp only [downDoors, triDoors, edgeH, edgeV, edgeD]
  rw [door01_symm (c (i + 1) (j + 1)) (c (i + 1) j)]
  rw [door01_symm (c i (j + 1)) (c (i + 1) (j + 1))]
  omega

def totalTriDoors (c : Nat → Nat → Fin 3) (N : Nat) : Nat :=
  match N with
  | 0 => 0
  | 1 => upDoors c 0 0
  | k + 2 => sumSimplex (k + 1) (upDoors c) + sumSimplex k (downDoors c)

def internalDoors01 (c : Nat → Nat → Fin 3) (N : Nat) : Nat :=
  match N with
  | 0 | 1 => 0
  | k + 2 =>
    sumSimplex k (fun i j => edgeH c i (j + 1)) +
    sumSimplex k (fun i j => edgeV c (i + 1) j) +
    sumSimplex k (edgeD c)

def boundaryBottomDoors01 (c : Nat → Nat → Fin 3) (N : Nat) : Nat :=
  sumRange N (fun i => edgeH c i 0)

def boundaryLeftDoors01 (c : Nat → Nat → Fin 3) (N : Nat) : Nat :=
  sumRange N (fun j => edgeV c 0 j)

def boundaryDiagDoors01 (c : Nat → Nat → Fin 3) (N : Nat) : Nat :=
  sumRange N (fun j => edgeD c (N - 1 - j) j)

def boundaryDoors01 (c : Nat → Nat → Fin 3) (N : Nat) : Nat :=
  boundaryBottomDoors01 c N + boundaryLeftDoors01 c N + boundaryDiagDoors01 c N

def twoCol01Count (c : Nat → Nat → Fin 3) (N : Nat) : Nat :=
  match N with
  | 0 => 0
  | 1 => if isTwoCol01 (c 0 0) (c 1 0) (c 0 1) then 1 else 0
  | k + 2 =>
    sumSimplex (k + 1) (fun i j => if isTwoCol01 (c i j) (c (i + 1) j) (c i (j + 1)) then 1 else 0) +
    sumSimplex k (fun i j => if isTwoCol01 (c (i + 1) (j + 1)) (c (i + 1) j) (c i (j + 1)) then 1 else 0)

def rainbowCount (c : Nat → Nat → Fin 3) (N : Nat) : Nat :=
  match N with
  | 0 => 0
  | 1 => if isRainbow (c 0 0) (c 1 0) (c 0 1) then 1 else 0
  | k + 2 =>
    sumSimplex (k + 1) (fun i j => if isRainbow (c i j) (c (i + 1) j) (c i (j + 1)) then 1 else 0) +
    sumSimplex k (fun i j => if isRainbow (c (i + 1) (j + 1)) (c (i + 1) j) (c i (j + 1)) then 1 else 0)

/-- Side 1 of double-counting: total doors across all triangles = `2 * twoCol01 + rainbow`. -/
theorem totalTriDoors_eq_tri_class (c : Nat → Nat → Fin 3) (N : Nat) :
    totalTriDoors c N = 2 * twoCol01Count c N + rainbowCount c N := by
  match N with
  | 0 => rfl
  | 1 =>
    simp only [totalTriDoors, upDoors, twoCol01Count, rainbowCount]
    exact triDoors_decomposition (c 0 0) (c 1 0) (c 0 1)
  | k + 2 =>
    simp only [totalTriDoors, twoCol01Count, rainbowCount]
    have hup : sumSimplex (k + 1) (upDoors c) =
        2 * sumSimplex (k + 1) (fun i j => if isTwoCol01 (c i j) (c (i + 1) j) (c i (j + 1)) then 1 else 0) +
        sumSimplex (k + 1) (fun i j => if isRainbow (c i j) (c (i + 1) j) (c i (j + 1)) then 1 else 0) := by
      rw [← sumSimplex_const_mul, ← sumSimplex_add]
      apply sumSimplex_congr
      intro i j _
      exact triDoors_decomposition (c i j) (c (i + 1) j) (c i (j + 1))
    have hdn : sumSimplex k (downDoors c) =
        2 * sumSimplex k (fun i j => if isTwoCol01 (c (i + 1) (j + 1)) (c (i + 1) j) (c i (j + 1)) then 1 else 0) +
        sumSimplex k (fun i j => if isRainbow (c (i + 1) (j + 1)) (c (i + 1) j) (c i (j + 1)) then 1 else 0) := by
      rw [← sumSimplex_const_mul, ← sumSimplex_add]
      apply sumSimplex_congr
      intro i j _
      exact triDoors_decomposition (c (i + 1) (j + 1)) (c (i + 1) j) (c i (j + 1))
    rw [hup, hdn]
    omega

/-- Side 2 of double-counting: total doors across all triangles = `2 * internal + boundary`. -/
theorem totalTriDoors_eq_edge_decomp (c : Nat → Nat → Fin 3) (N : Nat) :
    totalTriDoors c N = 2 * internalDoors01 c N + boundaryDoors01 c N := by
  match N with
  | 0 => rfl
  | 1 =>
    simp only [totalTriDoors, internalDoors01, boundaryDoors01,
      boundaryBottomDoors01, boundaryLeftDoors01, boundaryDiagDoors01, sumRange]
    have h0 : 1 - 1 - 0 = 0 := rfl
    rw [h0, upDoors_eq_edges]
    omega
  | k + 2 =>
    simp only [totalTriDoors, internalDoors01, boundaryDoors01,
      boundaryBottomDoors01, boundaryLeftDoors01, boundaryDiagDoors01]
    have hup : sumSimplex (k + 1) (upDoors c) =
        sumSimplex (k + 1) (edgeH c) + sumSimplex (k + 1) (edgeV c) + sumSimplex (k + 1) (edgeD c) := by
      rw [← sumSimplex_add, ← sumSimplex_add]
      apply sumSimplex_congr
      intro i j _
      exact upDoors_eq_edges c i j
    have hdn : sumSimplex k (downDoors c) =
        sumSimplex k (fun i j => edgeH c i (j + 1)) +
        sumSimplex k (fun i j => edgeV c (i + 1) j) +
        sumSimplex k (edgeD c) := by
      rw [← sumSimplex_add, ← sumSimplex_add]
      apply sumSimplex_congr
      intro i j _
      exact downDoors_eq_edges c i j
    rw [hup, hdn]
    rw [sumSimplex_split_horiz k (edgeH c)]
    rw [sumSimplex_split_vert k (edgeV c)]
    rw [sumSimplex_split_diag k (edgeD c)]
    have hdiag : sumRange (k + 2) (fun j => edgeD c (k + 2 - 1 - j) j) =
        sumRange (k + 2) (fun j => edgeD c (k + 1 - j) j) := by
      apply sumRange_congr
      intro j _
      rfl
    rw [hdiag]
    omega

/-- LANDMARK EXACT INTEGER IDENTITY: for EVERY `N` and EVERY 3-coloring `c`,
    `2 * internalDoors01 + boundaryDoors01 = 2 * twoCol01Count + rainbowCount`. -/
theorem sperner_2d_exact_double_count (c : Nat → Nat → Fin 3) (N : Nat) :
    2 * internalDoors01 c N + boundaryDoors01 c N = 2 * twoCol01Count c N + rainbowCount c N := by
  rw [← totalTriDoors_eq_edge_decomp, totalTriDoors_eq_tri_class]

/-- Universal 2D Door-Parity Congruence: `rainbowCount % 2 = boundaryDoors01 % 2` for ALL `N, c`. -/
theorem sperner_2d_parity_congruence (c : Nat → Nat → Fin 3) (N : Nat) :
    rainbowCount c N % 2 = boundaryDoors01 c N % 2 := by
  have h := sperner_2d_exact_double_count c N
  omega

/-- Valid 2D Sperner boundary specification on the `N`-subdivided 2-simplex. -/
structure IsValidSperner (c : Nat → Nat → Fin 3) (N : Nat) : Prop where
  corner0 : c 0 0 = ⟨0, by omega⟩
  corner1 : c N 0 = ⟨1, by omega⟩
  corner2 : c 0 N = ⟨2, by omega⟩
  bottom_ne2 : ∀ i, i ≤ N → c i 0 ≠ ⟨2, by omega⟩
  left_ne1 : ∀ j, j ≤ N → c 0 j ≠ ⟨1, by omega⟩
  diag_ne0 : ∀ i j, i + j = N → c i j ≠ ⟨0, by omega⟩

theorem sperner_2d_left_boundary_zero {c : Nat → Nat → Fin 3} {N : Nat}
    (hv : IsValidSperner c N) : boundaryLeftDoors01 c N = 0 := by
  apply sumRange_zero_all
  intro j hj
  exact door01_zero_of_ne1 (hv.left_ne1 j (by omega)) (hv.left_ne1 (j + 1) (by omega))

theorem sperner_2d_diag_boundary_zero {c : Nat → Nat → Fin 3} {N : Nat}
    (hv : IsValidSperner c N) : boundaryDiagDoors01 c N = 0 := by
  apply sumRange_zero_all
  intro j hj
  exact door01_zero_of_ne0
    (hv.diag_ne0 (N - 1 - j + 1) j (by omega))
    (hv.diag_ne0 (N - 1 - j) (j + 1) (by omega))

theorem sperner_2d_bottom_boundary_odd {c : Nat → Nat → Fin 3} {N : Nat}
    (hv : IsValidSperner c N) : boundaryBottomDoors01 c N % 2 = 1 := by
  let b : Nat → Bool := fun i => (c i 0).val == 1
  have heq : boundaryBottomDoors01 c N = flipCount1D b N := by
    simp only [boundaryBottomDoors01, flipCount1D, edgeH, b]
    apply sumRange_congr
    intro i hi
    exact door01_eq_flip01_of_ne2 (hv.bottom_ne2 i (by omega)) (hv.bottom_ne2 (i + 1) (by omega))
  rw [heq]
  apply sperner_1d_odd N b
  · simp only [b, hv.corner0]; decide
  · simp only [b, hv.corner1]; decide

/-- LANDMARK UNIVERSAL 2D SPERNER PARITY THEOREM:
    For EVERY `N ≥ 1` and EVERY valid Sperner coloring `c`, `#rainbow_triangles` is ODD! -/
theorem sperner_2d_rainbow_odd (N : Nat) (c : Nat → Nat → Fin 3)
    (hv : IsValidSperner c N) : rainbowCount c N % 2 = 1 := by
  rw [sperner_2d_parity_congruence c N]
  simp only [boundaryDoors01]
  rw [sperner_2d_left_boundary_zero hv, sperner_2d_diag_boundary_zero hv]
  have hb := sperner_2d_bottom_boundary_odd hv
  omega

/-- LANDMARK UNIVERSAL 2D SPERNER POSITIVITY: at least 1 rainbow triangle exists for EVERY `N ≥ 1`. -/
theorem sperner_2d_rainbow_pos (N : Nat) (c : Nat → Nat → Fin 3)
    (hv : IsValidSperner c N) : rainbowCount c N ≥ 1 := by
  have hodd := sperner_2d_rainbow_odd N c hv
  omega

/-- LANDMARK UNIVERSAL 2D SPERNER EXISTENCE THEOREM:
    Unconditionally extracts an explicit elementary rainbow triangle `(i, j)` for EVERY `N ≥ 1`! -/
theorem sperner_2d_exists_rainbow_triangle (N : Nat) (hN : N ≥ 1)
    (c : Nat → Nat → Fin 3) (hv : IsValidSperner c N) :
    ∃ i j,
      (i + j < N ∧ isRainbow (c i j) (c (i + 1) j) (c i (j + 1)) = true) ∨
      (i + j + 1 < N ∧ isRainbow (c (i + 1) (j + 1)) (c (i + 1) j) (c i (j + 1)) = true) := by
  have hpos := sperner_2d_rainbow_pos N c hv
  match N with
  | 0 => omega
  | 1 =>
    simp only [rainbowCount] at hpos
    refine ⟨0, 0, Or.inl ⟨by omega, ?_⟩⟩
    cases hr : isRainbow (c 0 0) (c 1 0) (c 0 1) with
    | true => rfl
    | false => rw [hr] at hpos; simp at hpos
  | k + 2 =>
    simp only [rainbowCount] at hpos
    by_cases hup : sumSimplex (k + 1)
        (fun i j => if isRainbow (c i j) (c (i + 1) j) (c i (j + 1)) then 1 else 0) > 0
    · obtain ⟨i, j, hij, hrb⟩ := sumSimplex_pos_exists hup
      refine ⟨i, j, Or.inl ⟨by omega, ?_⟩⟩
      cases hr : isRainbow (c i j) (c (i + 1) j) (c i (j + 1)) with
      | true => rfl
      | false => rw [hr] at hrb; simp at hrb
    · have hdn : sumSimplex k
          (fun i j => if isRainbow (c (i + 1) (j + 1)) (c (i + 1) j) (c i (j + 1)) then 1 else 0) > 0 := by
        omega
      obtain ⟨i, j, hij, hrb⟩ := sumSimplex_pos_exists hdn
      refine ⟨i, j, Or.inr ⟨by omega, ?_⟩⟩
      cases hr : isRainbow (c (i + 1) (j + 1)) (c (i + 1) j) (c i (j + 1)) with
      | true => rfl
      | false => rw [hr] at hrb; simp at hrb

/-! ## Section 3: Universal LP Weak Duality, Complementary Slackness & Farkas Infeasibility -/

def dotInt (n : Nat) (u v : Nat → Int) : Int :=
  sumRangeInt n (fun i => u i * v i)

def matVec (n : Nat) (A : Nat → Nat → Int) (x : Nat → Int) (i : Nat) : Int :=
  sumRangeInt n (fun j => A i j * x j)

def matTVec (m : Nat) (A : Nat → Nat → Int) (y : Nat → Int) (j : Nat) : Int :=
  sumRangeInt m (fun i => A i j * y i)

/-- Universal bilinear transpose identity: `y^T (Ax) = x^T (A^T y)` for ALL `m, n : Nat`. -/
theorem dot_matVec_eq_dot_matTVec (m n : Nat) (A : Nat → Nat → Int) (x y : Nat → Int) :
    dotInt m y (matVec n A x) = dotInt n x (matTVec m A y) := by
  simp only [dotInt, matVec, matTVec]
  have hL : sumRangeInt m (fun i => y i * sumRangeInt n (fun j => A i j * x j)) =
      sumRangeInt m (fun i => sumRangeInt n (fun j => y i * (A i j * x j))) := by
    apply sumRangeInt_congr
    intro i _
    exact (sumRangeInt_mul_left n (y i) (fun j => A i j * x j)).symm
  have hR : sumRangeInt n (fun j => x j * sumRangeInt m (fun i => A i j * y i)) =
      sumRangeInt n (fun j => sumRangeInt m (fun i => x j * (A i j * y i))) := by
    apply sumRangeInt_congr
    intro j _
    exact (sumRangeInt_mul_left m (x j) (fun i => A i j * y i)).symm
  rw [hL, hR, sumRangeInt_swap m n]
  apply sumRangeInt_congr
  intro j _
  apply sumRangeInt_congr
  intro i _
  calc y i * (A i j * x j) = (y i * A i j) * x j := (Int.mul_assoc _ _ _).symm
    _ = x j * (y i * A i j) := Int.mul_comm _ _
    _ = x j * (A i j * y i) := by rw [Int.mul_comm (y i) (A i j)]

/-- Exact rational primal feasibility: `x / dx ≥ 0` and `A (x / dx) ≤ b` (`dx > 0`). -/
structure IsPrimalFeas (m n : Nat) (A : Nat → Nat → Int) (b x : Nat → Int) (dx : Int) : Prop where
  dx_pos : dx > 0
  x_nonneg : ∀ j, j < n → x j ≥ 0
  ax_le_b : ∀ i, i < m → matVec n A x i ≤ dx * b i

/-- Exact rational dual feasibility: `y / dy ≥ 0` and `A^T (y / dy) ≥ c` (`dy > 0`). -/
structure IsDualFeas (m n : Nat) (A : Nat → Nat → Int) (c y : Nat → Int) (dy : Int) : Prop where
  dy_pos : dy > 0
  y_nonneg : ∀ i, i < m → y i ≥ 0
  aty_ge_c : ∀ j, j < n → matTVec m A y j ≥ dy * c j

/-- Universal LP Weak Duality: for ALL `m, n` and ALL feasible rational primal/dual pairs,
    `c^T (x / dx) ≤ b^T (y / dy)` (cleared as `dy * (c^T x) ≤ dx * (b^T y)`). -/
theorem lp_weak_duality {m n : Nat} {A : Nat → Nat → Int} {b c x y : Nat → Int} {dx dy : Int}
    (hp : IsPrimalFeas m n A b x dx) (hd : IsDualFeas m n A c y dy) :
    dy * dotInt n c x ≤ dx * dotInt m b y := by
  have h1 : dy * dotInt n c x ≤ dotInt n x (matTVec m A y) := by
    simp only [dotInt]
    rw [← sumRangeInt_mul_left]
    apply sumRangeInt_le_of_le
    intro j hj
    have hxj : x j ≥ 0 := hp.x_nonneg j hj
    have hge : dy * c j ≤ matTVec m A y j := hd.aty_ge_c j hj
    have hmul := Int.mul_le_mul_of_nonneg_left hge hxj
    rw [Int.mul_comm (x j) (dy * c j), Int.mul_assoc dy (c j) (x j)] at hmul
    exact hmul
  have h2 : dotInt m y (matVec n A x) ≤ dx * dotInt m b y := by
    simp only [dotInt]
    rw [← sumRangeInt_mul_left]
    apply sumRangeInt_le_of_le
    intro i hi
    have hyi : y i ≥ 0 := hd.y_nonneg i hi
    have hle : matVec n A x i ≤ dx * b i := hp.ax_le_b i hi
    have hmul := Int.mul_le_mul_of_nonneg_left hle hyi
    have hcomm : y i * (dx * b i) = dx * (b i * y i) := by
      rw [Int.mul_comm (y i), Int.mul_assoc dx (b i) (y i)]
    rw [hcomm] at hmul
    exact hmul
  rw [dot_matVec_eq_dot_matTVec] at h2
  exact Int.le_trans h1 h2

/-- Exact duality-gap decomposition into primal + dual complementary slackness sums. -/
theorem lp_duality_gap_decomp (m n : Nat) (A : Nat → Nat → Int) (b c x y : Nat → Int)
    (dx dy : Int) :
    dx * dotInt m b y - dy * dotInt n c x =
      sumRangeInt m (fun i => y i * (dx * b i - matVec n A x i)) +
      sumRangeInt n (fun j => x j * (matTVec m A y j - dy * c j)) := by
  have hP : sumRangeInt m (fun i => y i * (dx * b i - matVec n A x i)) =
      dx * dotInt m b y - dotInt m y (matVec n A x) := by
    have h1 : sumRangeInt m (fun i => y i * (dx * b i - matVec n A x i)) =
        sumRangeInt m (fun i => dx * (b i * y i) - y i * matVec n A x i) := by
      apply sumRangeInt_congr
      intro i _
      rw [Int.mul_sub, Int.mul_comm (y i) (dx * b i), Int.mul_assoc dx (b i) (y i)]
    rw [h1, sumRangeInt_sub, sumRangeInt_mul_left]
    rfl
  have hD : sumRangeInt n (fun j => x j * (matTVec m A y j - dy * c j)) =
      dotInt n x (matTVec m A y) - dy * dotInt n c x := by
    have h1 : sumRangeInt n (fun j => x j * (matTVec m A y j - dy * c j)) =
        sumRangeInt n (fun j => x j * matTVec m A y j - dy * (c j * x j)) := by
      apply sumRangeInt_congr
      intro j _
      rw [Int.mul_sub, Int.mul_comm (x j) (dy * c j), Int.mul_assoc dy (c j) (x j)]
    rw [h1, sumRangeInt_sub, sumRangeInt_mul_left]
    rfl
  rw [hP, hD, dot_matVec_eq_dot_matTVec]
  omega

/-- Universal Strong Primal Optimality from Zero Duality Gap. -/
theorem lp_strong_primal_optimal {m n : Nat} {A : Nat → Nat → Int} {b c x y : Nat → Int}
    {dx dy : Int} (hp : IsPrimalFeas m n A b x dx) (hd : IsDualFeas m n A c y dy)
    (hgap : dy * dotInt n c x = dx * dotInt m b y) :
    ∀ x' dx', IsPrimalFeas m n A b x' dx' → dx * dotInt n c x' ≤ dx' * dotInt n c x := by
  intro x' dx' hp'
  have hw := lp_weak_duality hp' hd
  have hmul : dx * (dy * dotInt n c x') ≤ dx * (dx' * dotInt m b y) :=
    Int.mul_le_mul_of_nonneg_left hw (by have := hp.dx_pos; omega)
  have hL : dx * (dy * dotInt n c x') = dy * (dx * dotInt n c x') := by
    rw [Int.mul_left_comm]
  have hR : dx * (dx' * dotInt m b y) = dy * (dx' * dotInt n c x) := by
    calc dx * (dx' * dotInt m b y) = dx' * (dx * dotInt m b y) := Int.mul_left_comm dx dx' _
      _ = dx' * (dy * dotInt n c x) := by rw [hgap]
      _ = dy * (dx' * dotInt n c x) := Int.mul_left_comm dx' dy _
  rw [hL, hR] at hmul
  exact Int.le_of_mul_le_mul_left hmul hd.dy_pos

/-- Universal Strong Dual Optimality from Zero Duality Gap. -/
theorem lp_strong_dual_optimal {m n : Nat} {A : Nat → Nat → Int} {b c x y : Nat → Int}
    {dx dy : Int} (hp : IsPrimalFeas m n A b x dx) (hd : IsDualFeas m n A c y dy)
    (hgap : dy * dotInt n c x = dx * dotInt m b y) :
    ∀ y' dy', IsDualFeas m n A c y' dy' → dy' * dotInt m b y ≤ dy * dotInt m b y' := by
  intro y' dy' hd'
  have hw := lp_weak_duality hp hd'
  have hmul : dy * (dy' * dotInt n c x) ≤ dy * (dx * dotInt m b y') :=
    Int.mul_le_mul_of_nonneg_left hw (by have := hd.dy_pos; omega)
  have hL : dy * (dy' * dotInt n c x) = dx * (dy' * dotInt m b y) := by
    calc dy * (dy' * dotInt n c x) = dy' * (dy * dotInt n c x) := Int.mul_left_comm dy dy' _
      _ = dy' * (dx * dotInt m b y) := by rw [hgap]
      _ = dx * (dy' * dotInt m b y) := Int.mul_left_comm dy' dx _
  have hR : dy * (dx * dotInt m b y') = dx * (dy * dotInt m b y') := Int.mul_left_comm dy dx _
  rw [hL, hR] at hmul
  exact Int.le_of_mul_le_mul_left hmul hp.dx_pos

/-- Universal Complementary Slackness Characterization (`↔`). -/
theorem lp_comp_slackness_iff {m n : Nat} {A : Nat → Nat → Int} {b c x y : Nat → Int}
    {dx dy : Int} (hp : IsPrimalFeas m n A b x dx) (hd : IsDualFeas m n A c y dy) :
    dy * dotInt n c x = dx * dotInt m b y ↔
      (∀ i, i < m → y i * (dx * b i - matVec n A x i) = 0) ∧
      (∀ j, j < n → x j * (matTVec m A y j - dy * c j) = 0) := by
  have hdecomp := lp_duality_gap_decomp m n A b c x y dx dy
  have hnnP : ∀ i, i < m → y i * (dx * b i - matVec n A x i) ≥ 0 := by
    intro i hi
    have hy := hd.y_nonneg i hi
    have hs : dx * b i - matVec n A x i ≥ 0 := by have := hp.ax_le_b i hi; omega
    exact Int.mul_nonneg hy hs
  have hnnD : ∀ j, j < n → x j * (matTVec m A y j - dy * c j) ≥ 0 := by
    intro j hj
    have hx := hp.x_nonneg j hj
    have hs : matTVec m A y j - dy * c j ≥ 0 := by have := hd.aty_ge_c j hj; omega
    exact Int.mul_nonneg hx hs
  constructor
  · intro hgap
    have hz : sumRangeInt m (fun i => y i * (dx * b i - matVec n A x i)) +
              sumRangeInt n (fun j => x j * (matTVec m A y j - dy * c j)) = 0 := by omega
    have hsp := sumRangeInt_nonneg hnnP
    have hsd := sumRangeInt_nonneg hnnD
    exact ⟨sumRangeInt_eq_zero_of_nonneg hnnP (by omega),
           sumRangeInt_eq_zero_of_nonneg hnnD (by omega)⟩
  · intro ⟨hcsP, hcsD⟩
    rw [sumRangeInt_zero_all hcsP, sumRangeInt_zero_all hcsD] at hdecomp
    omega

/-- Universal Farkas Infeasibility Lemma (Inequality Form `Ax ≤ b, x ≥ 0`):
    If `y ≥ 0, A^T y ≥ 0, b^T y < 0`, then NO rational primal feasible point `(x, dx)` exists. -/
theorem farkas_infeasibility_ineq {m n : Nat} {A : Nat → Nat → Int} {b y : Nat → Int}
    (hy : ∀ i, i < m → y i ≥ 0)
    (haty : ∀ j, j < n → matTVec m A y j ≥ 0)
    (hby : dotInt m b y < 0) :
    ¬ ∃ x dx, IsPrimalFeas m n A b x dx := by
  intro ⟨x, dx, hp⟩
  have h0 : 0 ≤ dotInt n x (matTVec m A y) := by
    apply sumRangeInt_nonneg
    intro j hj
    exact Int.mul_nonneg (hp.x_nonneg j hj) (haty j hj)
  have h1 : dotInt m y (matVec n A x) ≤ dx * dotInt m b y := by
    simp only [dotInt]
    rw [← sumRangeInt_mul_left]
    apply sumRangeInt_le_of_le
    intro i hi
    have hmul := Int.mul_le_mul_of_nonneg_left (hp.ax_le_b i hi) (hy i hi)
    rw [Int.mul_comm (y i) (dx * b i), Int.mul_assoc dx (b i) (y i)] at hmul
    exact hmul
  rw [dot_matVec_eq_dot_matTVec] at h1
  have hneg : dx * dotInt m b y < 0 := Int.mul_neg_of_pos_of_neg hp.dx_pos hby
  omega

/-- Universal Farkas Infeasibility Lemma (Equality Form `Ax = b, x ≥ 0`):
    If `A^T y ≥ 0` and `b^T y < 0` (no sign restriction on `y`), then NO `x ≥ 0` satisfies `Ax = dx*b`. -/
theorem farkas_infeasibility_eq {m n : Nat} {A : Nat → Nat → Int} {b y : Nat → Int}
    (haty : ∀ j, j < n → matTVec m A y j ≥ 0)
    (hby : dotInt m b y < 0) :
    ¬ ∃ x dx, dx > 0 ∧ (∀ j, j < n → x j ≥ 0) ∧ (∀ i, i < m → matVec n A x i = dx * b i) := by
  intro ⟨x, dx, hdx, hx, heq⟩
  have h0 : 0 ≤ dotInt n x (matTVec m A y) := by
    apply sumRangeInt_nonneg
    intro j hj
    exact Int.mul_nonneg (hx j hj) (haty j hj)
  have h1 : dotInt m y (matVec n A x) = dx * dotInt m b y := by
    simp only [dotInt]
    rw [← sumRangeInt_mul_left]
    apply sumRangeInt_congr
    intro i hi
    rw [heq i hi, Int.mul_comm (y i) (dx * b i), Int.mul_assoc dx (b i) (y i)]
  rw [dot_matVec_eq_dot_matTVec] at h1
  have hneg : dx * dotInt m b y < 0 := Int.mul_neg_of_pos_of_neg hdx hby
  omega

/-- Universal Dual Infeasibility / Unboundedness Ray Certificate:
    If `d ≥ 0, Ad ≤ 0, c^T d > 0`, then NO rational dual feasible point `(y, dy)` exists. -/
theorem farkas_dual_infeasibility {m n : Nat} {A : Nat → Nat → Int} {c d : Nat → Int}
    (hd : ∀ j, j < n → d j ≥ 0)
    (had : ∀ i, i < m → matVec n A d i ≤ 0)
    (hcd : dotInt n c d > 0) :
    ¬ ∃ y dy, IsDualFeas m n A c y dy := by
  intro ⟨y, dy, hdual⟩
  have h1 : dy * dotInt n c d ≤ dotInt n d (matTVec m A y) := by
    simp only [dotInt]
    rw [← sumRangeInt_mul_left]
    apply sumRangeInt_le_of_le
    intro j hj
    have hmul := Int.mul_le_mul_of_nonneg_left (hdual.aty_ge_c j hj) (hd j hj)
    rw [Int.mul_comm (d j) (dy * c j), Int.mul_assoc dy (c j) (d j)] at hmul
    exact hmul
  have h2 : dotInt m y (matVec n A d) ≤ 0 := by
    have hneg : sumRangeInt m (fun i => -(y i * matVec n A d i)) ≥ 0 := by
      apply sumRangeInt_nonneg
      intro i hi
      have hm := Int.mul_nonpos_of_nonneg_of_nonpos (hdual.y_nonneg i hi) (had i hi)
      omega
    have hsub : sumRangeInt m (fun i => 0 - y i * matVec n A d i) ≥ 0 := by
      refine Int.le_trans hneg (Int.le_of_eq ?_)
      apply sumRangeInt_congr
      intro i _
      omega
    rw [sumRangeInt_sub] at hsub
    have hz : sumRangeInt m (fun _ => (0 : Int)) = 0 := sumRangeInt_zero_all (fun _ _ => rfl)
    rw [hz] at hsub
    simp only [dotInt]
    omega
  rw [dot_matVec_eq_dot_matTVec] at h2
  have hpos : dy * dotInt n c d > 0 := Int.mul_pos hdual.dy_pos hcd
  omega

/-! ### Exact LP & Farkas Certificates (Instantiating the Universal Theorems) -/

def lp1A (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 3
  | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 2
  | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 1
  | _, _ => 0
def lp1b (i : Nat) : Int := match i with | 0 => 10 | 1 => 12 | 2 => 11 | _ => 0
def lp1c (j : Nat) : Int := match j with | 0 => 7 | 1 => 5 | 2 => 6 | _ => 0
def lp1x (j : Nat) : Int := match j with | 0 => 3 | 1 => 5 | 2 => 3 | _ => 0
def lp1y (i : Nat) : Int := match i with | 0 => 4 | 1 => 1 | 2 => 4 | _ => 0

theorem cert_lp1_primal_feas : IsPrimalFeas 3 3 lp1A lp1b lp1x 2 := by
  refine ⟨by omega, ?_, ?_⟩
  · intro j hj; match j with | 0 | 1 | 2 => decide | n + 3 => omega
  · intro i hi; match i with | 0 | 1 | 2 => decide | n + 3 => omega

theorem cert_lp1_dual_feas : IsDualFeas 3 3 lp1A lp1c lp1y 3 := by
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi; match i with | 0 | 1 | 2 => decide | n + 3 => omega
  · intro j hj; match j with | 0 | 1 | 2 => decide | n + 3 => omega

theorem cert_lp1_fractional_optimal :
    (∀ x' dx', IsPrimalFeas 3 3 lp1A lp1b x' dx' → 2 * dotInt 3 lp1c x' ≤ dx' * 64) ∧
    (∀ y' dy', IsDualFeas 3 3 lp1A lp1c y' dy' → dy' * 96 ≤ 3 * dotInt 3 lp1b y') := by
  have hgap : 3 * dotInt 3 lp1c lp1x = 2 * dotInt 3 lp1b lp1y := by decide
  have hcx : dotInt 3 lp1c lp1x = 64 := by decide
  have hby : dotInt 3 lp1b lp1y = 96 := by decide
  refine ⟨?_, ?_⟩
  · intro x' dx' hp'
    have h := lp_strong_primal_optimal cert_lp1_primal_feas cert_lp1_dual_feas hgap x' dx' hp'
    rwa [hcx] at h
  · intro y' dy' hd'
    have h := lp_strong_dual_optimal cert_lp1_primal_feas cert_lp1_dual_feas hgap y' dy' hd'
    rwa [hby] at h

def km3A (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 1
  | 1, 0 => 4 | 1, 1 => 1
  | 2, 0 => 8 | 2, 1 => 4 | 2, 2 => 1
  | _, _ => 0
def km3b (i : Nat) : Int := match i with | 0 => 5 | 1 => 25 | 2 => 125 | _ => 0
def km3c (j : Nat) : Int := match j with | 0 => 4 | 1 => 2 | 2 => 1 | _ => 0
def km3x (j : Nat) : Int := match j with | 2 => 125 | _ => 0
def km3y (i : Nat) : Int := match i with | 2 => 1 | _ => 0

theorem cert_kleeminty_3d_optimal :
    ∀ x' dx', IsPrimalFeas 3 3 km3A km3b x' dx' → dotInt 3 km3c x' ≤ dx' * 125 := by
  have hp : IsPrimalFeas 3 3 km3A km3b km3x 1 := by
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj; match j with | 0 | 1 | 2 => decide | n + 3 => omega
    · intro i hi; match i with | 0 | 1 | 2 => decide | n + 3 => omega
  have hd : IsDualFeas 3 3 km3A km3c km3y 1 := by
    refine ⟨by omega, ?_, ?_⟩
    · intro i hi; match i with | 0 | 1 | 2 => decide | n + 3 => omega
    · intro j hj; match j with | 0 | 1 | 2 => decide | n + 3 => omega
  have hgap : 1 * dotInt 3 km3c km3x = 1 * dotInt 3 km3b km3y := by decide
  have hcx : dotInt 3 km3c km3x = 125 := by decide
  intro x' dx' hp'
  have h := lp_strong_primal_optimal hp hd hgap x' dx' hp'
  rw [hcx] at h
  omega

def km4A (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 1
  | 1, 0 => 4 | 1, 1 => 1
  | 2, 0 => 8 | 2, 1 => 4 | 2, 2 => 1
  | 3, 0 => 16 | 3, 1 => 8 | 3, 2 => 4 | 3, 3 => 1
  | _, _ => 0
def km4b (i : Nat) : Int := match i with | 0 => 5 | 1 => 25 | 2 => 125 | 3 => 625 | _ => 0
def km4c (j : Nat) : Int := match j with | 0 => 8 | 1 => 4 | 2 => 2 | 3 => 1 | _ => 0
def km4x (j : Nat) : Int := match j with | 3 => 625 | _ => 0
def km4y (i : Nat) : Int := match i with | 3 => 1 | _ => 0

theorem cert_kleeminty_4d_optimal :
    ∀ x' dx', IsPrimalFeas 4 4 km4A km4b x' dx' → dotInt 4 km4c x' ≤ dx' * 625 := by
  have hp : IsPrimalFeas 4 4 km4A km4b km4x 1 := by
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj; match j with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
    · intro i hi; match i with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
  have hd : IsDualFeas 4 4 km4A km4c km4y 1 := by
    refine ⟨by omega, ?_, ?_⟩
    · intro i hi; match i with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
    · intro j hj; match j with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
  have hgap : 1 * dotInt 4 km4c km4x = 1 * dotInt 4 km4b km4y := by decide
  have hcx : dotInt 4 km4c km4x = 625 := by decide
  intro x' dx' hp'
  have h := lp_strong_primal_optimal hp hd hgap x' dx' hp'
  rw [hcx] at h
  omega

def fk2A (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => -1
  | 1, 0 => 2 | 1, 1 => -1 | 1, 2 => 1
  | 2, 0 => -7 | 2, 1 => -1 | 2, 2 => 0
  | _, _ => 0
def fk2b (i : Nat) : Int := match i with | 0 => 3 | 1 => 2 | 2 => -13 | _ => 0
def fk2y (i : Nat) : Int := match i with | 0 => 2 | 1 => 3 | 2 => 1 | _ => 0

theorem cert_farkas2_infeasible : ¬ ∃ x dx, IsPrimalFeas 3 3 fk2A fk2b x dx := by
  apply farkas_infeasibility_ineq (y := fk2y)
  · intro i hi; match i with | 0 | 1 | 2 => decide | n + 3 => omega
  · intro j hj; match j with | 0 | 1 | 2 => decide | n + 3 => omega
  · decide

def fk4A (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 1 | 1, 1 => 1
  | 2, 0 => -1 | 2, 2 => 1
  | 3, 1 => -1 | 3, 3 => 1
  | 4, 2 => -1 | 4, 3 => -1
  | _, _ => 0
def fk4b (i : Nat) : Int := match i with | 0 => 3 | 1 => 4 | 4 => -8 | _ => 0
def fk4y (_ : Nat) : Int := 1

theorem cert_farkas4_network_cut_infeasible : ¬ ∃ x dx, IsPrimalFeas 5 4 fk4A fk4b x dx := by
  apply farkas_infeasibility_ineq (y := fk4y)
  · intro i hi; match i with | 0 | 1 | 2 | 3 | 4 => decide | n + 5 => omega
  · intro j hj; match j with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
  · decide

/-! ## Section 4: Universal von Neumann Minimax Saddle-Point Theorem & Value Uniqueness -/

structure IsSimplex (n : Nat) (p : Nat → Int) (dp : Int) : Prop where
  dp_pos : dp > 0
  nonneg : ∀ i, i < n → p i ≥ 0
  sum_eq : sumRangeInt n p = dp

def gamePayoff (m n : Nat) (A : Nat → Nat → Int) (p q : Nat → Int) : Int :=
  dotInt m p (matVec n A q)

theorem gamePayoff_eq_col_form (m n : Nat) (A : Nat → Nat → Int) (p q : Nat → Int) :
    gamePayoff m n A p q = dotInt n q (matTVec m A p) :=
  dot_matVec_eq_dot_matTVec m n A q p

structure IsSaddlePoint (m n : Nat) (A : Nat → Nat → Int)
    (p : Nat → Int) (dp : Int) (q : Nat → Int) (dq : Int) (v dv : Int) : Prop where
  dv_pos : dv > 0
  p_simplex : IsSimplex m p dp
  q_simplex : IsSimplex n q dq
  row_guar : ∀ j, j < n → dv * matTVec m A p j ≥ v * dp
  col_cap : ∀ i, i < m → dv * matVec n A q i ≤ v * dq

/-- Row saddle strategy guarantees at least `v / dv` against EVERY mixed column strategy `q'`. -/
theorem minimax_row_guarantees_all_mixed {m n : Nat} {A : Nat → Nat → Int}
    {p q : Nat → Int} {dp dq v dv : Int} (hs : IsSaddlePoint m n A p dp q dq v dv) :
    ∀ q' dq', IsSimplex n q' dq' → dv * gamePayoff m n A p q' ≥ v * dp * dq' := by
  intro q' dq' hq'
  rw [gamePayoff_eq_col_form]
  simp only [dotInt]
  rw [← sumRangeInt_mul_left]
  have hle : sumRangeInt n (fun j => q' j * (v * dp)) ≤
      sumRangeInt n (fun j => dv * (q' j * matTVec m A p j)) := by
    apply sumRangeInt_le_of_le
    intro j hj
    have hmul := Int.mul_le_mul_of_nonneg_left (hs.row_guar j hj) (hq'.nonneg j hj)
    rw [Int.mul_left_comm (q' j) dv (matTVec m A p j)] at hmul
    exact hmul
  rw [sumRangeInt_mul_right, hq'.sum_eq, Int.mul_comm dq' (v * dp)] at hle
  exact hle

/-- Column saddle strategy caps row payoff to at most `v / dv` against EVERY mixed row strategy `p'`. -/
theorem minimax_col_caps_all_mixed {m n : Nat} {A : Nat → Nat → Int}
    {p q : Nat → Int} {dp dq v dv : Int} (hs : IsSaddlePoint m n A p dp q dq v dv) :
    ∀ p' dp', IsSimplex m p' dp' → dv * gamePayoff m n A p' q ≤ v * dp' * dq := by
  intro p' dp' hp'
  simp only [gamePayoff, dotInt]
  rw [← sumRangeInt_mul_left]
  have hle : sumRangeInt m (fun i => dv * (p' i * matVec n A q i)) ≤
      sumRangeInt m (fun i => p' i * (v * dq)) := by
    apply sumRangeInt_le_of_le
    intro i hi
    have hmul := Int.mul_le_mul_of_nonneg_left (hs.col_cap i hi) (hp'.nonneg i hi)
    rw [Int.mul_left_comm (p' i) dv (matVec n A q i)] at hmul
    exact hmul
  rw [sumRangeInt_mul_right, hp'.sum_eq] at hle
  have hcomm : dp' * (v * dq) = v * dp' * dq := by
    rw [Int.mul_left_comm dp' v dq, Int.mul_assoc]
  rw [hcomm] at hle
  exact hle

/-- At any saddle point `(p, q, v/dv)`, the exact payoff equals `v / dv`. -/
theorem minimax_saddle_payoff_eq {m n : Nat} {A : Nat → Nat → Int}
    {p q : Nat → Int} {dp dq v dv : Int} (hs : IsSaddlePoint m n A p dp q dq v dv) :
    dv * gamePayoff m n A p q = v * dp * dq := by
  have hge := minimax_row_guarantees_all_mixed hs q dq hs.q_simplex
  have hle := minimax_col_caps_all_mixed hs p dp hs.p_simplex
  omega

private theorem int_mul4_factor (a b c d : Int) : a * (b * c * d) = (c * d) * (b * a) := by
  calc a * (b * c * d) = a * (b * (c * d)) := by rw [Int.mul_assoc b c d]
    _ = (a * b) * (c * d) := (Int.mul_assoc a b (c * d)).symm
    _ = (b * a) * (c * d) := by rw [Int.mul_comm a b]
    _ = (c * d) * (b * a) := Int.mul_comm _ _

/-- LANDMARK UNIVERSAL VALUE UNIQUENESS THEOREM:
    Any two saddle points `(v1/dv1)` and `(v2/dv2)` of the same game `A` have IDENTICAL value! -/
theorem minimax_value_unique {m n : Nat} {A : Nat → Nat → Int}
    {p1 q1 p2 q2 : Nat → Int} {dp1 dq1 v1 dv1 dp2 dq2 v2 dv2 : Int}
    (hs1 : IsSaddlePoint m n A p1 dp1 q1 dq1 v1 dv1)
    (hs2 : IsSaddlePoint m n A p2 dp2 q2 dq2 v2 dv2) :
    v1 * dv2 = v2 * dv1 := by
  have h1 := minimax_row_guarantees_all_mixed hs1 q2 dq2 hs2.q_simplex
  have h2 := minimax_col_caps_all_mixed hs2 p1 dp1 hs1.p_simplex
  have hmul1 : dv2 * (v1 * dp1 * dq2) ≤ dv2 * (dv1 * gamePayoff m n A p1 q2) :=
    Int.mul_le_mul_of_nonneg_left h1 (by have := hs2.dv_pos; omega)
  have hmul2 : dv1 * (dv2 * gamePayoff m n A p1 q2) ≤ dv1 * (v2 * dp1 * dq2) :=
    Int.mul_le_mul_of_nonneg_left h2 (by have := hs1.dv_pos; omega)
  rw [Int.mul_left_comm dv2 dv1] at hmul1
  have h12 : dv2 * (v1 * dp1 * dq2) ≤ dv1 * (v2 * dp1 * dq2) := Int.le_trans hmul1 hmul2
  rw [int_mul4_factor dv2 v1 dp1 dq2, int_mul4_factor dv1 v2 dp1 dq2] at h12
  have hle : v1 * dv2 ≤ v2 * dv1 :=
    Int.le_of_mul_le_mul_left h12 (Int.mul_pos hs1.p_simplex.dp_pos hs2.q_simplex.dp_pos)
  have h3 := minimax_row_guarantees_all_mixed hs2 q1 dq1 hs1.q_simplex
  have h4 := minimax_col_caps_all_mixed hs1 p2 dp2 hs2.p_simplex
  have hmul3 : dv1 * (v2 * dp2 * dq1) ≤ dv1 * (dv2 * gamePayoff m n A p2 q1) :=
    Int.mul_le_mul_of_nonneg_left h3 (by have := hs1.dv_pos; omega)
  have hmul4 : dv2 * (dv1 * gamePayoff m n A p2 q1) ≤ dv2 * (v1 * dp2 * dq1) :=
    Int.mul_le_mul_of_nonneg_left h4 (by have := hs2.dv_pos; omega)
  rw [Int.mul_left_comm dv1 dv2] at hmul3
  have h21 : dv1 * (v2 * dp2 * dq1) ≤ dv2 * (v1 * dp2 * dq1) := Int.le_trans hmul3 hmul4
  rw [int_mul4_factor dv1 v2 dp2 dq1, int_mul4_factor dv2 v1 dp2 dq1] at h21
  have hge : v2 * dv1 ≤ v1 * dv2 :=
    Int.le_of_mul_le_mul_left h21 (Int.mul_pos hs2.p_simplex.dp_pos hs1.q_simplex.dp_pos)
  omega

/-- LANDMARK SADDLE-POINT INTERCHANGEABILITY THEOREM:
    If `(p1, q1)` and `(p2, q2)` are saddle points of `A`, then `(p1, q2)` is ALSO a saddle point! -/
theorem minimax_interchangeability {m n : Nat} {A : Nat → Nat → Int}
    {p1 q1 p2 q2 : Nat → Int} {dp1 dq1 v1 dv1 dp2 dq2 v2 dv2 : Int}
    (hs1 : IsSaddlePoint m n A p1 dp1 q1 dq1 v1 dv1)
    (hs2 : IsSaddlePoint m n A p2 dp2 q2 dq2 v2 dv2) :
    IsSaddlePoint m n A p1 dp1 q2 dq2 v1 dv1 := by
  have hval := minimax_value_unique hs1 hs2
  refine ⟨hs1.dv_pos, hs1.p_simplex, hs2.q_simplex, hs1.row_guar, ?_⟩
  intro i hi
  have hcap := hs2.col_cap i hi
  have hmul : dv1 * (dv2 * matVec n A q2 i) ≤ dv1 * (v2 * dq2) :=
    Int.mul_le_mul_of_nonneg_left hcap (by have := hs1.dv_pos; omega)
  have hL : dv1 * (dv2 * matVec n A q2 i) = dv2 * (dv1 * matVec n A q2 i) :=
    Int.mul_left_comm dv1 dv2 _
  have hR : dv1 * (v2 * dq2) = dv2 * (v1 * dq2) := by
    calc dv1 * (v2 * dq2) = (v2 * dv1) * dq2 := by rw [Int.mul_comm dv1 (v2 * dq2), Int.mul_assoc, Int.mul_comm dq2 dv1, ← Int.mul_assoc]
      _ = (v1 * dv2) * dq2 := by rw [hval]
      _ = dv2 * (v1 * dq2) := by rw [Int.mul_comm v1 dv2, Int.mul_assoc]
  rw [hL, hR] at hmul
  exact Int.le_of_mul_le_mul_left hmul hs2.dv_pos

/-- Universal Maximin Optimality: no row strategy `p'` can guarantee strictly more than `v / dv`. -/
theorem minimax_row_maximin_optimal {m n : Nat} {A : Nat → Nat → Int}
    {p q : Nat → Int} {dp dq v dv : Int} (hs : IsSaddlePoint m n A p dp q dq v dv)
    {p' : Nat → Int} {dp' w dw : Int} (hp' : IsSimplex m p' dp') (hdw : dw > 0)
    (hguar : ∀ j, j < n → dw * matTVec m A p' j ≥ w * dp') :
    w * dv ≤ v * dw := by
  have h1 : dw * gamePayoff m n A p' q ≥ w * dp' * dq := by
    rw [gamePayoff_eq_col_form]
    simp only [dotInt]
    rw [← sumRangeInt_mul_left]
    have hle : sumRangeInt n (fun j => q j * (w * dp')) ≤
        sumRangeInt n (fun j => dw * (q j * matTVec m A p' j)) := by
      apply sumRangeInt_le_of_le
      intro j hj
      have hm := Int.mul_le_mul_of_nonneg_left (hguar j hj) (hs.q_simplex.nonneg j hj)
      rw [Int.mul_left_comm (q j) dw (matTVec m A p' j)] at hm
      exact hm
    rw [sumRangeInt_mul_right, hs.q_simplex.sum_eq, Int.mul_comm dq (w * dp')] at hle
    exact hle
  have h2 := minimax_col_caps_all_mixed hs p' dp' hp'
  have hm1 : dv * (w * dp' * dq) ≤ dv * (dw * gamePayoff m n A p' q) :=
    Int.mul_le_mul_of_nonneg_left h1 (by have := hs.dv_pos; omega)
  have hm2 : dw * (dv * gamePayoff m n A p' q) ≤ dw * (v * dp' * dq) :=
    Int.mul_le_mul_of_nonneg_left h2 (by omega)
  rw [Int.mul_left_comm dv dw] at hm1
  have htr := Int.le_trans hm1 hm2
  rw [int_mul4_factor dv w dp' dq, int_mul4_factor dw v dp' dq] at htr
  exact Int.le_of_mul_le_mul_left htr (Int.mul_pos hp'.dp_pos hs.q_simplex.dp_pos)

/-- Universal Minimax Optimality: no column strategy `q'` can hold row strictly below `v / dv`. -/
theorem minimax_col_minimax_optimal {m n : Nat} {A : Nat → Nat → Int}
    {p q : Nat → Int} {dp dq v dv : Int} (hs : IsSaddlePoint m n A p dp q dq v dv)
    {q' : Nat → Int} {dq' w dw : Int} (hq' : IsSimplex n q' dq') (hdw : dw > 0)
    (hcap : ∀ i, i < m → dw * matVec n A q' i ≤ w * dq') :
    v * dw ≤ w * dv := by
  have h1 := minimax_row_guarantees_all_mixed hs q' dq' hq'
  have h2 : dw * gamePayoff m n A p q' ≤ w * dp * dq' := by
    simp only [gamePayoff, dotInt]
    rw [← sumRangeInt_mul_left]
    have hle : sumRangeInt m (fun i => dw * (p i * matVec n A q' i)) ≤
        sumRangeInt m (fun i => p i * (w * dq')) := by
      apply sumRangeInt_le_of_le
      intro i hi
      have hm := Int.mul_le_mul_of_nonneg_left (hcap i hi) (hs.p_simplex.nonneg i hi)
      rw [Int.mul_left_comm (p i) dw (matVec n A q' i)] at hm
      exact hm
    rw [sumRangeInt_mul_right, hs.p_simplex.sum_eq] at hle
    have hcomm : dp * (w * dq') = w * dp * dq' := by rw [Int.mul_left_comm dp w dq', Int.mul_assoc]
    rwa [hcomm] at hle
  have hm1 : dw * (v * dp * dq') ≤ dw * (dv * gamePayoff m n A p q') :=
    Int.mul_le_mul_of_nonneg_left h1 (by omega)
  have hm2 : dv * (dw * gamePayoff m n A p q') ≤ dv * (w * dp * dq') :=
    Int.mul_le_mul_of_nonneg_left h2 (by have := hs.dv_pos; omega)
  rw [Int.mul_left_comm dw dv] at hm1
  have htr := Int.le_trans hm1 hm2
  rw [int_mul4_factor dw v dp dq', int_mul4_factor dv w dp dq'] at htr
  exact Int.le_of_mul_le_mul_left htr (Int.mul_pos hs.p_simplex.dp_pos hq'.dp_pos)

/-! ### Exact Zero-Sum Minimax Game Certificates -/

def rpsA (i j : Nat) : Int :=
  match i, j with
  | 0, 1 => -1 | 0, 2 => 1
  | 1, 0 => 1  | 1, 2 => -1
  | 2, 0 => -1 | 2, 1 => 1
  | _, _ => 0

theorem cert_rps_saddle : IsSaddlePoint 3 3 rpsA (fun _ => 1) 3 (fun _ => 1) 3 0 1 := by
  refine ⟨by omega, ⟨by omega, ?_, by decide⟩, ⟨by omega, ?_, by decide⟩, ?_, ?_⟩
  · intro i hi; match i with | 0 | 1 | 2 => decide | n + 3 => omega
  · intro j hj; match j with | 0 | 1 | 2 => decide | n + 3 => omega
  · intro j hj; match j with | 0 | 1 | 2 => decide | n + 3 => omega
  · intro i hi; match i with | 0 | 1 | 2 => decide | n + 3 => omega

def asym3A (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 3 | 0, 2 => 2
  | 1, 0 => 1 | 1, 1 => 4
  | 2, 1 => 2 | 2, 2 => 5
  | _, _ => 0
def asym3p (i : Nat) : Int := match i with | 0 => 17 | 1 => 13 | 2 => 6 | _ => 0
def asym3q (j : Nat) : Int := match j with | 0 => 4 | 1 => 3 | 2 => 2 | _ => 0

theorem cert_asym3_saddle : IsSaddlePoint 3 3 asym3A asym3p 36 asym3q 9 16 9 := by
  refine ⟨by omega, ⟨by omega, ?_, by decide⟩, ⟨by omega, ?_, by decide⟩, ?_, ?_⟩
  · intro i hi; match i with | 0 | 1 | 2 => decide | n + 3 => omega
  · intro j hj; match j with | 0 | 1 | 2 => decide | n + 3 => omega
  · intro j hj; match j with | 0 | 1 | 2 => decide | n + 3 => omega
  · intro i hi; match i with | 0 | 1 | 2 => decide | n + 3 => omega

def morra4A (i j : Nat) : Int :=
  match i, j with
  | 0, 1 => 2 | 0, 2 => -3
  | 1, 0 => -2 | 1, 3 => 3
  | 2, 0 => 3 | 2, 3 => -4
  | 3, 1 => -3 | 3, 2 => 4
  | _, _ => 0
def morra4p (i : Nat) : Int := match i with | 1 => 7 | 2 => 5 | _ => 0

theorem cert_morra4_saddle : IsSaddlePoint 4 4 morra4A morra4p 12 morra4p 12 0 1 := by
  refine ⟨by omega, ⟨by omega, ?_, by decide⟩, ⟨by omega, ?_, by decide⟩, ?_, ?_⟩
  · intro i hi; match i with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
  · intro j hj; match j with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
  · intro j hj; match j with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
  · intro i hi; match i with | 0 | 1 | 2 | 3 => decide | n + 4 => omega

def blotto4A (i j : Nat) : Int :=
  match i, j with
  | 0, 1 => 2 | 0, 2 => -2 | 0, 3 => -6
  | 1, 0 => -2 | 1, 2 => 2 | 1, 3 => 6
  | 2, 0 => 2 | 2, 1 => -2
  | 3, 0 => 6 | 3, 1 => -6
  | _, _ => 0
def blotto4p1 (i : Nat) : Int := match i with | 0 | 1 | 2 => 1 | _ => 0
def blotto4p2 (i : Nat) : Int := match i with | 0 | 1 => 3 | 3 => 1 | _ => 0

theorem cert_blotto4_saddle_1 : IsSaddlePoint 4 4 blotto4A blotto4p1 3 blotto4p1 3 0 1 := by
  refine ⟨by omega, ⟨by omega, ?_, by decide⟩, ⟨by omega, ?_, by decide⟩, ?_, ?_⟩
  · intro i hi; match i with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
  · intro j hj; match j with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
  · intro j hj; match j with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
  · intro i hi; match i with | 0 | 1 | 2 | 3 => decide | n + 4 => omega

theorem cert_blotto4_saddle_2 : IsSaddlePoint 4 4 blotto4A blotto4p2 7 blotto4p2 7 0 1 := by
  refine ⟨by omega, ⟨by omega, ?_, by decide⟩, ⟨by omega, ?_, by decide⟩, ?_, ?_⟩
  · intro i hi; match i with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
  · intro j hj; match j with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
  · intro j hj; match j with | 0 | 1 | 2 | 3 => decide | n + 4 => omega
  · intro i hi; match i with | 0 | 1 | 2 | 3 => decide | n + 4 => omega

theorem cert_blotto4_interchanged : IsSaddlePoint 4 4 blotto4A blotto4p1 3 blotto4p2 7 0 1 :=
  minimax_interchangeability cert_blotto4_saddle_1 cert_blotto4_saddle_2

def asym5A (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 4 | 0, 2 => 2 | 0, 3 => 1 | 0, 4 => 3
  | 1, 0 => 1 | 1, 1 => 5 | 1, 3 => 3 | 1, 4 => 2
  | 2, 0 => 3 | 2, 1 => 1 | 2, 2 => 4 | 2, 4 => 2
  | 3, 1 => 3 | 3, 2 => 2 | 3, 3 => 5 | 3, 4 => 1
  | 4, 0 => 2 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 2 | 4, 4 => 6
  | _, _ => 0
def asym5p (i : Nat) : Int := match i with | 0 => 37 | 1 => 32 | 2 => 41 | 3 => 34 | 4 => 3 | _ => 0
def asym5q (j : Nat) : Int := match j with | 0 => 47 | 1 => 30 | 2 => 29 | 3 => 30 | 4 => 11 | _ => 0

theorem cert_asym5_saddle : IsSaddlePoint 5 5 asym5A asym5p 147 asym5q 147 103 49 := by
  refine ⟨by omega, ⟨by omega, ?_, by decide⟩, ⟨by omega, ?_, by decide⟩, ?_, ?_⟩
  · intro i hi; match i with | 0 | 1 | 2 | 3 | 4 => decide | n + 5 => omega
  · intro j hj; match j with | 0 | 1 | 2 | 3 | 4 => decide | n + 5 => omega
  · intro j hj; match j with | 0 | 1 | 2 | 3 | 4 => decide | n + 5 => omega
  · intro i hi; match i with | 0 | 1 | 2 | 3 | 4 => decide | n + 5 => omega

/-! ## Section 5: Universal Max-Flow ≤ Min-Cut Weak Duality & Tight 6-Node Network Certificate -/

structure FlowNetwork where
  numNodes : Nat
  numArcs : Nat
  src : Nat
  snk : Nat
  src_lt : src < numNodes
  snk_lt : snk < numNodes
  src_ne_snk : src ≠ snk
  arcU : Nat → Nat
  arcV : Nat → Nat
  arcCap : Nat → Int
  arcU_lt : ∀ e, e < numArcs → arcU e < numNodes
  arcV_lt : ∀ e, e < numArcs → arcV e < numNodes
  cap_nonneg : ∀ e, e < numArcs → arcCap e ≥ 0

def netNodeBalance (net : FlowNetwork) (f : Nat → Int) (v : Nat) : Int :=
  sumRangeInt net.numArcs (fun e =>
    (if net.arcU e = v then f e else 0) - (if net.arcV e = v then f e else 0))

structure IsValidFlow (net : FlowNetwork) (f : Nat → Int) : Prop where
  nonneg : ∀ e, e < net.numArcs → f e ≥ 0
  cap_bound : ∀ e, e < net.numArcs → f e ≤ net.arcCap e
  conserve : ∀ v, v < net.numNodes → v ≠ net.src → v ≠ net.snk → netNodeBalance net f v = 0

structure IsSTCut (net : FlowNetwork) (S : Nat → Bool) : Prop where
  src_in : S net.src = true
  snk_out : S net.snk = false

def flowValue (net : FlowNetwork) (f : Nat → Int) : Int :=
  netNodeBalance net f net.src

def netCutFlow (net : FlowNetwork) (f : Nat → Int) (S : Nat → Bool) : Int :=
  sumRangeInt net.numArcs (fun e =>
    (if S (net.arcU e) && !(S (net.arcV e)) then f e else 0) -
    (if !(S (net.arcU e)) && S (net.arcV e) then f e else 0))

def cutCapacity (net : FlowNetwork) (S : Nat → Bool) : Int :=
  sumRangeInt net.numArcs (fun e =>
    if S (net.arcU e) && !(S (net.arcV e)) then net.arcCap e else 0)

private theorem sumRangeInt_indicator_eq {n k : Nat} {val : Int} (hk : k < n) :
    sumRangeInt n (fun v => if k = v then val else 0) = val := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRangeInt]
    by_cases hkm : k = m
    · subst hkm
      rw [ite_t rfl]
      have hz : sumRangeInt k (fun v => if k = v then val else 0) = 0 := by
        apply sumRangeInt_zero_all
        intro v hv
        rw [ite_f (by omega)]
      rw [hz]; omega
    · rw [ite_f hkm, ih (by omega)]; omega

/-- Universal Flow-Cut Identity: `flowValue net f = netCutFlow net f S` for EVERY flow & cut! -/
theorem flow_value_eq_net_cut_flow (net : FlowNetwork) (f : Nat → Int) (S : Nat → Bool)
    (hf : IsValidFlow net f) (hS : IsSTCut net S) :
    flowValue net f = netCutFlow net f S := by
  have hsumS : sumRangeInt net.numNodes (fun v => if S v then netNodeBalance net f v else 0) =
      flowValue net f := by
    have h1 : sumRangeInt net.numNodes (fun v => if S v then netNodeBalance net f v else 0) =
        sumRangeInt net.numNodes (fun v => if net.src = v then flowValue net f else 0) := by
      apply sumRangeInt_congr
      intro v hv
      by_cases hvs : net.src = v
      · subst hvs
        rw [ite_t rfl, ite_t hS.src_in]
        rfl
      · rw [ite_f hvs]
        by_cases hvt : v = net.snk
        · subst hvt
          rw [ite_f (by rw [hS.snk_out]; decide)]
        · by_cases hSv : S v = true
          · rw [ite_t hSv]
            exact hf.conserve v hv (Ne.symm hvs) hvt
          · rw [ite_f hSv]
    rw [h1]
    exact sumRangeInt_indicator_eq net.src_lt
  rw [← hsumS]
  have hpush : sumRangeInt net.numNodes (fun v => if S v then netNodeBalance net f v else 0) =
      sumRangeInt net.numNodes (fun v => sumRangeInt net.numArcs (fun e =>
        (if S v then (if net.arcU e = v then f e else 0) else 0) -
        (if S v then (if net.arcV e = v then f e else 0) else 0))) := by
    apply sumRangeInt_congr
    intro v _
    by_cases hSv : S v = true
    · rw [ite_t hSv]
      simp only [netNodeBalance]
      apply sumRangeInt_congr
      intro e _
      rw [ite_t hSv, ite_t hSv]
    · rw [ite_f hSv]
      symm
      apply sumRangeInt_zero_all
      intro e _
      rw [ite_f hSv, ite_f hSv]; omega
  rw [hpush, sumRangeInt_swap]
  simp only [netCutFlow]
  apply sumRangeInt_congr
  intro e he
  rw [sumRangeInt_sub]
  have hU : sumRangeInt net.numNodes (fun v => if S v then (if net.arcU e = v then f e else 0) else 0) =
      if S (net.arcU e) then f e else 0 := by
    have hEq : sumRangeInt net.numNodes (fun v => if S v then (if net.arcU e = v then f e else 0) else 0) =
        sumRangeInt net.numNodes (fun v => if net.arcU e = v then (if S (net.arcU e) then f e else 0) else 0) := by
      apply sumRangeInt_congr
      intro v _
      by_cases huv : net.arcU e = v
      · subst huv
        by_cases hSu : S (net.arcU e) = true <;> simp [hSu]
      · by_cases hSv : S v = true <;> simp [huv, hSv]
    rw [hEq]
    exact sumRangeInt_indicator_eq (net.arcU_lt e he)
  have hV : sumRangeInt net.numNodes (fun v => if S v then (if net.arcV e = v then f e else 0) else 0) =
      if S (net.arcV e) then f e else 0 := by
    have hEq : sumRangeInt net.numNodes (fun v => if S v then (if net.arcV e = v then f e else 0) else 0) =
        sumRangeInt net.numNodes (fun v => if net.arcV e = v then (if S (net.arcV e) then f e else 0) else 0) := by
      apply sumRangeInt_congr
      intro v _
      by_cases hvv : net.arcV e = v
      · subst hvv
        by_cases hSv : S (net.arcV e) = true <;> simp [hSv]
      · by_cases hSv : S v = true <;> simp [hvv, hSv]
    rw [hEq]
    exact sumRangeInt_indicator_eq (net.arcV_lt e he)
  rw [hU, hV]
  cases S (net.arcU e) <;> cases S (net.arcV e) <;> simp

/-- LANDMARK UNIVERSAL MAX-FLOW ≤ MIN-CUT WEAK DUALITY THEOREM:
    For EVERY finite directed network, EVERY valid flow `f`, and EVERY `s-t` cut `S`:
    `flowValue net f ≤ cutCapacity net S`. -/
theorem maxflow_le_mincut (net : FlowNetwork) (f : Nat → Int) (S : Nat → Bool)
    (hf : IsValidFlow net f) (hS : IsSTCut net S) :
    flowValue net f ≤ cutCapacity net S := by
  rw [flow_value_eq_net_cut_flow net f S hf hS]
  simp only [netCutFlow, cutCapacity]
  apply sumRangeInt_le_of_le
  intro e he
  have hnn := hf.nonneg e he
  have hcap := hf.cap_bound e he
  cases S (net.arcU e) <;> cases S (net.arcV e) <;> (simp; try omega)

/-- Universal Strong Optimality Certificate for Max-Flow / Min-Cut. -/
theorem maxflow_mincut_strong_optimal {net : FlowNetwork} {f : Nat → Int} {S : Nat → Bool}
    (hf : IsValidFlow net f) (hS : IsSTCut net S)
    (heq : flowValue net f = cutCapacity net S) :
    (∀ f', IsValidFlow net f' → flowValue net f' ≤ flowValue net f) ∧
    (∀ S', IsSTCut net S' → cutCapacity net S ≤ cutCapacity net S') := by
  refine ⟨?_, ?_⟩
  · intro f' hf'
    rw [heq]
    exact maxflow_le_mincut net f' S hf' hS
  · intro S' hS'
    rw [← heq]
    exact maxflow_le_mincut net f S' hf hS'

/-- Concrete 6-Node CLRS Network (`s=0, t=5`, 10 directed arcs, exact Max-Flow = Min-Cut = 23). -/
def net6 : FlowNetwork where
  numNodes := 6
  numArcs := 10
  src := 0
  snk := 5
  src_lt := by omega
  snk_lt := by omega
  src_ne_snk := by omega
  arcU := fun e => match e with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 3 | 6 => 2 | 7 => 4 | 8 => 3 | 9 => 4 | _ => 0
  arcV := fun e => match e with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 2 | 6 => 4 | 7 => 3 | 8 => 5 | 9 => 5 | _ => 0
  arcCap := fun e => match e with | 0 => 16 | 1 => 13 | 2 => 10 | 3 => 4 | 4 => 12 | 5 => 9 | 6 => 14 | 7 => 7 | 8 => 20 | 9 => 4 | _ => 0
  arcU_lt := by intro e he; match e with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide | n + 10 => omega
  arcV_lt := by intro e he; match e with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide | n + 10 => omega
  cap_nonneg := by intro e he; match e with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide | n + 10 => omega

def net6Flow (e : Nat) : Int :=
  match e with | 0 => 12 | 1 => 11 | 4 => 12 | 6 => 11 | 7 => 7 | 8 => 19 | 9 => 4 | _ => 0

def net6Cut (v : Nat) : Bool :=
  match v with | 0 | 1 | 2 | 4 => true | _ => false

theorem cert_net6_valid_flow : IsValidFlow net6 net6Flow := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he; simp only [net6] at he; match e with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide | n + 10 => omega
  · intro e he; simp only [net6] at he; match e with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide | n + 10 => omega
  · intro v hv hns hnt
    simp only [net6] at hv hns hnt
    match v with
    | 0 => exact absurd rfl hns
    | 1 | 2 | 3 | 4 => decide
    | 5 => exact absurd rfl hnt
    | n + 6 => omega

theorem cert_net6_valid_cut : IsSTCut net6 net6Cut := ⟨rfl, rfl⟩

theorem cert_net6_maxflow_mincut_23 :
    flowValue net6 net6Flow = 23 ∧
    cutCapacity net6 net6Cut = 23 ∧
    (∀ f', IsValidFlow net6 f' → flowValue net6 f' ≤ 23) ∧
    (∀ S', IsSTCut net6 S' → 23 ≤ cutCapacity net6 S') := by
  have hf : flowValue net6 net6Flow = 23 := by decide
  have hc : cutCapacity net6 net6Cut = 23 := by decide
  have ⟨hmax, hmin⟩ := maxflow_mincut_strong_optimal cert_net6_valid_flow cert_net6_valid_cut (by omega)
  refine ⟨hf, hc, ?_, ?_⟩
  · intro f' hf'; rw [← hf]; exact hmax f' hf'
  · intro S' hS'; rw [← hc]; exact hmin S' hS'

/-! ## Section 6: Universal Bimatrix Nash Equilibria & Exact Braess's Paradox -/

structure IsBimatrixNash (m n : Nat) (A B : Nat → Nat → Int)
    (p : Nat → Int) (dp : Int) (q : Nat → Int) (dq : Int) : Prop where
  p_simplex : IsSimplex m p dp
  q_simplex : IsSimplex n q dq
  p1_no_dev : ∀ i, i < m → dp * matVec n A q i ≤ gamePayoff m n A p q
  p2_no_dev : ∀ j, j < n → dq * matTVec m B p j ≤ gamePayoff m n B p q

/-- Universal Mixed-Deviation Closure for Player 1: pure non-deviation blocks EVERY mixed `p'`. -/
theorem nash_no_mixed_deviation_p1 {m n : Nat} {A B : Nat → Nat → Int}
    {p q : Nat → Int} {dp dq : Int} (hn : IsBimatrixNash m n A B p dp q dq) :
    ∀ p' dp', IsSimplex m p' dp' → dp * gamePayoff m n A p' q ≤ dp' * gamePayoff m n A p q := by
  intro p' dp' hp'
  simp only [gamePayoff, dotInt]
  rw [← sumRangeInt_mul_left]
  have hle : sumRangeInt m (fun i => dp * (p' i * matVec n A q i)) ≤
      sumRangeInt m (fun i => p' i * gamePayoff m n A p q) := by
    apply sumRangeInt_le_of_le
    intro i hi
    have hm := Int.mul_le_mul_of_nonneg_left (hn.p1_no_dev i hi) (hp'.nonneg i hi)
    rw [Int.mul_left_comm (p' i) dp (matVec n A q i)] at hm
    exact hm
  rw [sumRangeInt_mul_right, hp'.sum_eq] at hle
  exact hle

/-- Universal Mixed-Deviation Closure for Player 2: pure non-deviation blocks EVERY mixed `q'`. -/
theorem nash_no_mixed_deviation_p2 {m n : Nat} {A B : Nat → Nat → Int}
    {p q : Nat → Int} {dp dq : Int} (hn : IsBimatrixNash m n A B p dp q dq) :
    ∀ q' dq', IsSimplex n q' dq' → dq * gamePayoff m n B p q' ≤ dq' * gamePayoff m n B p q := by
  intro q' dq' hq'
  rw [gamePayoff_eq_col_form m n B p q']
  simp only [dotInt]
  rw [← sumRangeInt_mul_left]
  have hle : sumRangeInt n (fun j => dq * (q' j * matTVec m B p j)) ≤
      sumRangeInt n (fun j => q' j * gamePayoff m n B p q) := by
    apply sumRangeInt_le_of_le
    intro j hj
    have hm := Int.mul_le_mul_of_nonneg_left (hn.p2_no_dev j hj) (hq'.nonneg j hj)
    rw [Int.mul_left_comm (q' j) dq (matTVec m B p j)] at hm
    exact hm
  rw [sumRangeInt_mul_right, hq'.sum_eq] at hle
  exact hle

def pdA (i j : Nat) : Int := match i, j with | 0, 0 => 3 | 0, 1 => 0 | 1, 0 => 5 | 1, 1 => 1 | _, _ => 0
def pdB (i j : Nat) : Int := match i, j with | 0, 0 => 3 | 0, 1 => 5 | 1, 0 => 0 | 1, 1 => 1 | _, _ => 0

/-- Prisoner's Dilemma: `(Defect, Defect)` is a Nash equilibrium AND strictly Pareto-dominated by `(Coop, Coop)`. -/
theorem cert_pd_defect_nash_and_pareto_dominated :
    IsBimatrixNash 2 2 pdA pdB (fun i => if i = 1 then 1 else 0) 1 (fun j => if j = 1 then 1 else 0) 1 ∧
    pdA 1 1 < pdA 0 0 ∧ pdB 1 1 < pdB 0 0 := by
  refine ⟨⟨⟨by omega, ?_, by decide⟩, ⟨by omega, ?_, by decide⟩, ?_, ?_⟩, by decide, by decide⟩
  · intro i hi; match i with | 0 | 1 => decide | n + 2 => omega
  · intro j hj; match j with | 0 | 1 => decide | n + 2 => omega
  · intro i hi; match i with | 0 | 1 => decide | n + 2 => omega
  · intro j hj; match j with | 0 | 1 => decide | n + 2 => omega

/-- Prisoner's Dilemma Universal Uniqueness: EVERY mixed Nash equilibrium places `0` weight on `Cooperate`! -/
theorem cert_pd_unique_nash_even_mixed {p q : Nat → Int} {dp dq : Int}
    (hn : IsBimatrixNash 2 2 pdA pdB p dp q dq) :
    p 0 = 0 ∧ p 1 = dp ∧ q 0 = 0 ∧ q 1 = dq := by
  have hps := hn.p_simplex.sum_eq
  have hqs := hn.q_simplex.sum_eq
  simp only [sumRangeInt] at hps hqs
  have hp0 : p 0 ≥ 0 := hn.p_simplex.nonneg 0 (by omega)
  have hp1 : p 1 ≥ 0 := hn.p_simplex.nonneg 1 (by omega)
  have hq0 : q 0 ≥ 0 := hn.q_simplex.nonneg 0 (by omega)
  have hq1 : q 1 ≥ 0 := hn.q_simplex.nonneg 1 (by omega)
  have hdev1 := hn.p1_no_dev 1 (by omega)
  have hdev2 := hn.p2_no_dev 1 (by omega)
  simp only [matVec, matTVec, gamePayoff, dotInt, sumRangeInt, pdA, pdB,
    Int.zero_add, Int.add_zero, Int.zero_mul, Int.one_mul] at hdev1 hdev2
  have hdp_eq : dp = p 0 + p 1 := by omega
  have hdq_eq : dq = q 0 + q 1 := by omega
  rw [hdp_eq] at hdev1
  rw [hdq_eq] at hdev2
  have h1 : p 0 * (2 * q 0 + q 1) ≤ 0 := by
    have hmul : (p 0 + p 1) * (5 * q 0 + q 1) - (p 0 * (3 * q 0) + p 1 * (5 * q 0 + q 1)) =
        p 0 * (2 * q 0 + q 1) := by
      rw [Int.add_mul (p 0) (p 1) (5 * q 0 + q 1),
          Int.mul_add (p 0) (5 * q 0) (q 1),
          Int.mul_add (p 0) (2 * q 0) (q 1)]
      have c1 : p 0 * (5 * q 0) = 5 * (p 0 * q 0) := by rw [Int.mul_left_comm]
      have c2 : p 0 * (3 * q 0) = 3 * (p 0 * q 0) := by rw [Int.mul_left_comm]
      have c3 : p 0 * (2 * q 0) = 2 * (p 0 * q 0) := by rw [Int.mul_left_comm]
      omega
    omega
  have hqpos : 2 * q 0 + q 1 > 0 := by have := hn.q_simplex.dp_pos; omega
  have hp0z : p 0 = 0 := by
    by_cases hz : p 0 = 0
    · exact hz
    · have hgt : p 0 > 0 := by omega
      have hpos := Int.mul_pos hgt hqpos
      omega
  have h2 : q 0 * (2 * p 0 + p 1) ≤ 0 := by
    have hmul : (q 0 + q 1) * (5 * p 0 + p 1) - (p 0 * (3 * q 0 + 5 * q 1) + p 1 * q 1) =
        q 0 * (2 * p 0 + p 1) := by
      rw [Int.add_mul (q 0) (q 1) (5 * p 0 + p 1),
          Int.mul_add (q 0) (5 * p 0) (p 1),
          Int.mul_add (q 1) (5 * p 0) (p 1),
          Int.mul_add (p 0) (3 * q 0) (5 * q 1),
          Int.mul_add (q 0) (2 * p 0) (p 1)]
      have c1 : q 0 * (5 * p 0) = 5 * (p 0 * q 0) := by rw [Int.mul_comm (q 0), Int.mul_assoc]
      have c2 : q 0 * p 1 = p 1 * q 0 := Int.mul_comm (q 0) (p 1)
      have c3 : q 1 * (5 * p 0) = 5 * (p 0 * q 1) := by rw [Int.mul_comm (q 1), Int.mul_assoc]
      have c4 : q 1 * p 1 = p 1 * q 1 := Int.mul_comm (q 1) (p 1)
      have c5 : p 0 * (3 * q 0) = 3 * (p 0 * q 0) := by rw [Int.mul_left_comm]
      have c6 : p 0 * (5 * q 1) = 5 * (p 0 * q 1) := by rw [Int.mul_left_comm]
      have c7 : q 0 * (2 * p 0) = 2 * (p 0 * q 0) := by rw [Int.mul_comm (q 0), Int.mul_assoc]
      omega
    omega
  have hppos : 2 * p 0 + p 1 > 0 := by have := hn.p_simplex.dp_pos; omega
  have hq0z : q 0 = 0 := by
    by_cases hz : q 0 = 0
    · exact hz
    · have hgt : q 0 > 0 := by omega
      have hpos := Int.mul_pos hgt hppos
      omega
  exact ⟨hp0z, by omega, hq0z, by omega⟩

def stagA (i j : Nat) : Int := match i, j with | 0, 0 => 4 | 1, 0 => 3 | 1, 1 => 2 | _, _ => 0
def stagB (i j : Nat) : Int := match i, j with | 0, 0 => 4 | 0, 1 => 3 | 1, 1 => 2 | _, _ => 0

theorem cert_stag_hunt_mixed_nash :
    IsBimatrixNash 2 2 stagA stagB (fun i => if i = 0 then 2 else 1) 3
      (fun j => if j = 0 then 2 else 1) 3 := by
  refine ⟨⟨by omega, ?_, by decide⟩, ⟨by omega, ?_, by decide⟩, ?_, ?_⟩
  · intro i hi; match i with | 0 | 1 => decide | n + 2 => omega
  · intro j hj; match j with | 0 | 1 => decide | n + 2 => omega
  · intro i hi; match i with | 0 | 1 => decide | n + 2 => omega
  · intro j hj; match j with | 0 | 1 => decide | n + 2 => omega

def bosA (i j : Nat) : Int := match i, j with | 0, 0 => 3 | 1, 1 => 2 | _, _ => 0
def bosB (i j : Nat) : Int := match i, j with | 0, 0 => 2 | 1, 1 => 3 | _, _ => 0

theorem cert_bos_mixed_nash :
    IsBimatrixNash 2 2 bosA bosB (fun i => if i = 0 then 3 else 2) 5
      (fun j => if j = 0 then 2 else 3) 5 := by
  refine ⟨⟨by omega, ?_, by decide⟩, ⟨by omega, ?_, by decide⟩, ?_, ?_⟩
  · intro i hi; match i with | 0 | 1 => decide | n + 2 => omega
  · intro j hj; match j with | 0 | 1 => decide | n + 2 => omega
  · intro i hi; match i with | 0 | 1 => decide | n + 2 => omega
  · intro j hj; match j with | 0 | 1 => decide | n + 2 => omega

def hdA (i j : Nat) : Int := match i, j with | 0, 0 => -1 | 0, 1 => 4 | 1, 1 => 2 | _, _ => 0
def hdB (i j : Nat) : Int := match i, j with | 0, 0 => -1 | 1, 0 => 4 | 1, 1 => 2 | _, _ => 0

theorem cert_hawk_dove_mixed_nash :
    IsBimatrixNash 2 2 hdA hdB (fun i => if i = 0 then 2 else 1) 3
      (fun j => if j = 0 then 2 else 1) 3 := by
  refine ⟨⟨by omega, ?_, by decide⟩, ⟨by omega, ?_, by decide⟩, ?_, ?_⟩
  · intro i hi; match i with | 0 | 1 => decide | n + 2 => omega
  · intro j hj; match j with | 0 | 1 => decide | n + 2 => omega
  · intro i hi; match i with | 0 | 1 => decide | n + 2 => omega
  · intro j hj; match j with | 0 | 1 => decide | n + 2 => omega

/-! ### Exact Universal Braess's Paradox over ALL Rational Flows (`f_i / D`, `D > 0`) -/

/-- Scaled latency (× `100 * D`) before shortcut: `R1 = s→a→t`, `R2 = s→b→t`, total flow `4000 * D`. -/
def braessLatBefore1 (f1 D : Int) : Int := f1 + 4500 * D
def braessLatBefore2 (f2 D : Int) : Int := 4500 * D + f2

structure IsWardropBefore (f1 f2 D : Int) : Prop where
  D_pos : D > 0
  f1_nn : f1 ≥ 0
  f2_nn : f2 ≥ 0
  tot : f1 + f2 = 4000 * D
  eq1 : f1 > 0 → braessLatBefore1 f1 D ≤ braessLatBefore2 f2 D
  eq2 : f2 > 0 → braessLatBefore2 f2 D ≤ braessLatBefore1 f1 D

/-- Universal Uniqueness Before Shortcut: `(2000, 2000)` with latency `65` is the UNIQUE Wardrop equilibrium! -/
theorem braess_before_unique_wardrop (f1 f2 D : Int) :
    IsWardropBefore f1 f2 D ↔ (D > 0 ∧ f1 = 2000 * D ∧ f2 = 2000 * D) := by
  constructor
  · intro h
    have hD := h.D_pos
    have h1 := h.f1_nn
    have h2 := h.f2_nn
    have ht := h.tot
    by_cases hlt : f1 < 2000 * D
    · have hf2p : f2 > 0 := by omega
      have hle := h.eq2 hf2p
      simp only [braessLatBefore1, braessLatBefore2] at hle
      omega
    · by_cases hgt : f1 > 2000 * D
      · have hf1p : f1 > 0 := by omega
        have hle := h.eq1 hf1p
        simp only [braessLatBefore1, braessLatBefore2] at hle
        omega
      · exact ⟨hD, by omega, by omega⟩
  · intro ⟨hD, hf1, hf2⟩
    refine ⟨hD, by omega, by omega, by omega, ?_, ?_⟩
    · intro _; simp only [braessLatBefore1, braessLatBefore2]; omega
    · intro _; simp only [braessLatBefore1, braessLatBefore2]; omega

/-- Scaled latencies (× `100 * D`) AFTER adding zero-cost shortcut `a→b`:
    `R1 = s→a→t`, `R2 = s→b→t`, `R3 = s→a→b→t`. -/
def braessLatAfter1 (f1 f3 D : Int) : Int := (f1 + f3) + 4500 * D
def braessLatAfter2 (f2 f3 D : Int) : Int := 4500 * D + (f2 + f3)
def braessLatAfter3 (f1 f2 f3 : Int) : Int := (f1 + f3) + (f2 + f3)

structure IsWardropAfter (f1 f2 f3 D : Int) : Prop where
  D_pos : D > 0
  f1_nn : f1 ≥ 0
  f2_nn : f2 ≥ 0
  f3_nn : f3 ≥ 0
  tot : f1 + f2 + f3 = 4000 * D
  eq1 : f1 > 0 → braessLatAfter1 f1 f3 D ≤ braessLatAfter3 f1 f2 f3
  eq2 : f2 > 0 → braessLatAfter2 f2 f3 D ≤ braessLatAfter3 f1 f2 f3
  eq3a : f3 > 0 → braessLatAfter3 f1 f2 f3 ≤ braessLatAfter1 f1 f3 D
  eq3b : f3 > 0 → braessLatAfter3 f1 f2 f3 ≤ braessLatAfter2 f2 f3 D

/-- Strict Dominance of Shortcut Route `R3` at EVERY feasible rational traffic profile! -/
theorem braess_shortcut_strictly_dominates {f1 f2 f3 D : Int}
    (_hD : D > 0) (hf1 : f1 ≥ 0) (hf2 : f2 ≥ 0) (_hf3 : f3 ≥ 0)
    (htot : f1 + f2 + f3 = 4000 * D) :
    braessLatAfter3 f1 f2 f3 + 500 * D ≤ braessLatAfter1 f1 f3 D ∧
    braessLatAfter3 f1 f2 f3 + 500 * D ≤ braessLatAfter2 f2 f3 D := by
  simp only [braessLatAfter1, braessLatAfter2, braessLatAfter3]
  omega

/-- Universal Uniqueness After Shortcut: `(0, 0, 4000)` with latency `80` is the UNIQUE Wardrop equilibrium! -/
theorem braess_after_unique_wardrop (f1 f2 f3 D : Int) :
    IsWardropAfter f1 f2 f3 D ↔ (D > 0 ∧ f1 = 0 ∧ f2 = 0 ∧ f3 = 4000 * D) := by
  constructor
  · intro h
    have ⟨hd1, hd2⟩ := braess_shortcut_strictly_dominates h.D_pos h.f1_nn h.f2_nn h.f3_nn h.tot
    have hf1z : f1 = 0 := by
      by_cases hp : f1 > 0
      · have hle := h.eq1 hp; have := h.D_pos; omega
      · have := h.f1_nn; omega
    have hf2z : f2 = 0 := by
      by_cases hp : f2 > 0
      · have hle := h.eq2 hp; have := h.D_pos; omega
      · have := h.f2_nn; omega
    exact ⟨h.D_pos, hf1z, hf2z, by have := h.tot; omega⟩
  · intro ⟨hD, hf1, hf2, hf3⟩
    refine ⟨hD, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · intro hp; omega
    · intro hp; omega
    · intro _; simp only [braessLatAfter1, braessLatAfter3]; omega
    · intro _; simp only [braessLatAfter2, braessLatAfter3]; omega

/-- LANDMARK BRAESS PARADOX EXACT PENALTY THEOREM:
    Before latency = `65`, After latency = `80`, Paradox Penalty = `+15 > 0`, Price of Anarchy = `16 / 13`! -/
theorem braess_paradox_exact_penalty_15 (D : Int) (hD : D > 0) :
    braessLatBefore1 (2000 * D) D = 65 * (100 * D) ∧
    braessLatAfter3 0 0 (4000 * D) = 80 * (100 * D) ∧
    braessLatAfter3 0 0 (4000 * D) - braessLatBefore1 (2000 * D) D = 15 * (100 * D) ∧
    braessLatAfter3 0 0 (4000 * D) > braessLatBefore1 (2000 * D) D ∧
    80 * 13 = 65 * 16 := by
  have h65 : (65 : Int) * (100 * D) = 6500 * D := by rw [← Int.mul_assoc]; rfl
  have h80 : (80 : Int) * (100 * D) = 8000 * D := by rw [← Int.mul_assoc]; rfl
  have h15 : (15 : Int) * (100 * D) = 1500 * D := by rw [← Int.mul_assoc]; rfl
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · simp only [braessLatBefore1, h65]; omega
  · simp only [braessLatAfter3, h80]; omega
  · simp only [braessLatBefore1, braessLatAfter3, h15]; omega
  · simp only [braessLatBefore1, braessLatAfter3]; omega

/-! ## Section 7: 18 Formal Broken-Model Negative Control Theorems (`neg_ctrl_*`) -/

/-- NC1: 1D Sperner with equal endpoints `c 0 = c 4 = false` has 0 flips (even, violates odd parity). -/
theorem neg_ctrl_sperner_1d_same_endpoints_zero_flips :
    flipCount1D (fun _ => false) 4 = 0 ∧ flipCount1D (fun _ => false) 4 % 2 = 0 := by
  decide

/-- NC2: 2D `N=2` single hypotenuse violation `c(1,1)=0` produces 0 rainbow triangles! -/
def badHypColor (i j : Nat) : Fin 3 :=
  if i == 2 && j == 0 then ⟨1, by omega⟩
  else if i == 0 && j == 2 then ⟨2, by omega⟩
  else ⟨0, by omega⟩

theorem neg_ctrl_sperner_2d_hypotenuse_violation_zero_rainbows :
    ¬ IsValidSperner badHypColor 2 ∧ rainbowCount badHypColor 2 = 0 := by
  refine ⟨?_, by decide⟩
  intro hv
  have h11 := hv.diag_ne0 1 1 (by omega)
  exact h11 rfl

/-- NC3: 2D `N=2` single bottom-edge violation `c(1,0)=2` produces 0 rainbow triangles! -/
def badBotColor (i j : Nat) : Fin 3 :=
  if i == 0 && j == 0 then ⟨0, by omega⟩
  else if i == 2 && j == 0 then ⟨1, by omega⟩
  else ⟨2, by omega⟩

theorem neg_ctrl_sperner_2d_bottom_violation_zero_rainbows :
    ¬ IsValidSperner badBotColor 2 ∧ rainbowCount badBotColor 2 = 0 := by
  refine ⟨?_, by decide⟩
  intro hv
  have h10 := hv.bottom_ne2 1 (by omega)
  exact h10 rfl

/-- NC4: 2D `N=2` single left-edge violation `c(0,1)=1` produces 0 rainbow triangles! -/
def badLeftColor (i j : Nat) : Fin 3 :=
  if i == 0 && j == 0 then ⟨0, by omega⟩
  else if i == 0 && j == 2 then ⟨2, by omega⟩
  else ⟨1, by omega⟩

theorem neg_ctrl_sperner_2d_left_violation_zero_rainbows :
    ¬ IsValidSperner badLeftColor 2 ∧ rainbowCount badLeftColor 2 = 0 := by
  refine ⟨?_, by decide⟩
  intro hv
  have h01 := hv.left_ne1 1 (by omega)
  exact h01 rfl

/-- NC5: LP1 perturbed primal `x = (10, 5, 3)/2` violates `Ax ≤ 2b` (row 0: `34 > 20`). -/
theorem neg_ctrl_lp1_primal_infeasible_violation :
    ¬ IsPrimalFeas 3 3 lp1A lp1b (fun j => match j with | 0 => 10 | 1 => 5 | 2 => 3 | _ => 0) 2 := by
  intro hp
  have h0 := hp.ax_le_b 0 (by omega)
  simp only [matVec, sumRangeInt, lp1A, lp1b] at h0
  omega

/-- NC6: LP1 negative primal coordinate `x0 = -1` fails `IsPrimalFeas`. -/
theorem neg_ctrl_lp1_negative_primal_violation :
    ¬ IsPrimalFeas 3 3 lp1A lp1b (fun j => match j with | 0 => -1 | 1 => 5 | 2 => 3 | _ => 0) 2 := by
  intro hp
  have h0 := hp.x_nonneg 0 (by omega)
  simp at h0

/-- NC7: LP1 reduced dual `y = (1, 1, 4)/3` fails `A^T y ≥ 3c` (col 0: `15 < 21`). -/
theorem neg_ctrl_lp1_dual_infeasible_violation :
    ¬ IsDualFeas 3 3 lp1A lp1c (fun i => match i with | 0 => 1 | 1 => 1 | 2 => 4 | _ => 0) 3 := by
  intro hd
  have h0 := hd.aty_ge_c 0 (by omega)
  simp only [matTVec, sumRangeInt, lp1A, lp1c] at h0
  omega

/-- NC8: LP1 feasible origin `x = (0, 0, 0)` has strict duality gap (`0 < 96`). -/
theorem neg_ctrl_lp1_suboptimal_gap :
    IsPrimalFeas 3 3 lp1A lp1b (fun _ => 0) 1 ∧
    3 * dotInt 3 lp1c (fun _ => 0) < 1 * dotInt 3 lp1b lp1y := by
  refine ⟨⟨by omega, fun _ _ => by omega, ?_⟩, by decide⟩
  intro i hi; match i with | 0 | 1 | 2 => decide | n + 3 => omega

/-- NC9: Klee-Minty 3D sub-optimal vertex `x = (5, 0, 0)` violates complementary slackness with optimal dual `y*`. -/
theorem neg_ctrl_kleeminty3d_comp_slackness_violation :
    IsPrimalFeas 3 3 km3A km3b (fun j => if j = 0 then 5 else 0) 1 ∧
    dotInt 3 km3c (fun j => if j = 0 then 5 else 0) < dotInt 3 km3b km3y := by
  refine ⟨⟨by omega, ?_, ?_⟩, by decide⟩
  · intro j hj; match j with | 0 | 1 | 2 => decide | n + 3 => omega
  · intro i hi; match i with | 0 | 1 | 2 => decide | n + 3 => omega

/-- NC10: Farkas invalid negative multiplier `y = (-1, 0, 0)` gives `b^T y = -10 < 0` on FEASIBLE LP1. -/
theorem neg_ctrl_farkas_negative_y_fails :
    dotInt 3 lp1b (fun i => if i = 0 then -1 else 0) < 0 ∧
    (∃ x dx, IsPrimalFeas 3 3 lp1A lp1b x dx) := by
  exact ⟨by decide, ⟨lp1x, 2, cert_lp1_primal_feas⟩⟩

/-- NC11: Farkas non-negative `y = (0, 0, 1)` with `b^T y < 0` fails `A^T y ≥ 0` on `fk2A`. -/
theorem neg_ctrl_farkas_negative_ATy_fails :
    dotInt 3 fk2b (fun i => if i = 2 then 1 else 0) < 0 ∧
    matTVec 3 fk2A (fun i => if i = 2 then 1 else 0) 0 < 0 := by
  exact ⟨by decide, by decide⟩

/-- NC12: Farkas witness with `b^T y = 0` (not `< 0`) does NOT imply infeasibility (`x1+x2 ≤ 4, -x1-x2 ≤ -4` is feasible at `(2,2)`!). -/
def fk1TightA (i j : Nat) : Int := match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -1 | _, _ => 0
def fk1Tightb (i : Nat) : Int := match i with | 0 => 4 | 1 => -4 | _ => 0

theorem neg_ctrl_farkas_zero_bTy_not_infeasible :
    dotInt 2 fk1Tightb (fun _ => 1) = 0 ∧
    IsPrimalFeas 2 2 fk1TightA fk1Tightb (fun _ => 2) 1 := by
  refine ⟨by decide, ⟨by omega, ?_, ?_⟩⟩
  · intro j hj; match j with | 0 | 1 => decide | n + 2 => omega
  · intro i hi; match i with | 0 | 1 => decide | n + 2 => omega

/-- NC13: Biased RPS strategy `p = (2, 1, 1)/4` FAILS saddle-point guarantee for `v = 0` against Paper (`j = 1`). -/
theorem neg_ctrl_minimax_rps_biased_strategy_fails :
    ¬ IsSaddlePoint 3 3 rpsA (fun i => if i = 0 then 2 else 1) 4 (fun _ => 1) 3 0 1 := by
  intro hs
  have hcol := hs.row_guar 1 (by omega)
  simp [matTVec, sumRangeInt, rpsA] at hcol

/-- NC14: Claiming wrong minimax value `v = 2` (instead of `16/9`) on `asym3A` is IMPOSSIBLE for ANY strategies! -/
theorem neg_ctrl_minimax_asym3_wrong_value_2_fails :
    ¬ ∃ p dp q dq, IsSaddlePoint 3 3 asym3A p dp q dq 2 1 := by
  intro ⟨p, dp, q, dq, hs⟩
  have hu := minimax_value_unique cert_asym3_saddle hs
  omega

/-- NC15: On 6-node network `net6`, cut `S = {0}` has sub-optimal capacity `29 > 23`, and flow `f(4→5)=5 > 4` is invalid! -/
theorem neg_ctrl_maxflow_net6_suboptimal_cut_and_overcap :
    cutCapacity net6 (fun v => v == 0) = 29 ∧
    ¬ IsValidFlow net6 (fun e => if e = 9 then 5 else net6Flow e) := by
  refine ⟨by decide, ?_⟩
  intro hf
  have h9 := hf.cap_bound 9 (by decide)
  simp [net6] at h9

/-- NC16: Prisoner's Dilemma `(Cooperate, Cooperate)` is NOT a Nash equilibrium (unilateral Defect gives `5 > 3`). -/
theorem neg_ctrl_pd_coop_not_nash :
    ¬ IsBimatrixNash 2 2 pdA pdB (fun i => if i = 0 then 1 else 0) 1
      (fun j => if j = 0 then 1 else 0) 1 := by
  intro hn
  have hdev := hn.p1_no_dev 1 (by omega)
  simp [matVec, gamePayoff, dotInt, sumRangeInt, pdA] at hdev

/-- NC17: Battle of the Sexes uniform `(1/2, 1/2)` is NOT a Nash equilibrium (Opera gives `3/2 > 5/4`). -/
theorem neg_ctrl_bos_uniform_not_nash :
    ¬ IsBimatrixNash 2 2 bosA bosB (fun _ => 1) 2 (fun _ => 1) 2 := by
  intro hn
  have hdev := hn.p1_no_dev 0 (by omega)
  simp only [matVec, gamePayoff, dotInt, sumRangeInt, bosA] at hdev
  omega

/-- NC18: Braess's Paradox social optimum `(2000, 2000, 0)` (latency `65`) is NOT a Wardrop equilibrium WITH the shortcut! -/
theorem neg_ctrl_braess_social_optimum_not_wardrop_with_shortcut (D : Int) (hD : D > 0) :
    ¬ IsWardropAfter (2000 * D) (2000 * D) 0 D := by
  intro hw
  have h1 := hw.eq1 (by omega)
  simp only [braessLatAfter1, braessLatAfter3] at h1
  omega

end DualityFarkasSpernerLaw
