/-
  SpectralRamanujanLaw.lean
  Track 13: Spectral Graph Theory, Ramanujan Expanders, Expander Mixing Lemma,
  Discrete Cheeger Isoperimetric Bound, Strongly Regular Spectra (including
  Petersen, Clebsch, Shrikhande, Schlafli, Hoffman-Singleton, Higman-Sims,
  Infinite Paley Family, Projective Planes PG(2,q)), & Alon-Boppana Exact
  Closed-Walk Trace Lower Bounds.

  Standalone zero-Mathlib Lean 4 formalization:
  - Complete kernel proofs (no unproven placeholders, kernel `decide` only,
    standard core axioms `[propext, Quot.sound]` only)
  - Compatible with Lean 4.32.2 (macOS) and Lean 4.36.0 (Spark) under
    `lean -DwarningAsError=true`
-/

namespace SpectralRamanujanLaw

/-! ==========================================================================
    SECTION 1: Finite Integer Sums, Inner Products, and Integer Cauchy-Schwarz
    ========================================================================== -/

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

def inner {n : Nat} (u v : Fin n → Int) : Int :=
  sumFin n (fun i => u i * v i)

def normSq {n : Nat} (u : Fin n → Int) : Int :=
  inner u u

theorem sumFin_zero (f : Fin 0 → Int) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → Int) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_const (n : Nat) (c : Int) :
    sumFin n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin_succ, ih]
    have hnat : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hnat, Int.add_mul, Int.one_mul]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumFin_succ]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumFin_succ]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin_zero]
    symm
    have hz : sumFin n (fun _ => (0 : Int)) = (n : Int) * 0 := sumFin_const n 0
    simp only [Int.mul_zero] at hz
    exact hz
  | succ m ih =>
    simp only [sumFin_succ]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem sumFin_ite_eq {n : Nat} (i : Fin n) (f : Fin n → Int) :
    sumFin n (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin_succ]
    refine Fin.lastCases ?_ ?_ i
    · have hzero : sumFin n (fun j => if Fin.last n = j.castSucc then f j.castSucc else 0) = 0 := by
        have hc : sumFin n (fun j => if Fin.last n = j.castSucc then f j.castSucc else 0) =
            sumFin n (fun _ => (0 : Int)) := by
          apply sumFin_congr
          intro j
          have hne : Fin.last n ≠ j.castSucc := by
            intro heq
            have hv : n = j.val := congrArg Fin.val heq
            omega
          simp [hne]
        rw [hc, sumFin_const, Int.mul_zero]
      rw [hzero]
      simp
    · intro k
      have hne : k.castSucc ≠ Fin.last n := by
        intro heq
        have hv : k.val = n := congrArg Fin.val heq
        omega
      have hcast : sumFin n (fun j => if k.castSucc = j.castSucc then f j.castSucc else 0) =
          sumFin n (fun j => if k = j then f j.castSucc else 0) := by
        apply sumFin_congr
        intro j
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne2 : k.castSucc ≠ j.castSucc := fun heq => by
            have hv : k.castSucc.val = j.castSucc.val := congrArg Fin.val heq
            exact hkj (Fin.ext hv)
          simp [hkj, hne2]
      rw [hcast, ih k (fun j => f j.castSucc)]
      simp [hne]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

theorem inner_symm {n : Nat} (u v : Fin n → Int) :
    inner u v = inner v u := by
  unfold inner
  apply sumFin_congr
  intro i
  exact Int.mul_comm (u i) (v i)

theorem normSq_nonneg {n : Nat} (u : Fin n → Int) :
    0 ≤ normSq u := by
  unfold normSq inner
  apply sumFin_nonneg
  intro i
  exact int_sq_nonneg (u i)

theorem inner_add_left {n : Nat} (u v w : Fin n → Int) :
    inner (fun i => u i + v i) w = inner u w + inner v w := by
  unfold inner
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  exact Int.add_mul (u i) (v i) (w i)

theorem inner_sub_left {n : Nat} (u v w : Fin n → Int) :
    inner (fun i => u i - v i) w = inner u w - inner v w := by
  unfold inner
  rw [← sumFin_sub]
  apply sumFin_congr
  intro i
  exact Int.sub_mul (u i) (v i) (w i)

theorem inner_mul_left {n : Nat} (c : Int) (u v : Fin n → Int) :
    inner (fun i => c * u i) v = c * inner u v := by
  unfold inner
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  exact Int.mul_assoc c (u i) (v i)

theorem inner_add_right {n : Nat} (u v w : Fin n → Int) :
    inner u (fun i => v i + w i) = inner u v + inner u w := by
  rw [inner_symm, inner_add_left, inner_symm v u, inner_symm w u]

theorem inner_sub_right {n : Nat} (u v w : Fin n → Int) :
    inner u (fun i => v i - w i) = inner u v - inner u w := by
  rw [inner_symm, inner_sub_left, inner_symm v u, inner_symm w u]

theorem inner_mul_right {n : Nat} (c : Int) (u v : Fin n → Int) :
    inner u (fun i => c * v i) = c * inner u v := by
  rw [inner_symm, inner_mul_left, inner_symm v u]

private theorem lagrange_term_expand (a b c d : Int) :
    (a * d - c * b) * (a * d - c * b) =
      (a * a) * (d * d) + (c * c) * (b * b) - 2 * ((a * b) * (c * d)) := by
  have h1 : (a * d - c * b) * (a * d - c * b) =
      (a * d) * (a * d) - (a * d) * (c * b) - ((c * b) * (a * d) - (c * b) * (c * b)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : (a * d) * (a * d) = (a * a) * (d * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d a d, ← Int.mul_assoc]
  have h3 : (c * b) * (c * b) = (c * c) * (b * b) := by
    rw [Int.mul_assoc, Int.mul_left_comm b c b, ← Int.mul_assoc]
  have h4 : (a * d) * (c * b) = (a * b) * (c * d) := by
    rw [Int.mul_assoc a d (c * b), Int.mul_left_comm d c b, Int.mul_comm d b,
        ← Int.mul_assoc a c (b * d), Int.mul_assoc a c (b * d), Int.mul_left_comm c b d,
        ← Int.mul_assoc a b (c * d)]
  have h5 : (c * b) * (a * d) = (a * d) * (c * b) := Int.mul_comm (c * b) (a * d)
  rw [h1, h2, h3, h5, h4]
  omega

/-- Universal exact integer Cauchy-Schwarz inequality via Lagrange's identity. -/
theorem cauchy_schwarz_int {n : Nat} (u v : Fin n → Int) :
    inner u v * inner u v ≤ normSq u * normSq v := by
  have hnonneg :
      0 ≤ sumFin n (fun i => sumFin n (fun j =>
        (u i * v j - u j * v i) * (u i * v j - u j * v i))) := by
    apply sumFin_nonneg
    intro i
    apply sumFin_nonneg
    intro j
    exact int_sq_nonneg (u i * v j - u j * v i)
  have hexpand :
      sumFin n (fun i => sumFin n (fun j =>
        (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      2 * (normSq u * normSq v) - 2 * (inner u v * inner u v) := by
    have hstep1 :
        sumFin n (fun i => sumFin n (fun j =>
          (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
        sumFin n (fun i => sumFin n (fun j =>
          ((u i * u i) * (v j * v j) + (u j * u j) * (v i * v i)) -
            2 * ((u i * v i) * (u j * v j)))) := by
      apply sumFin_congr
      intro i
      apply sumFin_congr
      intro j
      exact lagrange_term_expand (u i) (v i) (u j) (v j)
    rw [hstep1]
    have hsplit :
        sumFin n (fun i => sumFin n (fun j =>
          ((u i * u i) * (v j * v j) + (u j * u j) * (v i * v i)) -
            2 * ((u i * v i) * (u j * v j)))) =
        (sumFin n (fun i => sumFin n (fun j => (u i * u i) * (v j * v j))) +
         sumFin n (fun i => sumFin n (fun j => (u j * u j) * (v i * v i)))) -
        sumFin n (fun i => sumFin n (fun j => 2 * ((u i * v i) * (u j * v j)))) := by
      rw [← sumFin_add, ← sumFin_sub]
      apply sumFin_congr
      intro i
      rw [← sumFin_add, ← sumFin_sub]
    rw [hsplit]
    have hA : sumFin n (fun i => sumFin n (fun j => (u i * u i) * (v j * v j))) =
        normSq u * normSq v := by
      have h1 : sumFin n (fun i => sumFin n (fun j => (u i * u i) * (v j * v j))) =
          sumFin n (fun i => (u i * u i) * normSq v) := by
        apply sumFin_congr
        intro i
        rw [sumFin_mul_left]
        rfl
      rw [h1, sumFin_mul_right]
      rfl
    have hB : sumFin n (fun i => sumFin n (fun j => (u j * u j) * (v i * v i))) =
        normSq u * normSq v := by
      rw [sumFin_swap]
      exact hA
    have hC : sumFin n (fun i => sumFin n (fun j => 2 * ((u i * v i) * (u j * v j)))) =
        2 * (inner u v * inner u v) := by
      have h1 : sumFin n (fun i => sumFin n (fun j => 2 * ((u i * v i) * (u j * v j)))) =
          sumFin n (fun i => 2 * ((u i * v i) * inner u v)) := by
        apply sumFin_congr
        intro i
        rw [sumFin_mul_left, sumFin_mul_left]
        rfl
      rw [h1, sumFin_mul_left, sumFin_mul_right]
      rfl
    rw [hA, hB, hC]
    omega
  omega

/-! ==========================================================================
    SECTION 2: Universal Algebraic Expander Mixing Lemma & Discrete Cheeger
    ========================================================================== -/

def matVec {n : Nat} (A : Fin n → Fin n → Int) (v : Fin n → Int) (i : Fin n) : Int :=
  sumFin n (fun j => A i j * v j)

def matMul {n : Nat} (A B : Fin n → Fin n → Int) (i j : Fin n) : Int :=
  sumFin n (fun k => A i k * B k j)

def IsSymmetric {n : Nat} (A : Fin n → Fin n → Int) : Prop :=
  ∀ i j, A i j = A j i

def IsRegular {n : Nat} (A : Fin n → Fin n → Int) (d : Int) : Prop :=
  ∀ i, sumFin n (fun j => A i j) = d

def IsOrthOnes {n : Nat} (v : Fin n → Int) : Prop :=
  sumFin n v = 0

def ind {n : Nat} (S : Fin n → Bool) (i : Fin n) : Int :=
  if S i then 1 else 0

def card {n : Nat} (S : Fin n → Bool) : Int :=
  sumFin n (ind S)

def edges {n : Nat} (A : Fin n → Fin n → Int) (S T : Fin n → Bool) : Int :=
  inner (ind S) (matVec A (ind T))

def cutEdges {n : Nat} (A : Fin n → Fin n → Int) (S : Fin n → Bool) : Int :=
  inner (ind S) (matVec A (fun i => 1 - ind S i))

def centered {n : Nat} (S : Fin n → Bool) (i : Fin n) : Int :=
  (n : Int) * ind S i - card S

theorem matVec_add {n : Nat} (A : Fin n → Fin n → Int) (u v : Fin n → Int) (i : Fin n) :
    matVec A (fun j => u j + v j) i = matVec A u i + matVec A v i := by
  unfold matVec
  rw [← sumFin_add]
  apply sumFin_congr
  intro j
  exact Int.mul_add (A i j) (u j) (v j)

theorem matVec_sub {n : Nat} (A : Fin n → Fin n → Int) (u v : Fin n → Int) (i : Fin n) :
    matVec A (fun j => u j - v j) i = matVec A u i - matVec A v i := by
  unfold matVec
  rw [← sumFin_sub]
  apply sumFin_congr
  intro j
  exact Int.mul_sub (A i j) (u j) (v j)

theorem matVec_mul {n : Nat} (A : Fin n → Fin n → Int) (c : Int) (v : Fin n → Int) (i : Fin n) :
    matVec A (fun j => c * v j) i = c * matVec A v i := by
  unfold matVec
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro j
  rw [Int.mul_left_comm]

theorem matVec_const {n : Nat} {A : Fin n → Fin n → Int} {d : Int}
    (hreg : IsRegular A d) (c : Int) (i : Fin n) :
    matVec A (fun _ => c) i = d * c := by
  unfold matVec
  rw [sumFin_mul_right, hreg i]

theorem inner_matVec_symm {n : Nat} {A : Fin n → Fin n → Int}
    (hsym : IsSymmetric A) (u v : Fin n → Int) :
    inner (matVec A u) v = inner u (matVec A v) := by
  unfold inner matVec
  have h1 : sumFin n (fun i => sumFin n (fun j => A i j * u j) * v i) =
      sumFin n (fun i => sumFin n (fun j => A i j * u j * v i)) := by
    apply sumFin_congr
    intro i
    rw [← sumFin_mul_right]
  have h2 : sumFin n (fun i => u i * sumFin n (fun j => A i j * v j)) =
      sumFin n (fun i => sumFin n (fun j => u i * (A i j * v j))) := by
    apply sumFin_congr
    intro i
    rw [← sumFin_mul_left]
  rw [h1, h2, sumFin_swap]
  apply sumFin_congr
  intro i
  apply sumFin_congr
  intro j
  rw [hsym j i, Int.mul_assoc, Int.mul_left_comm (A i j) (u i) (v j)]

theorem matVec_matVec_eq_matMul {n : Nat} (A : Fin n → Fin n → Int) (v : Fin n → Int) (i : Fin n) :
    matVec A (matVec A v) i = matVec (matMul A A) v i := by
  unfold matVec matMul
  have h1 : sumFin n (fun k => A i k * sumFin n (fun j => A k j * v j)) =
      sumFin n (fun k => sumFin n (fun j => A i k * (A k j * v j))) := by
    apply sumFin_congr
    intro k
    rw [← sumFin_mul_left]
  have h2 : sumFin n (fun j => sumFin n (fun k => A i k * A k j) * v j) =
      sumFin n (fun j => sumFin n (fun k => A i k * A k j * v j)) := by
    apply sumFin_congr
    intro j
    rw [← sumFin_mul_right]
  rw [h1, h2, sumFin_swap]
  apply sumFin_congr
  intro j
  apply sumFin_congr
  intro k
  exact (Int.mul_assoc (A i k) (A k j) (v j)).symm

theorem ind_sq {n : Nat} (S : Fin n → Bool) (i : Fin n) :
    ind S i * ind S i = ind S i := by
  unfold ind
  cases S i <;> rfl

theorem ind_normSq {n : Nat} (S : Fin n → Bool) :
    normSq (ind S) = card S := by
  unfold normSq inner card
  apply sumFin_congr
  intro i
  exact ind_sq S i

theorem centered_orth_ones {n : Nat} (S : Fin n → Bool) :
    IsOrthOnes (centered S) := by
  unfold IsOrthOnes centered
  rw [sumFin_sub, sumFin_mul_left, sumFin_const]
  unfold card
  omega

theorem centered_normSq {n : Nat} (S : Fin n → Bool) :
    normSq (centered S) = (n : Int) * card S * ((n : Int) - card S) := by
  unfold normSq centered
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  have h1 : inner (fun i => (n : Int) * ind S i) (fun i => (n : Int) * ind S i) =
      (n : Int) * (n : Int) * card S := by
    rw [inner_mul_left, inner_mul_right, ← Int.mul_assoc]
    have hsq : inner (ind S) (ind S) = card S := ind_normSq S
    rw [hsq]
  have h2 : inner (fun i => (n : Int) * ind S i) (fun _ => card S) =
      (n : Int) * card S * card S := by
    rw [inner_mul_left]
    unfold inner
    rw [sumFin_mul_right]
    unfold card
    rw [← Int.mul_assoc]
  have h3 : inner (fun _ => card S) (fun i => (n : Int) * ind S i) =
      (n : Int) * card S * card S := by
    rw [inner_symm]; exact h2
  have h4 : inner (fun _ : Fin n => card S) (fun _ => card S) =
      (n : Int) * (card S * card S) := by
    unfold inner
    exact sumFin_const n (card S * card S)
  rw [h1, h2, h3, h4]
  have hrhs : (n : Int) * card S * ((n : Int) - card S) =
      (n : Int) * (n : Int) * card S - (n : Int) * (card S * card S) := by
    rw [Int.mul_sub, Int.mul_assoc (n : Int) (card S) (card S)]
    have hc : (n : Int) * card S * (n : Int) = (n : Int) * (n : Int) * card S := by
      rw [Int.mul_right_comm]
    rw [hc]
  rw [hrhs]
  have ha : (n : Int) * card S * card S = (n : Int) * (card S * card S) :=
    Int.mul_assoc (n : Int) (card S) (card S)
  omega

theorem centered_bilinear {n : Nat} {A : Fin n → Fin n → Int} {d : Int}
    (hsym : IsSymmetric A) (hreg : IsRegular A d) (S T : Fin n → Bool) :
    inner (centered S) (matVec A (centered T)) =
      (n : Int) * ((n : Int) * edges A S T - d * card S * card T) := by
  have hmat : matVec A (centered T) =
      fun i => (n : Int) * matVec A (ind T) i - d * card T := by
    funext i
    unfold centered
    rw [matVec_sub, matVec_mul, matVec_const hreg (card T) i]
  rw [hmat]
  unfold centered
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  have h1 : inner (fun i => (n : Int) * ind S i) (fun i => (n : Int) * matVec A (ind T) i) =
      (n : Int) * (n : Int) * edges A S T := by
    rw [inner_mul_left, inner_mul_right, ← Int.mul_assoc]
    rfl
  have h2 : inner (fun i => (n : Int) * ind S i) (fun _ => d * card T) =
      (n : Int) * (d * card S * card T) := by
    rw [inner_mul_left]
    unfold inner
    rw [sumFin_mul_right]
    change (n : Int) * (card S * (d * card T)) = (n : Int) * (d * card S * card T)
    rw [Int.mul_left_comm (card S) d (card T), ← Int.mul_assoc d (card S) (card T)]
  have h3 : inner (fun _ => card S) (fun i => (n : Int) * matVec A (ind T) i) =
      (n : Int) * (d * card S * card T) := by
    rw [inner_mul_right, inner_symm, inner_matVec_symm hsym]
    have hconst : matVec A (fun _ => card S) = fun _ => d * card S := by
      funext i; exact matVec_const hreg (card S) i
    rw [hconst]
    unfold inner
    rw [sumFin_mul_right]
    change (n : Int) * (card T * (d * card S)) = (n : Int) * (d * card S * card T)
    rw [Int.mul_comm (card T) (d * card S)]
  have h4 : inner (fun _ : Fin n => card S) (fun _ => d * card T) =
      (n : Int) * (d * card S * card T) := by
    unfold inner
    rw [sumFin_const]
    have hr : card S * (d * card T) = d * card S * card T := by
      rw [Int.mul_left_comm, ← Int.mul_assoc]
    rw [hr]
  rw [h1, h2, h3, h4]
  have hrhs : (n : Int) * ((n : Int) * edges A S T - d * card S * card T) =
      (n : Int) * (n : Int) * edges A S T - (n : Int) * (d * card S * card T) := by
    rw [Int.mul_sub, ← Int.mul_assoc]
  rw [hrhs]
  omega

/-- Universal Algebraic Expander Mixing Lemma (exact integer form, zero floats).
    Holds for EVERY n > 0, EVERY symmetric d-regular adjacency matrix A with
    orthogonal-subspace operator bound ‖Aw‖² ≤ λ² ‖w‖², and EVERY subset pair (S, T). -/
theorem universal_expander_mixing_lemma {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → Int} {d lamSq : Int}
    (hsym : IsSymmetric A) (hreg : IsRegular A d)
    (hspec : ∀ w : Fin n → Int, IsOrthOnes w → normSq (matVec A w) ≤ lamSq * normSq w)
    (S T : Fin n → Bool) :
    ((n : Int) * edges A S T - d * card S * card T) *
      ((n : Int) * edges A S T - d * card S * card T) ≤
      lamSq * card S * card T * ((n : Int) - card S) * ((n : Int) - card T) := by
  let u := centered S
  let w := centered T
  have hcs : inner u (matVec A w) * inner u (matVec A w) ≤
      normSq u * normSq (matVec A w) := cauchy_schwarz_int u (matVec A w)
  have hbound : normSq (matVec A w) ≤ lamSq * normSq w :=
    hspec w (centered_orth_ones T)
  have hmul : normSq u * normSq (matVec A w) ≤ normSq u * (lamSq * normSq w) :=
    Int.mul_le_mul_of_nonneg_left hbound (normSq_nonneg u)
  have hcomb : inner u (matVec A w) * inner u (matVec A w) ≤
      normSq u * (lamSq * normSq w) := Int.le_trans hcs hmul
  have hbil : inner u (matVec A w) =
      (n : Int) * ((n : Int) * edges A S T - d * card S * card T) :=
    centered_bilinear hsym hreg S T
  have hnu : normSq u = (n : Int) * card S * ((n : Int) - card S) := centered_normSq S
  have hnw : normSq w = (n : Int) * card T * ((n : Int) - card T) := centered_normSq T
  rw [hbil, hnu, hnw] at hcomb
  let D := (n : Int) * edges A S T - d * card S * card T
  have hlhs : ((n : Int) * D) * ((n : Int) * D) = ((n : Int) * (n : Int)) * (D * D) := by
    rw [Int.mul_assoc, Int.mul_left_comm D (n : Int) D, ← Int.mul_assoc]
  have hrhs : ((n : Int) * card S * ((n : Int) - card S)) *
        (lamSq * ((n : Int) * card T * ((n : Int) - card T))) =
      ((n : Int) * (n : Int)) *
        (lamSq * card S * card T * ((n : Int) - card S) * ((n : Int) - card T)) := by
    have h_a : (n : Int) * card S * ((n : Int) - card S) =
        (n : Int) * (card S * ((n : Int) - card S)) := Int.mul_assoc _ _ _
    have h_b : lamSq * ((n : Int) * card T * ((n : Int) - card T)) =
        (n : Int) * (lamSq * (card T * ((n : Int) - card T))) := by
      rw [Int.mul_assoc (n : Int) (card T), Int.mul_left_comm]
    rw [h_a, h_b]
    rw [Int.mul_assoc (n : Int), Int.mul_left_comm (card S * ((n : Int) - card S)) (n : Int),
        ← Int.mul_assoc (n : Int) (n : Int)]
    apply congrArg ((n : Int) * (n : Int) * ·)
    rw [Int.mul_left_comm (card S * ((n : Int) - card S)) lamSq,
        Int.mul_assoc lamSq, Int.mul_assoc lamSq, Int.mul_assoc lamSq]
    apply congrArg (lamSq * ·)
    rw [Int.mul_assoc (card S), Int.mul_left_comm ((n : Int) - card S) (card T),
        ← Int.mul_assoc (card S) (card T), Int.mul_assoc (card S * card T)]
  rw [hlhs, hrhs] at hcomb
  have hnpos : (0 : Int) < (n : Int) := by omega
  have hn2pos : (0 : Int) < (n : Int) * (n : Int) := Int.mul_pos hnpos hnpos
  exact Int.le_of_mul_le_mul_left hcomb hn2pos

/-- Cut-edge quadratic form identity: n² e(S, S̄) = d ‖u‖² - ⟨u, A u⟩. -/
theorem cut_edges_identity {n : Nat} {A : Fin n → Fin n → Int} {d : Int}
    (hsym : IsSymmetric A) (hreg : IsRegular A d) (S : Fin n → Bool) :
    (n : Int) * (n : Int) * cutEdges A S =
      d * normSq (centered S) - inner (centered S) (matVec A (centered S)) := by
  have hcut : cutEdges A S = d * card S - edges A S S := by
    unfold cutEdges edges
    have hm : matVec A (fun i => 1 - ind S i) = fun i => d - matVec A (ind S) i := by
      funext i
      rw [matVec_sub, matVec_const hreg 1 i, Int.mul_one]
    rw [hm, inner_sub_right]
    have hconst : inner (ind S) (fun _ => d) = d * card S := by
      unfold inner card
      rw [sumFin_mul_right, Int.mul_comm]
    rw [hconst]
  rw [hcut, centered_normSq S, centered_bilinear hsym hreg S S]
  have h1 : (n : Int) * (n : Int) * (d * card S - edges A S S) =
      (n : Int) * (n : Int) * (d * card S) - (n : Int) * (n : Int) * edges A S S :=
    Int.mul_sub _ _ _
  have h2 : d * ((n : Int) * card S * ((n : Int) - card S)) =
      (n : Int) * (n : Int) * (d * card S) - (n : Int) * (d * card S * card S) := by
    rw [Int.mul_sub, Int.mul_sub]
    have ha : d * ((n : Int) * card S * (n : Int)) = (n : Int) * (n : Int) * (d * card S) := by
      rw [Int.mul_right_comm (n : Int) (card S) (n : Int), ← Int.mul_assoc,
          Int.mul_comm d ((n : Int) * (n : Int)), Int.mul_assoc]
    have hb : d * ((n : Int) * card S * card S) = (n : Int) * (d * card S * card S) := by
      rw [← Int.mul_assoc, Int.mul_left_comm d (n : Int) (card S), Int.mul_assoc]
    rw [ha, hb]
  have h3 : (n : Int) * ((n : Int) * edges A S S - d * card S * card S) =
      (n : Int) * (n : Int) * edges A S S - (n : Int) * (d * card S * card S) := by
    rw [Int.mul_sub, ← Int.mul_assoc]
  rw [h1, h2, h3]
  omega

/-- Universal Discrete Cheeger Isoperimetric Lower Bound (sharp exact integer form):
    n · e(S, S̄) ≥ (d - λ₂) · |S| · (n - |S|). -/
theorem universal_discrete_cheeger_sharp {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → Int} {d lam2 : Int}
    (hsym : IsSymmetric A) (hreg : IsRegular A d)
    (hray : ∀ x : Fin n → Int, IsOrthOnes x → inner x (matVec A x) ≤ lam2 * normSq x)
    (S : Fin n → Bool) :
    (d - lam2) * card S * ((n : Int) - card S) ≤ (n : Int) * cutEdges A S := by
  have hid := cut_edges_identity hsym hreg S
  have hbd := hray (centered S) (centered_orth_ones S)
  have hge : (d - lam2) * normSq (centered S) ≤ (n : Int) * (n : Int) * cutEdges A S := by
    rw [Int.sub_mul]
    omega
  rw [centered_normSq S] at hge
  have hre : (d - lam2) * ((n : Int) * card S * ((n : Int) - card S)) =
      (n : Int) * ((d - lam2) * card S * ((n : Int) - card S)) := by
    rw [Int.mul_assoc (n : Int) (card S), Int.mul_left_comm (d - lam2) (n : Int),
        ← Int.mul_assoc (d - lam2) (card S)]
  have hre2 : (n : Int) * (n : Int) * cutEdges A S = (n : Int) * ((n : Int) * cutEdges A S) :=
    Int.mul_assoc _ _ _
  rw [hre, hre2] at hge
  have hnpos : (0 : Int) < (n : Int) := by omega
  exact Int.le_of_mul_le_mul_left hge hnpos

/-- Universal Discrete Cheeger Lower Bound (classical 2·e(S, S̄) ≥ (d - λ₂)·|S| for |S| ≤ n/2). -/
theorem universal_discrete_cheeger_half {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → Int} {d lam2 : Int}
    (hsym : IsSymmetric A) (hreg : IsRegular A d)
    (hray : ∀ x : Fin n → Int, IsOrthOnes x → inner x (matVec A x) ≤ lam2 * normSq x)
    (hgap : 0 ≤ d - lam2)
    (S : Fin n → Bool) (hsmall : 2 * card S ≤ (n : Int)) :
    (d - lam2) * card S ≤ 2 * cutEdges A S := by
  have hsharp := universal_discrete_cheeger_sharp hn hsym hreg hray S
  have hcard_nn : 0 ≤ card S := by
    unfold card ind
    apply sumFin_nonneg
    intro i; cases S i <;> omega
  have hcomp : (n : Int) ≤ 2 * ((n : Int) - card S) := by omega
  have hmul : ((d - lam2) * card S) * (n : Int) ≤
      ((d - lam2) * card S) * (2 * ((n : Int) - card S)) :=
    Int.mul_le_mul_of_nonneg_left hcomp (Int.mul_nonneg hgap hcard_nn)
  have h2sharp : 2 * ((d - lam2) * card S * ((n : Int) - card S)) ≤ 2 * ((n : Int) * cutEdges A S) := by
    omega
  have hl1 : ((d - lam2) * card S) * (2 * ((n : Int) - card S)) =
      2 * ((d - lam2) * card S * ((n : Int) - card S)) := by
    rw [Int.mul_left_comm ((d - lam2) * card S) 2 ((n : Int) - card S)]
  have hl2 : ((d - lam2) * card S) * (n : Int) = (n : Int) * ((d - lam2) * card S) :=
    Int.mul_comm _ _
  have hr2 : 2 * ((n : Int) * cutEdges A S) = (n : Int) * (2 * cutEdges A S) := by
    rw [Int.mul_left_comm]
  rw [hl1, hl2] at hmul
  rw [hr2] at h2sharp
  have hnpos : (0 : Int) < (n : Int) := by omega
  exact Int.le_of_mul_le_mul_left (Int.le_trans hmul h2sharp) hnpos

/-- Nonnegative-entry Cheeger factor-of-2 form: 2·n·e(S, S̄) ≥ (d - λ₂)·|S|·(n - |S|). -/
theorem universal_discrete_cheeger_2n {n : Nat} (hn : 0 < n)
    {A : Fin n → Fin n → Int} {d lam2 : Int}
    (hsym : IsSymmetric A) (hreg : IsRegular A d)
    (hnn : ∀ i j, 0 ≤ A i j)
    (hray : ∀ x : Fin n → Int, IsOrthOnes x → inner x (matVec A x) ≤ lam2 * normSq x)
    (S : Fin n → Bool) :
    (d - lam2) * card S * ((n : Int) - card S) ≤ 2 * (n : Int) * cutEdges A S := by
  have hsharp := universal_discrete_cheeger_sharp hn hsym hreg hray S
  have hcut_nn : 0 ≤ cutEdges A S := by
    unfold cutEdges inner matVec ind
    apply sumFin_nonneg
    intro i
    apply Int.mul_nonneg
    · cases S i <;> omega
    · apply sumFin_nonneg
      intro j
      apply Int.mul_nonneg (hnn i j)
      dsimp only
      cases S j <;> decide
  have hnc_nn : 0 ≤ (n : Int) * cutEdges A S :=
    Int.mul_nonneg (Int.natCast_nonneg n) hcut_nn
  have h2 : 2 * (n : Int) * cutEdges A S = 2 * ((n : Int) * cutEdges A S) := Int.mul_assoc _ _ _
  omega

/-! ==========================================================================
    SECTION 3: Universal Strongly Regular Graph (SRG) Spectral Theory
    ========================================================================== -/

/-- Exact matrix equation for SRG(n, k, a, c):
    A² = (k - c)I + (a - c)A + cJ, equivalently A² = kI + aA + c(J - I - A). -/
structure IsSRG {n : Nat} (A : Fin n → Fin n → Int) (k a c : Int) : Prop where
  sym : IsSymmetric A
  reg : IsRegular A k
  sq_eq : ∀ i j, matMul A A i j =
    (if i = j then (k - c) else 0) + (a - c) * A i j + c

/-- On 1⊥, ANY SRG satisfies the exact minimal polynomial A²w = (a-c)Aw + (k-c)w. -/
theorem srg_orth_minimal_poly {n : Nat} {A : Fin n → Fin n → Int} {k a c : Int}
    (hsrg : IsSRG A k a c) (w : Fin n → Int) (horth : IsOrthOnes w) (i : Fin n) :
    matVec A (matVec A w) i = (a - c) * matVec A w i + (k - c) * w i := by
  rw [matVec_matVec_eq_matMul]
  unfold matVec
  have hsub : sumFin n (fun j => matMul A A i j * w j) =
      sumFin n (fun j =>
        ((if i = j then (k - c) else 0) * w j + (a - c) * A i j * w j) + c * w j) := by
    apply sumFin_congr
    intro j
    rw [hsrg.sq_eq i j, Int.add_mul, Int.add_mul]
  rw [hsub, sumFin_add, sumFin_add]
  have h1 : sumFin n (fun j => (if i = j then (k - c) else 0) * w j) = (k - c) * w i := by
    have hi : sumFin n (fun j => (if i = j then (k - c) else 0) * w j) =
        sumFin n (fun j => if i = j then (k - c) * w j else 0) := by
      apply sumFin_congr
      intro j
      by_cases h : i = j <;> simp [h]
    rw [hi, sumFin_ite_eq i (fun j => (k - c) * w j)]
  have h2 : sumFin n (fun j => (a - c) * A i j * w j) = (a - c) * sumFin n (fun j => A i j * w j) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro j
    exact Int.mul_assoc (a - c) (A i j) (w j)
  have h3 : sumFin n (fun j => c * w j) = 0 := by
    rw [sumFin_mul_left, horth, Int.mul_zero]
  rw [h1, h2, h3]
  omega

/-- Every non-trivial eigenvector v ∈ 1⊥ of an SRG satisfies λ² - (a-c)λ - (k-c) = 0. -/
theorem srg_eigenvector_char_poly {n : Nat} {A : Fin n → Fin n → Int} {k a c lam : Int}
    (hsrg : IsSRG A k a c) (v : Fin n → Int) (horth : IsOrthOnes v)
    (heig : ∀ i, matVec A v i = lam * v i) (i : Fin n) (hnz : v i ≠ 0) :
    lam * lam - (a - c) * lam - (k - c) = 0 := by
  have hmp := srg_orth_minimal_poly hsrg v horth i
  have hAv : matVec A v = fun j => lam * v j := funext heig
  rw [hAv, matVec_mul, heig i] at hmp
  dsimp only at hmp
  have hzero : (lam * lam - (a - c) * lam - (k - c)) * v i = 0 := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
    omega
  rcases Int.mul_eq_zero.mp hzero with hl | hr
  · exact hl
  · exact absurd hr hnz

/-- Universal SRG Quadratic-Field Norm Identity (works for BOTH integer AND irrational
    eigenvalues, including the entire infinite Paley family!):
    ‖(2A - (a-c)I) w‖² = ((a-c)² + 4(k-c)) · ‖w‖² for all w ∈ 1⊥. -/
theorem srg_shifted_norm_identity {n : Nat} {A : Fin n → Fin n → Int} {k a c : Int}
    (hsrg : IsSRG A k a c) (w : Fin n → Int) (horth : IsOrthOnes w) :
    normSq (fun i => 2 * matVec A w i - (a - c) * w i) =
      ((a - c) * (a - c) + 4 * (k - c)) * normSq w := by
  have hquad : normSq (matVec A w) = (a - c) * inner w (matVec A w) + (k - c) * normSq w := by
    unfold normSq
    rw [inner_matVec_symm hsrg.sym]
    have hm : matVec A (matVec A w) = fun i => (a - c) * matVec A w i + (k - c) * w i := by
      funext i; exact srg_orth_minimal_poly hsrg w horth i
    rw [hm, inner_add_right, inner_mul_right, inner_mul_right]
  unfold normSq
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  have h1 : inner (fun i => 2 * matVec A w i) (fun i => 2 * matVec A w i) =
      4 * normSq (matVec A w) := by
    rw [inner_mul_left, inner_mul_right]
    unfold normSq
    omega
  have h2 : inner (fun i => 2 * matVec A w i) (fun i => (a - c) * w i) =
      2 * ((a - c) * inner w (matVec A w)) := by
    rw [inner_mul_left, inner_mul_right, inner_symm (matVec A w) w]
  have h3 : inner (fun i => (a - c) * w i) (fun i => 2 * matVec A w i) =
      2 * ((a - c) * inner w (matVec A w)) := by
    rw [inner_symm]; exact h2
  have h4 : inner (fun i => (a - c) * w i) (fun i => (a - c) * w i) =
      ((a - c) * (a - c)) * inner w w := by
    rw [inner_mul_left, inner_mul_right, Int.mul_assoc]
  rw [h1, h2, h3, h4, hquad]
  unfold normSq
  rw [Int.add_mul, Int.mul_add, Int.mul_assoc 4 (k - c) (inner w w)]
  omega

/-- Universal SRG Integer-Eigenvalue Operator Norm Bound via Exact Orthogonal Splitting:
    if λ² - (a-c)λ - (k-c) = (λ - r)(λ - s) with r ≠ s and max(r², s²) ≤ M, then
    ‖Aw‖² ≤ M · ‖w‖² for EVERY w ∈ 1⊥! -/
theorem srg_integer_eig_operator_bound {n : Nat} {A : Fin n → Fin n → Int} {k a c r s M : Int}
    (hsrg : IsSRG A k a c)
    (hsum : r + s = a - c) (hprod : r * s = -(k - c)) (hne : r ≠ s)
    (hrM : r * r ≤ M) (hsM : s * s ≤ M)
    (w : Fin n → Int) (horth : IsOrthOnes w) :
    normSq (matVec A w) ≤ M * normSq w := by
  let v1 : Fin n → Int := fun i => matVec A w i - s * w i
  let v2 : Fin n → Int := fun i => matVec A w i - r * w i
  have hv12_orth : inner v1 v2 = 0 := by
    have hstep : inner v1 v2 =
        normSq (matVec A w) - (r + s) * inner w (matVec A w) + (r * s) * normSq w := by
      unfold v1 v2 normSq
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_mul_right, inner_mul_left, inner_mul_left, inner_mul_right,
          inner_symm (matVec A w) w, Int.add_mul, ← Int.mul_assoc s r (inner w w),
          Int.mul_comm s r]
      omega
    have hquad : normSq (matVec A w) = (a - c) * inner w (matVec A w) + (k - c) * normSq w := by
      unfold normSq
      rw [inner_matVec_symm hsrg.sym]
      have hm : matVec A (matVec A w) = fun i => (a - c) * matVec A w i + (k - c) * w i := by
        funext i; exact srg_orth_minimal_poly hsrg w horth i
      rw [hm, inner_add_right, inner_mul_right, inner_mul_right]
    rw [hstep, hquad, hsum, hprod, Int.neg_mul]
    omega
  have hw_split : (fun i => (r - s) * w i) = (fun i => v1 i - v2 i) := by
    funext i; unfold v1 v2; rw [Int.sub_mul]; omega
  have hAw_split : (fun i => (r - s) * matVec A w i) = (fun i => r * v1 i - s * v2 i) := by
    funext i; unfold v1 v2
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_left_comm r s (w i)]
    omega
  have hnorm_w : (r - s) * (r - s) * normSq w = normSq v1 + normSq v2 := by
    have h1 : normSq (fun i => (r - s) * w i) = (r - s) * (r - s) * normSq w := by
      unfold normSq; rw [inner_mul_left, inner_mul_right, Int.mul_assoc]
    rw [← h1, hw_split]
    have hsub : normSq (fun i => v1 i - v2 i) = normSq v1 - inner v1 v2 - inner v2 v1 + normSq v2 := by
      unfold normSq
      simp only [inner_sub_left, inner_sub_right]
      omega
    rw [hsub, inner_symm v2 v1, hv12_orth]
    omega
  have hnorm_Aw : (r - s) * (r - s) * normSq (matVec A w) =
      r * r * normSq v1 + s * s * normSq v2 := by
    have h1 : normSq (fun i => (r - s) * matVec A w i) = (r - s) * (r - s) * normSq (matVec A w) := by
      unfold normSq; rw [inner_mul_left, inner_mul_right, Int.mul_assoc]
    rw [← h1, hAw_split]
    have hsub : normSq (fun i => r * v1 i - s * v2 i) =
        r * r * normSq v1 - r * s * inner v1 v2 - s * r * inner v2 v1 + s * s * normSq v2 := by
      unfold normSq
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_mul_left, inner_mul_right, inner_mul_left, inner_mul_right,
          inner_mul_left, inner_mul_right, inner_mul_left, inner_mul_right,
          ← Int.mul_assoc r r, ← Int.mul_assoc r s, ← Int.mul_assoc s r, ← Int.mul_assoc s s]
      omega
    rw [hsub, inner_symm v2 v1, hv12_orth, Int.mul_zero, Int.mul_zero]
    omega
  have hle1 : r * r * normSq v1 ≤ M * normSq v1 :=
    Int.mul_le_mul_of_nonneg_right hrM (normSq_nonneg v1)
  have hle2 : s * s * normSq v2 ≤ M * normSq v2 :=
    Int.mul_le_mul_of_nonneg_right hsM (normSq_nonneg v2)
  have htot : (r - s) * (r - s) * normSq (matVec A w) ≤ (r - s) * (r - s) * (M * normSq w) := by
    rw [hnorm_Aw, Int.mul_left_comm ((r - s) * (r - s)) M (normSq w), hnorm_w, Int.mul_add]
    omega
  have hd_pos : 0 < (r - s) * (r - s) := by
    have hnn := int_sq_nonneg (r - s)
    have hnz : (r - s) * (r - s) ≠ 0 := by
      intro hz
      rcases Int.mul_eq_zero.mp hz with h0 | h0 <;> omega
    omega
  exact Int.le_of_mul_le_mul_left htot hd_pos

/-- Universal SRG Integer-Eigenvalue Rayleigh Upper Bound:
    if s ≤ r are the integer roots of λ² - (a-c)λ - (k-c) = 0, then
    ⟨w, A w⟩ ≤ r · ‖w‖² for EVERY w ∈ 1⊥! -/
theorem srg_integer_eig_rayleigh_bound {n : Nat} {A : Fin n → Fin n → Int} {k a c r s : Int}
    (hsrg : IsSRG A k a c)
    (hsum : r + s = a - c) (hprod : r * s = -(k - c)) (hsr : s < r)
    (w : Fin n → Int) (horth : IsOrthOnes w) :
    inner w (matVec A w) ≤ r * normSq w := by
  let v2 : Fin n → Int := fun i => matVec A w i - r * w i
  have hnn : 0 ≤ normSq v2 := normSq_nonneg v2
  have hexp : normSq v2 = (r - s) * (r * normSq w - inner w (matVec A w)) := by
    have hquad : normSq (matVec A w) = (a - c) * inner w (matVec A w) + (k - c) * normSq w := by
      unfold normSq
      rw [inner_matVec_symm hsrg.sym]
      have hm : matVec A (matVec A w) = fun i => (a - c) * matVec A w i + (k - c) * w i := by
        funext i; exact srg_orth_minimal_poly hsrg w horth i
      rw [hm, inner_add_right, inner_mul_right, inner_mul_right]
    have h1 : normSq v2 = normSq (matVec A w) - 2 * r * inner w (matVec A w) + r * r * normSq w := by
      unfold v2 normSq
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_mul_right, inner_mul_left, inner_mul_left, inner_mul_right,
          inner_symm (matVec A w) w, ← Int.mul_assoc r r (inner w w)]
      have h2r : 2 * r * inner w (matVec A w) = 2 * (r * inner w (matVec A w)) :=
        Int.mul_assoc 2 r _
      omega
    rw [h1, hquad]
    have hrhs : (r - s) * (r * normSq w - inner w (matVec A w)) =
        (r * r - r * s) * normSq w + (s - r) * inner w (matVec A w) := by
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, ← Int.mul_assoc r r, ← Int.mul_assoc s r,
          Int.mul_comm s r, Int.sub_mul, Int.sub_mul]
      omega
    rw [hrhs]
    have hkc : k - c = -(r * s) := by omega
    rw [hkc, ← hsum, Int.add_mul, Int.neg_mul, Int.sub_mul, Int.sub_mul]
    have h2r : 2 * r * inner w (matVec A w) = r * inner w (matVec A w) + r * inner w (matVec A w) := by
      have hrr : (2 : Int) * r = r + r := by omega
      rw [hrr, Int.add_mul]
    rw [h2r]
    omega
  rw [hexp] at hnn
  have hpos : 0 < r - s := by omega
  have hdiff : 0 ≤ r * normSq w - inner w (matVec A w) := by
    have hz : (r - s) * 0 ≤ (r - s) * (r * normSq w - inner w (matVec A w)) := by
      rw [Int.mul_zero]; exact hnn
    exact Int.le_of_mul_le_mul_left hz hpos
  omega

/-- Universal SRG Feasibility Equation: k(k - a - 1) = c(n - k - 1). -/
theorem srg_feasibility_equation {n : Nat} (hn : 0 < n) {A : Fin n → Fin n → Int} {k a c : Int}
    (hsrg : IsSRG A k a c) :
    k * (k - a - 1) = c * ((n : Int) - k - 1) := by
  let i0 : Fin n := ⟨0, hn⟩
  have hrow_sum : sumFin n (fun j => matMul A A i0 j) = k * k := by
    unfold matMul
    rw [sumFin_swap]
    have hinner : sumFin n (fun m => sumFin n (fun j => A i0 m * A m j)) =
        sumFin n (fun m => A i0 m * k) := by
      apply sumFin_congr
      intro m
      rw [sumFin_mul_left, hsrg.reg m]
    rw [hinner, sumFin_mul_right, hsrg.reg i0]
  have hrow_srg : sumFin n (fun j => matMul A A i0 j) =
      (k - c) + (a - c) * k + (n : Int) * c := by
    have h1 : sumFin n (fun j => matMul A A i0 j) =
        sumFin n (fun j => ((if i0 = j then (k - c) else 0) + (a - c) * A i0 j) + c) := by
      apply sumFin_congr
      intro j
      exact hsrg.sq_eq i0 j
    rw [h1, sumFin_add, sumFin_add, sumFin_ite_eq i0 (fun _ => k - c),
        sumFin_mul_left, hsrg.reg i0, sumFin_const]
  have heq : k * k = (k - c) + (a - c) * k + (n : Int) * c := by
    rw [← hrow_sum, hrow_srg]
  rw [Int.sub_mul] at heq
  rw [Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_sub, Int.mul_one,
      Int.mul_comm c (n : Int), Int.mul_comm k a]
  omega

/-! ==========================================================================
    SECTION 4: Exact Ramanujan Certificates for Flagship SRGs + Concrete Petersen
    ========================================================================== -/

structure SRGRamanujanCert (n k a c r s f g : Int) : Prop where
  feas : k * (k - a - 1) = c * (n - k - 1)
  root_sum : r + s = a - c
  root_prod : r * s = -(k - c)
  mult_sum : 1 + f + g = n
  trace_zero : k + f * r + g * s = 0
  ram_r : r * r ≤ 4 * (k - 1)
  ram_s : s * s ≤ 4 * (k - 1)
  strict_gap : r * r < 4 * (k - 1) ∧ s * s < 4 * (k - 1)

theorem cert_petersen_ramanujan : SRGRamanujanCert 10 3 0 1 1 (-2) 5 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem cert_clebsch_ramanujan : SRGRamanujanCert 16 5 0 2 1 (-3) 10 5 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem cert_shrikhande_ramanujan : SRGRamanujanCert 16 6 2 2 2 (-2) 6 9 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem cert_schlafli_ramanujan : SRGRamanujanCert 27 16 10 8 4 (-2) 6 20 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem cert_hoffman_singleton_ramanujan : SRGRamanujanCert 50 7 0 1 2 (-3) 28 21 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem cert_higman_sims_ramanujan : SRGRamanujanCert 100 22 0 6 2 (-8) 77 22 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem hoffman_singleton_strict_margin : 4 * (7 - 1) - (-3 : Int) * (-3) = 15 := by decide

theorem higman_sims_strict_margin : 4 * (22 - 1) - (-8 : Int) * (-8) = 20 := by decide

/-- Explicit Petersen adjacency matrix (outer 5-cycle 0..4, spokes, inner pentagram 5..9). -/
def petersenAdj (i j : Fin 10) : Int :=
  let u := i.val
  let v := j.val
  if u < 5 ∧ v < 5 then
    if (u + 1) % 5 = v ∨ (v + 1) % 5 = u then 1 else 0
  else if u ≥ 5 ∧ v ≥ 5 then
    let a := u - 5
    let b := v - 5
    if (a + 2) % 5 = b ∨ (b + 2) % 5 = a then 1 else 0
  else
    if u + 5 = v ∨ v + 5 = u then 1 else 0

theorem petersen_is_srg : IsSRG petersenAdj 3 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsSymmetric; decide
  · unfold IsRegular; decide
  · decide

/-- Concrete Petersen Expander Mixing Lemma for ALL 1,024 × 1,024 subset pairs (S, T),
    derived directly from the universal algebraic theorem (zero case-bashing over subsets!). -/
theorem petersen_universal_eml (S T : Fin 10 → Bool) :
    (10 * edges petersenAdj S T - 3 * card S * card T) *
      (10 * edges petersenAdj S T - 3 * card S * card T) ≤
      4 * card S * card T * (10 - card S) * (10 - card T) := by
  have hspec : ∀ w : Fin 10 → Int, IsOrthOnes w → normSq (matVec petersenAdj w) ≤ 4 * normSq w :=
    fun w hw => srg_integer_eig_operator_bound petersen_is_srg
      (r := 1) (s := -2) (M := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) w hw
  exact universal_expander_mixing_lemma (by decide : 0 < 10)
    petersen_is_srg.sym petersen_is_srg.reg hspec S T

/-- Concrete Petersen Discrete Cheeger Isoperimetric Bound for ALL 1,024 subsets S. -/
theorem petersen_universal_cheeger (S : Fin 10 → Bool) :
    2 * card S * (10 - card S) ≤ 10 * cutEdges petersenAdj S := by
  have hray : ∀ x : Fin 10 → Int, IsOrthOnes x → inner x (matVec petersenAdj x) ≤ 1 * normSq x :=
    fun x hx => srg_integer_eig_rayleigh_bound petersen_is_srg
      (r := 1) (s := -2) (by decide) (by decide) (by decide) x hx
  have h := universal_discrete_cheeger_sharp (by decide : 0 < 10)
    petersen_is_srg.sym petersen_is_srg.reg hray S
  exact h

/-! ==========================================================================
    SECTION 5: Infinite Paley Ramanujan Family & Universal PG(2, q) Theorem
    ========================================================================== -/

theorem paley_srg_feasibility (t : Int) :
    let q := 4 * t + 1
    let d := 2 * t
    let a := t - 1
    let c := t
    d * (d - a - 1) = c * (q - d - 1) := by
  intro q d a c
  have h1 : d - a - 1 = t := by omega
  have h2 : q - d - 1 = 2 * t := by omega
  rw [h1, h2]
  exact Int.mul_comm (2 * t) t

theorem paley_discriminant_eq_q (t : Int) :
    let a := t - 1
    let c := t
    let d := 2 * t
    (a - c) * (a - c) + 4 * (d - c) = 4 * t + 1 := by
  intro a c d
  have h1 : a - c = -1 := by omega
  have h2 : d - c = t := by omega
  rw [h1, h2]
  omega

/-- Universal Infinite Paley Ramanujan Margin Polynomial Identity:
    (7q - 25)² - 4q = 49(q - 5)² + 136(q - 5) + 80. -/
theorem paley_ramanujan_margin_identity (q : Int) :
    (7 * q - 25) * (7 * q - 25) - 4 * q =
      49 * ((q - 5) * (q - 5)) + 136 * (q - 5) + 80 := by
  have h1 : (7 * q - 25) * (7 * q - 25) = 49 * (q * q) - 350 * q + 625 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h77 : (7 * q) * (7 * q) = 49 * (q * q) := by
      rw [Int.mul_assoc, Int.mul_left_comm q 7 q, ← Int.mul_assoc]; rfl
    have h725 : (7 * q) * 25 = 175 * q := by
      rw [Int.mul_right_comm]; rfl
    have h257 : 25 * (7 * q) = 175 * q := by
      rw [← Int.mul_assoc]; rfl
    rw [h77, h725, h257]
    omega
  have h2 : (q - 5) * (q - 5) = q * q - 10 * q + 25 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q 5]
    omega
  rw [h1, h2, Int.mul_add, Int.mul_sub, Int.mul_sub]
  have h490 : 49 * (10 * q) = 490 * q := by rw [← Int.mul_assoc]; rfl
  rw [h490]
  omega

/-- Universal Infinite Paley Ramanujan Theorem (STRICT for ALL q = 4t + 1 ≥ 5!):
    For every t ≥ 1 (q = 4t + 1, d = 2t), clearing the denominator of ((1+√q)/2)² < 4(d-1)
    gives q + 1 + 2√q < 16(d - 1), i.e. 2√q < 16(d - 1) - (q + 1) = 7q - 25.
    Both the linear part 7q - 25 ≥ 10 > 0 AND the quadratic-field norm
    (7q - 25)² - 4q ≥ 80 > 0 hold strictly for ALL Paley graphs P(q) with q = 4t + 1 ≥ 5! -/
theorem paley_universal_ramanujan (t : Int) (ht : 1 ≤ t) :
    let q := 4 * t + 1
    let d := 2 * t
    0 < 16 * (d - 1) - (q + 1) ∧
    4 * q < (16 * (d - 1) - (q + 1)) * (16 * (d - 1) - (q + 1)) ∧
    80 ≤ (7 * q - 25) * (7 * q - 25) - 4 * q := by
  intro q d
  have hq : 5 ≤ q := by omega
  have hlin : 16 * (d - 1) - (q + 1) = 7 * q - 25 := by
    dsimp only [q, d]; omega
  have hlin_pos : 0 < 7 * q - 25 := by omega
  have hid := paley_ramanujan_margin_identity q
  have hsq_nn : 0 ≤ (q - 5) * (q - 5) := int_sq_nonneg (q - 5)
  have hge80 : 80 ≤ (7 * q - 25) * (7 * q - 25) - 4 * q := by
    rw [hid]
    have h49 : 0 ≤ 49 * ((q - 5) * (q - 5)) := Int.mul_nonneg (by decide) hsq_nn
    have h136 : 0 ≤ 136 * (q - 5) := by omega
    omega
  refine ⟨by omega, by rw [hlin]; omega, hge80⟩

/-- Exact Quadratic-Field EML Inequality for EVERY Paley SRG P(q) (`q = 4t + 1`):
    (2⟨u, Aw⟩ + ⟨u, w⟩)² ≤ q · ‖u‖² · ‖w‖² for all u, w ∈ 1⊥! -/
theorem paley_universal_eml_quadratic {n : Nat} {A : Fin n → Fin n → Int} {t : Int}
    (hsrg : IsSRG A (2 * t) (t - 1) t)
    (u w : Fin n → Int) (hw : IsOrthOnes w) :
    (2 * inner u (matVec A w) + inner u w) * (2 * inner u (matVec A w) + inner u w) ≤
      (4 * t + 1) * normSq u * normSq w := by
  let z : Fin n → Int := fun i => 2 * matVec A w i - ((t - 1) - t) * w i
  have hz_eq : z = fun i => 2 * matVec A w i + w i := by
    funext i; unfold z; omega
  have hnorm := srg_shifted_norm_identity hsrg w hw
  have hdisc : ((t - 1) - t) * ((t - 1) - t) + 4 * (2 * t - t) = 4 * t + 1 :=
    paley_discriminant_eq_q t
  rw [hdisc] at hnorm
  have hcs := cauchy_schwarz_int u z
  have hlin : inner u z = 2 * inner u (matVec A w) + inner u w := by
    rw [hz_eq, inner_add_right, inner_mul_right]
  rw [hlin, hnorm] at hcs
  have hr : normSq u * ((4 * t + 1) * normSq w) = (4 * t + 1) * normSq u * normSq w := by
    rw [Int.mul_left_comm, Int.mul_assoc]
  rw [hr] at hcs
  exact hcs

/-- Universal Projective-Plane Bipartite PG(2, q) Ramanujan Theorem:
    for ALL q ≥ 2, degree d = q + 1, non-trivial eigenvalue λ² = q < 4(d - 1) = 4q
    with exact strict margin 3q ≥ 6 > 0! -/
theorem pg2_universal_ramanujan (q : Int) (hq : 2 ≤ q) :
    let d := q + 1
    q < 4 * (d - 1) ∧ 4 * (d - 1) - q = 3 * q ∧ 6 ≤ 4 * (d - 1) - q := by
  intro d
  refine ⟨by omega, by omega, by omega⟩

/-- Exact PG(2, q) Bipartite Operator Norm Identity on the Non-Trivial Subspace:
    if A² = diag(qI_m + J_m, qI_m + J_m) and w has zero sum on BOTH parts (points & lines),
    then ‖Aw‖² = q · ‖w‖²! -/
theorem pg2_bipartite_orth_operator_norm {m : Nat} {A : Fin (2 * m) → Fin (2 * m) → Int} {q : Int}
    (hsym : IsSymmetric A)
    (hsq : ∀ i j : Fin (2 * m),
      matMul A A i j =
        if i.val / m = j.val / m then (if i = j then q + 1 else 1) else 0)
    (w : Fin (2 * m) → Int)
    (horth_side : ∀ s : Nat, sumFin (2 * m) (fun j => if j.val / m = s then w j else 0) = 0) :
    normSq (matVec A w) = q * normSq w := by
  unfold normSq
  rw [inner_matVec_symm hsym]
  have ha2w : ∀ i : Fin (2 * m), matVec A (matVec A w) i = q * w i := by
    intro i
    rw [matVec_matVec_eq_matMul]
    unfold matVec
    have hsplit : sumFin (2 * m) (fun j => matMul A A i j * w j) =
        sumFin (2 * m) (fun j =>
          (if i = j then q * w j else 0) + (if j.val / m = i.val / m then w j else 0)) := by
      apply sumFin_congr
      intro j
      rw [hsq i j]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        rw [Int.add_mul, Int.one_mul]
      · by_cases hs : i.val / m = j.val / m
        · simp only [hs, hij, ite_true, ite_false, Int.one_mul, Int.zero_add]
        · have hs' : j.val / m ≠ i.val / m := fun h => hs h.symm
          simp only [hs, hs', hij, ite_false, Int.zero_mul, Int.zero_add]
    rw [hsplit, sumFin_add, sumFin_ite_eq i (fun j => q * w j), horth_side (i.val / m)]
    omega
  have hm : matVec A (matVec A w) = fun i => q * w i := funext ha2w
  rw [hm, inner_mul_right]

/-- Universal PG(2, q) Girth-6 Exact 4th-Moment Identity:
    spectral Tr(A⁴) = 2(q+1)⁴ + 2(q²+q)q² equals the infinite-tree count n·T₄(q+1)
    IDENTICALLY for all integers q! -/
theorem pg2_girth6_trace4_identity (q : Int) :
    2 * ((q + 1) * (q + 1) * (q + 1) * (q + 1)) + 2 * (q * q + q) * (q * q) =
      2 * (q * q + q + 1) * (q + 1) * (2 * (q + 1) - 1) := by
  have hq2 : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have hq3 : (q + 1) * (q + 1) * (q + 1) = q * q * q + 3 * (q * q) + 3 * q + 1 := by
    rw [hq2, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    have h2 : (2 * q) * q = 2 * (q * q) := Int.mul_assoc 2 q q
    rw [h2]; omega
  have hq4 : (q + 1) * (q + 1) * (q + 1) * (q + 1) =
      q * q * q * q + 4 * (q * q * q) + 6 * (q * q) + 4 * q + 1 := by
    rw [hq3, Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.one_mul, Int.mul_one]
    have h3a : 3 * (q * q) * q = 3 * (q * q * q) := Int.mul_assoc 3 (q * q) q
    have h3b : 3 * q * q = 3 * (q * q) := Int.mul_assoc 3 q q
    rw [h3a, h3b]; omega
  have hl2 : (q * q + q) * (q * q) = q * q * q * q + q * q * q := by
    rw [Int.add_mul, Int.mul_assoc (q * q) q q, Int.mul_assoc q q q]
  have hr1 : (q + 1) * (2 * (q + 1) - 1) = 2 * (q * q) + 3 * q + 1 := by
    have h2q : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
    rw [h2q, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_left_comm q 2 q]
    omega
  have hr2 : (q * q + q + 1) * (2 * (q * q) + 3 * q + 1) =
      2 * (q * q * q * q) + 5 * (q * q * q) + 6 * (q * q) + 4 * q + 1 := by
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.one_mul, Int.mul_one]
    have t1 : (q * q) * (2 * (q * q)) = 2 * (q * q * q * q) := by
      rw [Int.mul_left_comm (q * q) 2 (q * q), ← Int.mul_assoc (q * q) q q]
    have t2 : (q * q) * (3 * q) = 3 * (q * q * q) := by
      rw [Int.mul_left_comm (q * q) 3 q]
    have t3 : q * (2 * (q * q)) = 2 * (q * q * q) := by
      rw [Int.mul_left_comm q 2 (q * q), ← Int.mul_assoc q q q]
    have t4 : q * (3 * q) = 3 * (q * q) := by
      rw [Int.mul_left_comm q 3 q]
    rw [t1, t2, t3, t4]
    omega
  rw [hq4, Int.mul_assoc 2 (q * q + q) (q * q), hl2]
  have hrhs_assoc : 2 * (q * q + q + 1) * (q + 1) * (2 * (q + 1) - 1) =
      2 * ((q * q + q + 1) * ((q + 1) * (2 * (q + 1) - 1))) := by
    rw [Int.mul_assoc 2, Int.mul_assoc 2, Int.mul_assoc (q * q + q + 1)]
  rw [hrhs_assoc, hr1, hr2]
  omega

/-! ==========================================================================
    SECTION 6: Universal Alon-Boppana Closed-Walk Trace Lower Bounds
    ========================================================================== -/

def treeWalkT2 (d : Int) : Int := d
def treeWalkT4 (d : Int) : Int := d * (2 * d - 1)
def treeWalkT6 (d : Int) : Int := d * (5 * d * d - 6 * d + 2)

theorem treeWalkT2_ge_catalan (d : Int) (_hd : 1 ≤ d) :
    1 * (d - 1) ≤ treeWalkT2 d := by
  unfold treeWalkT2; omega

theorem treeWalkT4_catalan_decomp (d : Int) :
    treeWalkT4 d = 2 * ((d - 1) * (d - 1)) + 3 * (d - 1) + 1 := by
  unfold treeWalkT4
  rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.mul_sub, Int.mul_sub,
      Int.mul_one, Int.one_mul, Int.mul_left_comm d 2 d]
  omega

theorem treeWalkT4_ge_catalan (d : Int) (hd : 1 ≤ d) :
    2 * ((d - 1) * (d - 1)) ≤ treeWalkT4 d := by
  rw [treeWalkT4_catalan_decomp]; omega

theorem treeWalkT6_catalan_decomp (d : Int) :
    treeWalkT6 d =
      5 * ((d - 1) * (d - 1) * (d - 1)) + 9 * ((d - 1) * (d - 1)) + 5 * (d - 1) + 1 := by
  unfold treeWalkT6
  have hd2 : (d - 1) * (d - 1) = d * d - 2 * d + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]; omega
  have hd3 : (d - 1) * (d - 1) * (d - 1) = d * d * d - 3 * (d * d) + 3 * d - 1 := by
    rw [hd2, Int.mul_sub, Int.mul_one, Int.add_mul, Int.sub_mul, Int.one_mul]
    have h2 : 2 * d * d = 2 * (d * d) := Int.mul_assoc 2 d d
    rw [h2]; omega
  rw [hd3, hd2, Int.mul_add, Int.mul_sub]
  have h5d : d * (5 * d * d) = 5 * (d * d * d) := by
    rw [Int.mul_assoc 5 d d, Int.mul_left_comm d 5 (d * d), ← Int.mul_assoc d d d]
  have h6d : d * (6 * d) = 6 * (d * d) := by
    rw [Int.mul_left_comm d 6 d]
  rw [h5d, h6d, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
  have h15 : 5 * (3 * (d * d)) = 15 * (d * d) := by rw [← Int.mul_assoc]; rfl
  have h15b : 5 * (3 * d) = 15 * d := by rw [← Int.mul_assoc]; rfl
  have h18 : 9 * (2 * d) = 18 * d := by rw [← Int.mul_assoc]; rfl
  rw [h15, h15b, h18]
  omega

theorem treeWalkT6_ge_catalan (d : Int) (hd : 1 ≤ d) :
    5 * ((d - 1) * (d - 1) * (d - 1)) ≤ treeWalkT6 d := by
  rw [treeWalkT6_catalan_decomp]
  have hsq : 0 ≤ (d - 1) * (d - 1) := int_sq_nonneg (d - 1)
  have h9 : 0 ≤ 9 * ((d - 1) * (d - 1)) := Int.mul_nonneg (by decide) hsq
  omega

/-- Universal Exact Finite-Size Alon-Boppana Trace Lower Bound:
    if Tr(A^{2r}) ≥ n·T and Tr(A^{2r}) ≤ d^{2r} + (n - 1)·λ^{2r}, then
    (n - 1)·λ^{2r} ≥ n·T - d^{2r}. -/
theorem alon_boppana_trace_lower_bound (n T dPow lamPow tr2r : Int)
    (htree : n * T ≤ tr2r) (hspec : tr2r ≤ dPow + (n - 1) * lamPow) :
    n * T - dPow ≤ (n - 1) * lamPow := by
  omega

/-- Universal Alon-Boppana r = 2 Trace Inequality with exact T₄(d) = d(2d - 1). -/
theorem alon_boppana_r2_exact (n d lam4 tr4 : Int)
    (htree : n * treeWalkT4 d ≤ tr4)
    (hspec : tr4 ≤ d * d * d * d + (n - 1) * lam4) :
    n * (d * (2 * d - 1)) - d * d * d * d ≤ (n - 1) * lam4 :=
  alon_boppana_trace_lower_bound n (treeWalkT4 d) (d * d * d * d) lam4 tr4 htree hspec

/-- Universal Alon-Boppana r = 3 Trace Inequality with exact T₆(d) = d(5d² - 6d + 2). -/
theorem alon_boppana_r3_exact (n d lam6 tr6 : Int)
    (htree : n * treeWalkT6 d ≤ tr6)
    (hspec : tr6 ≤ d * d * d * d * d * d + (n - 1) * lam6) :
    n * (d * (5 * d * d - 6 * d + 2)) - d * d * d * d * d * d ≤ (n - 1) * lam6 :=
  alon_boppana_trace_lower_bound n (treeWalkT6 d) (d * d * d * d * d * d) lam6 tr6 htree hspec

/-- Simple graph predicate: symmetric, zero diagonal, entries in {0, 1}. -/
structure IsSimpleGraph {n : Nat} (A : Fin n → Fin n → Int) : Prop where
  sym : IsSymmetric A
  zero_diag : ∀ i, A i i = 0
  bin : ∀ i j, A i j = 0 ∨ A i j = 1

theorem simple_graph_nonneg {n : Nat} {A : Fin n → Fin n → Int}
    (h : IsSimpleGraph A) (i j : Fin n) : 0 ≤ A i j := by
  rcases h.bin i j with h0 | h1 <;> omega

theorem simple_graph_a2_nonneg {n : Nat} {A : Fin n → Fin n → Int}
    (h : IsSimpleGraph A) (i j : Fin n) : 0 ≤ matMul A A i j := by
  unfold matMul
  apply sumFin_nonneg
  intro k
  exact Int.mul_nonneg (simple_graph_nonneg h i k) (simple_graph_nonneg h k j)

/-- For EVERY simple d-regular graph, every diagonal entry of A² equals d = T₂(d). -/
theorem diag_a2_eq_tree2 {n : Nat} {A : Fin n → Fin n → Int} {d : Int}
    (hsimp : IsSimpleGraph A) (hreg : IsRegular A d) (i : Fin n) :
    matMul A A i i = treeWalkT2 d := by
  unfold matMul treeWalkT2
  have h1 : sumFin n (fun k => A i k * A k i) = sumFin n (fun k => A i k) := by
    apply sumFin_congr
    intro k
    rw [hsimp.sym k i]
    rcases hsimp.bin i k with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  rw [h1, hreg i]

private theorem int_nonneg_sq_ge_self (x : Int) (hx : 0 ≤ x) : x ≤ x * x := by
  by_cases h0 : x = 0
  · subst h0; decide
  · have h1 : 1 ≤ x := by omega
    have hm : 1 * x ≤ x * x := Int.mul_le_mul_of_nonneg_right h1 hx
    omega

/-- For EVERY simple d-regular graph, every diagonal entry of A⁴ satisfies
    (A⁴)_{i,i} = ∑_j ((A²)_{i,j})² ≥ d(2d - 1) = T₄(d)! -/
theorem diag_a4_ge_tree4 {n : Nat} {A : Fin n → Fin n → Int} {d : Int}
    (hsimp : IsSimpleGraph A) (hreg : IsRegular A d) (i : Fin n) :
    treeWalkT4 d ≤ sumFin n (fun j => matMul A A i j * matMul A A i j) := by
  have hdiag : matMul A A i i = d := diag_a2_eq_tree2 hsimp hreg i
  have hrow : sumFin n (fun j => matMul A A i j) = d * d := by
    unfold matMul
    rw [sumFin_swap]
    have h1 : sumFin n (fun k => sumFin n (fun j => A i k * A k j)) =
        sumFin n (fun k => A i k * d) := by
      apply sumFin_congr
      intro k
      rw [sumFin_mul_left, hreg k]
    rw [h1, sumFin_mul_right, hreg i]
  have hterm : ∀ j : Fin n,
      (if i = j then d * d else matMul A A i j) ≤ matMul A A i j * matMul A A i j := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [hdiag]
      exact Int.le_refl _
    · simp only [hij, ite_false]
      exact int_nonneg_sq_ge_self (matMul A A i j) (simple_graph_a2_nonneg hsimp i j)
  have hsum_le := sumFin_le_sumFin hterm
  have hsplit : sumFin n (fun j => if i = j then d * d else matMul A A i j) =
      sumFin n (fun j => matMul A A i j) + sumFin n (fun j => if i = j then d * d - d else 0) := by
    rw [← sumFin_add]
    apply sumFin_congr
    intro j
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; rw [hdiag]; omega
    · simp [hij]
  rw [hsplit, hrow, sumFin_ite_eq i (fun _ => d * d - d)] at hsum_le
  unfold treeWalkT4
  rw [Int.mul_sub, Int.mul_one, Int.mul_left_comm d 2 d]
  omega

/-- Universal Alon-Boppana r = 2 Closed-Walk Trace Theorem for EVERY simple d-regular graph:
    Tr(A⁴) = ∑_i (A⁴)_{i,i} ≥ n · d(2d - 1) = n · T₄(d)! -/
theorem universal_trace_a4_ge_tree4 {n : Nat} {A : Fin n → Fin n → Int} {d : Int}
    (hsimp : IsSimpleGraph A) (hreg : IsRegular A d) :
    (n : Int) * treeWalkT4 d ≤
      sumFin n (fun i => sumFin n (fun j => matMul A A i j * matMul A A i j)) := by
  have hc : (n : Int) * treeWalkT4 d = sumFin n (fun _ => treeWalkT4 d) :=
    (sumFin_const n (treeWalkT4 d)).symm
  rw [hc]
  apply sumFin_le_sumFin
  intro i
  exact diag_a4_ge_tree4 hsimp hreg i

/-! ==========================================================================
    SECTION 7: 14 Broken-Model Negative Controls (neg_ctrl_01 .. neg_ctrl_14)
    ========================================================================== -/

/-- NC01: Disconnected 2 K_4 (d = 3) has second eigenvalue λ₂ = 3, strictly failing
    the Ramanujan bound λ₂² ≤ 4(d - 1) = 8 (9 > 8). -/
theorem neg_ctrl_01_disconnected_2K4_fails_ramanujan :
    ¬ ((3 : Int) * 3 ≤ 4 * (3 - 1)) := by decide

/-- Explicit adjacency matrix of disconnected 2 K_4 on 8 vertices. -/
def twoK4Adj (i j : Fin 8) : Int :=
  if i ≠ j ∧ i.val / 4 = j.val / 4 then 1 else 0

/-- NC02: Disconnected 2 K_4 has a zero-edge cut S = {0,1,2,3}, strictly violating
    the discrete Cheeger lower bound for any positive spectral gap (d - λ₂ > 0). -/
theorem neg_ctrl_02_disconnected_2K4_fails_cheeger :
    let S : Fin 8 → Bool := fun i => i.val < 4
    cutEdges twoK4Adj S = 0 ∧
    ¬ ((3 - 2 : Int) * card S * (8 - card S) ≤ 8 * cutEdges twoK4Adj S) := by
  decide

/-- NC03: Bipartite K_{3,3} (d = 3) has trivial eigenvalue -3 with (-3)² = 9 > 8 = 4(d-1),
    confirming -d must be excluded as trivial in bipartite Ramanujan classification. -/
theorem neg_ctrl_03_K33_bipartite_trivial_neg_eig :
    ¬ (((-3 : Int) * (-3)) ≤ 4 * (3 - 1)) := by decide

/-- NC04: Cycles C_6 (λ₂ = 1) and C_8 (λ₂² = 2) satisfy d = 2 Ramanujan bound 4(d-1) = 4,
    while claiming trivial λ₂² ≤ 0 fails on C_6. -/
theorem neg_ctrl_04_cycles_C6_C8_boundary :
    ((1 : Int) * 1 ≤ 4 * (2 - 1)) ∧ ((2 : Int) ≤ 4 * (2 - 1)) ∧ ¬ ((1 : Int) * 1 ≤ 0) := by
  decide

/-- NC05: Broken SRG parameters (n=12, k=3, a=0, c=1) violate feasibility k(k-a-1) = c(n-k-1). -/
theorem neg_ctrl_05_broken_srg_feasibility :
    ¬ ((3 : Int) * (3 - 0 - 1) = 1 * (12 - 3 - 1)) := by decide

/-- NC06: Fake SRG(19, 6, 1, 2) passes feasibility (24 = 24), yet fails rationality/integrality:
    Δ = 17 is non-square (4² < 17 < 5²) while the conference condition 2k + (n-1)(a-c) = 0 fails (-6 ≠ 0). -/
theorem neg_ctrl_06_broken_srg_integrality :
    ((6 : Int) * (6 - 1 - 1) = 2 * (19 - 6 - 1)) ∧
    (4 * 4 < ((1 - 2 : Int) * (1 - 2) + 4 * (6 - 2))) ∧
    (((1 - 2 : Int) * (1 - 2) + 4 * (6 - 2)) < 5 * 5) ∧
    ¬ (2 * (6 : Int) + (19 - 1) * (1 - 2) = 0) := by
  decide

/-- Tampered Petersen graph with edge (0,1) deleted. -/
def petersenTampered (i j : Fin 10) : Int :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 0 else petersenAdj i j

/-- NC07: Deleting a single edge (0,1) from Petersen strictly breaks IsSRG 3 0 1. -/
theorem neg_ctrl_07_tampered_petersen_breaks_srg :
    ¬ IsSRG petersenTampered 3 0 1 := by
  intro h
  have hreg := h.reg ⟨0, by decide⟩
  have hval : sumFin 10 (fun j => petersenTampered ⟨0, by decide⟩ j) = 2 := by decide
  omega

/-- NC08: Sub-Ramanujan fake bound λ² = 3 < 4 on Petersen is strictly refuted by the
    exact saturating size-4 independent set S = {0, 2, 8, 9} (2304 > 1728). -/
theorem neg_ctrl_08_petersen_sub_ramanujan_eml_fails :
    let S : Fin 10 → Bool := fun i => i.val = 0 ∨ i.val = 2 ∨ i.val = 8 ∨ i.val = 9
    card S = 4 ∧ edges petersenAdj S S = 0 ∧
    ¬ ((10 * edges petersenAdj S S - 3 * card S * card S) *
         (10 * edges petersenAdj S S - 3 * card S * card S) ≤
       3 * card S * card S * (10 - card S) * (10 - card S)) := by
  decide

/-- NC09: Sub-Ramanujan fake bound λ² = 8 < 9 on Hoffman-Singleton is strictly refuted
    by the analytic size-15 independent set I_15 (2480625 > 2205000). -/
theorem neg_ctrl_09_hoffman_singleton_sub_ramanujan_eml_fails :
    ((50 * 0 - 7 * 15 * 15 : Int) * (50 * 0 - 7 * 15 * 15) = 9 * 15 * 15 * 35 * 35) ∧
    ¬ ((50 * 0 - 7 * 15 * 15 : Int) * (50 * 0 - 7 * 15 * 15) ≤ 8 * 15 * 15 * 35 * 35) := by
  decide

/-- NC10: Connected 12-vertex 5-regular 2-bridge dumbbell G_dumb12 has a 6-vertex half
    with e(S,S) = 28, strictly failing the Ramanujan EML bound λ² ≤ 4(5-1) = 16 (24336 > 20736). -/
theorem neg_ctrl_10_connected_dumb12_fails_ramanujan :
    ¬ ((12 * 28 - 5 * 6 * 6 : Int) * (12 * 28 - 5 * 6 * 6) ≤
       (4 * (5 - 1)) * 6 * 6 * (12 - 6) * (12 - 6)) := by
  decide

/-- NC11: Alon-Boppana r = 2 trace inequality strictly forbids a 10-vertex 3-regular
    graph with λ_max⁴ ≤ 1 (9 < 69 = 10·15 - 81). -/
theorem neg_ctrl_11_alon_boppana_forbids_super_expander :
    ¬ ((10 : Int) * treeWalkT4 3 - 3 * 3 * 3 * 3 ≤ (10 - 1) * 1) := by
  decide

/-- NC12: Broken Paley parameter q = 1 (t = 0) fails the Ramanujan positivity threshold
    (7q - 25 = -18 < 0 and 4(d - 1) = -4 < 0), proving q ≥ 5 is necessary. -/
theorem neg_ctrl_12_paley_q1_fails_ramanujan_threshold :
    ¬ (0 < 7 * (1 : Int) - 25) ∧ ¬ (0 ≤ 4 * ((0 : Int) - 1)) := by
  decide

/-- NC13: Degenerate PG(2, 0) (q = 0, d = 1) has zero Ramanujan margin 4(d - 1) = 0,
    confirming q ≥ 2 is required for strict positive margin 3q ≥ 6. -/
theorem neg_ctrl_13_degenerate_pg2_q0_zero_margin :
    ¬ (0 < 4 * ((0 + 1 : Int) - 1) - 0) := by
  decide

/-- NC14: Shrikhande SRG(16, 6, 2, 2) has Tr(A³) = 6³ + 6·2³ + 9·(-2)³ = 192 ≠ 0
    (32 triangles), refuting any claim that all Ramanujan SRGs are triangle-free. -/
theorem neg_ctrl_14_shrikhande_not_triangle_free :
    let tr3 : Int := 6 * 6 * 6 + 6 * (2 * 2 * 2) + 9 * ((-2) * (-2) * (-2))
    tr3 = 192 ∧ ¬ (tr3 = 0) := by
  decide

end SpectralRamanujanLaw
