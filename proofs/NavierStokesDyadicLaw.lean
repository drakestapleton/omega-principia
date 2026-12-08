/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  experiments/navier_stokes_dyadic_regularity/NavierStokesDyadicLaw.lean

  Discovery Track 5: 3D Navier-Stokes & Dyadic Shell-Model Exact Regularity / Blowup Thresholds
  Standalone Zero-Mathlib Lean 4 Formalization (0 sorry, 0 native_decide, standard core axioms only)

  HONEST SCOPE STATEMENT:
  The full 3D physical-space unforced incompressible Navier-Stokes Clay Millennium Problem
  (Clay A/B) remains OPEN. All machine-checked theorems in this file govern the canonical
  Katz-Pavlovic (2005) / Friedlander-Pavlovic (2004) / Cheskidov (2008) dyadic shell-cascade
  models:
      u_dot_j = d_j * u_{j-1}^2 - d_{j+1} * u_j * u_{j+1} - nu * k_j * u_j
  with d_j = lambda^(alpha * j) and k_j = lambda^(2 * theta * j).
-/

namespace NavierStokesDyadicLaw

/-- Explicit machine-readable scope marker: full 3D physical-space unforced Navier-Stokes
    (Clay Millennium Problem A/B) remains OPEN; this file formalizes dyadic shell models. -/
def clayMillennium3DPhysicalNSStatus : String :=
  "OPEN_IN_PHYSICAL_R3_UNFORCED_CLAY_AB__FORMALIZED_FOR_KATZ_PAVLOVIC_CHESKIDOV_DYADIC_SHELL_MODELS"

/-! ==========================================================================
    PART 0: Elementary Integer Sums, Powers, and Polynomial Inequalities
    ========================================================================== -/

/-- Exact finite sum `∑_{j=0}^{n-1} f j`. -/
def sumN (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumN f n + f n

theorem sumN_zero (f : Nat → Int) : sumN f 0 = 0 := rfl

theorem sumN_succ (f : Nat → Int) (n : Nat) : sumN f (n + 1) = sumN f n + f n := rfl

theorem sumN_add (f g : Nat → Int) (n : Nat) :
    sumN (fun j => f j + g j) n = sumN f n + sumN g n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumN_succ, sumN_succ, sumN_succ, ih]; omega

theorem sumN_sub (f g : Nat → Int) (n : Nat) :
    sumN (fun j => f j - g j) n = sumN f n - sumN g n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumN_succ, sumN_succ, sumN_succ, ih]; omega

theorem sumN_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumN (fun j => c * f j) n = c * sumN f n := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => rw [sumN_succ, sumN_succ, ih, Int.mul_add]

theorem sumN_nonneg (f : Nat → Int) (n : Nat) (h : ∀ j, j < n → 0 ≤ f j) :
    0 ≤ sumN f n := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    rw [sumN_succ]
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumN_le_sumN (f g : Nat → Int) (n : Nat) (h : ∀ j, j < n → f j ≤ g j) :
    sumN f n ≤ sumN g n := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    rw [sumN_succ, sumN_succ]
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumN_lt_sumN (f g : Nat → Int) (n : Nat)
    (hle : ∀ j, j < n → f j ≤ g j)
    (hlt : ∃ j, j < n ∧ f j < g j) :
    sumN f n < sumN g n := by
  induction n with
  | zero =>
    rcases hlt with ⟨j, hj, _⟩
    omega
  | succ k ih =>
    rw [sumN_succ, sumN_succ]
    rcases hlt with ⟨j, hj, hltj⟩
    by_cases hjk : j = k
    · have h1 := sumN_le_sumN f g k (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      rw [hjk] at hltj
      omega
    · have hjk_lt : j < k := by omega
      have h1 := ih (fun i hi => hle i (Nat.lt_succ_of_lt hi)) ⟨j, hjk_lt, hltj⟩
      have h2 := hle k (Nat.lt_succ_self k)
      omega

theorem sumN_single_le (f : Nat → Int) (n idx : Nat) (hidx : idx < n)
    (hnn : ∀ j, j < n → 0 ≤ f j) :
    f idx ≤ sumN f n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [sumN_succ]
    by_cases h : idx = k
    · have h1 := sumN_nonneg f k (fun j hj => hnn j (Nat.lt_succ_of_lt hj))
      rw [h]
      omega
    · have hlt : idx < k := by omega
      have h1 := ih hlt (fun j hj => hnn j (Nat.lt_succ_of_lt hj))
      have h2 := hnn k (Nat.lt_succ_self k)
      omega

theorem sumN_shift_eq (f : Nat → Int) (n : Nat) :
    f 0 + sumN (fun j => f (j + 1)) n = sumN f (n + 1) := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    rw [sumN_succ (fun j => f (j + 1)) k, sumN_succ f (k + 1)]
    omega

theorem sumN_shift_le (f : Nat → Int) (n : Nat) (hf0 : 0 ≤ f 0) :
    sumN (fun j => f (j + 1)) n ≤ sumN f (n + 1) := by
  have := sumN_shift_eq f n
  omega

theorem sumN_eq_zero_of_nonneg (f : Nat → Int) (n : Nat)
    (hnn : ∀ j, j < n → 0 ≤ f j) (hsum : sumN f n = 0) :
    ∀ j, j < n → f j = 0 := by
  intro j hj
  have h1 := hnn j hj
  have h2 := sumN_single_le f n j hj hnn
  omega

theorem sumN_exists_pos_of_pos (f : Nat → Int) (n : Nat) (hpos : 0 < sumN f n) :
    ∃ j, j < n ∧ 0 < f j := by
  induction n with
  | zero => simp [sumN] at hpos
  | succ k ih =>
    rw [sumN_succ] at hpos
    by_cases hk : 0 < f k
    · exact ⟨k, Nat.lt_succ_self k, hk⟩
    · have h1 : 0 < sumN f k := by omega
      rcases ih h1 with ⟨j, hj, hfj⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, hfj⟩

/-- Integer power `a^n`. -/
def ipow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => ipow a n * a

theorem ipow_zero (a : Int) : ipow a 0 = 1 := rfl
theorem ipow_succ (a : Int) (n : Nat) : ipow a (n + 1) = ipow a n * a := rfl

theorem ipow_add (a : Int) (m n : Nat) : ipow a (m + n) = ipow a m * ipow a n := by
  induction n with
  | zero => simp [ipow]
  | succ k ih =>
    have : m + (k + 1) = (m + k) + 1 := by omega
    rw [this, ipow_succ, ipow_succ, ih]; grind

theorem ipow_nonneg (a : Int) (ha : 0 ≤ a) (n : Nat) : 0 ≤ ipow a n := by
  induction n with
  | zero => simp [ipow]
  | succ k ih => exact Int.mul_nonneg ih ha

theorem ipow_pos (a : Int) (ha : 0 < a) (n : Nat) : 0 < ipow a n := by
  induction n with
  | zero => simp [ipow]
  | succ k ih => exact Int.mul_pos ih ha

theorem ipow_mul (a b : Int) (n : Nat) : ipow (a * b) n = ipow a n * ipow b n := by
  induction n with
  | zero => simp [ipow]
  | succ k ih => rw [ipow_succ, ipow_succ, ipow_succ, ih]; grind

theorem ipow_mono {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    ipow a n ≤ ipow b n := by
  induction n with
  | zero => simp [ipow]
  | succ k ih =>
    rw [ipow_succ, ipow_succ]
    have hb : 0 ≤ b := by omega
    have hbk : 0 ≤ ipow b k := ipow_nonneg b hb k
    have h1 : ipow a k * a ≤ ipow b k * a := Int.mul_le_mul_of_nonneg_right ih ha
    have h2 : ipow b k * a ≤ ipow b k * b := Int.mul_le_mul_of_nonneg_left hab hbk
    omega

/-- Exact telescoping geometric difference identity:
    `(b - a) * ∑_{j=0}^{r} a^j * b^(r-j) = b^(r+1) - a^(r+1)`. -/
theorem geom_ratio_sum_exact (a b : Int) (r : Nat) :
    (b - a) * sumN (fun j => ipow a j * ipow b (r - j)) (r + 1) =
      ipow b (r + 1) - ipow a (r + 1) := by
  induction r with
  | zero => simp [sumN, ipow]
  | succ t iht =>
    have hsp : sumN (fun j => ipow a j * ipow b (t + 1 - j)) (t + 2) =
        b * sumN (fun j => ipow a j * ipow b (t - j)) (t + 1) + ipow a (t + 1) := by
      rw [sumN_succ]
      have hl : ipow a (t + 1) * ipow b (t + 1 - (t + 1)) = ipow a (t + 1) := by simp [ipow]
      rw [hl]; congr 1; rw [← sumN_mul_left]
      have ht2 : ∀ s, s ≤ t + 1 →
          sumN (fun j => ipow a j * ipow b (t + 1 - j)) s =
          sumN (fun j => b * (ipow a j * ipow b (t - j))) s := by
        intro s hs
        induction s with
        | zero => rfl
        | succ u ihu =>
          rw [sumN_succ, sumN_succ, ihu (by omega)]
          congr 1
          have hsub : t + 1 - u = (t - u) + 1 := by omega
          rw [hsub, ipow_succ]; grind
      exact ht2 (t + 1) (Nat.le_refl _)
    rw [hsp]
    have hcalc : (b - a) * (b * sumN (fun j => ipow a j * ipow b (t - j)) (t + 1) + ipow a (t + 1)) =
        b * ((b - a) * sumN (fun j => ipow a j * ipow b (t - j)) (t + 1)) +
        (b - a) * ipow a (t + 1) := by grind
    rw [hcalc, iht, ipow_succ b (t + 1), ipow_succ a (t + 1)]
    grind

theorem geom_ratio_sum_bound (a b : Int) (ha : 0 ≤ a) (n : Nat) :
    (b - a) * sumN (fun j => ipow a j * ipow b (n - 1 - j)) n ≤ ipow b n := by
  cases n with
  | zero => simp [sumN, ipow]
  | succ r =>
    have hsimp : (fun j => ipow a j * ipow b (r + 1 - 1 - j)) =
        (fun j => ipow a j * ipow b (r - j)) := by
      funext j; simp
    rw [hsimp, geom_ratio_sum_exact a b r]
    have hann := ipow_nonneg a ha (r + 1)
    omega

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg h' h'
    grind

theorem am_gm_2 (a b : Int) : 2 * a * b ≤ a * a + b * b := by
  have h : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  grind

/-- Pure polynomial quadratic completion: `4 * B * (A * X - B * X^2) <= A^2`. -/
theorem quad_complete_sq (A B X : Int) :
    4 * B * (A * X - B * (X * X)) ≤ A * A := by
  have h : 0 ≤ (A - 2 * B * X) * (A - 2 * B * X) := sq_nonneg (A - 2 * B * X)
  grind

/-- Pure polynomial cubic Young inequality: `3 * x * y^2 <= x^3 + 2 * y^3` for `x, y >= 0`. -/
theorem cubic_young_int {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3 * x * (y * y) ≤ x * x * x + 2 * (y * y * y) := by
  have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
  have hlin : 0 ≤ x + 2 * y := by omega
  have hprod : 0 ≤ (x - y) * (x - y) * (x + 2 * y) := Int.mul_nonneg hsq hlin
  grind

/-- Pure polynomial cubic absorption of quadratic viscosity:
    `27 * B^2 * (A * u^2) <= 27 * B^2 * (B * u^3) + 4 * A^3` for `A, B, u >= 0`. -/
theorem cubic_visc_absorb {A B u : Int} (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u) :
    27 * (B * B) * (A * (u * u)) ≤ 27 * (B * B) * (B * (u * u * u)) + 4 * (A * A * A) := by
  have h1 : 0 ≤ (3 * B * u - 2 * A) * (3 * B * u - 2 * A) := sq_nonneg _
  have h2 : 0 ≤ 3 * B * u + A := by
    have := Int.mul_nonneg (by omega : 0 ≤ 3 * B) hu; omega
  have hp := Int.mul_nonneg h1 h2
  grind

/-- Pure polynomial 3-variable AM-GM: `27 * a * b^2 <= (a + 2*b)^3` for `a, b >= 0`. -/
theorem am_gm_3_pair {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    27 * a * (b * b) ≤ (a + 2 * b) * (a + 2 * b) * (a + 2 * b) := by
  have h1 : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  have h2 : 0 ≤ a + 8 * b := by omega
  have hp : 0 ≤ (a - b) * (a - b) * (a + 8 * b) := Int.mul_nonneg h1 h2
  grind

theorem cube_le_cancel {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a * a ≤ b * b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have h1 : b * b ≤ a * a := by
      have p1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hb
      have p2 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hlt) ha
      omega
    have h2 : b * b * b < a * a * a := by
      have p1 := Int.mul_le_mul_of_nonneg_right h1 hb
      have p2 : a * a * b < a * a * a := Int.mul_lt_mul_of_pos_left hlt (Int.mul_pos (by omega) (by omega))
      omega
    omega

theorem cube_lt_cancel {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a * a < b * b * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := by omega
    have h1 : b * b ≤ a * a := by
      have p1 := Int.mul_le_mul_of_nonneg_left hle hb
      have p2 := Int.mul_le_mul_of_nonneg_right hle ha
      omega
    have h2 : b * b * b ≤ a * a * a := by
      have p1 := Int.mul_le_mul_of_nonneg_right h1 hb
      have p2 := Int.mul_le_mul_of_nonneg_left hle (Int.mul_nonneg ha ha)
      omega
    omega

/-- Exact zero-root, zero-Mathlib finite discrete Holder (3, 3/2) inequality over `Int`:
    If `x_j, p_j, q_j >= 0` and `x_j^3 <= p_j * q_j^2` for every `j < n`, then
    `(∑ x_j)^3 <= (∑ p_j) * (∑ q_j)^2`. -/
theorem discrete_holder_3_int (x p q : Nat → Int) (n : Nat)
    (hx : ∀ j, j < n → 0 ≤ x j)
    (hp : ∀ j, j < n → 0 ≤ p j)
    (hq : ∀ j, j < n → 0 ≤ q j)
    (hdom : ∀ j, j < n → x j * x j * x j ≤ p j * (q j * q j)) :
    sumN x n * sumN x n * sumN x n ≤ sumN p n * (sumN q n * sumN q n) := by
  let X := sumN x n
  let P := sumN p n
  let Q := sumN q n
  change X * X * X ≤ P * (Q * Q)
  have hXnn : 0 ≤ X := sumN_nonneg x n hx
  have hPnn : 0 ≤ P := sumN_nonneg p n hp
  have hQnn : 0 ≤ Q := sumN_nonneg q n hq
  by_cases hX0 : X = 0
  · rw [hX0]; simp; exact Int.mul_nonneg hPnn (sq_nonneg Q)
  · have hXpos : 0 < X := by omega
    by_cases hP0 : P = 0
    · have hp0 := sumN_eq_zero_of_nonneg p n hp hP0
      have hx0 : ∀ j, j < n → x j = 0 := by
        intro j hj
        have hdj := hdom j hj
        rw [hp0 j hj] at hdj
        have hxj := hx j hj
        have hle := cube_le_cancel hxj (by omega : (0 : Int) ≤ 0) (by simpa using hdj)
        omega
      rcases sumN_exists_pos_of_pos x n hXpos with ⟨j, hj, hposj⟩
      have := hx0 j hj; omega
    · by_cases hQ0 : Q = 0
      · have hq0 := sumN_eq_zero_of_nonneg q n hq hQ0
        have hx0 : ∀ j, j < n → x j = 0 := by
          intro j hj
          have hdj := hdom j hj
          rw [hq0 j hj] at hdj
          have hxj := hx j hj
          have hle := cube_le_cancel hxj (by omega : (0 : Int) ≤ 0) (by simpa using hdj)
          omega
        rcases sumN_exists_pos_of_pos x n hXpos with ⟨j, hj, hposj⟩
        have := hx0 j hj; omega
      · have hPpos : 0 < P := by omega
        have hQpos : 0 < Q := by omega
        by_cases hgoal : X * X * X ≤ P * (Q * Q)
        · exact hgoal
        · have hcontra : P * (Q * Q) < X * X * X := by omega
          have hPPQ_pos : 0 < 27 * (P * P * Q) :=
            Int.mul_pos (by omega) (Int.mul_pos (Int.mul_pos hPpos hPpos) hQpos)
          have hXXX_pos : 0 < X * X * X := Int.mul_pos (Int.mul_pos hXpos hXpos) hXpos
          have hterm_le : ∀ j, j < n →
              3 * P * Q * x j ≤ Q * X * p j + 2 * (P * X * q j) := by
            intro j hj
            have ha : 0 ≤ Q * X * p j := Int.mul_nonneg (Int.mul_nonneg hQnn hXnn) (hp j hj)
            have hb : 0 ≤ P * X * q j := Int.mul_nonneg (Int.mul_nonneg hPnn hXnn) (hq j hj)
            have h3 := am_gm_3_pair ha hb
            have hstep1 : 27 * (Q * X * p j) * ((P * X * q j) * (P * X * q j)) =
                27 * (P * P * Q) * (X * X * X) * (p j * (q j * q j)) := by grind
            have hstep2 : 27 * (P * P * Q) * (X * X * X) * (x j * x j * x j) ≤
                27 * (P * P * Q) * (X * X * X) * (p j * (q j * q j)) :=
              Int.mul_le_mul_of_nonneg_left (hdom j hj) (Int.le_of_lt (Int.mul_pos hPPQ_pos hXXX_pos))
            have hstep3 : 27 * (P * P * Q) * (P * (Q * Q)) * (x j * x j * x j) ≤
                27 * (P * P * Q) * (X * X * X) * (x j * x j * x j) := by
              have h1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hcontra) (Int.le_of_lt hPPQ_pos)
              have hxj3 : 0 ≤ x j * x j * x j :=
                Int.mul_nonneg (Int.mul_nonneg (hx j hj) (hx j hj)) (hx j hj)
              exact Int.mul_le_mul_of_nonneg_right h1 hxj3
            have hcube_eq : (3 * P * Q * x j) * (3 * P * Q * x j) * (3 * P * Q * x j) =
                27 * (P * P * Q) * (P * (Q * Q)) * (x j * x j * x j) := by grind
            have hle_cube : (3 * P * Q * x j) * (3 * P * Q * x j) * (3 * P * Q * x j) ≤
                (Q * X * p j + 2 * (P * X * q j)) * (Q * X * p j + 2 * (P * X * q j)) *
                (Q * X * p j + 2 * (P * X * q j)) := by
              rw [hcube_eq]; rw [hstep1] at h3; omega
            have h3pqx : 0 ≤ 3 * P * Q * x j :=
              Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hPnn) hQnn) (hx j hj)
            exact cube_le_cancel h3pqx (by omega) hle_cube
          rcases sumN_exists_pos_of_pos x n hXpos with ⟨j0, hj0, hxj0_pos⟩
          have hterm_lt : 3 * P * Q * x j0 < Q * X * p j0 + 2 * (P * X * q j0) := by
            have ha : 0 ≤ Q * X * p j0 := Int.mul_nonneg (Int.mul_nonneg hQnn hXnn) (hp j0 hj0)
            have hb : 0 ≤ P * X * q j0 := Int.mul_nonneg (Int.mul_nonneg hPnn hXnn) (hq j0 hj0)
            have h3 := am_gm_3_pair ha hb
            have hstep1 : 27 * (Q * X * p j0) * ((P * X * q j0) * (P * X * q j0)) =
                27 * (P * P * Q) * (X * X * X) * (p j0 * (q j0 * q j0)) := by grind
            have hstep2 : 27 * (P * P * Q) * (X * X * X) * (x j0 * x j0 * x j0) ≤
                27 * (P * P * Q) * (X * X * X) * (p j0 * (q j0 * q j0)) :=
              Int.mul_le_mul_of_nonneg_left (hdom j0 hj0) (Int.le_of_lt (Int.mul_pos hPPQ_pos hXXX_pos))
            have hstep3 : 27 * (P * P * Q) * (P * (Q * Q)) * (x j0 * x j0 * x j0) <
                27 * (P * P * Q) * (X * X * X) * (x j0 * x j0 * x j0) := by
              have h1 := Int.mul_lt_mul_of_pos_left hcontra hPPQ_pos
              have hxj3 : 0 < x j0 * x j0 * x j0 :=
                Int.mul_pos (Int.mul_pos hxj0_pos hxj0_pos) hxj0_pos
              exact Int.mul_lt_mul_of_pos_right h1 hxj3
            have hcube_eq : (3 * P * Q * x j0) * (3 * P * Q * x j0) * (3 * P * Q * x j0) =
                27 * (P * P * Q) * (P * (Q * Q)) * (x j0 * x j0 * x j0) := by grind
            have hlt_cube : (3 * P * Q * x j0) * (3 * P * Q * x j0) * (3 * P * Q * x j0) <
                (Q * X * p j0 + 2 * (P * X * q j0)) * (Q * X * p j0 + 2 * (P * X * q j0)) *
                (Q * X * p j0 + 2 * (P * X * q j0)) := by
              rw [hcube_eq]; rw [hstep1] at h3; omega
            have h3pqx : 0 ≤ 3 * P * Q * x j0 :=
              Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hPnn) hQnn) (hx j0 hj0)
            exact cube_lt_cancel h3pqx (by omega) hlt_cube
          have hsum_lt := sumN_lt_sumN
            (fun j => 3 * P * Q * x j)
            (fun j => Q * X * p j + 2 * (P * X * q j))
            n hterm_le ⟨j0, hj0, hterm_lt⟩
          rw [sumN_mul_left (3 * P * Q) x n,
              sumN_add (fun j => Q * X * p j) (fun j => 2 * (P * X * q j)) n,
              sumN_mul_left (Q * X) p n] at hsum_lt
          have h2q : sumN (fun j => 2 * (P * X * q j)) n = 2 * (P * X * Q) := by
            rw [sumN_mul_left 2 (fun j => P * X * q j) n, sumN_mul_left (P * X) q n]
          rw [h2q] at hsum_lt
          grind

/-! ==========================================================================
    PART 1: Exact Ordered Ring Z[sqrt(2)] for Canonical lambda = 2, alpha = 5/2
    ========================================================================== -/

/-- Exact element `a + b * sqrt(2)` of the quadratic integer ring `Z[sqrt(2)]`.
    Represents `2^(5/2) = 4*sqrt(2) = ⟨0, 4⟩` with ZERO approximation or floats. -/
structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def ofInt (n : Int) : ZSqrt2 := ⟨n, 0⟩
def sqrt2 : ZSqrt2 := ⟨0, 1⟩
def fourSqrt2 : ZSqrt2 := ⟨0, 4⟩

def zadd (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def zneg (x : ZSqrt2) : ZSqrt2 := ⟨-x.a, -x.b⟩
def zsub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def zmul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Add ZSqrt2 := ⟨zadd⟩
instance : Neg ZSqrt2 := ⟨zneg⟩
instance : Sub ZSqrt2 := ⟨zsub⟩
instance : Mul ZSqrt2 := ⟨zmul⟩
instance : OfNat ZSqrt2 0 := ⟨⟨0, 0⟩⟩
instance : OfNat ZSqrt2 1 := ⟨⟨1, 0⟩⟩

@[simp] theorem zero_a : (0 : ZSqrt2).a = 0 := rfl
@[simp] theorem zero_b : (0 : ZSqrt2).b = 0 := rfl
@[simp] theorem one_a : (1 : ZSqrt2).a = 1 := rfl
@[simp] theorem one_b : (1 : ZSqrt2).b = 0 := rfl
@[simp] theorem ofInt_a (n : Int) : (ofInt n).a = n := rfl
@[simp] theorem ofInt_b (n : Int) : (ofInt n).b = 0 := rfl
@[simp] theorem fourSqrt2_a : fourSqrt2.a = 0 := rfl
@[simp] theorem fourSqrt2_b : fourSqrt2.b = 4 := rfl
@[simp] theorem add_a (x y : ZSqrt2) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : ZSqrt2) : (x + y).b = x.b + y.b := rfl
@[simp] theorem sub_a (x y : ZSqrt2) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : ZSqrt2) : (x - y).b = x.b - y.b := rfl
@[simp] theorem neg_a (x : ZSqrt2) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : ZSqrt2) : (-x).b = -x.b := rfl
@[simp] theorem mul_a (x y : ZSqrt2) : (x * y).a = x.a * y.a + 2 * x.b * y.b := rfl
@[simp] theorem mul_b (x y : ZSqrt2) : (x * y).b = x.a * y.b + x.b * y.a := rfl

def zpow (x : ZSqrt2) : Nat → ZSqrt2
  | 0 => ⟨1, 0⟩
  | n + 1 => zpow x n * x

def sumZ (f : Nat → ZSqrt2) : Nat → ZSqrt2
  | 0 => ⟨0, 0⟩
  | n + 1 => sumZ f n + f n

@[simp] theorem sumZ_zero (f : Nat → ZSqrt2) : sumZ f 0 = 0 := rfl
@[simp] theorem sumZ_succ (f : Nat → ZSqrt2) (n : Nat) : sumZ f (n + 1) = sumZ f n + f n := rfl
@[simp] theorem zpow_zero (x : ZSqrt2) : zpow x 0 = 1 := rfl
@[simp] theorem zpow_succ (x : ZSqrt2) (n : Nat) : zpow x (n + 1) = zpow x n * x := rfl

/-- Exact order predicate `0 <= a + b * sqrt(2)`. -/
def Nonneg (x : ZSqrt2) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b) ∨
  (0 ≤ x.a ∧ x.b < 0 ∧ 2 * (x.b * x.b) ≤ x.a * x.a) ∨
  (x.a < 0 ∧ 0 ≤ x.b ∧ x.a * x.a ≤ 2 * (x.b * x.b))

theorem ext_z {x y : ZSqrt2} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp at ha hb; simp [ha, hb]

theorem mul_comm (x y : ZSqrt2) : x * y = y * x := by
  apply ext_z <;> simp <;> grind

theorem mul_zero (x : ZSqrt2) : x * (0 : ZSqrt2) = 0 := by
  apply ext_z <;> simp

theorem mul_sub (x y z : ZSqrt2) : x * (y - z) = x * y - x * z := by
  apply ext_z <;> simp <;> grind

theorem mul_add (x y z : ZSqrt2) : x * (y + z) = x * y + x * z := by
  apply ext_z <;> simp <;> grind

theorem mul_assoc (x y z : ZSqrt2) : (x * y) * z = x * (y * z) := by
  apply ext_z <;> simp <;> grind

theorem fourSqrt2_sq : fourSqrt2 * fourSqrt2 = ofInt 32 := by
  apply ext_z <;> decide

theorem ofInt_nonneg {n : Int} (h : 0 ≤ n) : Nonneg (ofInt n) :=
  Or.inl ⟨h, Int.le_refl 0⟩

theorem ofInt_mul (m n : Int) : ofInt m * ofInt n = ofInt (m * n) := by
  apply ext_z <;> simp

theorem sq_nonneg_z (x : ZSqrt2) : Nonneg (x * x) := by
  have ha : 0 ≤ (x * x).a := by
    simp; have h1 := sq_nonneg x.a; have h2 := sq_nonneg x.b; grind
  by_cases hb : 0 ≤ (x * x).b
  · exact Or.inl ⟨ha, hb⟩
  · right; left
    refine ⟨ha, by omega, ?_⟩
    simp
    have hdiff : 0 ≤ (x.a * x.a - 2 * (x.b * x.b)) * (x.a * x.a - 2 * (x.b * x.b)) := sq_nonneg _
    grind

private theorem sq_2_mul {a b c d : Int} (_ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a * a ≤ 2 * (b * b)) (h2 : c * c ≤ 2 * (d * d)) :
    a * c ≤ 2 * (b * d) := by
  by_cases h : a * c ≤ 2 * (b * d)
  · exact h
  · have hlt : 2 * (b * d) < a * c := by omega
    have hbd : 0 ≤ 2 * (b * d) := Int.mul_nonneg (by omega) (Int.mul_nonneg hb hd)
    have hsq_lt : (2 * (b * d)) * (2 * (b * d)) < (a * c) * (a * c) := by
      have p1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hbd
      have p2 := Int.mul_lt_mul_of_pos_right hlt (by omega : 0 < a * c)
      omega
    have hprod : (a * a) * (c * c) ≤ (2 * (b * b)) * (2 * (d * d)) := by
      have p1 : (a * a) * (c * c) ≤ (2 * (b * b)) * (c * c) := Int.mul_le_mul_of_nonneg_right h1 (sq_nonneg c)
      have p2 : (2 * (b * b)) * (c * c) ≤ (2 * (b * b)) * (2 * (d * d)) :=
        Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg (by omega) (sq_nonneg b))
      omega
    have e1 : (a * c) * (a * c) = (a * a) * (c * c) := by grind
    have e2 : (2 * (b * d)) * (2 * (b * d)) = (2 * (b * b)) * (2 * (d * d)) := by grind
    omega

private theorem sq_2_mul_ge {a b c d : Int} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (_hd : 0 ≤ d)
    (h1 : 2 * (b * b) ≤ a * a) (h2 : 2 * (d * d) ≤ c * c) :
    2 * (b * d) ≤ a * c := by
  by_cases h : 2 * (b * d) ≤ a * c
  · exact h
  · have hlt : a * c < 2 * (b * d) := by omega
    have hac : 0 ≤ a * c := Int.mul_nonneg ha hc
    have hsq_lt : (a * c) * (a * c) < (2 * (b * d)) * (2 * (b * d)) := by
      have p1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hac
      have p2 := Int.mul_lt_mul_of_pos_right hlt (by omega : 0 < 2 * (b * d))
      omega
    have hprod : (2 * (b * b)) * (2 * (d * d)) ≤ (a * a) * (c * c) := by
      have p1 : (2 * (b * b)) * (2 * (d * d)) ≤ (a * a) * (2 * (d * d)) :=
        Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by omega) (sq_nonneg d))
      have p2 : (a * a) * (2 * (d * d)) ≤ (a * a) * (c * c) :=
        Int.mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
      omega
    have e1 : (a * c) * (a * c) = (a * a) * (c * c) := by grind
    have e2 : (2 * (b * d)) * (2 * (b * d)) = (2 * (b * b)) * (2 * (d * d)) := by grind
    omega

private theorem sub_sq_ge_2 {u v p q : Int}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hup : p ≤ u) (hvq : q ≤ v)
    (hu : 2 * (v * v) ≤ u * u) (hpq : p * p ≤ 2 * (q * q)) :
    2 * ((v - q) * (v - q)) ≤ (u - p) * (u - p) := by
  by_cases h : 2 * ((v - q) * (v - q)) ≤ (u - p) * (u - p)
  · exact h
  · have hlt : (u - p) * (u - p) < 2 * ((v - q) * (v - q)) := by omega
    have hmul := sq_2_mul (by omega : 0 ≤ u - p) (by omega : 0 ≤ v - q) hp hq (Int.le_of_lt hlt) hpq
    grind

private theorem sub_sq_le_2 {u v p q : Int}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hpu : u ≤ p) (hqv : v ≤ q)
    (h1 : 2 * (v * v) ≤ u * u) (h2 : p * p ≤ 2 * (q * q)) :
    (p - u) * (p - u) ≤ 2 * ((q - v) * (q - v)) := by
  by_cases h : (p - u) * (p - u) ≤ 2 * ((q - v) * (q - v))
  · exact h
  · have hlt : 2 * ((q - v) * (q - v)) < (p - u) * (p - u) := by omega
    have hmul := sq_2_mul_ge (by omega : 0 ≤ p - u) (by omega : 0 ≤ q - v) hu hv (Int.le_of_lt hlt) h1
    grind

private theorem sq_mono_nn {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have p1 := Int.mul_le_mul_of_nonneg_left hab ha
  have p2 := Int.mul_le_mul_of_nonneg_right hab (by omega : 0 ≤ b)
  omega

private theorem sq_lt_nn {a b : Int} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have p1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hab) ha
  have p2 := Int.mul_lt_mul_of_pos_right hab (by omega : 0 < b)
  omega

theorem nonneg_add {x y : ZSqrt2} (hx : Nonneg x) (hy : Nonneg y) : Nonneg (x + y) := by
  simp only [Nonneg, add_a, add_b] at *
  by_cases ha : 0 ≤ x.a + y.a
  · by_cases hb : 0 ≤ x.b + y.b
    · exact Or.inl ⟨ha, hb⟩
    · right; left; refine ⟨ha, by omega, ?_⟩
      rcases hx with ⟨hxa, hxb⟩ | ⟨hxa, hxb, hxsq⟩ | ⟨hxa, hxb, hxsq⟩ <;>
      rcases hy with ⟨hya, hyb⟩ | ⟨hya, hyb, hysq⟩ | ⟨hya, hyb, hysq⟩
      · omega
      · have h1 := sq_mono_nn (by omega : 0 ≤ -(x.b + y.b)) (by omega : -(x.b + y.b) ≤ -y.b)
        have h2 := sq_mono_nn hya (by omega : y.a ≤ x.a + y.a)
        grind
      · omega
      · have h1 := sq_mono_nn (by omega : 0 ≤ -(x.b + y.b)) (by omega : -(x.b + y.b) ≤ -x.b)
        have h2 := sq_mono_nn hxa (by omega : x.a ≤ x.a + y.a)
        grind
      · have hm := sq_2_mul_ge hxa (by omega : 0 ≤ -x.b) hya (by omega : 0 ≤ -y.b) (by grind) (by grind)
        grind
      · have hs := sub_sq_ge_2 (by omega : 0 ≤ -y.a) hyb (by omega : -y.a ≤ x.a)
          (by omega : y.b ≤ -x.b) (by grind) (by grind)
        grind
      · omega
      · have hs := sub_sq_ge_2 (by omega : 0 ≤ -x.a) hxb (by omega : -x.a ≤ y.a)
          (by omega : x.b ≤ -y.b) (by grind) (by grind)
        grind
      · omega
  · right; right
    rcases hx with ⟨hxa, hxb⟩ | ⟨hxa, hxb, hxsq⟩ | ⟨hxa, hxb, hxsq⟩ <;>
    rcases hy with ⟨hya, hyb⟩ | ⟨hya, hyb, hysq⟩ | ⟨hya, hyb, hysq⟩
    · omega
    · omega
    · refine ⟨by omega, by omega, ?_⟩
      have h1 := sq_mono_nn (by omega : 0 ≤ -(x.a + y.a)) (by omega : -(x.a + y.a) ≤ -y.a)
      have h2 := sq_mono_nn hyb (by omega : y.b ≤ x.b + y.b)
      grind
    · omega
    · omega
    · have hsum_b : 0 ≤ x.b + y.b := by
        by_cases h : 0 ≤ x.b + y.b
        · exact h
        · have h1 := sq_lt_nn hyb (by omega : y.b < -x.b)
          have h2 := sq_lt_nn hxa (by omega : x.a < -y.a)
          grind
      refine ⟨by omega, hsum_b, ?_⟩
      have hs := sub_sq_le_2 hxa (by omega : 0 ≤ -x.b) (by omega : x.a ≤ -y.a)
        (by omega : -x.b ≤ y.b) (by grind) (by grind)
      grind
    · refine ⟨by omega, by omega, ?_⟩
      have h1 := sq_mono_nn (by omega : 0 ≤ -(x.a + y.a)) (by omega : -(x.a + y.a) ≤ -x.a)
      have h2 := sq_mono_nn hxb (by omega : x.b ≤ x.b + y.b)
      grind
    · have hsum_b : 0 ≤ x.b + y.b := by
        by_cases h : 0 ≤ x.b + y.b
        · exact h
        · have h1 := sq_lt_nn hxb (by omega : x.b < -y.b)
          have h2 := sq_lt_nn hya (by omega : y.a < -x.a)
          grind
      refine ⟨by omega, hsum_b, ?_⟩
      have hs := sub_sq_le_2 hya (by omega : 0 ≤ -y.b) (by omega : y.a ≤ -x.a)
        (by omega : -y.b ≤ x.b) (by grind) (by grind)
      grind
    · refine ⟨by omega, by omega, ?_⟩
      have hm := sq_2_mul (by omega : 0 ≤ -x.a) hxb (by omega : 0 ≤ -y.a) hyb (by grind) (by grind)
      grind

theorem nonneg_mul_ofInt {c : Int} {x : ZSqrt2} (hc : 0 ≤ c) (hx : Nonneg x) :
    Nonneg (ofInt c * x) := by
  have heq : ofInt c * x = ⟨c * x.a, c * x.b⟩ := by apply ext_z <;> simp
  rw [heq]
  by_cases hc0 : c = 0
  · subst hc0; exact Or.inl ⟨by simp, by simp⟩
  · have hcpos : 0 < c := by omega
    rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
    · exact Or.inl ⟨Int.mul_nonneg hc ha, Int.mul_nonneg hc hb⟩
    · right; left
      refine ⟨Int.mul_nonneg hc ha, Int.mul_neg_of_pos_of_neg hcpos hb, ?_⟩
      have hm := Int.mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
      grind
    · right; right
      refine ⟨Int.mul_neg_of_pos_of_neg hcpos ha, Int.mul_nonneg hc hb, ?_⟩
      have hm := Int.mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
      grind

theorem nonneg_of_pos_int_mul {c : Int} {x : ZSqrt2} (hc : 0 < c) (hx : Nonneg (ofInt c * x)) :
    Nonneg x := by
  have heq : ofInt c * x = ⟨c * x.a, c * x.b⟩ := by apply ext_z <;> simp
  rw [heq] at hx
  have hcc : 0 < c * c := Int.mul_pos hc hc
  rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · exact Or.inl ⟨Int.nonneg_of_mul_nonneg_right ha hc, Int.nonneg_of_mul_nonneg_right hb hc⟩
  · right; left
    have hxa : 0 ≤ x.a := Int.nonneg_of_mul_nonneg_right ha hc
    have hxb : x.b < 0 := by
      by_cases h : x.b < 0
      · exact h
      · have hnn : 0 ≤ c * x.b := Int.mul_nonneg (Int.le_of_lt hc) (by omega)
        simp at hb; omega
    refine ⟨hxa, hxb, ?_⟩
    simp at hsq
    have hsq' : (c * c) * (2 * (x.b * x.b)) ≤ (c * c) * (x.a * x.a) := by grind
    exact Int.le_of_mul_le_mul_left hsq' hcc
  · right; right
    have hxb : 0 ≤ x.b := Int.nonneg_of_mul_nonneg_right hb hc
    have hxa : x.a < 0 := by
      by_cases h : x.a < 0
      · exact h
      · have hnn : 0 ≤ c * x.a := Int.mul_nonneg (Int.le_of_lt hc) (by omega)
        simp at ha; omega
    refine ⟨hxa, hxb, ?_⟩
    simp at hsq
    have hsq' : (c * c) * (x.a * x.a) ≤ (c * c) * (2 * (x.b * x.b)) := by grind
    exact Int.le_of_mul_le_mul_left hsq' hcc

theorem sumZ_nonneg (f : Nat → ZSqrt2) (n : Nat) (h : ∀ j, j < n → Nonneg (f j)) :
    Nonneg (sumZ f n) := by
  induction n with
  | zero => exact Or.inl ⟨Int.le_refl 0, Int.le_refl 0⟩
  | succ k ih =>
    rw [sumZ_succ]
    exact nonneg_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

theorem sumZ_sub (f g : Nat → ZSqrt2) (n : Nat) :
    sumZ (fun j => f j - g j) n = sumZ f n - sumZ g n := by
  induction n with
  | zero => apply ext_z <;> simp
  | succ k ih => rw [sumZ_succ, sumZ_succ, sumZ_succ, ih]; apply ext_z <;> simp <;> omega

theorem sumZ_add (f g : Nat → ZSqrt2) (n : Nat) :
    sumZ (fun j => f j + g j) n = sumZ f n + sumZ g n := by
  induction n with
  | zero => apply ext_z <;> simp
  | succ k ih => rw [sumZ_succ, sumZ_succ, sumZ_succ, ih]; apply ext_z <;> simp <;> omega

theorem sumZ_mul_left (c : ZSqrt2) (f : Nat → ZSqrt2) (n : Nat) :
    sumZ (fun j => c * f j) n = c * sumZ f n := by
  induction n with
  | zero => simp [mul_zero]
  | succ k ih => rw [sumZ_succ, sumZ_succ, ih, mul_add]

theorem zpow_fourSqrt2_sq (j : Nat) :
    zpow fourSqrt2 j * zpow fourSqrt2 j = ofInt (ipow 32 j) := by
  induction j with
  | zero => apply ext_z <;> decide
  | succ k ih =>
    rw [zpow_succ, ipow_succ]
    calc (zpow fourSqrt2 k * fourSqrt2) * (zpow fourSqrt2 k * fourSqrt2)
        = (zpow fourSqrt2 k * zpow fourSqrt2 k) * (fourSqrt2 * fourSqrt2) := by
          rw [mul_assoc (zpow fourSqrt2 k), ← mul_assoc fourSqrt2 (zpow fourSqrt2 k),
              mul_comm fourSqrt2 (zpow fourSqrt2 k), mul_assoc (zpow fourSqrt2 k) fourSqrt2,
              ← mul_assoc (zpow fourSqrt2 k) (zpow fourSqrt2 k)]
      _ = ofInt (ipow 32 k) * ofInt 32 := by rw [ih, fourSqrt2_sq]
      _ = ofInt (ipow 32 k * 32) := ofInt_mul _ _

theorem nonneg_mul_zpow_fourSqrt2 {j : Nat} {x : ZSqrt2} (hx : Nonneg x) :
    Nonneg (zpow fourSqrt2 j * x) := by
  induction j with
  | zero =>
    have h1 : zpow fourSqrt2 0 * x = x := by apply ext_z <;> simp
    rw [h1]; exact hx
  | succ k ih =>
    have hstep : zpow fourSqrt2 (k + 1) * x = fourSqrt2 * (zpow fourSqrt2 k * x) := by
      rw [zpow_succ, mul_comm (zpow fourSqrt2 k) fourSqrt2, mul_assoc]
    rw [hstep]
    let y := zpow fourSqrt2 k * x
    have hy : Nonneg y := ih
    have heq : fourSqrt2 * y = ⟨8 * y.b, 4 * y.a⟩ := by apply ext_z <;> simp <;> omega
    rw [heq]
    rcases hy with ⟨ha, hb⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
    · exact Or.inl ⟨by simp; omega, by simp; omega⟩
    · right; right; refine ⟨by simp; omega, by simp; omega, ?_⟩; simp; grind
    · right; left; refine ⟨by simp; omega, by simp; omega, ?_⟩; simp; grind

end ZSqrt2

/-! ==========================================================================
    PART 2: Exact Discrete Telescoping Energy Identity & Monotonic Dissipation
    ========================================================================== -/

/-- Nonlinear Katz-Pavlovic / Cheskidov dyadic drift at shell `j`. -/
def dyadicB (d u : Nat → Int) : Nat → Int
  | 0 => -(d 1 * u 0 * u 1)
  | j + 1 => d (j + 1) * u j * u j - d (j + 2) * u (j + 1) * u (j + 2)

/-- Full viscous dyadic Navier-Stokes drift at shell `j`. -/
def dyadicDrift (d kappa u : Nat → Int) (nu : Int) (j : Nat) : Int :=
  dyadicB d u j - nu * kappa j * u j

/-- Shell energy flux `Pi_j(u) = d_{j+1} u_j^2 u_{j+1}` from shell `j` to `j+1`. -/
def shellFlux (d u : Nat → Int) (j : Nat) : Int :=
  d (j + 1) * u j * u j * u (j + 1)

/-- Theorem 1a: Exact discrete telescoping energy identity at EVERY finite truncation `N >= 1`. -/
theorem telescoping_nonlinear_flux (d u : Nat → Int) (N : Nat) :
    sumN (fun j => u j * dyadicB d u j) (N + 1) = -(shellFlux d u N) := by
  induction N with
  | zero => simp [sumN, dyadicB, shellFlux]; grind
  | succ k ih => rw [sumN_succ, ih]; simp [dyadicB, shellFlux]; grind

/-- Theorem 1b: Exact Galerkin inviscid Euler energy conservation (`u_{N+1} = 0` => `dE/dt = 0`). -/
theorem galerkin_euler_energy_conservation (d u : Nat → Int) (N : Nat) (hbc : u (N + 1) = 0) :
    sumN (fun j => u j * dyadicB d u j) (N + 1) = 0 := by
  rw [telescoping_nonlinear_flux, shellFlux, hbc]; simp

/-- Theorem 1c: Exact Galerkin viscous Navier-Stokes monotonic energy dissipation (`dE/dt <= 0`). -/
theorem galerkin_ns_energy_dissipation (d kappa u : Nat → Int) (nu : Int) (N : Nat)
    (hbc : u (N + 1) = 0) (hnu : 0 ≤ nu) (hk : ∀ j, j < N + 1 → 0 ≤ kappa j) :
    sumN (fun j => u j * dyadicDrift d kappa u nu j) (N + 1) =
      -(nu * sumN (fun j => kappa j * (u j * u j)) (N + 1)) ∧
    sumN (fun j => u j * dyadicDrift d kappa u nu j) (N + 1) ≤ 0 := by
  have hsplit : sumN (fun j => u j * dyadicDrift d kappa u nu j) (N + 1) =
      sumN (fun j => u j * dyadicB d u j) (N + 1) -
      sumN (fun j => u j * (nu * kappa j * u j)) (N + 1) := by
    rw [← sumN_sub]; congr 1; funext j; simp [dyadicDrift, Int.mul_sub]
  have hvisc : sumN (fun j => u j * (nu * kappa j * u j)) (N + 1) =
      nu * sumN (fun j => kappa j * (u j * u j)) (N + 1) := by
    rw [← sumN_mul_left]; congr 1; funext j; grind
  have heuler := galerkin_euler_energy_conservation d u N hbc
  have heq : sumN (fun j => u j * dyadicDrift d kappa u nu j) (N + 1) =
      -(nu * sumN (fun j => kappa j * (u j * u j)) (N + 1)) := by
    rw [hsplit, heuler, hvisc]; omega
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnn : 0 ≤ sumN (fun j => kappa j * (u j * u j)) (N + 1) :=
    sumN_nonneg _ (N + 1) (fun j hj => Int.mul_nonneg (hk j hj) (sq_nonneg (u j)))
  have hprod := Int.mul_nonneg hnu hnn
  omega

/-- Theorem 1d: Exact rational Cayley-split 2-shell rotation energy conservation identity. -/
theorem cayley_pair_energy_conservation (x y s t : Int) :
    let a := s * s - t * t
    let b := 2 * s * t
    let x' := a * x - b * y
    let y' := b * x + a * y
    x' * x' + y' * y' = (s * s + t * t) * (s * s + t * t) * (x * x + y * y) := by
  intro a b x' y'; grind

/-- Nonlinear Katz-Pavlovic dyadic drift over `Z[sqrt(2)]`. -/
def dyadicB_Z (d u : Nat → ZSqrt2) : Nat → ZSqrt2
  | 0 => -(d 1 * u 0 * u 1)
  | j + 1 => d (j + 1) * u j * u j - d (j + 2) * u (j + 1) * u (j + 2)

/-- Theorem 1e: Exact `Z[sqrt(2)]` telescoping flux for canonical 3D `lambda = 2, alpha = 5/2`. -/
theorem zsqrt2_lambda2_alpha52_telescoping_flux (u : Nat → ZSqrt2) (N : Nat) :
    let d := fun j => ZSqrt2.zpow ZSqrt2.fourSqrt2 j
    ZSqrt2.sumZ (fun j => u j * dyadicB_Z d u j) (N + 1) =
      -(d (N + 1) * u N * u N * u (N + 1)) := by
  intro d
  induction N with
  | zero => apply ZSqrt2.ext_z <;> simp [dyadicB_Z] <;> grind
  | succ k ih => rw [ZSqrt2.sumZ_succ, ih]; apply ZSqrt2.ext_z <;> simp [dyadicB_Z] <;> grind

/-- Theorem 1f: Exact Galerkin energy conservation & viscous dissipation for canonical
    3D `lambda = 2, alpha = 5/2` (`d_j = (4*sqrt(2))^j`, `kappa_j = 4^j`). -/
theorem zsqrt2_lambda2_alpha52_galerkin_dissipation (u : Nat → Int) (nu : Int) (N : Nat)
    (hbc : u (N + 1) = 0) (hnu : 0 ≤ nu) :
    let d := fun j => ZSqrt2.zpow ZSqrt2.fourSqrt2 j
    let uZ := fun j => ZSqrt2.ofInt (u j)
    let drift := fun j => dyadicB_Z d uZ j - ZSqrt2.ofInt (nu * ipow 4 j * u j)
    ZSqrt2.sumZ (fun j => uZ j * drift j) (N + 1) =
      ZSqrt2.ofInt (-(nu * sumN (fun j => ipow 4 j * (u j * u j)) (N + 1))) ∧
    ZSqrt2.Nonneg (-(ZSqrt2.sumZ (fun j => uZ j * drift j) (N + 1))) := by
  intro d uZ drift
  have hsplit : ZSqrt2.sumZ (fun j => uZ j * drift j) (N + 1) =
      ZSqrt2.sumZ (fun j => uZ j * dyadicB_Z d uZ j) (N + 1) -
      ZSqrt2.sumZ (fun j => uZ j * ZSqrt2.ofInt (nu * ipow 4 j * u j)) (N + 1) := by
    rw [← ZSqrt2.sumZ_sub]; congr 1; funext j; simp [drift, ZSqrt2.mul_sub]
  have htel := zsqrt2_lambda2_alpha52_telescoping_flux uZ N
  have hzero : -(d (N + 1) * uZ N * uZ N * uZ (N + 1)) = 0 := by
    apply ZSqrt2.ext_z <;> simp [uZ, hbc]
  have hvisc : ∀ m, ZSqrt2.sumZ (fun j => uZ j * ZSqrt2.ofInt (nu * ipow 4 j * u j)) m =
      ZSqrt2.ofInt (nu * sumN (fun j => ipow 4 j * (u j * u j)) m) := by
    intro m
    induction m with
    | zero => apply ZSqrt2.ext_z <;> simp [sumN]
    | succ k ih =>
      rw [ZSqrt2.sumZ_succ, sumN_succ, ih]
      apply ZSqrt2.ext_z <;> simp [uZ] <;> grind
  have heq : ZSqrt2.sumZ (fun j => uZ j * drift j) (N + 1) =
      ZSqrt2.ofInt (-(nu * sumN (fun j => ipow 4 j * (u j * u j)) (N + 1))) := by
    rw [hsplit, htel, hzero, hvisc]; apply ZSqrt2.ext_z <;> simp
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnn : 0 ≤ nu * sumN (fun j => ipow 4 j * (u j * u j)) (N + 1) :=
    Int.mul_nonneg hnu (sumN_nonneg _ (N + 1) (fun j _ =>
      Int.mul_nonneg (ipow_nonneg 4 (by omega) j) (sq_nonneg (u j))))
  have hneg : -(ZSqrt2.ofInt (-(nu * sumN (fun j => ipow 4 j * (u j * u j)) (N + 1)))) =
      ZSqrt2.ofInt (nu * sumN (fun j => ipow 4 j * (u j * u j)) (N + 1)) := by
    apply ZSqrt2.ext_z <;> simp
  rw [hneg]
  exact ZSqrt2.ofInt_nonneg hnn

/-! ==========================================================================
    PART 3: Exact Weighted Enstrophy Identity & Critical Regularity Theorems
    ========================================================================== -/

/-- Theorem 2a: Exact weighted enstrophy nonlinear derivative identity for ANY weights `w_j`. -/
theorem weighted_enstrophy_derivative (w d u : Nat → Int) (N : Nat) :
    sumN (fun j => w j * (u j * dyadicB d u j)) (N + 1) =
      sumN (fun j => (w (j + 1) - w j) * d (j + 1) * (u j * u j) * u (j + 1)) N -
      w N * shellFlux d u N := by
  induction N with
  | zero => simp [sumN, dyadicB, shellFlux]; grind
  | succ k ih => rw [sumN_succ, ih, sumN_succ]; simp only [dyadicB, shellFlux]; grind

/-- Theorem 2b: Exact square-root-free Sum-of-Squares (SOS) pairwise Lyapunov certificate! -/
theorem pair_sos_lyapunov_certificate
    (wj wj1 dj1 kj kj1 nu uj uj1 : Int)
    (hpos : 0 < nu * wj1 * kj1)
    (hcond : (wj1 - wj) * (wj1 - wj) * (dj1 * dj1) * (uj * uj) ≤
             (nu * nu) * wj * wj1 * kj * kj1) :
    2 * (wj1 - wj) * dj1 * (uj * uj) * uj1 ≤
      nu * wj * kj * (uj * uj) + nu * wj1 * kj1 * (uj1 * uj1) := by
  let S := nu * wj1 * kj1
  have hsq : 0 ≤ (S * uj1 - (wj1 - wj) * dj1 * (uj * uj)) *
                  (S * uj1 - (wj1 - wj) * dj1 * (uj * uj)) := sq_nonneg _
  have hrem : 0 ≤ (uj * uj) * ((nu * nu) * wj * wj1 * kj * kj1 -
                  (wj1 - wj) * (wj1 - wj) * (dj1 * dj1) * (uj * uj)) :=
    Int.mul_nonneg (sq_nonneg uj) (by omega)
  have hident :
      S * (nu * wj * kj * (uj * uj) + nu * wj1 * kj1 * (uj1 * uj1) -
           2 * (wj1 - wj) * dj1 * (uj * uj) * uj1) =
      (S * uj1 - (wj1 - wj) * dj1 * (uj * uj)) *
      (S * uj1 - (wj1 - wj) * dj1 * (uj * uj)) +
      (uj * uj) * ((nu * nu) * wj * wj1 * kj * kj1 -
                   (wj1 - wj) * (wj1 - wj) * (dj1 * dj1) * (uj * uj)) := by grind
  have hmul_nn : 0 ≤ S * (nu * wj * kj * (uj * uj) + nu * wj1 * kj1 * (uj1 * uj1) -
                          2 * (wj1 - wj) * dj1 * (uj * uj) * uj1) := by omega
  have hdiff_nn : 0 ≤ nu * wj * kj * (uj * uj) + nu * wj1 * kj1 * (uj1 * uj1) -
                      2 * (wj1 - wj) * dj1 * (uj * uj) * uj1 :=
    Int.nonneg_of_mul_nonneg_right hmul_nn hpos
  omega

/-- Theorem 2c: Global weighted Lyapunov decay (`2 * dPhi_w/dt <= 0`) from pairwise SOS certificates. -/
theorem global_lyapunov_decay_general
    (w d kappa u : Nat → Int) (nu : Int) (N : Nat)
    (hbc : u (N + 1) = 0)
    (hnu : 0 < nu)
    (hw : ∀ j, j < N + 1 → 0 < w j)
    (hk : ∀ j, j < N + 1 → 0 < kappa j)
    (hpair : ∀ j, j < N →
      (w (j + 1) - w j) * (w (j + 1) - w j) * (d (j + 1) * d (j + 1)) * (u j * u j) ≤
      (nu * nu) * w j * w (j + 1) * kappa j * kappa (j + 1)) :
    2 * sumN (fun j => w j * (u j * dyadicDrift d kappa u nu j)) (N + 1) ≤ 0 := by
  have hsplit : sumN (fun j => w j * (u j * dyadicDrift d kappa u nu j)) (N + 1) =
      sumN (fun j => w j * (u j * dyadicB d u j)) (N + 1) -
      sumN (fun j => nu * w j * kappa j * (u j * u j)) (N + 1) := by
    rw [← sumN_sub]; congr 1; funext j; simp [dyadicDrift]; grind
  have hwe := weighted_enstrophy_derivative w d u N
  have hbc0 : w N * shellFlux d u N = 0 := by simp [shellFlux, hbc]
  rw [hbc0] at hwe
  have hnl : 2 * sumN (fun j => (w (j + 1) - w j) * d (j + 1) * (u j * u j) * u (j + 1)) N ≤
      sumN (fun j => nu * w j * kappa j * (u j * u j) +
                     nu * w (j + 1) * kappa (j + 1) * (u (j + 1) * u (j + 1))) N := by
    rw [← sumN_mul_left]
    apply sumN_le_sumN
    intro j hj
    have hpos : 0 < nu * w (j + 1) * kappa (j + 1) :=
      Int.mul_pos (Int.mul_pos hnu (hw (j + 1) (by omega))) (hk (j + 1) (by omega))
    have hcert := pair_sos_lyapunov_certificate
      (w j) (w (j + 1)) (d (j + 1)) (kappa j) (kappa (j + 1)) nu (u j) (u (j + 1))
      hpos (hpair j hj)
    grind
  let hf : Nat → Int := fun j => nu * w j * kappa j * (u j * u j)
  have hf_nn : ∀ j, j < N + 1 → 0 ≤ hf j := by
    intro j hj
    exact Int.mul_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hnu) (Int.le_of_lt (hw j hj)))
        (Int.le_of_lt (hk j hj)))
      (sq_nonneg (u j))
  have hdiss_split :
      sumN (fun j => hf j + hf (j + 1)) N ≤ 2 * sumN hf (N + 1) := by
    rw [sumN_add]
    have h1 : sumN hf N ≤ sumN hf (N + 1) := by
      rw [sumN_succ]; have := hf_nn N (Nat.lt_succ_self N); omega
    have h2 : sumN (fun j => hf (j + 1)) N ≤ sumN hf (N + 1) :=
      sumN_shift_le hf N (hf_nn 0 (by omega))
    omega
  have hdiss_eq : sumN (fun j => nu * w j * kappa j * (u j * u j) +
      nu * w (j + 1) * kappa (j + 1) * (u (j + 1) * u (j + 1))) N =
      sumN (fun j => hf j + hf (j + 1)) N := rfl
  have hsum_eq : sumN (fun j => nu * w j * kappa j * (u j * u j)) (N + 1) = sumN hf (N + 1) := rfl
  omega

/-- Theorem 2d (Phase I — Unconditional Global Regularity at alpha <= 2, i.e. `D <= K`):
    For ANY `nu > 0` and ANY arbitrarily large initial energy bound `E2 >= 0` (`∑ u_j^2 <= E2`),
    the explicit strictly increasing geometric weight `w_j = (Q+1)^j * Q^(N-j)` (`Q = D*(E2+1)+1`)
    satisfies `2 * dPhi_w/dt <= 0` UNCONDITIONALLY! -/
theorem subcritical_critical_unconditional_regularity
    (D K nu E2 : Int) (u : Nat → Int) (N : Nat)
    (hD : 0 < D) (hDK : D ≤ K) (hnu : 0 < nu) (hE2 : 0 ≤ E2)
    (hbc : u (N + 1) = 0)
    (henergy : sumN (fun j => u j * u j) (N + 1) ≤ E2) :
    ∃ Q : Int, 0 < Q ∧
      let w := fun j => ipow (Q + 1) j * ipow Q (N - j)
      (∀ j, j < N → w j < w (j + 1)) ∧
      2 * sumN (fun j => w j * (u j * dyadicDrift (ipow D) (ipow K) u nu j)) (N + 1) ≤ 0 := by
  let Q := D * (E2 + 1) + 1
  have hQpos : 0 < Q := by
    have := Int.mul_nonneg (Int.le_of_lt hD) (by omega : 0 ≤ E2 + 1); omega
  refine ⟨Q, hQpos, ?_, ?_⟩
  · intro j hj
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    change ipow (Q + 1) j * ipow Q (N - j) < ipow (Q + 1) (j + 1) * ipow Q (N - (j + 1))
    rw [hsub, ipow_succ (Q + 1) j, ipow_succ Q (N - (j + 1))]
    have hp1 : 0 < ipow (Q + 1) j := ipow_pos (Q + 1) (by omega) j
    have hp2 : 0 < ipow Q (N - (j + 1)) := ipow_pos Q hQpos (N - (j + 1))
    have hprod : 0 < ipow (Q + 1) j * ipow Q (N - (j + 1)) := Int.mul_pos hp1 hp2
    grind
  · have hKpos : 0 < K := by omega
    apply global_lyapunov_decay_general
      (fun j => ipow (Q + 1) j * ipow Q (N - j)) (ipow D) (ipow K) u nu N hbc hnu
    · intro j _; exact Int.mul_pos (ipow_pos (Q + 1) (by omega) j) (ipow_pos Q hQpos (N - j))
    · intro j _; exact ipow_pos K hKpos j
    · intro j hj
      have hsub : N - j = (N - (j + 1)) + 1 := by omega
      have hwdiff : ipow (Q + 1) (j + 1) * ipow Q (N - (j + 1)) -
                    ipow (Q + 1) j * ipow Q (N - j) =
                    ipow (Q + 1) j * ipow Q (N - (j + 1)) := by
        rw [hsub, ipow_succ (Q + 1) j, ipow_succ Q (N - (j + 1))]; grind
      rw [hwdiff]
      have huj_le : u j * u j ≤ E2 := by
        have h1 := sumN_single_le (fun i => u i * u i) (N + 1) j (by omega) (fun i _ => sq_nonneg (u i))
        omega
      have hDj_le : ipow D j ≤ ipow K j := ipow_mono (Int.le_of_lt hD) hDK j
      have hDj2_le : ipow D j * ipow D j ≤ ipow K j * ipow K j := by
        have p1 := Int.mul_le_mul_of_nonneg_left hDj_le (ipow_nonneg D (Int.le_of_lt hD) j)
        have p2 := Int.mul_le_mul_of_nonneg_right hDj_le (ipow_nonneg K (Int.le_of_lt hKpos) j)
        omega
      have hDE_le_Q : D * (E2 + 1) < Q := by omega
      have hQ_sq : D * D * E2 ≤ Q * Q := by
        have h1 : E2 ≤ (E2 + 1) * (E2 + 1) := by have := sq_nonneg E2; grind
        have h2 : D * D * E2 ≤ (D * (E2 + 1)) * (D * (E2 + 1)) := by
          have h3 := Int.mul_le_mul_of_nonneg_left h1 (sq_nonneg D); grind
        have h3 : (D * (E2 + 1)) * (D * (E2 + 1)) ≤ Q * Q := by
          have hnn : 0 ≤ D * (E2 + 1) := Int.mul_nonneg (Int.le_of_lt hD) (by omega)
          have p1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hDE_le_Q) hnn
          have p2 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hDE_le_Q) (Int.le_of_lt hQpos)
          omega
        omega
      have hnuK : 1 ≤ nu * nu * K := by
        have h1 : 1 ≤ nu * nu := by
          have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ nu) (by omega : (0 : Int) ≤ 1)
          have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ nu) (Int.le_of_lt hnu)
          omega
        have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ K) (by omega : (0 : Int) ≤ 1)
        have := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hKpos)
        omega
      have hQQ1 : Q * Q ≤ Q * (Q + 1) := by grind
      have hbase : D * D * (u j * u j) ≤ (nu * nu) * Q * (Q + 1) * K := by
        have h1 : D * D * (u j * u j) ≤ D * D * E2 :=
          Int.mul_le_mul_of_nonneg_left huj_le (sq_nonneg D)
        have h2 : Q * Q ≤ (nu * nu * K) * (Q * (Q + 1)) := by
          have hQQ1_nn : 0 ≤ Q * (Q + 1) := Int.mul_nonneg (Int.le_of_lt hQpos) (by omega)
          have p1 := Int.mul_le_mul_of_nonneg_right hnuK hQQ1_nn
          omega
        grind
      let C := (ipow (Q + 1) j * ipow Q (N - (j + 1))) * (ipow (Q + 1) j * ipow Q (N - (j + 1)))
      have hCnn : 0 ≤ C := sq_nonneg _
      have hlhs :
          (ipow (Q + 1) j * ipow Q (N - (j + 1))) * (ipow (Q + 1) j * ipow Q (N - (j + 1))) *
          (ipow D (j + 1) * ipow D (j + 1)) * (u j * u j) =
          C * (ipow D j * ipow D j) * (D * D * (u j * u j)) := by
        rw [ipow_succ D j]; grind
      have hrhs :
          nu * nu * (ipow (Q + 1) j * ipow Q (N - j)) *
          (ipow (Q + 1) (j + 1) * ipow Q (N - (j + 1))) *
          ipow K j * ipow K (j + 1) =
          C * (ipow K j * ipow K j) * ((nu * nu) * Q * (Q + 1) * K) := by
        rw [hsub, ipow_succ (Q + 1) j, ipow_succ Q (N - (j + 1)), ipow_succ K j]; grind
      rw [hlhs, hrhs]
      have hstep1 : C * (ipow D j * ipow D j) * (D * D * (u j * u j)) ≤
          C * (ipow K j * ipow K j) * (D * D * (u j * u j)) :=
        Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hDj2_le hCnn)
          (Int.mul_nonneg (sq_nonneg D) (sq_nonneg (u j)))
      have hstep2 : C * (ipow K j * ipow K j) * (D * D * (u j * u j)) ≤
          C * (ipow K j * ipow K j) * ((nu * nu) * Q * (Q + 1) * K) :=
        Int.mul_le_mul_of_nonneg_left hbase (Int.mul_nonneg hCnn (sq_nonneg (ipow K j)))
      omega

/-- Theorem 2e (Phase II & III — Exact Critical Reynolds Global-Regularity Theorem for
    ANY supercritical `D > K`). -/
theorem supercritical_critical_reynolds_regularity
    (D K nu : Int) (u : Nat → Int) (N : Nat)
    (hK : 0 < K) (hDK : K < D) (hnu : 0 < nu)
    (hbc : u (N + 1) = 0)
    (hRe : (D * D - K * K) * (D * D - K * K) *
           sumN (fun j => ipow (D * D) j * ipow (K * K) (N - j) * (u j * u j)) (N + 1) ≤
           nu * nu * K * K * K * ipow (K * K) N) :
    let w := fun j => ipow (D * D) j * ipow (K * K) (N - j)
    2 * sumN (fun j => w j * (u j * dyadicDrift (ipow D) (ipow K) u nu j)) (N + 1) ≤ 0 := by
  intro w
  have hDpos : 0 < D := by omega
  have hD2pos : 0 < D * D := Int.mul_pos hDpos hDpos
  have hK2pos : 0 < K * K := Int.mul_pos hK hK
  apply global_lyapunov_decay_general w (ipow D) (ipow K) u nu N hbc hnu
  · intro j _; exact Int.mul_pos (ipow_pos (D * D) hD2pos j) (ipow_pos (K * K) hK2pos (N - j))
  · intro j _; exact ipow_pos K hK j
  · intro j hj
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    have hwdiff : w (j + 1) - w j =
        (D * D - K * K) * (ipow (D * D) j * ipow (K * K) (N - (j + 1))) := by
      simp only [w]; rw [hsub, ipow_succ (D * D) j, ipow_succ (K * K) (N - (j + 1))]; grind
    rw [hwdiff]
    have hsingle : w j * (u j * u j) ≤
        sumN (fun i => w i * (u i * u i)) (N + 1) :=
      sumN_single_le (fun i => w i * (u i * u i)) (N + 1) j (by omega)
        (fun i _ => Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg (D * D) (Int.le_of_lt hD2pos) i)
          (ipow_nonneg (K * K) (Int.le_of_lt hK2pos) (N - i))) (sq_nonneg (u i)))
    have hRe_j : (D * D - K * K) * (D * D - K * K) * (w j * (u j * u j)) ≤
        nu * nu * K * K * K * ipow (K * K) N := by
      have h1 := Int.mul_le_mul_of_nonneg_left hsingle (sq_nonneg (D * D - K * K))
      exact Int.le_trans h1 hRe
    have hKN : ipow (K * K) N = ipow (K * K) j * ipow (K * K) (N - j) := by
      have hsplitN : j + (N - j) = N := by omega
      have ha := ipow_add (K * K) j (N - j)
      rw [hsplitN] at ha
      exact ha
    have hKN_pos : 0 < ipow (K * K) (N - j) := ipow_pos (K * K) hK2pos (N - j)
    have hRe_cancel : (D * D - K * K) * (D * D - K * K) * (ipow (D * D) j * (u j * u j)) ≤
        nu * nu * K * K * K * ipow (K * K) j := by
      have h1 : ipow (K * K) (N - j) *
          ((D * D - K * K) * (D * D - K * K) * (ipow (D * D) j * (u j * u j))) ≤
          ipow (K * K) (N - j) * (nu * nu * K * K * K * ipow (K * K) j) := by
        simp only [w] at hRe_j; rw [hKN] at hRe_j; grind
      exact Int.le_of_mul_le_mul_left h1 hKN_pos
    let F := (D * D) * ((ipow (D * D) j * ipow (K * K) (N - (j + 1))) *
                         (ipow (D * D) j * ipow (K * K) (N - (j + 1))))
    have hFnn : 0 ≤ F := Int.mul_nonneg (Int.le_of_lt hD2pos) (sq_nonneg _)
    have hpowD : ipow D j * ipow D j = ipow (D * D) j := (ipow_mul D D j).symm
    have hpowK : ipow K j * ipow K j = ipow (K * K) j := (ipow_mul K K j).symm
    have hlhs :
        (D * D - K * K) * (ipow (D * D) j * ipow (K * K) (N - (j + 1))) *
        ((D * D - K * K) * (ipow (D * D) j * ipow (K * K) (N - (j + 1)))) *
        (ipow D (j + 1) * ipow D (j + 1)) * (u j * u j) =
        F * ((D * D - K * K) * (D * D - K * K) * (ipow (D * D) j * (u j * u j))) := by
      rw [ipow_succ D j]
      have : ipow D j * D * (ipow D j * D) = (D * D) * ipow (D * D) j := by
        rw [← hpowD]; grind
      rw [this]; grind
    have hrhs :
        nu * nu * w j * w (j + 1) * ipow K j * ipow K (j + 1) =
        F * (nu * nu * K * K * K * ipow (K * K) j) := by
      simp only [w]
      rw [hsub, ipow_succ (D * D) j, ipow_succ (K * K) (N - (j + 1)), ipow_succ K j]
      have : ipow K j * (ipow K j * K) = K * ipow (K * K) j := by
        rw [← hpowK]; grind
      grind
    rw [hlhs, hrhs]
    exact Int.mul_le_mul_of_nonneg_left hRe_cancel hFnn

/-- Theorem 2f (EXACT Canonical 3D Dyadic Navier-Stokes: `lambda = 2, alpha = 5/2, theta = 1`
    in exact `Z[sqrt(2)]`!): `Re_{1/2} <= 1/2` (`4 * ∑ 2^j u_j^2 <= nu^2`) => `2 * dPhi_{1/2}/dt <= 0`. -/
theorem zsqrt2_3d_lambda2_alpha52_critical_reynolds_regularity
    (u : Nat → Int) (nu : Int) (N : Nat)
    (hnu : 0 < nu) (hbc : u (N + 1) = 0)
    (hRe : 4 * sumN (fun j => ipow 2 j * (u j * u j)) (N + 1) ≤ nu * nu) :
    let d := fun j => ZSqrt2.zpow ZSqrt2.fourSqrt2 j
    let uZ := fun j => ZSqrt2.ofInt (u j)
    let drift := fun j => dyadicB_Z d uZ j - ZSqrt2.ofInt (nu * ipow 4 j * u j)
    let dPhi2 := ZSqrt2.ofInt 2 * ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (ipow 2 j) * (uZ j * drift j)) (N + 1)
    ZSqrt2.Nonneg (-dPhi2) := by
  intro d uZ drift dPhi2
  have hpairZ : ∀ j, j < N →
      ZSqrt2.Nonneg (
        ZSqrt2.ofInt (nu * ipow 8 j * (u j * u j) + nu * ipow 8 (j + 1) * (u (j + 1) * u (j + 1))) -
        ZSqrt2.ofInt (2 * ipow 2 j * (u j * u j) * u (j + 1)) * d (j + 1)) := by
    intro j hj
    have hsingle : ipow 2 j * (u j * u j) ≤ sumN (fun i => ipow 2 i * (u i * u i)) (N + 1) :=
      sumN_single_le (fun i => ipow 2 i * (u i * u i)) (N + 1) j (by omega)
        (fun i _ => Int.mul_nonneg (ipow_nonneg 2 (by omega) i) (sq_nonneg (u i)))
    have hRe_j : 4 * (ipow 2 j * (u j * u j)) ≤ nu * nu := by omega
    let S := nu * ipow 8 (j + 1)
    have hSpos : 0 < S := Int.mul_pos hnu (ipow_pos 8 (by omega) (j + 1))
    apply ZSqrt2.nonneg_of_pos_int_mul hSpos
    let X := ZSqrt2.ofInt (S * u (j + 1)) - ZSqrt2.ofInt (ipow 2 j * (u j * u j)) * d (j + 1)
    have hX2 : ZSqrt2.Nonneg (X * X) := ZSqrt2.sq_nonneg_z X
    have hrem_int : 0 ≤ ipow 8 j * ipow 8 (j + 1) * (u j * u j) * (nu * nu - 4 * (ipow 2 j * (u j * u j))) :=
      Int.mul_nonneg
        (Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg 8 (by omega) j) (ipow_nonneg 8 (by omega) (j + 1)))
          (sq_nonneg (u j)))
        (by omega)
    have hrem := ZSqrt2.ofInt_nonneg hrem_int
    have hsum_nn := ZSqrt2.nonneg_add hX2 hrem
    have hd_sq : d (j + 1) * d (j + 1) = ZSqrt2.ofInt (ipow 32 (j + 1)) :=
      ZSqrt2.zpow_fourSqrt2_sq (j + 1)
    have hpow_rel : ipow 2 j * ipow 2 j * ipow 32 (j + 1) =
        4 * ipow 2 j * (ipow 8 j * ipow 8 (j + 1)) := by
      have h1 : ipow 2 j * ipow 2 j = ipow 4 j := (ipow_mul 2 2 j).symm
      have h2 : ipow 4 j * ipow 32 j = ipow 128 j := (ipow_mul 4 32 j).symm
      have h3 : ipow 8 j * ipow 8 j = ipow 64 j := (ipow_mul 8 8 j).symm
      have h4 : ipow 2 j * ipow 64 j = ipow 128 j := (ipow_mul 2 64 j).symm
      rw [ipow_succ 32 j, ipow_succ 8 j]; grind
    have hXX : X * X =
        ZSqrt2.ofInt (S * u (j + 1) * (S * u (j + 1))) -
        ZSqrt2.ofInt (2 * S * ipow 2 j * (u j * u j) * u (j + 1)) * d (j + 1) +
        ZSqrt2.ofInt ((ipow 2 j * (u j * u j)) * (ipow 2 j * (u j * u j)) * ipow 32 (j + 1)) := by
      have he1 : X * X =
          ZSqrt2.ofInt (S * u (j + 1)) * ZSqrt2.ofInt (S * u (j + 1)) -
          ZSqrt2.ofInt (2 * S * ipow 2 j * (u j * u j) * u (j + 1)) * d (j + 1) +
          ZSqrt2.ofInt (ipow 2 j * (u j * u j)) * ZSqrt2.ofInt (ipow 2 j * (u j * u j)) * (d (j + 1) * d (j + 1)) := by
        apply ZSqrt2.ext_z <;> simp [X] <;> grind
      rw [he1, hd_sq]
      apply ZSqrt2.ext_z <;> simp <;> grind
    have hident :
        ZSqrt2.ofInt S *
          (ZSqrt2.ofInt (nu * ipow 8 j * (u j * u j) + nu * ipow 8 (j + 1) * (u (j + 1) * u (j + 1))) -
           ZSqrt2.ofInt (2 * ipow 2 j * (u j * u j) * u (j + 1)) * d (j + 1)) =
        X * X + ZSqrt2.ofInt (ipow 8 j * ipow 8 (j + 1) * (u j * u j) *
          (nu * nu - 4 * (ipow 2 j * (u j * u j)))) := by
      rw [hXX]; apply ZSqrt2.ext_z <;> simp <;> grind
    rw [hident]; exact hsum_nn
  have hwt_tel :
      ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (ipow 2 j) * (uZ j * dyadicB_Z d uZ j)) (N + 1) =
      ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (ipow 2 j * (u j * u j) * u (j + 1)) * d (j + 1)) N := by
    have hgen : ∀ m,
        ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (ipow 2 j) * (uZ j * dyadicB_Z d uZ j)) (m + 1) =
        ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (ipow 2 j * (u j * u j) * u (j + 1)) * d (j + 1)) m -
        ZSqrt2.ofInt (ipow 2 m * (u m * u m) * u (m + 1)) * d (m + 1) := by
      intro m
      induction m with
      | zero => apply ZSqrt2.ext_z <;> simp [uZ, dyadicB_Z, ipow] <;> grind
      | succ k ih =>
        rw [ZSqrt2.sumZ_succ, ih, ZSqrt2.sumZ_succ]
        apply ZSqrt2.ext_z <;> simp [uZ, dyadicB_Z, ipow] <;> grind
    rw [hgen N, hbc]; apply ZSqrt2.ext_z <;> simp
  have hsum_pair := ZSqrt2.sumZ_nonneg _ N hpairZ
  have hsurp : ZSqrt2.Nonneg (ZSqrt2.ofInt (nu * ipow 8 0 * (u 0 * u 0) +
                                             nu * ipow 8 N * (u N * u N))) :=
    ZSqrt2.ofInt_nonneg (Int.add_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hnu) (ipow_nonneg 8 (by omega) 0)) (sq_nonneg (u 0)))
      (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hnu) (ipow_nonneg 8 (by omega) N)) (sq_nonneg (u N))))
  have htot_nn := ZSqrt2.nonneg_add hsum_pair hsurp
  have hdiss_eq : ∀ m,
      ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (ipow 2 j) * (uZ j * ZSqrt2.ofInt (nu * ipow 4 j * u j))) m =
      ZSqrt2.ofInt (sumN (fun j => nu * ipow 8 j * (u j * u j)) m) := by
    intro m
    induction m with
    | zero => apply ZSqrt2.ext_z <;> simp [sumN]
    | succ k ih =>
      rw [ZSqrt2.sumZ_succ, sumN_succ, ih]
      have h24 : ipow 2 k * ipow 4 k = ipow 8 k := (ipow_mul 2 4 k).symm
      apply ZSqrt2.ext_z <;> simp [uZ] <;> grind
  have hpair_sum_int : ∀ m,
      ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (nu * ipow 8 j * (u j * u j) +
                                          nu * ipow 8 (j + 1) * (u (j + 1) * u (j + 1)))) m +
      ZSqrt2.ofInt (nu * ipow 8 0 * (u 0 * u 0) + nu * ipow 8 m * (u m * u m)) =
      ZSqrt2.ofInt (2 * sumN (fun j => nu * ipow 8 j * (u j * u j)) (m + 1)) := by
    intro m
    induction m with
    | zero => apply ZSqrt2.ext_z <;> simp [sumN] <;> omega
    | succ k ih =>
      rw [ZSqrt2.sumZ_succ, sumN_succ]
      have hrew :
          ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (nu * ipow 8 j * (u j * u j) +
                                              nu * ipow 8 (j + 1) * (u (j + 1) * u (j + 1)))) k +
          ZSqrt2.ofInt (nu * ipow 8 k * (u k * u k) + nu * ipow 8 (k + 1) * (u (k + 1) * u (k + 1))) +
          ZSqrt2.ofInt (nu * ipow 8 0 * (u 0 * u 0) + nu * ipow 8 (k + 1) * (u (k + 1) * u (k + 1))) =
          (ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (nu * ipow 8 j * (u j * u j) +
                                               nu * ipow 8 (j + 1) * (u (j + 1) * u (j + 1)))) k +
           ZSqrt2.ofInt (nu * ipow 8 0 * (u 0 * u 0) + nu * ipow 8 k * (u k * u k))) +
          ZSqrt2.ofInt (2 * (nu * ipow 8 (k + 1) * (u (k + 1) * u (k + 1)))) := by
        apply ZSqrt2.ext_z <;> simp <;> omega
      rw [hrew, ih]; apply ZSqrt2.ext_z <;> simp <;> omega
  have hneg_eq :
      -dPhi2 =
      ZSqrt2.sumZ (fun j =>
        ZSqrt2.ofInt (nu * ipow 8 j * (u j * u j) + nu * ipow 8 (j + 1) * (u (j + 1) * u (j + 1))) -
        ZSqrt2.ofInt (2 * ipow 2 j * (u j * u j) * u (j + 1)) * d (j + 1)) N +
      ZSqrt2.ofInt (nu * ipow 8 0 * (u 0 * u 0) + nu * ipow 8 N * (u N * u N)) := by
    simp only [dPhi2]
    have hsplit : ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (ipow 2 j) * (uZ j * drift j)) (N + 1) =
        ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (ipow 2 j) * (uZ j * dyadicB_Z d uZ j)) (N + 1) -
        ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (ipow 2 j) * (uZ j * ZSqrt2.ofInt (nu * ipow 4 j * u j))) (N + 1) := by
      rw [← ZSqrt2.sumZ_sub]; congr 1; funext j; simp [drift, ZSqrt2.mul_sub]
    rw [hsplit, hwt_tel, hdiss_eq (N + 1), ZSqrt2.sumZ_sub, ZSqrt2.mul_sub]
    have h2nl :
        ZSqrt2.ofInt 2 * ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (ipow 2 j * (u j * u j) * u (j + 1)) * d (j + 1)) N =
        ZSqrt2.sumZ (fun j => ZSqrt2.ofInt (2 * ipow 2 j * (u j * u j) * u (j + 1)) * d (j + 1)) N := by
      rw [← ZSqrt2.sumZ_mul_left]; congr 1; funext j; apply ZSqrt2.ext_z <;> simp <;> grind
    have h2diss :
        ZSqrt2.ofInt 2 * ZSqrt2.ofInt (sumN (fun j => nu * ipow 8 j * (u j * u j)) (N + 1)) =
        ZSqrt2.ofInt (2 * sumN (fun j => nu * ipow 8 j * (u j * u j)) (N + 1)) :=
      ZSqrt2.ofInt_mul _ _
    rw [h2nl, h2diss, ← hpair_sum_int N]
    apply ZSqrt2.ext_z <;> simp <;> omega
  rw [hneg_eq]
  exact htot_nn

/-! ==========================================================================
    PART 4: Positive-Cone Invariance & Cheskidov-Katz-Pavlovic Blowup Barrier
    ========================================================================== -/

/-- Theorem 3a: Exact positive-cone invariance on boundary `u_j = 0`. -/
theorem positive_cone_invariance_boundary (d kappa u : Nat → Int) (nu : Int) (j : Nat)
    (hd : 0 ≤ d j) (huj : u j = 0) :
    0 ≤ dyadicDrift d kappa u nu j := by
  cases j with
  | zero => simp [dyadicDrift, dyadicB, huj]
  | succ k =>
    simp [dyadicDrift, dyadicB, huj]
    have : d (k + 1) * u k * u k = d (k + 1) * (u k * u k) := by grind
    rw [this]; exact Int.mul_nonneg hd (sq_nonneg (u k))

/-- Cheskidov weighted positive-cone functional (cleared-denominator `V4 = 4*V`, `G = 2, eps = 1/4`). -/
def cheskidovY (u : Nat → Int) (N : Nat) : Int :=
  sumN (fun j => ipow 2 j * (u j * u j)) (N + 1)

def cheskidovV4 (u : Nat → Int) (N : Nat) : Int :=
  4 * cheskidovY u N + sumN (fun j => ipow 2 j * (u j * u (j + 1))) N

def cheskidovV4Dot (udot u : Nat → Int) (N : Nat) : Int :=
  8 * sumN (fun j => ipow 2 j * (u j * udot j)) (N + 1) +
  sumN (fun j => ipow 2 j * (udot j * u (j + 1) + u j * udot (j + 1))) N

/-- Theorem 3b: Exact equivalence `4 * Y(u) <= V4(u) <= 5 * Y(u)` on the positive cone `u_j >= 0`. -/
theorem cheskidov_functional_equivalence (u : Nat → Int) (N : Nat)
    (hpos : ∀ j, j < N + 1 → 0 ≤ u j) :
    4 * cheskidovY u N ≤ cheskidovV4 u N ∧ cheskidovV4 u N ≤ 5 * cheskidovY u N := by
  simp only [cheskidovV4, cheskidovY]
  have hcross_nn : 0 ≤ sumN (fun j => ipow 2 j * (u j * u (j + 1))) N :=
    sumN_nonneg _ N (fun j hj => Int.mul_nonneg (ipow_nonneg 2 (by omega) j)
      (Int.mul_nonneg (hpos j (by omega)) (hpos (j + 1) (by omega))))
  have hcross_le : 2 * sumN (fun j => ipow 2 j * (u j * u (j + 1))) N ≤
      2 * sumN (fun j => ipow 2 j * (u j * u j)) (N + 1) := by
    rw [← sumN_mul_left]
    have h1 : sumN (fun j => 2 * (ipow 2 j * (u j * u (j + 1)))) N ≤
        sumN (fun j => ipow 2 j * (u j * u j) + ipow 2 j * (u (j + 1) * u (j + 1))) N := by
      apply sumN_le_sumN
      intro j _
      have h2 := am_gm_2 (u j) (u (j + 1))
      have hm := Int.mul_le_mul_of_nonneg_left h2 (ipow_nonneg 2 (by omega) j)
      grind
    have h2 : sumN (fun j => ipow 2 j * (u j * u j) + ipow 2 j * (u (j + 1) * u (j + 1))) N ≤
        sumN (fun j => ipow 2 j * (u j * u j)) (N + 1) +
        sumN (fun j => ipow 2 (j + 1) * (u (j + 1) * u (j + 1))) N := by
      rw [sumN_add]
      have ha : sumN (fun j => ipow 2 j * (u j * u j)) N ≤
          sumN (fun j => ipow 2 j * (u j * u j)) (N + 1) := by
        rw [sumN_succ]; have := Int.mul_nonneg (ipow_nonneg 2 (by omega) N) (sq_nonneg (u N)); omega
      have hb : sumN (fun j => ipow 2 j * (u (j + 1) * u (j + 1))) N ≤
          sumN (fun j => ipow 2 (j + 1) * (u (j + 1) * u (j + 1))) N := by
        apply sumN_le_sumN; intro j _; rw [ipow_succ 2 j]
        have hnn := Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (sq_nonneg (u (j + 1))); grind
      omega
    have h3 : sumN (fun j => ipow 2 (j + 1) * (u (j + 1) * u (j + 1))) N ≤
        sumN (fun j => ipow 2 j * (u j * u j)) (N + 1) :=
      sumN_shift_le (fun j => ipow 2 j * (u j * u j)) N
        (Int.mul_nonneg (ipow_nonneg 2 (by omega) 0) (sq_nonneg (u 0)))
    omega
  omega

/-- Helper polynomial absorber 1: `12 * a * b^2 <= a^3 + 16 * b^3` for `a, b >= 0`. -/
theorem cubic_absorber_1 {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    12 * a * (b * b) ≤ a * a * a + 16 * (b * b * b) := by
  have h := cubic_young_int ha (by omega : 0 ≤ 2 * b); grind

/-- Helper polynomial absorber 2: `96 * D * a * b * c <= 768 * a^2 * b + D^2 * b^3 + 2 * D^2 * c^3`. -/
theorem trilinear_absorber_int {a b c D : Int} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    96 * D * a * b * c ≤ 768 * (a * a * b) + D * D * (b * b * b) + 2 * (D * D) * (c * c * c) := by
  have hq : 0 ≤ b * ((16 * a - D * c) * (16 * a - D * c)) := Int.mul_nonneg hb (sq_nonneg _)
  have hc3 := cubic_young_int hb hc
  have hm := Int.mul_le_mul_of_nonneg_left hc3 (sq_nonneg D)
  grind

/-- Theorem 3c (Exact Supercritical Nonlinear Cubic Lower Bound for `16 <= D <= 64`,
    covering BOTH `lambda=2, alpha=4` [`D=16`] AND `lambda=4, alpha=5/2` [`D=32`]). -/
theorem cheskidov_nonlinear_cubic_lower_bound_int
    (D : Int) (u : Nat → Int) (N : Nat)
    (hDlo : 16 ≤ D) (hDhi : D ≤ 64)
    (hpos : ∀ j, j < N + 2 → 0 ≤ u j)
    (hsupp0 : u N = 0) (hsupp1 : u (N + 1) = 0) :
    sumN (fun j => ipow 2 j * ipow D (j + 1) * (u j * u j * u j)) N ≤
      2 * cheskidovV4Dot (dyadicB (ipow D) u) u N := by
  let d := ipow D
  let Csum := sumN (fun j => ipow 2 j * d (j + 1) * (u j * u j * u j)) N
  let P1 := sumN (fun j => ipow 2 j * d (j + 1) * (u j * u j) * u (j + 1)) N
  let S1 := sumN (fun j => ipow 2 j * d (j + 1) * (u (j + 1) * u (j + 1) * u (j + 1))) N
  let S2 := sumN (fun j => ipow 2 j * d (j + 1) * (u (j + 2) * u (j + 2) * u (j + 2))) N
  have hDnn : 0 ≤ D := by omega
  have hS1nn : 0 ≤ S1 := sumN_nonneg _ N (fun j hj =>
    Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (ipow_nonneg D hDnn (j + 1)))
      (Int.mul_nonneg (sq_nonneg (u (j + 1))) (hpos (j + 1) (by omega))))
  have hS2nn : 0 ≤ S2 := sumN_nonneg _ N (fun j hj =>
    Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (ipow_nonneg D hDnn (j + 1)))
      (Int.mul_nonneg (sq_nonneg (u (j + 2))) (hpos (j + 2) (by omega))))
  have hCnn : 0 ≤ Csum := sumN_nonneg _ N (fun j hj =>
    Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (ipow_nonneg D hDnn (j + 1)))
      (Int.mul_nonneg (sq_nonneg (u j)) (hpos j (by omega))))
  have hpart1 : sumN (fun j => ipow 2 j * (u j * dyadicB d u j)) (N + 1) = P1 := by
    have hw := weighted_enstrophy_derivative (ipow 2) d u N
    rw [hw]
    have hbc0 : ipow 2 N * shellFlux d u N = 0 := by simp [shellFlux, hsupp1]
    rw [hbc0]
    have hcongr : sumN (fun j => (ipow 2 (j + 1) - ipow 2 j) * d (j + 1) * (u j * u j) * u (j + 1)) N = P1 := by
      congr 1; funext j; rw [ipow_succ]; grind
    rw [hcongr]; omega
  have hpart2_ge :
      Csum -
      sumN (fun j => ipow 2 j * d (j + 1) * (u j * (u (j + 1) * u (j + 1)))) N -
      sumN (fun j => ipow 2 j * d (j + 2) * (u j * u (j + 1) * u (j + 2))) N ≤
      sumN (fun j => ipow 2 j * (dyadicB d u j * u (j + 1) + u j * dyadicB d u (j + 1))) N := by
    rw [← sumN_sub, ← sumN_sub]
    apply sumN_le_sumN
    intro j hj
    cases j with
    | zero => simp only [dyadicB]; grind
    | succ k =>
      simp only [dyadicB]
      have hextra : 0 ≤ ipow 2 (k + 1) * (d (k + 1) * (u k * u k) * u (k + 2)) :=
        Int.mul_nonneg (ipow_nonneg 2 (by omega) (k + 1))
          (Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg D hDnn (k + 1)) (sq_nonneg (u k)))
            (hpos (k + 2) (by omega)))
      grind
  have hC_shift1 : (2 * D) * S1 ≤ Csum := by
    change (2 * D) * sumN (fun j => ipow 2 j * d (j + 1) * (u (j + 1) * u (j + 1) * u (j + 1))) N ≤ Csum
    rw [← sumN_mul_left]
    have hshift_eq : sumN (fun j => (2 * D) * (ipow 2 j * d (j + 1) * (u (j + 1) * u (j + 1) * u (j + 1)))) N =
        sumN (fun j => ipow 2 (j + 1) * d (j + 2) * (u (j + 1) * u (j + 1) * u (j + 1))) N := by
      congr 1; funext j; simp only [d, ipow_succ]; grind
    rw [hshift_eq]
    cases N with
    | zero => simp [Csum, sumN]
    | succ m =>
      rw [sumN_succ]
      have hlast : ipow 2 (m + 1) * d (m + 2) * (u (m + 1) * u (m + 1) * u (m + 1)) = 0 := by
        rw [hsupp0]; simp
      rw [hlast]
      have h0nn : 0 ≤ ipow 2 0 * d 1 * (u 0 * u 0 * u 0) :=
        Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg 2 (by omega) 0) (ipow_nonneg D hDnn 1))
          (Int.mul_nonneg (sq_nonneg (u 0)) (hpos 0 (by omega)))
      have hs := sumN_shift_le (fun j => ipow 2 j * d (j + 1) * (u j * u j * u j)) m h0nn
      have hadd0 : sumN (fun j => ipow 2 (j + 1) * d (j + 2) * (u (j + 1) * u (j + 1) * u (j + 1))) m + 0 =
          sumN (fun j => ipow 2 (j + 1) * d (j + 2) * (u (j + 1) * u (j + 1) * u (j + 1))) m := by omega
      rw [hadd0]; exact hs
  have hC_shift2 : (4 * D * D) * S2 ≤ Csum := by
    change (4 * D * D) * sumN (fun j => ipow 2 j * d (j + 1) * (u (j + 2) * u (j + 2) * u (j + 2))) N ≤ Csum
    rw [← sumN_mul_left]
    have hshift_eq : sumN (fun j => (4 * D * D) * (ipow 2 j * d (j + 1) * (u (j + 2) * u (j + 2) * u (j + 2)))) N =
        sumN (fun j => ipow 2 (j + 2) * d (j + 3) * (u (j + 2) * u (j + 2) * u (j + 2))) N := by
      congr 1; funext j; simp only [d, ipow_succ]; grind
    rw [hshift_eq]
    cases N with
    | zero => simp [Csum, sumN]
    | succ m =>
      cases m with
      | zero =>
        simp only [Csum, sumN]
        have hl : u 2 = 0 := hsupp1
        rw [hl]; simp
        exact Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg 2 (by omega) 0) (ipow_nonneg D hDnn 1))
          (Int.mul_nonneg (sq_nonneg (u 0)) (hpos 0 (by omega)))
      | succ r =>
        rw [sumN_succ, sumN_succ]
        have hl1 : u (r + 2) = 0 := hsupp0
        have hl2 : u (r + 3) = 0 := hsupp1
        rw [hl1, hl2]; simp
        have hf : ∀ j, j < r + 2 → 0 ≤ ipow 2 j * d (j + 1) * (u j * u j * u j) :=
          fun j hj => Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg 2 (by omega) j)
            (ipow_nonneg D hDnn (j + 1))) (Int.mul_nonneg (sq_nonneg (u j)) (hpos j (by omega)))
        have s1 := sumN_shift_le (fun j => ipow 2 (j + 1) * d (j + 2) * (u (j + 1) * u (j + 1) * u (j + 1))) r (hf 1 (by omega))
        have s2 := sumN_shift_le (fun j => ipow 2 j * d (j + 1) * (u j * u j * u j)) (r + 1) (hf 0 (by omega))
        exact Int.le_trans s1 s2
  have hneg1 : 96 * sumN (fun j => ipow 2 j * d (j + 1) * (u j * (u (j + 1) * u (j + 1)))) N ≤
      8 * Csum + 128 * S1 := by
    change 96 * sumN _ N ≤ 8 * sumN _ N + 128 * sumN _ N
    rw [← sumN_mul_left, ← sumN_mul_left, ← sumN_mul_left, ← sumN_add]
    apply sumN_le_sumN; intro j hj
    have hc := cubic_absorber_1 (hpos j (by omega)) (hpos (j + 1) (by omega))
    have hm := Int.mul_le_mul_of_nonneg_left hc
      (Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (ipow_nonneg D hDnn (j + 1)))
    grind
  have hneg2 : 96 * sumN (fun j => ipow 2 j * d (j + 2) * (u j * u (j + 1) * u (j + 2))) N ≤
      768 * P1 + (D * D) * S1 + (2 * (D * D)) * S2 := by
    change 96 * sumN _ N ≤ 768 * sumN _ N + (D * D) * sumN _ N + (2 * (D * D)) * sumN _ N
    rw [← sumN_mul_left, ← sumN_mul_left, ← sumN_mul_left, ← sumN_mul_left, ← sumN_add, ← sumN_add]
    apply sumN_le_sumN; intro j hj
    have ht := trilinear_absorber_int (D := D) (a := u j) (hpos (j + 1) (by omega)) (hpos (j + 2) (by omega))
    have hm := Int.mul_le_mul_of_nonneg_left ht
      (Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (ipow_nonneg D hDnn (j + 1)))
    have hd2 : d (j + 2) = d (j + 1) * D := ipow_succ D (j + 1)
    rw [hd2]; grind
  have hb1 : 128 * S1 ≤ 4 * Csum := by
    have h1 : 128 * S1 ≤ 4 * ((2 * D) * S1) := by
      have := Int.mul_le_mul_of_nonneg_right (by omega : (128 : Int) ≤ 4 * (2 * D)) hS1nn; grind
    omega
  have hb2 : (D * D) * S1 ≤ 32 * Csum := by
    have h1 : D * D ≤ 32 * (2 * D) := by
      have := Int.mul_le_mul_of_nonneg_right hDhi hDnn; grind
    have h2 := Int.mul_le_mul_of_nonneg_right h1 hS1nn
    have h3 : (32 * (2 * D)) * S1 = 32 * ((2 * D) * S1) := by grind
    omega
  have hb3 : (2 * (D * D)) * S2 ≤ Csum := by
    have h1 : 2 * (D * D) ≤ 4 * D * D := by have := sq_nonneg D; grind
    have h2 := Int.mul_le_mul_of_nonneg_right h1 hS2nn
    omega
  have hV4_96 : 48 * Csum ≤ 96 * cheskidovV4Dot (dyadicB d u) u N := by
    simp only [cheskidovV4Dot]; rw [hpart1]; omega
  change Csum ≤ 2 * cheskidovV4Dot (dyadicB d u) u N
  omega

/-- Helper: Exact Holder lower bound `(D^2 - 2) * V4^3 <= 125 * Csum^2` uniformly in `N`. -/
theorem cheskidov_holder_v4_le_csum_sq
    (D : Int) (u : Nat → Int) (N : Nat)
    (hDlo : 2 ≤ D)
    (hpos : ∀ j, j < N + 1 → 0 ≤ u j)
    (hsupp0 : u N = 0) :
    let Csum := sumN (fun j => ipow 2 j * ipow D (j + 1) * (u j * u j * u j)) N
    (D * D - 2) * (cheskidovV4 u N * cheskidovV4 u N * cheskidovV4 u N) ≤ 125 * (Csum * Csum) := by
  intro Csum
  let d := ipow D
  let Y := cheskidovY u N
  have hDnn : 0 ≤ D := by omega
  have hD2pos : 0 < D * D := Int.mul_pos (by omega) (by omega)
  have hYeq : Y = sumN (fun j => ipow 2 j * (u j * u j)) N := by
    simp only [Y, cheskidovY, sumN_succ, hsupp0]; simp
  have hV4_le := (cheskidov_functional_equivalence u N hpos).2
  have hYnn : 0 ≤ Y := sumN_nonneg _ (N + 1) (fun j _ =>
    Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (sq_nonneg (u j)))
  have hV4_nn : 0 ≤ cheskidovV4 u N := by
    have := (cheskidov_functional_equivalence u N hpos).1; omega
  let S := ipow (D * D) N
  have hSpos : 0 < S := ipow_pos (D * D) hD2pos N
  have hholder := discrete_holder_3_int
    (fun j => S * (ipow 2 j * (u j * u j)))
    (fun j => ipow 2 j * ipow (D * D) (N - 1 - j))
    (fun j => S * (ipow 2 j * d (j + 1) * (u j * u j * u j)))
    N
    (fun j _ => Int.mul_nonneg (Int.le_of_lt hSpos) (Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (sq_nonneg (u j))))
    (fun j _ => Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (ipow_nonneg (D * D) (Int.le_of_lt hD2pos) (N - 1 - j)))
    (fun j hj => Int.mul_nonneg (Int.le_of_lt hSpos)
      (Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (ipow_nonneg D hDnn (j + 1)))
        (Int.mul_nonneg (sq_nonneg (u j)) (hpos j (by omega)))))
    (fun j hj => by
      have hpowD : d (j + 1) * d (j + 1) = ipow (D * D) (j + 1) := (ipow_mul D D (j + 1)).symm
      have hsplit : (N - 1 - j) + (j + 1) = N := by omega
      have hDsum : ipow (D * D) (N - 1 - j) * (d (j + 1) * d (j + 1)) = S := by
        rw [hpowD, ← ipow_add, hsplit]
      have heq : (S * (ipow 2 j * (u j * u j))) * (S * (ipow 2 j * (u j * u j))) *
                 (S * (ipow 2 j * (u j * u j))) =
                 (ipow 2 j * ipow (D * D) (N - 1 - j)) *
                 ((S * (ipow 2 j * d (j + 1) * (u j * u j * u j))) *
                  (S * (ipow 2 j * d (j + 1) * (u j * u j * u j)))) := by
        calc (S * (ipow 2 j * (u j * u j))) * (S * (ipow 2 j * (u j * u j))) *
             (S * (ipow 2 j * (u j * u j)))
            = S * (S * S) * (ipow 2 j * ipow 2 j * ipow 2 j) * ((u j * u j) * (u j * u j) * (u j * u j)) := by grind
          _ = (ipow (D * D) (N - 1 - j) * (d (j + 1) * d (j + 1))) * (S * S) *
              (ipow 2 j * ipow 2 j * ipow 2 j) * ((u j * u j) * (u j * u j) * (u j * u j)) := by rw [hDsum]
          _ = (ipow 2 j * ipow (D * D) (N - 1 - j)) *
              ((S * (ipow 2 j * d (j + 1) * (u j * u j * u j))) *
               (S * (ipow 2 j * d (j + 1) * (u j * u j * u j)))) := by grind
      omega)
  rw [sumN_mul_left S, sumN_mul_left S] at hholder
  rw [← hYeq] at hholder
  let Pgeom := sumN (fun j => ipow 2 j * ipow (D * D) (N - 1 - j)) N
  have hgeom : (D * D - 2) * Pgeom ≤ S := geom_ratio_sum_bound 2 (D * D) (by omega) N
  have hS3_pos : 0 < S * S * S := Int.mul_pos (Int.mul_pos hSpos hSpos) hSpos
  have hD2_nn : 0 ≤ D * D - 2 := by
    have := Int.mul_le_mul_of_nonneg_left hDlo (by omega : (0 : Int) ≤ 2)
    have := Int.mul_le_mul_of_nonneg_right hDlo hDnn
    omega
  have hY3_scaled : (S * S * S) * ((D * D - 2) * (Y * Y * Y)) ≤ (S * S * S) * (Csum * Csum) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hholder hD2_nn
    have h2 : (D * D - 2) * (Pgeom * ((S * Csum) * (S * Csum))) =
        ((D * D - 2) * Pgeom) * ((S * Csum) * (S * Csum)) := by grind
    have h3 : ((D * D - 2) * Pgeom) * ((S * Csum) * (S * Csum)) ≤ S * ((S * Csum) * (S * Csum)) :=
      Int.mul_le_mul_of_nonneg_right hgeom (sq_nonneg _)
    have h4 : (D * D - 2) * ((S * Y) * (S * Y) * (S * Y)) = (S * S * S) * ((D * D - 2) * (Y * Y * Y)) := by grind
    have h5 : S * ((S * Csum) * (S * Csum)) = (S * S * S) * (Csum * Csum) := by grind
    rw [← h4, ← h5]
    exact Int.le_trans (Int.le_trans h1 (by rw [h2]; exact Int.le_refl _)) h3
  have hY3_le : (D * D - 2) * (Y * Y * Y) ≤ Csum * Csum :=
    Int.le_of_mul_le_mul_left hY3_scaled hS3_pos
  have hV4_cube : cheskidovV4 u N * cheskidovV4 u N * cheskidovV4 u N ≤ 125 * (Y * Y * Y) := by
    have h1 : cheskidovV4 u N * cheskidovV4 u N ≤ (5 * Y) * (5 * Y) := by
      have p1 : cheskidovV4 u N * cheskidovV4 u N ≤ cheskidovV4 u N * (5 * Y) :=
        Int.mul_le_mul_of_nonneg_left hV4_le hV4_nn
      have p2 : cheskidovV4 u N * (5 * Y) ≤ (5 * Y) * (5 * Y) :=
        Int.mul_le_mul_of_nonneg_right hV4_le (by omega : 0 ≤ 5 * Y)
      exact Int.le_trans p1 p2
    have h2 : cheskidovV4 u N * cheskidovV4 u N * cheskidovV4 u N ≤ (5 * Y) * (5 * Y) * (5 * Y) := by
      have p1 : cheskidovV4 u N * cheskidovV4 u N * cheskidovV4 u N ≤ (5 * Y) * (5 * Y) * cheskidovV4 u N :=
        Int.mul_le_mul_of_nonneg_right h1 hV4_nn
      have p2 : (5 * Y) * (5 * Y) * cheskidovV4 u N ≤ (5 * Y) * (5 * Y) * (5 * Y) :=
        Int.mul_le_mul_of_nonneg_left hV4_le (sq_nonneg (5 * Y))
      exact Int.le_trans p1 p2
    grind
  have hm1 := Int.mul_le_mul_of_nonneg_left hV4_cube hD2_nn
  have hm2 : (D * D - 2) * (125 * (Y * Y * Y)) = 125 * ((D * D - 2) * (Y * Y * Y)) := by grind
  omega

/-- Theorem 3d (Exact Supercritical Inviscid Finite-Time Blowup Barrier for `16 <= D <= 64`,
    e.g. `lambda=4, alpha=5/2` [`D=32`] and `lambda=2, alpha=4` [`D=16`]):
    `(D^2 - 2) * V4(u)^3 <= 500 * (V4_dot(u))^2` (uniformly in `N`!). -/
theorem cheskidov_inviscid_blowup_barrier_int
    (D : Int) (u : Nat → Int) (N : Nat)
    (hDlo : 16 ≤ D) (hDhi : D ≤ 64)
    (hpos : ∀ j, j < N + 2 → 0 ≤ u j)
    (hsupp0 : u N = 0) (hsupp1 : u (N + 1) = 0) :
    (D * D - 2) * (cheskidovV4 u N * cheskidovV4 u N * cheskidovV4 u N) ≤
      500 * (cheskidovV4Dot (dyadicB (ipow D) u) u N * cheskidovV4Dot (dyadicB (ipow D) u) u N) := by
  let Csum := sumN (fun j => ipow 2 j * ipow D (j + 1) * (u j * u j * u j)) N
  have hholder : (D * D - 2) * (cheskidovV4 u N * cheskidovV4 u N * cheskidovV4 u N) ≤ 125 * (Csum * Csum) :=
    cheskidov_holder_v4_le_csum_sq D u N (by omega) (fun j hj => hpos j (by omega)) hsupp0
  have hCge : Csum ≤ 2 * cheskidovV4Dot (dyadicB (ipow D) u) u N :=
    cheskidov_nonlinear_cubic_lower_bound_int D u N hDlo hDhi hpos hsupp0 hsupp1
  have hCnn : 0 ≤ Csum := sumN_nonneg _ N (fun j hj =>
    Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (ipow_nonneg D (by omega) (j + 1)))
      (Int.mul_nonneg (sq_nonneg (u j)) (hpos j (by omega))))
  have hVdot_nn : 0 ≤ cheskidovV4Dot (dyadicB (ipow D) u) u N := by omega
  have hC_sq : Csum * Csum ≤ 4 * (cheskidovV4Dot (dyadicB (ipow D) u) u N * cheskidovV4Dot (dyadicB (ipow D) u) u N) := by
    have p1 := Int.mul_le_mul_of_nonneg_left hCge hCnn
    have p2 := Int.mul_le_mul_of_nonneg_right hCge (by omega : 0 ≤ 2 * cheskidovV4Dot (dyadicB (ipow D) u) u N)
    grind
  omega

/-- Theorem 3e (Phase III — Exact Viscous Supercritical Cheskidov Blowup Barrier for `4*K^3 <= D^2`,
    e.g. `lambda=2, alpha=4, theta=1` [`D=16, K=4`] AND `lambda=4, alpha=5/2, theta=1/2` [`D=32, K=4`]):
    Proves uniform-in-`N` viscous penalty absorption AND exact super-quadratic blowup
    `(D^2 - 2) * V4^3 <= 8000 * (V4_dot)^2` whenever `V4^3` exceeds the exact viscous barrier! -/
theorem cheskidov_viscous_blowup_barrier_phase3
    (D K nu : Int) (u : Nat → Int) (N : Nat)
    (hDlo : 16 ≤ D) (hDhi : D ≤ 64)
    (hKpos : 1 ≤ K) (hPhase3 : 4 * (K * K * K) ≤ D * D)
    (hnu : 0 ≤ nu)
    (hpos : ∀ j, j < N + 2 → 0 ≤ u j)
    (hsupp0 : u N = 0) (hsupp1 : u (N + 1) = 0) :
    let d := ipow D
    let kappa := ipow K
    let V4 := cheskidovV4 u N
    let V4dot := cheskidovV4Dot (dyadicDrift d kappa u nu) u N
    let Csum := sumN (fun j => ipow 2 j * d (j + 1) * (u j * u j * u j)) N
    let Mvisc := 512 * ((9 + K) * (9 + K) * (9 + K)) * (nu * nu * nu)
    27 * (D * D) * Csum ≤ 108 * (D * D) * V4dot + Mvisc ∧
    (500 * (Mvisc * Mvisc) ≤ (D * D - 2) * ((27 * (D * D)) * (27 * (D * D))) * (V4 * V4 * V4) →
      0 ≤ V4dot ∧ (D * D - 2) * (V4 * V4 * V4) ≤ 8000 * (V4dot * V4dot)) := by
  intro d kappa V4 V4dot Csum Mvisc
  have hDnn : 0 ≤ D := by omega
  have hKnn : 0 ≤ K := by omega
  let V4dot_NL := cheskidovV4Dot (dyadicB d u) u N
  let V4dot_visc :=
    8 * sumN (fun j => ipow 2 j * (nu * kappa j * (u j * u j))) (N + 1) +
    sumN (fun j => ipow 2 j * (nu * (kappa j + kappa (j + 1)) * (u j * u (j + 1)))) N
  have hsplit : V4dot = V4dot_NL - V4dot_visc := by
    simp only [V4dot, V4dot_NL, V4dot_visc, cheskidovV4Dot]
    have h1 : sumN (fun j => ipow 2 j * (u j * dyadicDrift d kappa u nu j)) (N + 1) =
        sumN (fun j => ipow 2 j * (u j * dyadicB d u j)) (N + 1) -
        sumN (fun j => ipow 2 j * (nu * kappa j * (u j * u j))) (N + 1) := by
      rw [← sumN_sub]; congr 1; funext j; simp [dyadicDrift]; grind
    have h2 : sumN (fun j => ipow 2 j * (dyadicDrift d kappa u nu j * u (j + 1) +
                                         u j * dyadicDrift d kappa u nu (j + 1))) N =
        sumN (fun j => ipow 2 j * (dyadicB d u j * u (j + 1) + u j * dyadicB d u (j + 1))) N -
        sumN (fun j => ipow 2 j * (nu * (kappa j + kappa (j + 1)) * (u j * u (j + 1)))) N := by
      rw [← sumN_sub]; congr 1; funext j; simp [dyadicDrift]; grind
    rw [h1, h2]; omega
  let Wsum := sumN (fun j => ipow 2 j * kappa j * (u j * u j)) N
  have hvisc_le : V4dot_visc ≤ (9 + K) * nu * Wsum := by
    simp only [V4dot_visc]
    have hW1 : sumN (fun j => ipow 2 j * (nu * kappa j * (u j * u j))) (N + 1) = nu * Wsum := by
      rw [sumN_succ, hsupp0]; simp only [Wsum]
      rw [← sumN_mul_left]; simp; congr 1; funext j; grind
    have hcross : 2 * sumN (fun j => ipow 2 j * (nu * (kappa j + kappa (j + 1)) * (u j * u (j + 1)))) N ≤
        2 * ((1 + K) * nu * Wsum) := by
      rw [← sumN_mul_left]
      have hstep1 : sumN (fun j => 2 * (ipow 2 j * (nu * (kappa j + kappa (j + 1)) * (u j * u (j + 1))))) N ≤
          sumN (fun j => ipow 2 j * nu * (1 + K) * kappa j * (u j * u j) +
                         ipow 2 j * nu * (1 + K) * kappa j * (u (j + 1) * u (j + 1))) N := by
        apply sumN_le_sumN; intro j _
        have h2 := am_gm_2 (u j) (u (j + 1))
        have hk1 : kappa j + kappa (j + 1) = (1 + K) * kappa j := by
          simp only [kappa, ipow_succ]; grind
        have hfac : 0 ≤ ipow 2 j * nu * (1 + K) * kappa j :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg 2 (by omega) j) hnu) (by omega))
            (ipow_nonneg K hKnn j)
        have hm := Int.mul_le_mul_of_nonneg_left h2 hfac
        rw [hk1]; grind
      have hstep2 :
          sumN (fun j => ipow 2 j * nu * (1 + K) * kappa j * (u j * u j) +
                         ipow 2 j * nu * (1 + K) * kappa j * (u (j + 1) * u (j + 1))) N ≤
          2 * ((1 + K) * nu * Wsum) := by
        rw [sumN_add]
        have ha : sumN (fun j => ipow 2 j * nu * (1 + K) * kappa j * (u j * u j)) N =
            (1 + K) * nu * Wsum := by
          simp only [Wsum]; rw [← sumN_mul_left]; congr 1; funext j; grind
        have hb : sumN (fun j => ipow 2 j * nu * (1 + K) * kappa j * (u (j + 1) * u (j + 1))) N ≤
            (1 + K) * nu * Wsum := by
          have hb1 : sumN (fun j => ipow 2 j * nu * (1 + K) * kappa j * (u (j + 1) * u (j + 1))) N ≤
              sumN (fun j => (1 + K) * nu * (ipow 2 (j + 1) * kappa (j + 1) * (u (j + 1) * u (j + 1)))) N := by
            apply sumN_le_sumN; intro j _
            simp only [kappa, ipow_succ]
            have hnn : 0 ≤ ipow 2 j * nu * (1 + K) * ipow K j * (u (j + 1) * u (j + 1)) :=
              Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg 2 (by omega) j) hnu)
                (by omega)) (ipow_nonneg K hKnn j)) (sq_nonneg (u (j + 1)))
            have h12K : 1 ≤ 2 * K := by omega
            have hm := Int.mul_le_mul_of_nonneg_left h12K hnn
            grind
          rw [sumN_mul_left] at hb1
          have hb2 : sumN (fun j => ipow 2 (j + 1) * kappa (j + 1) * (u (j + 1) * u (j + 1))) N ≤ Wsum := by
            cases N with
            | zero => simp [Wsum, sumN]
            | succ m =>
              rw [sumN_succ]
              have hl : ipow 2 (m + 1) * kappa (m + 1) * (u (m + 1) * u (m + 1)) = 0 := by
                rw [hsupp0]; simp
              rw [hl]
              have hs := sumN_shift_le (fun j => ipow 2 j * kappa j * (u j * u j)) m
                (Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg 2 (by omega) 0) (ipow_nonneg K hKnn 0)) (sq_nonneg (u 0)))
              have hadd0 : sumN (fun j => ipow 2 (j + 1) * kappa (j + 1) * (u (j + 1) * u (j + 1))) m + 0 =
                  sumN (fun j => ipow 2 (j + 1) * kappa (j + 1) * (u (j + 1) * u (j + 1))) m := by omega
              rw [hadd0]; exact hs
          have hm := Int.mul_le_mul_of_nonneg_left hb2 (Int.mul_nonneg (by omega : 0 ≤ 1 + K) hnu)
          exact Int.le_trans hb1 hm
        omega
      omega
    rw [hW1]; grind
  -- Cubic absorption of viscosity: 27 * D^2 * (4*(9+K)*nu*Wsum) <= 27 * D^2 * Csum + Mvisc!
  have h2N_pos : 0 < ipow 2 N := ipow_pos 2 (by omega) N
  have hcub_sum : 27 * (D * D) * (4 * ((9 + K) * nu * Wsum)) ≤ 27 * (D * D) * Csum + Mvisc := by
    apply Int.le_of_mul_le_mul_left _ h2N_pos
    have hterm : ∀ j, j < N →
        ipow 2 N * (27 * (D * D) * (4 * ((9 + K) * nu * (ipow 2 j * kappa j * (u j * u j))))) ≤
        ipow 2 N * (27 * (D * D) * (ipow 2 j * d (j + 1) * (u j * u j * u j))) +
        256 * ((9 + K) * (9 + K) * (9 + K)) * (nu * nu * nu) * (2 * ipow 2 (N - 1 - j)) := by
      intro j hj
      let Aj := 4 * (9 + K) * nu * (ipow 2 j * kappa j)
      let Bj := ipow 2 j * d (j + 1)
      have hAj : 0 ≤ Aj :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) hnu)
          (Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (ipow_nonneg K hKnn j))
      have hBj : 0 < Bj := Int.mul_pos (ipow_pos 2 (by omega) j) (ipow_pos D (by omega) (j + 1))
      have hca := cubic_visc_absorb hAj (Int.le_of_lt hBj) (hpos j (by omega))
      have hB2_pos : 0 < (ipow 2 j * d j) * (ipow 2 j * d j) :=
        Int.mul_pos (Int.mul_pos (ipow_pos 2 (by omega) j) (ipow_pos D (by omega) j))
          (Int.mul_pos (ipow_pos 2 (by omega) j) (ipow_pos D (by omega) j))
      apply Int.le_of_mul_le_mul_left _ hB2_pos
      -- Since 4 * K^3 <= D^2, ipow (4 * K^3) j <= ipow (D^2) j = (d j)^2!
      have hpow_p3 : ipow (4 * (K * K * K)) j ≤ d j * d j := by
        have h1 := ipow_mono (Int.mul_nonneg (by omega) (Int.mul_nonneg (sq_nonneg K) hKnn)) hPhase3 j
        have h2 : ipow (D * D) j = d j * d j := ipow_mul D D j
        omega
      have hpow_expand : ipow (4 * (K * K * K)) j = (ipow 2 j * ipow 2 j) * (kappa j * kappa j * kappa j) := by
        rw [ipow_mul 4 (K * K * K) j]
        have h4 : ipow 4 j = ipow 2 j * ipow 2 j := ipow_mul 2 2 j
        have hk3 : ipow (K * K * K) j = kappa j * kappa j * kappa j := by
          rw [ipow_mul (K * K) K j, ipow_mul K K j]
        rw [h4, hk3]
      have h2split : ipow 2 N = ipow 2 j * (2 * ipow 2 (N - 1 - j)) := by
        have hadd : j + ((N - 1 - j) + 1) = N := by omega
        rw [← hadd, ipow_add, ipow_succ]; grind
      have hA3_bound :
          ipow 2 N * (4 * (Aj * Aj * Aj)) ≤
          ((ipow 2 j * d j) * (ipow 2 j * d j)) *
            (256 * ((9 + K) * (9 + K) * (9 + K)) * (nu * nu * nu) * (2 * ipow 2 (N - 1 - j))) := by
        have hfac_nn : 0 ≤ 256 * ((9 + K) * (9 + K) * (9 + K)) * (nu * nu * nu) *
                           (ipow 2 j * ipow 2 j * (2 * ipow 2 (N - 1 - j))) :=
          Int.mul_nonneg
            (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (sq_nonneg (9 + K)) (by omega)))
              (Int.mul_nonneg (sq_nonneg nu) hnu))
            (Int.mul_nonneg (sq_nonneg (ipow 2 j)) (Int.mul_nonneg (by omega) (ipow_nonneg 2 (by omega) (N - 1 - j))))
        have hm := Int.mul_le_mul_of_nonneg_left hpow_p3 hfac_nn
        rw [hpow_expand] at hm
        have hl : ipow 2 N * (4 * (Aj * Aj * Aj)) =
            256 * ((9 + K) * (9 + K) * (9 + K)) * (nu * nu * nu) *
            (ipow 2 j * ipow 2 j * (2 * ipow 2 (N - 1 - j))) *
            (ipow 2 j * ipow 2 j * (kappa j * kappa j * kappa j)) := by
          rw [h2split]; simp only [Aj]; grind
        have hr : ((ipow 2 j * d j) * (ipow 2 j * d j)) *
            (256 * ((9 + K) * (9 + K) * (9 + K)) * (nu * nu * nu) * (2 * ipow 2 (N - 1 - j))) =
            256 * ((9 + K) * (9 + K) * (9 + K)) * (nu * nu * nu) *
            (ipow 2 j * ipow 2 j * (2 * ipow 2 (N - 1 - j))) * (d j * d j) := by grind
        rw [hl, hr]; exact hm
      have hca_scaled := Int.mul_le_mul_of_nonneg_left hca (Int.le_of_lt h2N_pos)
      have hBj_eq : Bj * Bj = (ipow 2 j * d j) * (ipow 2 j * d j) * (D * D) := by
        simp only [Bj, d, ipow_succ]; grind
      have h1_eq :
          (ipow 2 j * d j) * (ipow 2 j * d j) *
            (ipow 2 N * (27 * (D * D) * (4 * ((9 + K) * nu * (ipow 2 j * kappa j * (u j * u j)))))) =
          ipow 2 N * (27 * (Bj * Bj) * (Aj * (u j * u j))) := by
        rw [hBj_eq]; simp only [Aj]; grind
      have h2_eq :
          (ipow 2 j * d j) * (ipow 2 j * d j) *
            (ipow 2 N * (27 * (D * D) * (ipow 2 j * d (j + 1) * (u j * u j * u j)))) =
          ipow 2 N * (27 * (Bj * Bj) * (Bj * (u j * u j * u j))) := by
        rw [hBj_eq]; simp only [Bj]; grind
      rw [Int.mul_add, h1_eq, h2_eq]
      grind
    have hsum_all := sumN_le_sumN _ _ N hterm
    rw [sumN_add] at hsum_all
    have hlhs : sumN (fun j => ipow 2 N * (27 * (D * D) * (4 * ((9 + K) * nu * (ipow 2 j * kappa j * (u j * u j)))))) N =
        ipow 2 N * (27 * (D * D) * (4 * ((9 + K) * nu * Wsum))) := by
      simp only [Wsum]
      rw [← sumN_mul_left, ← sumN_mul_left, ← sumN_mul_left, ← sumN_mul_left]
    have hrhs1 : sumN (fun j => ipow 2 N * (27 * (D * D) * (ipow 2 j * d (j + 1) * (u j * u j * u j)))) N =
        ipow 2 N * (27 * (D * D) * Csum) := by
      simp only [Csum]
      rw [← sumN_mul_left, ← sumN_mul_left]
    have hgeom2 : sumN (fun j => ipow 2 (N - 1 - j)) N ≤ ipow 2 N := by
      have hg := geom_ratio_sum_bound 1 2 (by omega) N
      have h1 : sumN (fun j => ipow 1 j * ipow 2 (N - 1 - j)) N = sumN (fun j => ipow 2 (N - 1 - j)) N := by
        congr 1; funext j
        have hp1 : ipow 1 j = 1 := by
          induction j with
          | zero => rfl
          | succ m ihm => rw [ipow_succ, ihm]; simp
        rw [hp1]; simp
      rw [h1] at hg; omega
    have hrhs2 : sumN (fun j => 256 * ((9 + K) * (9 + K) * (9 + K)) * (nu * nu * nu) * (2 * ipow 2 (N - 1 - j))) N ≤
        ipow 2 N * Mvisc := by
      have hrew : sumN (fun j => 256 * ((9 + K) * (9 + K) * (9 + K)) * (nu * nu * nu) * (2 * ipow 2 (N - 1 - j))) N =
          Mvisc * sumN (fun j => ipow 2 (N - 1 - j)) N := by
        simp only [Mvisc]; rw [← sumN_mul_left]; congr 1; funext j; grind
      rw [hrew]
      have hMnn : 0 ≤ Mvisc :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (sq_nonneg (9 + K)) (by omega)))
          (Int.mul_nonneg (sq_nonneg nu) hnu)
      have hm := Int.mul_le_mul_of_nonneg_left hgeom2 hMnn
      grind
    rw [hlhs, hrhs1] at hsum_all
    rw [Int.mul_add]
    omega
  -- Part 1: combine 2 * Csum <= 4 * V4dot_NL with hsplit & hcub_sum!
  have hNL : Csum ≤ 2 * V4dot_NL :=
    cheskidov_nonlinear_cubic_lower_bound_int D u N hDlo hDhi hpos hsupp0 hsupp1
  have hpart1 : 27 * (D * D) * Csum ≤ 108 * (D * D) * V4dot + Mvisc := by
    have hD2_nn : 0 ≤ 27 * (D * D) := Int.mul_nonneg (by omega) (sq_nonneg D)
    have h1 := Int.mul_le_mul_of_nonneg_left (by omega : 2 * Csum ≤ 4 * V4dot_NL) hD2_nn
    have h2 := Int.mul_le_mul_of_nonneg_left (by omega : 4 * V4dot_visc ≤ 4 * ((9 + K) * nu * Wsum)) hD2_nn
    have h3 : 27 * (D * D) * (4 * V4dot_NL) - 27 * (D * D) * (4 * V4dot_visc) = 108 * (D * D) * V4dot := by
      rw [hsplit]; grind
    have h4 : 27 * (D * D) * (2 * Csum) = 2 * (27 * (D * D) * Csum) := by grind
    omega
  refine ⟨hpart1, ?_⟩
  -- Part 2: above viscous threshold => V4dot >= 0 and (D^2 - 2) * V4^3 <= 8000 * V4dot^2!
  intro hthresh
  have hholder : (D * D - 2) * (V4 * V4 * V4) ≤ 125 * (Csum * Csum) :=
    cheskidov_holder_v4_le_csum_sq D u N (by omega) (fun j hj => hpos j (by omega)) hsupp0
  have hCnn : 0 ≤ Csum := sumN_nonneg _ N (fun j hj =>
    Int.mul_nonneg (Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (ipow_nonneg D hDnn (j + 1)))
      (Int.mul_nonneg (sq_nonneg (u j)) (hpos j (by omega))))
  have hMnn : 0 ≤ Mvisc :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (sq_nonneg (9 + K)) (by omega)))
      (Int.mul_nonneg (sq_nonneg nu) hnu)
  -- From hthresh & hholder: 500 * Mvisc^2 <= (D^2-2)*(27*D^2)^2*V4^3 <= 125 * (27*D^2*Csum)^2
  -- So 4 * Mvisc^2 <= (27*D^2*Csum)^2 => 2 * Mvisc <= 27 * D^2 * Csum!
  have h4M2 : (2 * Mvisc) * (2 * Mvisc) ≤ (27 * (D * D) * Csum) * (27 * (D * D) * Csum) := by
    have hmul := Int.mul_le_mul_of_nonneg_left hholder (sq_nonneg (27 * (D * D)))
    have e1 : (27 * (D * D)) * (27 * (D * D)) * ((D * D - 2) * (V4 * V4 * V4)) =
        (D * D - 2) * ((27 * (D * D)) * (27 * (D * D))) * (V4 * V4 * V4) := by grind
    have e2 : (27 * (D * D)) * (27 * (D * D)) * (125 * (Csum * Csum)) =
        125 * ((27 * (D * D) * Csum) * (27 * (D * D) * Csum)) := by grind
    grind
  have h2M_le : 2 * Mvisc ≤ 27 * (D * D) * Csum := by
    by_cases h : 2 * Mvisc ≤ 27 * (D * D) * Csum
    · exact h
    · have hlt : 27 * (D * D) * Csum < 2 * Mvisc := by omega
      have hnn : 0 ≤ 27 * (D * D) * Csum := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg D)) hCnn
      have hsq_lt : (27 * (D * D) * Csum) * (27 * (D * D) * Csum) < (2 * Mvisc) * (2 * Mvisc) := by
        have p1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hnn
        have p2 := Int.mul_lt_mul_of_pos_right hlt (by omega : 0 < 2 * Mvisc)
        omega
      omega
  -- Now 27*D^2*Csum <= 216*D^2*V4dot => Csum <= 8 * V4dot!
  have hD2pos : 0 < 27 * (D * D) := Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
  have hC_le_8V : Csum ≤ 8 * V4dot := by
    have h1 : 27 * (D * D) * Csum ≤ 27 * (D * D) * (8 * V4dot) := by grind
    exact Int.le_of_mul_le_mul_left h1 hD2pos
  have hVdot_nn : 0 ≤ V4dot := by omega
  refine ⟨hVdot_nn, ?_⟩
  have hC_sq : Csum * Csum ≤ 64 * (V4dot * V4dot) := by
    have p1 := Int.mul_le_mul_of_nonneg_left hC_le_8V hCnn
    have p2 := Int.mul_le_mul_of_nonneg_right hC_le_8V (by omega : 0 ≤ 8 * V4dot)
    grind
  omega

/-- Theorem 3f (Exact Riccati Telescoping Reciprocal Finite-Time Blowup Upper Bound):
    If a positive sequence `Z_k > 0` satisfies the super-quadratic growth step
    `S * (Z_{k+1} - Z_k) >= c * dt_k * Z_k * Z_{k+1}` for all `k < M` (with scale `S > 0, c > 0`),
    then the total elapsed time `T_M = ∑_{k=0}^{M-1} dt_k` MUST strictly satisfy
    `c * T_M * Z_0 < S` (i.e., finite-time blowup occurs strictly before `T* = S / (c * Z_0)`!). -/
theorem riccati_finite_time_blowup_bound
    (Z dt : Nat → Int) (S c : Int) (M : Nat)
    (hS : 0 < S)
    (hZ : ∀ k, k ≤ M → 0 < Z k)
    (hstep : ∀ k, k < M → c * dt k * Z k * Z (k + 1) ≤ S * (Z (k + 1) - Z k)) :
    c * sumN dt M * Z 0 < S := by
  -- Prove by induction on M: Z M * (c * sumN dt M * Z 0) <= S * (Z M - Z 0)
  have htel : ∀ m, m ≤ M → Z m * (c * sumN dt m * Z 0) ≤ S * (Z m - Z 0) := by
    intro m hm
    induction m with
    | zero => simp [sumN]
    | succ k ih =>
      have hk := ih (by omega)
      have hZk : 0 < Z k := hZ k (by omega)
      have hZk1 : 0 < Z (k + 1) := hZ (k + 1) hm
      have hZ0 : 0 < Z 0 := hZ 0 (by omega)
      have hsk := hstep k (by omega)
      -- Multiply hk by Z (k + 1) > 0, multiply hsk by Z 0 > 0, add, cancel Z k > 0!
      have h1 := Int.mul_le_mul_of_nonneg_left hk (Int.le_of_lt hZk1)
      have h2 := Int.mul_le_mul_of_nonneg_left hsk (Int.le_of_lt hZ0)
      have hcomb : Z k * (Z (k + 1) * (c * sumN dt (k + 1) * Z 0)) ≤
          Z k * (S * (Z (k + 1) - Z 0)) := by
        rw [sumN_succ]; grind
      exact Int.le_of_mul_le_mul_left hcomb hZk
  have hM := htel M (Nat.le_refl M)
  have hZM : 0 < Z M := hZ M (Nat.le_refl M)
  have hZ0 : 0 < Z 0 := hZ 0 (by omega)
  have hstrict : Z M * (c * sumN dt M * Z 0) < Z M * S := by
    have : 0 < S * Z 0 := Int.mul_pos hS hZ0
    grind
  exact Int.lt_of_mul_lt_mul_left hstrict (Int.le_of_lt hZM)

/-! ==========================================================================
    PART 5: Exact Beale-Kato-Majda (BKM) Discrete Shell Blowup Criteria
    ========================================================================== -/

/-- Theorem 4a (Inviscid + Viscous Dyadic Beale-Kato-Majda Shell Criterion, ANY `nu >= 0`, ANY `W > 1`):
    If `|d_{j+1} * u_j| <= M` for all `j < N` (dyadic vorticity supremum bound), then for EVERY
    Sobolev weight `w_j = W^j` (`W > 1`):
        `W * (2 * dPhi_W/dt) <= (W^2 - 1) * M * (2 * Phi_W)`! -/
theorem inviscid_bkm_shell_criterion
    (d kappa u : Nat → Int) (W nu M : Int) (N : Nat)
    (hW : 1 < W) (hnu : 0 ≤ nu) (hM : 0 ≤ M)
    (hbc : u (N + 1) = 0)
    (hk : ∀ j, j < N + 1 → 0 ≤ kappa j)
    (hbkm : ∀ j, j < N → -M ≤ d (j + 1) * u j ∧ d (j + 1) * u j ≤ M) :
    let w := ipow W
    let dPhi2 := 2 * sumN (fun j => w j * (u j * dyadicDrift d kappa u nu j)) (N + 1)
    let Phi2 := sumN (fun j => w j * (u j * u j)) (N + 1)
    W * dPhi2 ≤ (W * W - 1) * M * Phi2 := by
  intro w dPhi2 Phi2
  have hWpos : 0 < W := by omega
  have hWnn : 0 ≤ W := by omega
  have hsplit : sumN (fun j => w j * (u j * dyadicDrift d kappa u nu j)) (N + 1) =
      sumN (fun j => w j * (u j * dyadicB d u j)) (N + 1) -
      sumN (fun j => nu * w j * kappa j * (u j * u j)) (N + 1) := by
    rw [← sumN_sub]; congr 1; funext j; simp [dyadicDrift]; grind
  have hvisc_nn : 0 ≤ sumN (fun j => nu * w j * kappa j * (u j * u j)) (N + 1) :=
    sumN_nonneg _ (N + 1) (fun j hj =>
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hnu (ipow_nonneg W hWnn j)) (hk j hj)) (sq_nonneg (u j)))
  have hwe := weighted_enstrophy_derivative w d u N
  have hbc0 : w N * shellFlux d u N = 0 := by simp [shellFlux, hbc]
  rw [hbc0] at hwe
  -- Termwise: 2 * W * (w_{j+1} - w_j) * (d_{j+1} u_j) * u_j * u_{j+1}
  --   <= (W - 1) * M * (W * w_j * u_j^2 + w_{j+1} * u_{j+1}^2)!
  have hterm : ∀ j, j < N →
      2 * W * ((w (j + 1) - w j) * d (j + 1) * (u j * u j) * u (j + 1)) ≤
      (W - 1) * M * (W * (w j * (u j * u j)) + w (j + 1) * (u (j + 1) * u (j + 1))) := by
    intro j hj
    have hdiff : w (j + 1) - w j = (W - 1) * w j := by simp only [w, ipow_succ]; grind
    have hdu := hbkm j hj
    have hprod_le : 2 * (d (j + 1) * u j) * (u j * u (j + 1)) ≤ M * (u j * u j + u (j + 1) * u (j + 1)) := by
      have h1 : -(M * (u j * u j + u (j + 1) * u (j + 1))) ≤ 2 * (d (j + 1) * u j) * (u j * u (j + 1)) ∧
                2 * (d (j + 1) * u j) * (u j * u (j + 1)) ≤ M * (u j * u j + u (j + 1) * u (j + 1)) := by
        have habs_uv : -(u j * u j + u (j + 1) * u (j + 1)) ≤ 2 * u j * u (j + 1) ∧
                       2 * u j * u (j + 1) ≤ u j * u j + u (j + 1) * u (j + 1) := by
          have p1 := am_gm_2 (u j) (u (j + 1))
          have p2 := am_gm_2 (u j) (-(u (j + 1)))
          grind
        by_cases hsign : 0 ≤ 2 * u j * u (j + 1)
        · have a1 := Int.mul_le_mul_of_nonneg_right hdu.2 hsign
          have a2 := Int.mul_le_mul_of_nonneg_left habs_uv.2 hM
          have b1 := Int.mul_le_mul_of_nonneg_right hdu.1 hsign
          grind
        · have hneg : 0 ≤ -(2 * u j * u (j + 1)) := by omega
          have a1 := Int.mul_le_mul_of_nonneg_right hdu.1 hneg
          have a2 := Int.mul_le_mul_of_nonneg_left (by omega : -(2 * u j * u (j + 1)) ≤ u j * u j + u (j + 1) * u (j + 1)) hM
          have b1 := Int.mul_le_mul_of_nonneg_right hdu.2 hneg
          grind
      exact h1.2
    have hfac : 0 ≤ W * ((W - 1) * w j) :=
      Int.mul_nonneg hWnn (Int.mul_nonneg (by omega) (ipow_nonneg W hWnn j))
    have hm := Int.mul_le_mul_of_nonneg_left hprod_le hfac
    have hw1 : w (j + 1) = w j * W := ipow_succ W j
    rw [hdiff, hw1]; grind
  have hsum := sumN_le_sumN _ _ N hterm
  rw [sumN_mul_left (2 * W), sumN_mul_left ((W - 1) * M), sumN_add, sumN_mul_left W] at hsum
  have hPhi_le1 : sumN (fun j => w j * (u j * u j)) N ≤ Phi2 := by
    change sumN (fun j => w j * (u j * u j)) N ≤ sumN (fun j => w j * (u j * u j)) (N + 1)
    rw [sumN_succ]; have : 0 ≤ w N * (u N * u N) := Int.mul_nonneg (ipow_nonneg W hWnn N) (sq_nonneg (u N)); omega
  have hPhi_le2 : sumN (fun j => w (j + 1) * (u (j + 1) * u (j + 1))) N ≤ Phi2 :=
    sumN_shift_le (fun j => w j * (u j * u j)) N
      (Int.mul_nonneg (ipow_nonneg W hWnn 0) (sq_nonneg (u 0)))
  have hbound : (W - 1) * M * (W * sumN (fun j => w j * (u j * u j)) N +
                               sumN (fun j => w (j + 1) * (u (j + 1) * u (j + 1))) N) ≤
      (W * W - 1) * M * Phi2 := by
    have h1 : W * sumN (fun j => w j * (u j * u j)) N +
              sumN (fun j => w (j + 1) * (u (j + 1) * u (j + 1))) N ≤ (W + 1) * Phi2 := by
      have p1 := Int.mul_le_mul_of_nonneg_left hPhi_le1 hWnn
      grind
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.mul_nonneg (by omega : 0 ≤ W - 1) hM)
    grind
  have hdPhi_le : W * dPhi2 ≤
      2 * W * sumN (fun j => (w (j + 1) - w j) * d (j + 1) * (u j * u j) * u (j + 1)) N := by
    simp only [dPhi2]
    have h1 : sumN (fun j => w j * (u j * dyadicDrift d kappa u nu j)) (N + 1) ≤
        sumN (fun j => (w (j + 1) - w j) * d (j + 1) * (u j * u j) * u (j + 1)) N := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ 2 * W)
    grind
  omega

/-- Theorem 4b (Exact Viscous 3D Navier-Stokes BKM Criterion — NO smallness required!):
    For `K = lam^2` and `D^2 <= K^2 * lam` (EXACT equality at 3D NS `alpha = 5/2, theta = 1`!),
    for ANY `nu > 0` and ANY higher Sobolev weight `W > 1` (`H^s, s > 0`):
    if `lam^j * |u_j| <= M1` for every `j <= N`, then our exact two-square algebraic certificate proves:
        `4 * nu^3 * W^2 * K^2 * (2 * dPhi_W/dt) <= (W - 1)^4 * D^4 * M1^4 * (2 * Phi_W)`!
    (Thus NO finite-time blowup in ANY `H^s` without explosion of `sup_j lam^j |u_j|`!) -/
theorem viscous_3d_bkm_shell_criterion_int
    (lam D K W nu M1 : Int) (u : Nat → Int) (N : Nat)
    (hlam : 1 ≤ lam) (hK : K = lam * lam)
    (h3D : D * D ≤ K * K * lam)
    (hW : 1 < W) (hnu : 0 < nu)
    (hbc : u (N + 1) = 0)
    (hbkm : ∀ j, j < N → ipow K j * (u j * u j) ≤ M1 * M1) :
    let w := ipow W
    let dPhi2 := 2 * sumN (fun j => w j * (u j * dyadicDrift (ipow D) (ipow K) u nu j)) (N + 1)
    let Phi2 := sumN (fun j => w j * (u j * u j)) (N + 1)
    4 * (nu * nu * nu) * (W * W) * (K * K) * dPhi2 ≤
      ((W - 1) * (W - 1) * (W - 1) * (W - 1)) * ((D * D) * (D * D)) * ((M1 * M1) * (M1 * M1)) * Phi2 := by
  intro w dPhi2 Phi2
  have hKpos : 0 < K := by rw [hK]; exact Int.mul_pos (by omega) (by omega)
  have hKnn : 0 ≤ K := Int.le_of_lt hKpos
  have hWpos : 0 < W := by omega
  have hWnn : 0 ≤ W := by omega
  have hsplit : sumN (fun j => w j * (u j * dyadicDrift (ipow D) (ipow K) u nu j)) (N + 1) =
      sumN (fun j => w j * (u j * dyadicB (ipow D) u j)) (N + 1) -
      sumN (fun j => nu * w j * ipow K j * (u j * u j)) (N + 1) := by
    rw [← sumN_sub]; congr 1; funext j; simp [dyadicDrift]; grind
  have hwe := weighted_enstrophy_derivative w (ipow D) u N
  have hbc0 : w N * shellFlux (ipow D) u N = 0 := by simp [shellFlux, hbc]
  rw [hbc0] at hwe
  -- Split total viscous dissipation 2 * ∑ nu w_j K^j u_j^2 >= ∑_{j<N} (nu w_j K^j u_j^2 + nu w_{j+1} K^{j+1} u_{j+1}^2)
  let hf : Nat → Int := fun j => nu * w j * ipow K j * (u j * u j)
  have hf_nn : ∀ j, j < N + 1 → 0 ≤ hf j := fun j _ =>
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hnu) (ipow_nonneg W hWnn j))
      (ipow_nonneg K hKnn j)) (sq_nonneg (u j))
  have hdiss_ge : sumN (fun j => hf j + hf (j + 1)) N ≤ 2 * sumN hf (N + 1) := by
    rw [sumN_add]
    have h1 : sumN hf N ≤ sumN hf (N + 1) := by
      rw [sumN_succ]; have := hf_nn N (Nat.lt_succ_self N); omega
    have h2 : sumN (fun j => hf (j + 1)) N ≤ sumN hf (N + 1) :=
      sumN_shift_le hf N (hf_nn 0 (by omega))
    omega
  -- Now prove pairwise two-square inequality for EVERY j < N:
  -- 4 * nu^3 * W^2 * K^2 * [ 2 * (w_{j+1} - w_j) * d_{j+1} * u_j^2 * u_{j+1} - hf j - hf (j+1) ]
  --   <= (W - 1)^4 * D^4 * M1^4 * (w_j * u_j^2) !
  let Crate := ((W - 1) * (W - 1) * (W - 1) * (W - 1)) * ((D * D) * (D * D)) * ((M1 * M1) * (M1 * M1))
  let Cscale := 4 * (nu * nu * nu) * (W * W) * (K * K)
  have hCscale_pos : 0 < Cscale :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (Int.mul_pos (Int.mul_pos hnu hnu) hnu))
      (Int.mul_pos hWpos hWpos)) (Int.mul_pos hKpos hKpos)
  have hpair : ∀ j, j < N →
      Cscale * (2 * (w (j + 1) - w j) * ipow D (j + 1) * (u j * u j) * u (j + 1) - hf j - hf (j + 1)) ≤
      Crate * (w j * (u j * u j)) := by
    intro j hj
    -- Step 1 (Square 1 in u_{j+1}): multiply by S1 = nu * w_{j+1} * K^{j+1} > 0
    let S1 := nu * w (j + 1) * ipow K (j + 1)
    have hS1pos : 0 < S1 := Int.mul_pos (Int.mul_pos hnu (ipow_pos W hWpos (j + 1))) (ipow_pos K hKpos (j + 1))
    have hsq1 : 0 ≤ (S1 * u (j + 1) - (w (j + 1) - w j) * ipow D (j + 1) * (u j * u j)) *
                     (S1 * u (j + 1) - (w (j + 1) - w j) * ipow D (j + 1) * (u j * u j)) := sq_nonneg _
    have hstep1_scaled :
        S1 * (2 * (w (j + 1) - w j) * ipow D (j + 1) * (u j * u j) * u (j + 1) - hf (j + 1)) ≤
        ((w (j + 1) - w j) * (w (j + 1) - w j)) * (ipow D (j + 1) * ipow D (j + 1)) *
        ((u j * u j) * (u j * u j)) := by
      simp only [hf, S1]; grind
    -- Rewrite RHS using (D^2)^j <= (K^2 * lam)^j and K^j * u_j^2 <= M1^2:
    have hD2j : ipow D j * ipow D j ≤ (ipow K j * ipow K j) * ipow lam j := by
      have h1 : ipow D j * ipow D j = ipow (D * D) j := (ipow_mul D D j).symm
      have h2 := ipow_mono (sq_nonneg D) h3D j
      have h3 : ipow (K * K * lam) j = (ipow K j * ipow K j) * ipow lam j := by
        rw [ipow_mul (K * K) lam j, ipow_mul K K j]
      omega
    have hD_u : ipow D j * ipow D j * (u j * u j) ≤ ipow K j * ipow lam j * (M1 * M1) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hD2j (sq_nonneg (u j))
      have h2 := Int.mul_le_mul_of_nonneg_left (hbkm j hj)
        (Int.mul_nonneg (ipow_nonneg K hKnn j) (ipow_nonneg lam (by omega) j))
      grind
    -- Cancel common positive factor w j * K^{j+1} -> get:
    -- nu * W * K * (2 * (w_{j+1} - w_j) * d_{j+1} * u_j^2 * u_{j+1} - hf (j+1))
    --   <= (W - 1)^2 * D^2 * M1^2 * lam^j * (w_j * u_j^2)!
    have hstep1 :
        nu * W * K * (2 * (w (j + 1) - w j) * ipow D (j + 1) * (u j * u j) * u (j + 1) - hf (j + 1)) ≤
        (W - 1) * (W - 1) * (D * D) * (M1 * M1) * ipow lam j * (w j * (u j * u j)) := by
      have hfac_pos : 0 < w j * ipow K j := Int.mul_pos (ipow_pos W hWpos j) (ipow_pos K hKpos j)
      apply Int.le_of_mul_le_mul_left _ hfac_pos
      have hS1eq : (w j * ipow K j) * (nu * W * K) = S1 := by
        simp only [S1, w, ipow_succ]; grind
      have hwdiff : w (j + 1) - w j = (W - 1) * w j := by simp only [w, ipow_succ]; grind
      have hrhs_eq :
          (w j * ipow K j) * ((W - 1) * (W - 1) * (D * D) * (M1 * M1) * ipow lam j * (w j * (u j * u j))) =
          ((W - 1) * (W - 1) * (w j * w j) * (D * D) * (u j * u j)) *
          (ipow K j * ipow lam j * (M1 * M1)) := by grind
      have hlhs_eq :
          ((w (j + 1) - w j) * (w (j + 1) - w j)) * (ipow D (j + 1) * ipow D (j + 1)) *
          ((u j * u j) * (u j * u j)) =
          ((W - 1) * (W - 1) * (w j * w j) * (D * D) * (u j * u j)) *
          (ipow D j * ipow D j * (u j * u j)) := by
        rw [hwdiff, ipow_succ D j]; grind
      have hcoeff_nn : 0 ≤ (W - 1) * (W - 1) * (w j * w j) * (D * D) * (u j * u j) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (sq_nonneg (W - 1)) (sq_nonneg (w j)))
          (sq_nonneg D)) (sq_nonneg (u j))
      have hm := Int.mul_le_mul_of_nonneg_left hD_u hcoeff_nn
      rw [← Int.mul_assoc, hS1eq, hrhs_eq]
      rw [hlhs_eq] at hstep1_scaled
      omega
    -- Step 2 (Square 2 in X = lam^j!):
    -- A * X - B * X^2 <= A^2 / (4 * B) where A = (W-1)^2 * D^2 * M1^2, B = nu^2 * W * K!
    -- Since K^j = (lam^2)^j = (lam^j)^2 = X^2, hf j = nu * w_j * X^2 * u_j^2!
    let A := (W - 1) * (W - 1) * (D * D) * (M1 * M1)
    let B := nu * nu * W * K
    let X := ipow lam j
    have hKj_eq : ipow K j = X * X := by rw [hK]; exact ipow_mul lam lam j
    have hq := quad_complete_sq A B X
    -- Multiply by (w j * (u j * u j)) >= 0!
    have hwu_nn : 0 ≤ w j * (u j * u j) := Int.mul_nonneg (ipow_nonneg W hWnn j) (sq_nonneg (u j))
    have hq_mul := Int.mul_le_mul_of_nonneg_right hq hwu_nn
    have h4B_pos : 0 < 4 * B :=
      Int.mul_pos (by omega) (Int.mul_pos (Int.mul_pos (Int.mul_pos hnu hnu) hWpos) hKpos)
    have hstep1_mul := Int.mul_le_mul_of_nonneg_left hstep1 (Int.le_of_lt h4B_pos)
    have hscale_eq : (4 * B) * (nu * W * K) = Cscale := by simp only [B, Cscale]; grind
    have hA2_eq : A * A = Crate := by simp only [A, Crate]; grind
    have hhf_eq : (nu * W * K) * hf j = B * (X * X) * (w j * (u j * u j)) := by
      simp only [hf, B]; rw [hKj_eq]; grind
    have hsub_eq :
        4 * B * (A * X - B * (X * X)) * (w j * (u j * u j)) =
        4 * B * (A * X * (w j * (u j * u j)) - (nu * W * K) * hf j) := by
      rw [hhf_eq]; grind
    rw [hA2_eq, hsub_eq] at hq_mul
    grind
  have hsum_pair := sumN_le_sumN _ _ N hpair
  rw [sumN_mul_left Cscale, sumN_mul_left Crate] at hsum_pair
  have hPhi_le : sumN (fun j => w j * (u j * u j)) N ≤ Phi2 := by
    change sumN (fun j => w j * (u j * u j)) N ≤ sumN (fun j => w j * (u j * u j)) (N + 1)
    rw [sumN_succ]; have : 0 ≤ w N * (u N * u N) := Int.mul_nonneg (ipow_nonneg W hWnn N) (sq_nonneg (u N)); omega
  have hCrate_nn : 0 ≤ Crate := by
    have hw4 : 0 ≤ (W - 1) * (W - 1) * (W - 1) * (W - 1) := by
      have : (W - 1) * (W - 1) * (W - 1) * (W - 1) = ((W - 1) * (W - 1)) * ((W - 1) * (W - 1)) := by grind
      rw [this]; exact sq_nonneg _
    exact Int.mul_nonneg (Int.mul_nonneg hw4 (sq_nonneg (D * D))) (sq_nonneg (M1 * M1))
  have hR_le := Int.mul_le_mul_of_nonneg_left hPhi_le hCrate_nn
  have hL_le : Cscale * dPhi2 ≤
      Cscale * sumN (fun j => 2 * (w (j + 1) - w j) * ipow D (j + 1) * (u j * u j) * u (j + 1) -
                              hf j - hf (j + 1)) N := by
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt hCscale_pos)
    rw [sumN_sub, sumN_sub]
    have hsub_pair : sumN hf N + sumN (fun j => hf (j + 1)) N =
        sumN (fun j => hf j + hf (j + 1)) N := (sumN_add hf (fun j => hf (j + 1)) N).symm
    have h2nl : sumN (fun j => 2 * (w (j + 1) - w j) * ipow D (j + 1) * (u j * u j) * u (j + 1)) N =
        2 * sumN (fun j => (w (j + 1) - w j) * ipow D (j + 1) * (u j * u j) * u (j + 1)) N := by
      rw [← sumN_mul_left]; congr 1; funext j; grind
    have hhf_eq : sumN (fun j => nu * w j * ipow K j * (u j * u j)) (N + 1) = sumN hf (N + 1) := rfl
    change 2 * sumN (fun j => w j * (u j * dyadicDrift (ipow D) (ipow K) u nu j)) (N + 1) ≤
        sumN (fun j => 2 * (w (j + 1) - w j) * ipow D (j + 1) * (u j * u j) * u (j + 1)) N -
        sumN hf N - sumN (fun j => hf (j + 1)) N
    omega
  exact Int.le_trans (Int.le_trans hL_le hsum_pair) hR_le

/-- Theorem 4c (Exact Discrete Gronwall Exponential Bound):
    If `S * Phi(k+1) <= (S + R) * Phi(k)` with `S > 0, R >= 0`, then for EVERY step `n`:
        `S^n * Phi(n) <= (S + R)^n * Phi(0)`. -/
theorem discrete_gronwall_exponential_bound
    (Phi : Nat → Int) (S R : Int) (hS : 0 < S) (hR : 0 ≤ R)
    (hstep : ∀ k, S * Phi (k + 1) ≤ (S + R) * Phi k) :
    ∀ n, ipow S n * Phi n ≤ ipow (S + R) n * Phi 0 := by
  intro n
  induction n with
  | zero => simp [ipow]
  | succ k ih =>
    rw [ipow_succ S k, ipow_succ (S + R) k]
    have h1 := Int.mul_le_mul_of_nonneg_left (hstep k) (ipow_nonneg S (Int.le_of_lt hS) k)
    have h2 := Int.mul_le_mul_of_nonneg_left ih (by omega : 0 ≤ S + R)
    grind

/-! ==========================================================================
    PART 6: 14 Broken-Model Negative Controls (`neg_ctrl_01` .. `neg_ctrl_14`)
    ========================================================================== -/

/-- Broken drift 1: sign-flipped nonlinear flux (`+ d_{j+2} u_{j+1} u_{j+2}`). -/
def brokenSignFlippedB (d u : Nat → Int) : Nat → Int
  | 0 => d 1 * u 0 * u 1
  | j + 1 => d (j + 1) * u j * u j + d (j + 2) * u (j + 1) * u (j + 2)

/-- Negative Control 1: Sign-flipped flux violates Galerkin inviscid energy conservation! -/
theorem neg_ctrl_01_sign_flipped_flux_breaks_energy :
    ∃ (d u : Nat → Int), u 2 = 0 ∧
      sumN (fun j => u j * brokenSignFlippedB d u j) 2 ≠ 0 := by
  refine ⟨fun _ => 1, fun j => if j < 2 then 1 else 0, by decide, ?_⟩
  simp [sumN, brokenSignFlippedB]

/-- Broken drift 2: shifted coupling index (`d_j` instead of `d_{j+1}`). -/
def brokenShiftedB (d u : Nat → Int) : Nat → Int
  | 0 => -(d 1 * u 0 * u 1)
  | j + 1 => d j * u j * u j - d (j + 2) * u (j + 1) * u (j + 2)

/-- Negative Control 2: Mismatched shell coupling index breaks telescoping energy conservation! -/
theorem neg_ctrl_02_shifted_index_flux_breaks_telescoping :
    ∃ (d u : Nat → Int), u 2 = 0 ∧
      sumN (fun j => u j * brokenShiftedB d u j) 2 ≠ 0 := by
  refine ⟨fun j => ipow 4 j, fun j => if j < 2 then 1 else 0, by decide, ?_⟩
  simp [sumN, brokenShiftedB, ipow]

/-- Negative Control 3: Negative viscosity (`nu < 0`) violates monotonic energy dissipation! -/
theorem neg_ctrl_03_negative_viscosity_breaks_dissipation :
    ∃ (d kappa u : Nat → Int) (nu : Int),
      nu < 0 ∧ u 2 = 0 ∧ (∀ j, 0 ≤ kappa j) ∧
      0 < sumN (fun j => u j * dyadicDrift d kappa u nu j) 2 := by
  refine ⟨fun _ => 1, fun _ => 1, fun j => if j < 2 then 1 else 0, -1, by omega, by decide,
          fun _ => (by decide : (0 : Int) ≤ 1), ?_⟩
  simp [sumN, dyadicDrift, dyadicB]

/-- Negative Control 4: Supercritical `alpha = 5/2` (`D^2 = 32, K = 4`) violates unconditional
    `L^2`-only pairwise Lyapunov condition at sufficiently high shells `j`! -/
theorem neg_ctrl_04_supercritical_alpha52_violates_unconditional_lyapunov
    (W nu E2 : Int) (hW : 1 < W) (hE2 : 0 < E2) :
    ∃ j : Nat,
      (nu * nu) * W * 4 * ipow 16 j <
      (W - 1) * (W - 1) * 32 * ipow 32 j * E2 := by
  -- Since (32/16)^j = 2^j grows without bound, pick j = (nu*nu*W*4).toNat + 1!
  let M : Nat := (nu * nu * W * 4).toNat + 1
  refine ⟨M, ?_⟩
  have hpow2 : (M : Int) < ipow 2 M := by
    have hgen : ∀ n : Nat, (n : Int) < ipow 2 n := by
      intro n
      induction n with
      | zero => simp [ipow]
      | succ k ih => rw [ipow_succ]; omega
    exact hgen M
  have h32 : ipow 32 M = ipow 16 M * ipow 2 M := ipow_mul 16 2 M
  rw [h32]
  have h16pos : 0 < ipow 16 M := ipow_pos 16 (by omega) M
  have hW1 : 1 ≤ (W - 1) * (W - 1) := by
    have p1 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ W - 1) (by omega : (0 : Int) ≤ 1)
    have p2 := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ W - 1) (by omega : 0 ≤ W - 1)
    omega
  have hcoeff : 32 ≤ (W - 1) * (W - 1) * 32 * E2 := by
    have p1 := Int.mul_le_mul_of_nonneg_right hW1 (by omega : (0 : Int) ≤ 32)
    have p2 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ E2) (by omega : (0 : Int) ≤ 32)
    have p3 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ E2)
      (Int.mul_nonneg (sq_nonneg (W - 1)) (by omega : (0 : Int) ≤ 32))
    omega
  have hnuW4_lt : nu * nu * W * 4 < ipow 2 M := by
    have hnn : 0 ≤ nu * nu * W * 4 :=
      Int.mul_nonneg (Int.mul_nonneg (sq_nonneg nu) (by omega)) (by omega)
    omega
  have h1 : nu * nu * W * 4 < (W - 1) * (W - 1) * 32 * E2 * ipow 2 M := by
    have h2pos : 0 < ipow 2 M := ipow_pos 2 (by omega) M
    have hm := Int.mul_le_mul_of_nonneg_right hcoeff (Int.le_of_lt h2pos)
    omega
  have h2 := Int.mul_lt_mul_of_pos_right h1 h16pos
  grind

/-- Negative Control 5: Supercritical 3D `lambda = 4, alpha = 5/2` (`D=32, K=16, W=4`) with initial
    data ABOVE the critical Reynolds threshold produces STRICTLY POSITIVE `dPhi_{1/2}/dt > 0`! -/
theorem neg_ctrl_05_large_reynolds_violates_h12_decay :
    ∃ (u : Nat → Int) (nu : Int),
      0 < nu ∧ u 2 = 0 ∧
      0 < 2 * sumN (fun j => ipow 4 j * (u j * dyadicDrift (ipow 32) (ipow 16) u nu j)) 2 := by
  -- u_0 = 2, u_1 = 1, u_2 = 0, nu = 1:
  -- NL = (4 - 1) * 32 * 4 * 1 = 384; Visc = 1 * (1*1*4 + 4*16*1) = 68 => 2*(384 - 68) = 632 > 0!
  refine ⟨fun j => if j = 0 then 2 else if j = 1 then 1 else 0, 1, by omega, by decide, ?_⟩
  simp [sumN, dyadicDrift, dyadicB, ipow]

/-- Negative Control 6: Critical `alpha = 2` (`D = K > 1`) CANNOT satisfy Cheskidov's viscous
    supercritical blowup cone `K^3 < D^2`! -/
theorem neg_ctrl_06_critical_alpha2_cannot_satisfy_viscous_blowup_cone (K : Int) (hK : 1 < K) :
    ¬ (K * K * K < K * K) := by
  have hK2 : 0 < K * K := Int.mul_pos (by omega) (by omega)
  have h1 : K * K < K * K * K := by
    have := Int.mul_lt_mul_of_pos_left hK hK2
    grind
  omega

/-- Negative Control 7: Canonical 3D standard-viscosity dyadic NS (`lambda = 2, alpha = 5/2, theta = 1`:
    `K = 4, D^2 = 32`) lies STRICTLY OUTSIDE Cheskidov's viscous blowup cone (`K^3 = 64 > 32 = D^2`),
    so for EVERY `G > 1`, `G * K^3 > D^2` (matching Barbato-Morandin-Romito 2011 global regularity!). -/
theorem neg_ctrl_07_3d_standard_viscosity_outside_cheskidov_cone (G : Int) (hG : 1 ≤ G) :
    32 < G * (4 * 4 * 4) := by
  omega

/-- Negative Control 8: Sub-threshold initial data in Phase III (`D=16, K=4, nu=1`) CANNOT trigger
    the guaranteed viscous blowup barrier (the viscous penalty strictly dominates the cubic threshold)! -/
theorem neg_ctrl_08_sub_threshold_initial_data_no_viscous_blowup :
    let D : Int := 16
    let K : Int := 4
    let nu : Int := 1
    let Mvisc := 512 * ((9 + K) * (9 + K) * (9 + K)) * (nu * nu * nu)
    let V4 : Int := 10
    (D * D - 2) * ((27 * (D * D)) * (27 * (D * D))) * (V4 * V4 * V4) < 500 * (Mvisc * Mvisc) := by
  decide

/-- Negative Control 9: Mixed-sign shell data (`u_1 < 0`, outside the positive cone `C_+`) breaks
    positive-cone enstrophy production (gives backward cascade `(w_1 - w_0) d_1 u_0^2 u_1 < 0`)! -/
theorem neg_ctrl_09_mixed_sign_breaks_positive_cone_blowup :
    ∃ (u : Nat → Int), u 2 = 0 ∧
      sumN (fun j => ipow 2 j * (u j * dyadicB (ipow 32) u j)) 2 < 0 := by
  refine ⟨fun j => if j = 0 then 1 else if j = 1 then -1 else 0, by decide, ?_⟩
  simp [sumN, dyadicB, ipow]

/-- Negative Control 10: Nonzero truncation boundary shell (`u_{N+1} != 0`) breaks finite-Galerkin
    energy conservation (`sum != 0`, exact boundary flux leakage `-d_{N+1} u_N^2 u_{N+1}`)! -/
theorem neg_ctrl_10_nonzero_boundary_flux_breaks_finite_conservation :
    ∃ (d u : Nat → Int), u 2 ≠ 0 ∧
      sumN (fun j => u j * dyadicB d u j) 2 ≠ 0 := by
  refine ⟨fun _ => 1, fun _ => 1, by decide, ?_⟩
  simp [sumN, dyadicB]

/-- Negative Control 11: Any finite Galerkin truncation with bounded kinetic energy `2*E_0` CANNOT
    blow up in finite time (every single shell amplitude satisfies `u_j^2 <= 2*E_0`)! -/
theorem neg_ctrl_11_finite_galerkin_cannot_blow_up (u : Nat → Int) (N : Nat) (E2 : Int)
    (hE : sumN (fun j => u j * u j) (N + 1) ≤ E2) :
    ∀ j, j < N + 1 → u j * u j ≤ E2 := by
  intro j hj
  have h1 := sumN_single_le (fun i => u i * u i) (N + 1) j hj (fun i _ => sq_nonneg (u i))
  omega

/-- Negative Control 12: Without a uniform BKM bound on `d_{j+1} |u_j|`, the instantaneous growth
    ratio `dPhi_W / Phi_W` is UNBOUNDED across shells `j -> infinity`! -/
theorem neg_ctrl_12_unbounded_bkm_breaks_gronwall (C : Int) :
    ∃ (N : Nat) (u : Nat → Int),
      u (N + 1) = 0 ∧
      0 < sumN (fun j => ipow 2 j * (u j * u j)) (N + 1) ∧
      C * sumN (fun j => ipow 2 j * (u j * u j)) (N + 1) <
      sumN (fun j => ipow 2 j * (u j * dyadicB (ipow 4) u j)) (N + 1) := by
  -- Place u_k = 1, u_{k+1} = 1 with k large enough that 4^(k+1) > 3 * C!
  let k : Nat := C.toNat + 2
  refine ⟨k + 1, fun j => if j = k ∨ j = k + 1 then 1 else 0, ?_, ?_, ?_⟩
  · have h1 : k + 1 + 1 ≠ k := by omega
    simp [h1]
  · have hnn : ∀ j, j < k + 2 → 0 ≤ ipow 2 j * ((if j = k ∨ j = k + 1 then (1 : Int) else 0) *
                                                (if j = k ∨ j = k + 1 then (1 : Int) else 0)) :=
      fun j _ => Int.mul_nonneg (ipow_nonneg 2 (by omega) j) (sq_nonneg _)
    have hk_le := sumN_single_le _ (k + 2) k (by omega) hnn
    have hk_pos : 0 < ipow 2 k := ipow_pos 2 (by omega) k
    have hk_eq : ipow 2 k * ((if k = k ∨ k = k + 1 then (1 : Int) else 0) *
                             (if k = k ∨ k = k + 1 then (1 : Int) else 0)) = ipow 2 k := by simp
    rw [hk_eq] at hk_le
    exact Int.lt_of_lt_of_le hk_pos hk_le
  · have hwe := weighted_enstrophy_derivative (ipow 2) (ipow 4)
      (fun j => if j = k ∨ j = k + 1 then 1 else 0) (k + 1)
    have hbc0 : ipow 2 (k + 1) * shellFlux (ipow 4)
        (fun j => if j = k ∨ j = k + 1 then 1 else 0) (k + 1) = 0 := by
      have h1 : k + 1 + 1 ≠ k := by omega
      simp [shellFlux, h1]
    rw [hbc0] at hwe
    -- Phi2 = 2^k + 2^(k+1) = 3 * 2^k, while dPhi = (2^(k+1) - 2^k) * 4^(k+1) = 2^k * 4^(k+1)!
    have hphi : sumN (fun j => ipow 2 j * ((if j = k ∨ j = k + 1 then (1 : Int) else 0) *
                                           (if j = k ∨ j = k + 1 then (1 : Int) else 0))) (k + 2) =
        3 * ipow 2 k := by
      have hzero : ∀ m, m ≤ k →
          sumN (fun j => ipow 2 j * ((if j = k ∨ j = k + 1 then (1 : Int) else 0) *
                                     (if j = k ∨ j = k + 1 then (1 : Int) else 0))) m = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ r ihr =>
          rw [sumN_succ, ihr (by omega)]
          have hne : ¬ (r = k ∨ r = k + 1) := by omega
          simp [hne]
      rw [sumN_succ, sumN_succ, hzero k (Nat.le_refl k)]
      simp [ipow_succ]; omega
    have hdphi : sumN (fun j => (ipow 2 (j + 1) - ipow 2 j) * ipow 4 (j + 1) *
        ((if j = k ∨ j = k + 1 then (1 : Int) else 0) *
         (if j = k ∨ j = k + 1 then (1 : Int) else 0)) *
        (if j + 1 = k ∨ j + 1 = k + 1 then (1 : Int) else 0)) (k + 1) =
        ipow 2 k * ipow 4 (k + 1) := by
      have hzero : ∀ m, m ≤ k →
          sumN (fun j => (ipow 2 (j + 1) - ipow 2 j) * ipow 4 (j + 1) *
            ((if j = k ∨ j = k + 1 then (1 : Int) else 0) *
             (if j = k ∨ j = k + 1 then (1 : Int) else 0)) *
            (if j + 1 = k ∨ j + 1 = k + 1 then (1 : Int) else 0)) m = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ r ihr =>
          rw [sumN_succ, ihr (by omega)]
          have hne : ¬ (r = k ∨ r = k + 1) := by omega
          simp [hne]
      rw [sumN_succ, hzero k (Nat.le_refl k)]
      simp [ipow_succ]; grind
    rw [hphi, hwe, hdphi]
    have h4gt : 3 * C < ipow 4 (k + 1) := by
      have hgen : ∀ n : Nat, (n : Int) < ipow 4 n := by
        intro n
        induction n with
        | zero => simp [ipow]
        | succ r ihr => rw [ipow_succ]; omega
      have h1 := hgen k
      rw [ipow_succ 4 k]
      omega
    have h2pos : 0 < ipow 2 k := ipow_pos 2 (by omega) k
    have hm := Int.mul_lt_mul_of_pos_left h4gt h2pos
    grind

/-- Negative Control 13: Wrong sign in Cayley rotation (`+ b*y` instead of `- b*y`) breaks
    exact orthogonal energy preservation! -/
theorem neg_ctrl_13_wrong_cayley_sign_breaks_orthogonality :
    ∃ (x y s t : Int),
      let a := s * s - t * t
      let b := 2 * s * t
      let x' := a * x + b * y
      let y' := b * x + a * y
      x' * x' + y' * y' ≠ (s * s + t * t) * (s * s + t * t) * (x * x + y * y) := by
  refine ⟨1, 1, 2, 1, by decide⟩

/-- Negative Control 14: Mildly supercritical `alpha = 9/4` (`lambda = 16` => `K = 256, D = 512`)
    strictly lies in Phase II (`K < D`, so unconditional `L^2`-only Lyapunov fails, YET
    `K^3 = 16777216 > 262144 = D^2`, so it lies outside Cheskidov's viscous blowup cone)! -/
theorem neg_ctrl_14_alpha94_lies_strictly_in_phase2 :
    let K : Int := 256
    let D : Int := 512
    K < D ∧ D * D < K * K * K := by
  decide

/-! ==========================================================================
    PART 7: Standard-Axiom Audit (`#print axioms`)
    ========================================================================== -/

#print axioms telescoping_nonlinear_flux
#print axioms galerkin_euler_energy_conservation
#print axioms galerkin_ns_energy_dissipation
#print axioms cayley_pair_energy_conservation
#print axioms zsqrt2_lambda2_alpha52_telescoping_flux
#print axioms zsqrt2_lambda2_alpha52_galerkin_dissipation
#print axioms weighted_enstrophy_derivative
#print axioms pair_sos_lyapunov_certificate
#print axioms global_lyapunov_decay_general
#print axioms subcritical_critical_unconditional_regularity
#print axioms supercritical_critical_reynolds_regularity
#print axioms zsqrt2_3d_lambda2_alpha52_critical_reynolds_regularity
#print axioms positive_cone_invariance_boundary
#print axioms cheskidov_functional_equivalence
#print axioms cheskidov_nonlinear_cubic_lower_bound_int
#print axioms cheskidov_inviscid_blowup_barrier_int
#print axioms cheskidov_viscous_blowup_barrier_phase3
#print axioms riccati_finite_time_blowup_bound
#print axioms inviscid_bkm_shell_criterion
#print axioms viscous_3d_bkm_shell_criterion_int
#print axioms discrete_gronwall_exponential_bound
#print axioms neg_ctrl_01_sign_flipped_flux_breaks_energy
#print axioms neg_ctrl_02_shifted_index_flux_breaks_telescoping
#print axioms neg_ctrl_03_negative_viscosity_breaks_dissipation
#print axioms neg_ctrl_04_supercritical_alpha52_violates_unconditional_lyapunov
#print axioms neg_ctrl_05_large_reynolds_violates_h12_decay
#print axioms neg_ctrl_06_critical_alpha2_cannot_satisfy_viscous_blowup_cone
#print axioms neg_ctrl_07_3d_standard_viscosity_outside_cheskidov_cone
#print axioms neg_ctrl_08_sub_threshold_initial_data_no_viscous_blowup
#print axioms neg_ctrl_09_mixed_sign_breaks_positive_cone_blowup
#print axioms neg_ctrl_10_nonzero_boundary_flux_breaks_finite_conservation
#print axioms neg_ctrl_11_finite_galerkin_cannot_blow_up
#print axioms neg_ctrl_12_unbounded_bkm_breaks_gronwall
#print axioms neg_ctrl_13_wrong_cayley_sign_breaks_orthogonality
#print axioms neg_ctrl_14_alpha94_lies_strictly_in_phase2

end NavierStokesDyadicLaw
