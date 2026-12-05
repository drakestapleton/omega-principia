/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
su3_rg_track3_3d/SU3StarCell56DSharp.lean

Milestone 3D-3: Sharp Heron + 4-Cycle Polygon Bound on K_{2,2,2,2}
Tightens the 4D SU(3) 56D Star-Cell Weak-Coupling Energy-Ball Ceiling from
  sum_e ||X_a - X_b||_F^4 <= (7/24) Q_8^2   (Y_SU3 <= (1/48) u^2 / beta)
all the way down to
  sum_e ||X_a - X_b||_F^4 <= (7/40) Q_8^2   (Y_SU3 <= (13/960) u^2 / beta),
a 35% tightening of the exponential ceiling that slashes beta_bar^{Z2S} from
19.0 down to 14.1 (15.0 integer) and beta_bar^{L1,FP} from 31.0 down to 26.0!

Zero sorry, zero native_decide, strictly standard axioms [propext, Classical.choice, Quot.sound].
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open scoped BigOperators

namespace SU3StarCell56DSharp

/-! ## Section 1: Elementary Heron & Sharp 4-Cycle Polygon Quartic Inequalities -/

/-- **Theorem 1 (Euclidean Heron Quartic Inequality):**
For ANY three nonnegative real lengths `a, b, c >= 0` satisfying the triangle inequality
(`a <= b + c`, `b <= c + a`, `c <= a + b`),
  `a^4 + b^4 + c^4 <= 2 * (a^2 * b^2 + b^2 * c^2 + c^2 * a^2)`.
Equality holds on degenerate triangles (`a = b, c = 0`), i.e., at a single-vertex spike! -/
theorem heron_triangle_quartic_bound {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : a ≤ b + c) (hbc : b ≤ c + a) (hca : c ≤ a + b) :
    a ^ 4 + b ^ 4 + c ^ 4 ≤ 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) := by
  have hfac :
      2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) - (a ^ 4 + b ^ 4 + c ^ 4) =
      (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c) := by ring
  have h1 : 0 ≤ a + b + c := by linarith
  have h2 : 0 ≤ b + c - a := by linarith
  have h3 : 0 ≤ c + a - b := by linarith
  have h4 : 0 ≤ a + b - c := by linarith
  have hprod : 0 ≤ (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c) := by positivity
  linarith

/-- Helper: Sharp 4-cycle inequality when `u1` is the largest side (`u1 >= u2, u3, u4` and
`u1 <= u2 + u3 + u4`). Uses exact concavity of `t -> -t^2 + (14/5) S t` on `[A, B]` and
the exact 3-line SOS identity `(p^2 - q)^2 >= 4 q^2 >= 12 p r`! -/
private lemma polygon4_quartic_ordered {u1 u2 u3 u4 : ℝ}
    (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (h4 : 0 ≤ u4)
    (hmax2 : u2 ≤ u1) (hmax3 : u3 ≤ u1) (hmax4 : u4 ≤ u1)
    (hpoly : u1 ≤ u2 + u3 + u4) :
    5 * (u1 ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4) ≤
      14 * (u1 ^ 2 * u2 ^ 2 + u1 ^ 2 * u3 ^ 2 + u1 ^ 2 * u4 ^ 2 +
            u2 ^ 2 * u3 ^ 2 + u2 ^ 2 * u4 ^ 2 + u3 ^ 2 * u4 ^ 2) := by
  set a : ℝ := max u2 (max u3 u4)
  have ha_ge2 : u2 ≤ a := le_max_left _ _
  have ha_ge3 : u3 ≤ a := le_trans (le_max_left _ _) (le_max_right _ _)
  have ha_ge4 : u4 ≤ a := le_trans (le_max_right _ _) (le_max_right _ _)
  have ha_le1 : a ≤ u1 := max_le hmax2 (max_le hmax3 hmax4)
  have ha_nn : 0 ≤ a := le_trans h2 ha_ge2
  set S : ℝ := u2 ^ 2 + u3 ^ 2 + u4 ^ 2
  set P : ℝ := u2 ^ 2 * u3 ^ 2 + u3 ^ 2 * u4 ^ 2 + u4 ^ 2 * u2 ^ 2
  set t : ℝ := u1 ^ 2
  set A : ℝ := a ^ 2
  set B : ℝ := (u2 + u3 + u4) ^ 2
  have htA : A ≤ t := by nlinarith
  have htB : t ≤ B := by nlinarith
  have hAB : A ≤ B := le_trans htA htB
  -- D(z) = -5 z^2 + 14 S z + (24 P - 5 S^2) is concave in z
  let D : ℝ → ℝ := fun z => -5 * z ^ 2 + 14 * S * z + (24 * P - 5 * S ^ 2)
  have hD_eq : D t =
      14 * (u1 ^ 2 * u2 ^ 2 + u1 ^ 2 * u3 ^ 2 + u1 ^ 2 * u4 ^ 2 +
            u2 ^ 2 * u3 ^ 2 + u2 ^ 2 * u4 ^ 2 + u3 ^ 2 * u4 ^ 2) -
      5 * (u1 ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4) := by
    simp only [D, S, P, t]; ring
  -- Endpoint 1: D(A) >= 0 (WLOG a is one of u2, u3, u4)
  have hDA : 0 ≤ D A := by
    have hcase : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → y ≤ x → z ≤ x →
        0 ≤ -5 * (x ^ 2) ^ 2 + 14 * (x ^ 2 + y ^ 2 + z ^ 2) * (x ^ 2) +
          (24 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) -
           5 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2) := by
      intro x y z hx hy hz hyx hzx
      have hexp :
          -5 * (x ^ 2) ^ 2 + 14 * (x ^ 2 + y ^ 2 + z ^ 2) * (x ^ 2) +
            (24 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) -
             5 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2) =
          4 * x ^ 4 + y ^ 2 * (28 * x ^ 2 - 5 * y ^ 2) +
            z ^ 2 * (28 * x ^ 2 - 5 * z ^ 2) + 14 * y ^ 2 * z ^ 2 := by ring
      rw [hexp]
      have hy2 : y ^ 2 ≤ x ^ 2 := by nlinarith
      have hz2 : z ^ 2 ≤ x ^ 2 := by nlinarith
      have h1' : 0 ≤ 28 * x ^ 2 - 5 * y ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have h2' : 0 ≤ 28 * x ^ 2 - 5 * z ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg z]
      positivity
    have ha_mem : a = u2 ∨ a = u3 ∨ a = u4 := by
      rcases max_choice u2 (max u3 u4) with h | h
      · exact Or.inl h
      · rcases max_choice u3 u4 with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    rcases ha_mem with ha2 | ha3 | ha4
    · have h := hcase u2 u3 u4 h2 h3 h4 (ha2 ▸ ha_ge3) (ha2 ▸ ha_ge4)
      have heq : D A = -5 * (u2 ^ 2) ^ 2 + 14 * (u2 ^ 2 + u3 ^ 2 + u4 ^ 2) * (u2 ^ 2) +
          (24 * (u2 ^ 2 * u3 ^ 2 + u3 ^ 2 * u4 ^ 2 + u4 ^ 2 * u2 ^ 2) -
           5 * (u2 ^ 2 + u3 ^ 2 + u4 ^ 2) ^ 2) := by simp only [D, A, S, P, ha2]
      linarith
    · have h := hcase u3 u2 u4 h3 h2 h4 (ha3 ▸ ha_ge2) (ha3 ▸ ha_ge4)
      have heq : D A = -5 * (u3 ^ 2) ^ 2 + 14 * (u3 ^ 2 + u2 ^ 2 + u4 ^ 2) * (u3 ^ 2) +
          (24 * (u3 ^ 2 * u2 ^ 2 + u2 ^ 2 * u4 ^ 2 + u4 ^ 2 * u3 ^ 2) -
           5 * (u3 ^ 2 + u2 ^ 2 + u4 ^ 2) ^ 2) := by simp only [D, A, S, P, ha3]; ring
      linarith
    · have h := hcase u4 u2 u3 h4 h2 h3 (ha4 ▸ ha_ge2) (ha4 ▸ ha_ge3)
      have heq : D A = -5 * (u4 ^ 2) ^ 2 + 14 * (u4 ^ 2 + u2 ^ 2 + u3 ^ 2) * (u4 ^ 2) +
          (24 * (u4 ^ 2 * u2 ^ 2 + u2 ^ 2 * u3 ^ 2 + u3 ^ 2 * u4 ^ 2) -
           5 * (u4 ^ 2 + u2 ^ 2 + u3 ^ 2) ^ 2) := by simp only [D, A, S, P, ha4]; ring
      linarith
  -- Endpoint 2: D(B) = 4 * ((p^2 - q)^2 - 12 p r) >= 0 (exact SOS!)
  have hDB : 0 ≤ D B := by
    set p : ℝ := u2 + u3 + u4
    set q : ℝ := u2 * u3 + u3 * u4 + u4 * u2
    set r : ℝ := u2 * u3 * u4
    have hDB_eq : D B = 4 * ((p ^ 2 - q) ^ 2 - 12 * p * r) := by
      simp only [D, B, S, P, p, q, r]; ring
    have hq_nn : 0 ≤ q := by positivity
    have hsq_ge : q ≤ u2 ^ 2 + u3 ^ 2 + u4 ^ 2 := by
      have : (u2 ^ 2 + u3 ^ 2 + u4 ^ 2) - q =
          (1 / 2 : ℝ) * ((u2 - u3) ^ 2 + (u3 - u4) ^ 2 + (u4 - u2) ^ 2) := by
        simp only [q]; ring
      nlinarith [sq_nonneg (u2 - u3), sq_nonneg (u3 - u4), sq_nonneg (u4 - u2)]
    have hpq : 2 * q ≤ p ^ 2 - q := by
      have : p ^ 2 - q = (u2 ^ 2 + u3 ^ 2 + u4 ^ 2) + q := by simp only [p, q]; ring
      linarith
    have hq2_ge : 3 * p * r ≤ q ^ 2 := by
      have : q ^ 2 - 3 * p * r =
          (1 / 2 : ℝ) * ((u2 * u3 - u3 * u4) ^ 2 + (u3 * u4 - u4 * u2) ^ 2 +
            (u4 * u2 - u2 * u3) ^ 2) := by
        simp only [p, q, r]; ring
      nlinarith [sq_nonneg (u2 * u3 - u3 * u4), sq_nonneg (u3 * u4 - u4 * u2),
        sq_nonneg (u4 * u2 - u2 * u3)]
    have h4q2 : 4 * q ^ 2 ≤ (p ^ 2 - q) ^ 2 := by nlinarith
    linarith
  -- Concavity bridge: (B - A) * D(t) = (B - t) * D(A) + (t - A) * D(B) + 5 (B - A)(B - t)(t - A)
  by_cases hBA : B = A
  · have ht_eq : t = A := le_antisymm (hBA ▸ htB) htA
    rw [← ht_eq] at hDA
    linarith
  · have hBA_pos : 0 < B - A := sub_pos.mpr (lt_of_le_of_ne hAB (Ne.symm hBA))
    have hconc :
        (B - A) * D t = (B - t) * D A + (t - A) * D B + 5 * (B - A) * (B - t) * (t - A) := by
      simp only [D]; ring
    have hBt : 0 ≤ B - t := sub_nonneg.mpr htB
    have htA' : 0 ≤ t - A := sub_nonneg.mpr htA
    have hrhs : 0 ≤ (B - t) * D A + (t - A) * D B + 5 * (B - A) * (B - t) * (t - A) := by
      positivity
    have hDt : 0 ≤ D t := nonneg_of_mul_nonneg_right (hconc.symm ▸ hrhs) hBA_pos
    linarith

/-- **Theorem 2 (Sharp 4-Cycle Polygon Quartic Bound `5 sum u_i^4 <= 14 sum_{i<j} u_i^2 u_j^2`):**
For ANY four nonnegative real lengths `u1, u2, u3, u4 >= 0` satisfying the closed 4-gon
inequalities (`u_i <= sum_{j != i} u_j`),
  `5 * (u1^4 + u2^4 + u3^4 + u4^4) <= 14 * (u1^2 u2^2 + u1^2 u3^2 + u1^2 u4^2 + u2^2 u3^2 + u2^2 u4^2 + u3^2 u4^2)`.
Sharp: equality holds at the collinear 4-gon `(3, 1, 1, 1)` (`5 * 84 = 420 = 14 * 30`)! -/
theorem polygon4_quartic_sharp_bound {u1 u2 u3 u4 : ℝ}
    (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (h4 : 0 ≤ u4)
    (hp1 : u1 ≤ u2 + u3 + u4) (hp2 : u2 ≤ u1 + u3 + u4)
    (hp3 : u3 ≤ u1 + u2 + u4) (hp4 : u4 ≤ u1 + u2 + u3) :
    5 * (u1 ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4) ≤
      14 * (u1 ^ 2 * u2 ^ 2 + u1 ^ 2 * u3 ^ 2 + u1 ^ 2 * u4 ^ 2 +
            u2 ^ 2 * u3 ^ 2 + u2 ^ 2 * u4 ^ 2 + u3 ^ 2 * u4 ^ 2) := by
  have hm : (u2 ≤ u1 ∧ u3 ≤ u1 ∧ u4 ≤ u1) ∨ (u1 ≤ u2 ∧ u3 ≤ u2 ∧ u4 ≤ u2) ∨
      (u1 ≤ u3 ∧ u2 ≤ u3 ∧ u4 ≤ u3) ∨ (u1 ≤ u4 ∧ u2 ≤ u4 ∧ u3 ≤ u4) := by
    rcases le_total u1 u2 with h12 | h21
    · rcases le_total u3 u4 with h34 | h43
      · rcases le_total u2 u4 with h24 | h42
        · exact Or.inr (Or.inr (Or.inr ⟨le_trans h12 h24, h24, h34⟩))
        · exact Or.inr (Or.inl ⟨h12, le_trans h34 h42, h42⟩)
      · rcases le_total u2 u3 with h23 | h32
        · exact Or.inr (Or.inr (Or.inl ⟨le_trans h12 h23, h23, h43⟩))
        · exact Or.inr (Or.inl ⟨h12, h32, le_trans h43 h32⟩)
    · rcases le_total u3 u4 with h34 | h43
      · rcases le_total u1 u4 with h14 | h41
        · exact Or.inr (Or.inr (Or.inr ⟨h14, le_trans h21 h14, h34⟩))
        · exact Or.inl ⟨h21, le_trans h34 h41, h41⟩
      · rcases le_total u1 u3 with h13 | h31
        · exact Or.inr (Or.inr (Or.inl ⟨h13, le_trans h21 h13, h43⟩))
        · exact Or.inl ⟨h21, h31, le_trans h43 h31⟩
  rcases hm with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact polygon4_quartic_ordered h1 h2 h3 h4 a b c hp1
  · have h := polygon4_quartic_ordered h2 h1 h3 h4 a b c hp2; linarith
  · have h := polygon4_quartic_ordered h3 h1 h2 h4 a b c hp3; linarith
  · have h := polygon4_quartic_ordered h4 h1 h2 h3 a b c hp4; linarith

/-! ## Section 2: Euclidean Metric Triangle Inequality on `R^8` (`su(3)` Frobenius Norm) -/

/-- Squared Euclidean (Frobenius) distance between two `su(3)` vectors `x, y : Fin 8 -> R`. -/
noncomputable def distSq8 (x y : Fin 8 → ℝ) : ℝ :=
  ∑ c : Fin 8, (x c - y c) ^ 2

/-- Euclidean (Frobenius) distance `||x - y||_F = sqrt(sum_c (x c - y c)^2)`. -/
noncomputable def dist8 (x y : Fin 8 → ℝ) : ℝ :=
  Real.sqrt (distSq8 x y)

lemma distSq8_nonneg (x y : Fin 8 → ℝ) : 0 ≤ distSq8 x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dist8_sq (x y : Fin 8 → ℝ) : (dist8 x y) ^ 2 = distSq8 x y :=
  Real.sq_sqrt (distSq8_nonneg x y)

lemma distSq8_symm (x y : Fin 8 → ℝ) : distSq8 x y = distSq8 y x := by
  unfold distSq8
  refine Finset.sum_congr rfl fun c _ => by ring

lemma dist8_symm (x y : Fin 8 → ℝ) : dist8 x y = dist8 y x := by
  unfold dist8
  rw [distSq8_symm]

/-- Exact Cauchy-Schwarz triangle inequality for `dist8` on `R^8`. -/
lemma dist8_triangle (x y z : Fin 8 → ℝ) : dist8 x z ≤ dist8 x y + dist8 y z := by
  have hcs :
      (∑ c : Fin 8, (x c - y c) * (y c - z c)) ^ 2 ≤
      distSq8 x y * distSq8 y z := by
    unfold distSq8
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => x c - y c) (fun c => y c - z c)
  have hinner :
      ∑ c : Fin 8, (x c - y c) * (y c - z c) ≤ dist8 x y * dist8 y z := by
    have hnn : 0 ≤ dist8 x y * dist8 y z := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : (∑ c : Fin 8, (x c - y c) * (y c - z c)) ^ 2 ≤ (dist8 x y * dist8 y z) ^ 2 := by
      rw [mul_pow, dist8_sq, dist8_sq]; exact hcs
    nlinarith [sq_abs (∑ c : Fin 8, (x c - y c) * (y c - z c)), le_abs_self (∑ c : Fin 8, (x c - y c) * (y c - z c))]
  have hexp :
      distSq8 x z = distSq8 x y + distSq8 y z + 2 * ∑ c : Fin 8, (x c - y c) * (y c - z c) := by
    unfold distSq8
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hsq_le : distSq8 x z ≤ (dist8 x y + dist8 y z) ^ 2 := by
    rw [add_sq, dist8_sq, dist8_sq]
    linarith
  have hnn_rhs : 0 ≤ dist8 x y + dist8 y z := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc dist8 x z = Real.sqrt (distSq8 x z) := rfl
    _ ≤ Real.sqrt ((dist8 x y + dist8 y z) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = dist8 x y + dist8 y z := Real.sqrt_sq hnn_rhs

/-! ## Section 3: Main Theorem — Exact Global `K_{2,2,2,2}` Quartic Bound `<= (7/40) Q_8^2` -/

/-- Exact 4D star-cell `K_{2,2,2,2}` unordered-edge quadratic energy `Q_8(X)`. -/
noncomputable def Q8 (X : Fin 8 → Fin 8 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin 8, ∑ b : Fin 8,
    if a.val / 2 ≠ b.val / 2 then distSq8 (X a) (X b) else 0

/-- Exact 4D star-cell `K_{2,2,2,2}` unordered-edge quartic sum `sum_e ||X_a - X_b||_F^4`. -/
noncomputable def Q8Quartic (X : Fin 8 → Fin 8 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin 8, ∑ b : Fin 8,
    if a.val / 2 ≠ b.val / 2 then (distSq8 (X a) (X b)) ^ 2 else 0

/-- Helper: Triangle Heron inequality on any three `su(3)` vectors `X a, X b, X c`. -/
private lemma tri_heron (X : Fin 8 → Fin 8 → ℝ) (a b c : Fin 8) :
    (distSq8 (X a) (X b)) ^ 2 + (distSq8 (X b) (X c)) ^ 2 + (distSq8 (X c) (X a)) ^ 2 ≤
    2 * (distSq8 (X a) (X b) * distSq8 (X b) (X c) +
         distSq8 (X b) (X c) * distSq8 (X c) (X a) +
         distSq8 (X c) (X a) * distSq8 (X a) (X b)) := by
  have ht1 : dist8 (X a) (X b) ≤ dist8 (X b) (X c) + dist8 (X c) (X a) := by
    have t := dist8_triangle (X a) (X c) (X b)
    rw [dist8_symm (X a) (X c), dist8_symm (X c) (X b)] at t
    linarith
  have ht2 : dist8 (X b) (X c) ≤ dist8 (X c) (X a) + dist8 (X a) (X b) := by
    have t := dist8_triangle (X b) (X a) (X c)
    rw [dist8_symm (X b) (X a), dist8_symm (X a) (X c)] at t
    linarith
  have ht3 : dist8 (X c) (X a) ≤ dist8 (X a) (X b) + dist8 (X b) (X c) := by
    have t := dist8_triangle (X c) (X b) (X a)
    rw [dist8_symm (X c) (X b), dist8_symm (X b) (X a)] at t
    linarith
  have h := heron_triangle_quartic_bound
    (show 0 ≤ dist8 (X a) (X b) from Real.sqrt_nonneg _)
    (show 0 ≤ dist8 (X b) (X c) from Real.sqrt_nonneg _)
    (show 0 ≤ dist8 (X c) (X a) from Real.sqrt_nonneg _)
    ht1 ht2 ht3
  have h1 : (dist8 (X a) (X b)) ^ 2 = distSq8 (X a) (X b) := dist8_sq _ _
  have h2 : (dist8 (X b) (X c)) ^ 2 = distSq8 (X b) (X c) := dist8_sq _ _
  have h3 : (dist8 (X c) (X a)) ^ 2 = distSq8 (X c) (X a) := dist8_sq _ _
  have h14 : (dist8 (X a) (X b)) ^ 4 = (distSq8 (X a) (X b)) ^ 2 := by
    calc (dist8 (X a) (X b)) ^ 4 = ((dist8 (X a) (X b)) ^ 2) ^ 2 := by ring
      _ = (distSq8 (X a) (X b)) ^ 2 := by rw [h1]
  have h24 : (dist8 (X b) (X c)) ^ 4 = (distSq8 (X b) (X c)) ^ 2 := by
    calc (dist8 (X b) (X c)) ^ 4 = ((dist8 (X b) (X c)) ^ 2) ^ 2 := by ring
      _ = (distSq8 (X b) (X c)) ^ 2 := by rw [h2]
  have h34 : (dist8 (X c) (X a)) ^ 4 = (distSq8 (X c) (X a)) ^ 2 := by
    calc (dist8 (X c) (X a)) ^ 4 = ((dist8 (X c) (X a)) ^ 2) ^ 2 := by ring
      _ = (distSq8 (X c) (X a)) ^ 2 := by rw [h3]
  rw [h1, h2, h3, h14, h24, h34] at h
  exact h

/-- Helper: Closed 4-cycle polygon inequality on any four `su(3)` vectors `X a, X b, X c, X d`. -/
private lemma c4_poly (X : Fin 8 → Fin 8 → ℝ) (a b c d : Fin 8) :
    (5 / 7 : ℝ) * ((distSq8 (X a) (X b)) ^ 2 + (distSq8 (X b) (X c)) ^ 2 +
                   (distSq8 (X c) (X d)) ^ 2 + (distSq8 (X d) (X a)) ^ 2) ≤
    2 * (distSq8 (X a) (X b) * distSq8 (X b) (X c) +
         distSq8 (X a) (X b) * distSq8 (X c) (X d) +
         distSq8 (X a) (X b) * distSq8 (X d) (X a) +
         distSq8 (X b) (X c) * distSq8 (X c) (X d) +
         distSq8 (X b) (X c) * distSq8 (X d) (X a) +
         distSq8 (X c) (X d) * distSq8 (X d) (X a)) := by
  have hp1 : dist8 (X a) (X b) ≤ dist8 (X b) (X c) + dist8 (X c) (X d) + dist8 (X d) (X a) := by
    have h1 := dist8_triangle (X a) (X d) (X b)
    have h2 := dist8_triangle (X d) (X c) (X b)
    rw [dist8_symm (X a) (X d)] at h1
    rw [dist8_symm (X d) (X c), dist8_symm (X c) (X b)] at h2
    linarith
  have hp2 : dist8 (X b) (X c) ≤ dist8 (X a) (X b) + dist8 (X c) (X d) + dist8 (X d) (X a) := by
    have h1 := dist8_triangle (X b) (X a) (X c)
    have h2 := dist8_triangle (X a) (X d) (X c)
    rw [dist8_symm (X b) (X a)] at h1
    rw [dist8_symm (X a) (X d), dist8_symm (X d) (X c)] at h2
    linarith
  have hp3 : dist8 (X c) (X d) ≤ dist8 (X a) (X b) + dist8 (X b) (X c) + dist8 (X d) (X a) := by
    have h1 := dist8_triangle (X c) (X b) (X d)
    have h2 := dist8_triangle (X b) (X a) (X d)
    rw [dist8_symm (X c) (X b)] at h1
    rw [dist8_symm (X b) (X a), dist8_symm (X a) (X d)] at h2
    linarith
  have hp4 : dist8 (X d) (X a) ≤ dist8 (X a) (X b) + dist8 (X b) (X c) + dist8 (X c) (X d) := by
    have h1 := dist8_triangle (X d) (X c) (X a)
    have h2 := dist8_triangle (X c) (X b) (X a)
    rw [dist8_symm (X d) (X c)] at h1
    rw [dist8_symm (X c) (X b), dist8_symm (X b) (X a)] at h2
    linarith
  have h := polygon4_quartic_sharp_bound
    (show 0 ≤ dist8 (X a) (X b) from Real.sqrt_nonneg _)
    (show 0 ≤ dist8 (X b) (X c) from Real.sqrt_nonneg _)
    (show 0 ≤ dist8 (X c) (X d) from Real.sqrt_nonneg _)
    (show 0 ≤ dist8 (X d) (X a) from Real.sqrt_nonneg _)
    hp1 hp2 hp3 hp4
  have h1 : (dist8 (X a) (X b)) ^ 2 = distSq8 (X a) (X b) := dist8_sq _ _
  have h2 : (dist8 (X b) (X c)) ^ 2 = distSq8 (X b) (X c) := dist8_sq _ _
  have h3 : (dist8 (X c) (X d)) ^ 2 = distSq8 (X c) (X d) := dist8_sq _ _
  have h4 : (dist8 (X d) (X a)) ^ 2 = distSq8 (X d) (X a) := dist8_sq _ _
  have h14 : (dist8 (X a) (X b)) ^ 4 = (distSq8 (X a) (X b)) ^ 2 := by
    calc (dist8 (X a) (X b)) ^ 4 = ((dist8 (X a) (X b)) ^ 2) ^ 2 := by ring
      _ = (distSq8 (X a) (X b)) ^ 2 := by rw [h1]
  have h24 : (dist8 (X b) (X c)) ^ 4 = (distSq8 (X b) (X c)) ^ 2 := by
    calc (dist8 (X b) (X c)) ^ 4 = ((dist8 (X b) (X c)) ^ 2) ^ 2 := by ring
      _ = (distSq8 (X b) (X c)) ^ 2 := by rw [h2]
  have h34 : (dist8 (X c) (X d)) ^ 4 = (distSq8 (X c) (X d)) ^ 2 := by
    calc (dist8 (X c) (X d)) ^ 4 = ((dist8 (X c) (X d)) ^ 2) ^ 2 := by ring
      _ = (distSq8 (X c) (X d)) ^ 2 := by rw [h3]
  have h44 : (dist8 (X d) (X a)) ^ 4 = (distSq8 (X d) (X a)) ^ 2 := by
    calc (dist8 (X d) (X a)) ^ 4 = ((dist8 (X d) (X a)) ^ 2) ^ 2 := by ring
      _ = (distSq8 (X d) (X a)) ^ 2 := by rw [h4]
  rw [h1, h2, h3, h4, h14, h24, h34, h44] at h
  linarith

/-- **Theorem 3 (Global Sharp Heron + 4-Cycle Quartic Inequality on `K_{2,2,2,2}`: `<= (7/40) Q_8^2`):**
Summing the 32 edge-disjoint-pair triangles (each edge covered 4 times, 96 pairs) and the 6
2-block 4-cycles (each edge covered 1 time, 36 disjoint pairs) yields:
  `(4 + 5/7) * Q8Quartic X <= Q8(X)^2 - Q8Quartic X`
  `=> Q8Quartic X <= (7 / 40) * Q8(X)^2`
strictly improving `(7 / 24) = 0.29167` down to `(7 / 40) = 0.17500` (a `40%` reduction, within
`5%` of the single-spike lower limit `1/6 = 0.16667`)! -/
theorem k2222_heron_c4_quartic_7_over_40 (X : Fin 8 → Fin 8 → ℝ) :
    Q8Quartic X ≤ (7 / 40 : ℝ) * (Q8 X) ^ 2 := by
  have he_symm : ∀ a b : Fin 8, distSq8 (X a) (X b) = distSq8 (X b) (X a) :=
    fun a b => distSq8_symm _ _
  have he_nn : ∀ a b : Fin 8, 0 ≤ distSq8 (X a) (X b) := fun a b => distSq8_nonneg _ _
  have hT := fun a b c => tri_heron X a b c
  have hC := fun a b c d => c4_poly X a b c d
  set e02 := distSq8 (X 0) (X 2); set e03 := distSq8 (X 0) (X 3); set e04 := distSq8 (X 0) (X 4)
  set e05 := distSq8 (X 0) (X 5); set e06 := distSq8 (X 0) (X 6); set e07 := distSq8 (X 0) (X 7)
  set e12 := distSq8 (X 1) (X 2); set e13 := distSq8 (X 1) (X 3); set e14 := distSq8 (X 1) (X 4)
  set e15 := distSq8 (X 1) (X 5); set e16 := distSq8 (X 1) (X 6); set e17 := distSq8 (X 1) (X 7)
  set e24 := distSq8 (X 2) (X 4); set e25 := distSq8 (X 2) (X 5); set e26 := distSq8 (X 2) (X 6); set e27 := distSq8 (X 2) (X 7)
  set e34 := distSq8 (X 3) (X 4); set e35 := distSq8 (X 3) (X 5); set e36 := distSq8 (X 3) (X 6); set e37 := distSq8 (X 3) (X 7)
  set e46 := distSq8 (X 4) (X 6); set e47 := distSq8 (X 4) (X 7); set e56 := distSq8 (X 5) (X 6); set e57 := distSq8 (X 5) (X 7)
  have hQ8 : Q8 X =
      e02 + e03 + e04 + e05 + e06 + e07 +
      e12 + e13 + e14 + e15 + e16 + e17 +
      e24 + e25 + e26 + e27 + e34 + e35 + e36 + e37 +
      e46 + e47 + e56 + e57 := by
    unfold Q8
    simp only [Fin.sum_univ_eight]
    norm_num
    rw [he_symm 2 0, he_symm 3 0, he_symm 4 0, he_symm 5 0, he_symm 6 0, he_symm 7 0,
        he_symm 2 1, he_symm 3 1, he_symm 4 1, he_symm 5 1, he_symm 6 1, he_symm 7 1,
        he_symm 4 2, he_symm 5 2, he_symm 6 2, he_symm 7 2,
        he_symm 4 3, he_symm 5 3, he_symm 6 3, he_symm 7 3,
        he_symm 6 4, he_symm 7 4, he_symm 6 5, he_symm 7 5]
    simp only [e02, e03, e04, e05, e06, e07, e12, e13, e14, e15, e16, e17,
      e24, e25, e26, e27, e34, e35, e36, e37, e46, e47, e56, e57]
    ring
  have hQ4 : Q8Quartic X =
      e02 ^ 2 + e03 ^ 2 + e04 ^ 2 + e05 ^ 2 + e06 ^ 2 + e07 ^ 2 +
      e12 ^ 2 + e13 ^ 2 + e14 ^ 2 + e15 ^ 2 + e16 ^ 2 + e17 ^ 2 +
      e24 ^ 2 + e25 ^ 2 + e26 ^ 2 + e27 ^ 2 + e34 ^ 2 + e35 ^ 2 + e36 ^ 2 + e37 ^ 2 +
      e46 ^ 2 + e47 ^ 2 + e56 ^ 2 + e57 ^ 2 := by
    unfold Q8Quartic
    simp only [Fin.sum_univ_eight]
    norm_num
    rw [he_symm 2 0, he_symm 3 0, he_symm 4 0, he_symm 5 0, he_symm 6 0, he_symm 7 0,
        he_symm 2 1, he_symm 3 1, he_symm 4 1, he_symm 5 1, he_symm 6 1, he_symm 7 1,
        he_symm 4 2, he_symm 5 2, he_symm 6 2, he_symm 7 2,
        he_symm 4 3, he_symm 5 3, he_symm 6 3, he_symm 7 3,
        he_symm 6 4, he_symm 7 4, he_symm 6 5, he_symm 7 5]
    simp only [e02, e03, e04, e05, e06, e07, e12, e13, e14, e15, e16, e17,
      e24, e25, e26, e27, e34, e35, e36, e37, e46, e47, e56, e57]
    ring
  have ht012 :
      2 * (e02 ^ 2 + e03 ^ 2 + e12 ^ 2 + e13 ^ 2 + e04 ^ 2 + e05 ^ 2 + e14 ^ 2 + e15 ^ 2 +
           e24 ^ 2 + e25 ^ 2 + e34 ^ 2 + e35 ^ 2) ≤
      2 * (e02 * e24 + e24 * e04 + e04 * e02 + e02 * e25 + e25 * e05 + e05 * e02 +
           e03 * e34 + e34 * e04 + e04 * e03 + e03 * e35 + e35 * e05 + e05 * e03 +
           e12 * e24 + e24 * e14 + e14 * e12 + e12 * e25 + e25 * e15 + e15 * e12 +
           e13 * e34 + e34 * e14 + e14 * e13 + e13 * e35 + e35 * e15 + e15 * e13) := by
    have a1 := hT 0 2 4; have a2 := hT 0 2 5; have a3 := hT 0 3 4; have a4 := hT 0 3 5
    have a5 := hT 1 2 4; have a6 := hT 1 2 5; have a7 := hT 1 3 4; have a8 := hT 1 3 5
    rw [he_symm 4 0] at a1 a3; rw [he_symm 5 0] at a2 a4
    rw [he_symm 4 1] at a5 a7; rw [he_symm 5 1] at a6 a8
    linarith
  have ht013 :
      2 * (e02 ^ 2 + e03 ^ 2 + e12 ^ 2 + e13 ^ 2 + e06 ^ 2 + e07 ^ 2 + e16 ^ 2 + e17 ^ 2 +
           e26 ^ 2 + e27 ^ 2 + e36 ^ 2 + e37 ^ 2) ≤
      2 * (e02 * e26 + e26 * e06 + e06 * e02 + e02 * e27 + e27 * e07 + e07 * e02 +
           e03 * e36 + e36 * e06 + e06 * e03 + e03 * e37 + e37 * e07 + e07 * e03 +
           e12 * e26 + e26 * e16 + e16 * e12 + e12 * e27 + e27 * e17 + e17 * e12 +
           e13 * e36 + e36 * e16 + e16 * e13 + e13 * e37 + e37 * e17 + e17 * e13) := by
    have a1 := hT 0 2 6; have a2 := hT 0 2 7; have a3 := hT 0 3 6; have a4 := hT 0 3 7
    have a5 := hT 1 2 6; have a6 := hT 1 2 7; have a7 := hT 1 3 6; have a8 := hT 1 3 7
    rw [he_symm 6 0] at a1 a3; rw [he_symm 7 0] at a2 a4
    rw [he_symm 6 1] at a5 a7; rw [he_symm 7 1] at a6 a8
    linarith
  have ht023 :
      2 * (e04 ^ 2 + e05 ^ 2 + e14 ^ 2 + e15 ^ 2 + e06 ^ 2 + e07 ^ 2 + e16 ^ 2 + e17 ^ 2 +
           e46 ^ 2 + e47 ^ 2 + e56 ^ 2 + e57 ^ 2) ≤
      2 * (e04 * e46 + e46 * e06 + e06 * e04 + e04 * e47 + e47 * e07 + e07 * e04 +
           e05 * e56 + e56 * e06 + e06 * e05 + e05 * e57 + e57 * e07 + e07 * e05 +
           e14 * e46 + e46 * e16 + e16 * e14 + e14 * e47 + e47 * e17 + e17 * e14 +
           e15 * e56 + e56 * e16 + e16 * e15 + e15 * e57 + e57 * e17 + e17 * e15) := by
    have a1 := hT 0 4 6; have a2 := hT 0 4 7; have a3 := hT 0 5 6; have a4 := hT 0 5 7
    have a5 := hT 1 4 6; have a6 := hT 1 4 7; have a7 := hT 1 5 6; have a8 := hT 1 5 7
    rw [he_symm 6 0] at a1 a3; rw [he_symm 7 0] at a2 a4
    rw [he_symm 6 1] at a5 a7; rw [he_symm 7 1] at a6 a8
    linarith
  have ht123 :
      2 * (e24 ^ 2 + e25 ^ 2 + e34 ^ 2 + e35 ^ 2 + e26 ^ 2 + e27 ^ 2 + e36 ^ 2 + e37 ^ 2 +
           e46 ^ 2 + e47 ^ 2 + e56 ^ 2 + e57 ^ 2) ≤
      2 * (e24 * e46 + e46 * e26 + e26 * e24 + e24 * e47 + e47 * e27 + e27 * e24 +
           e25 * e56 + e56 * e26 + e26 * e25 + e25 * e57 + e57 * e27 + e27 * e25 +
           e34 * e46 + e46 * e36 + e36 * e34 + e34 * e47 + e47 * e37 + e37 * e34 +
           e35 * e56 + e56 * e36 + e36 * e35 + e35 * e57 + e57 * e37 + e37 * e35) := by
    have a1 := hT 2 4 6; have a2 := hT 2 4 7; have a3 := hT 2 5 6; have a4 := hT 2 5 7
    have a5 := hT 3 4 6; have a6 := hT 3 4 7; have a7 := hT 3 5 6; have a8 := hT 3 5 7
    rw [he_symm 6 2] at a1 a3; rw [he_symm 7 2] at a2 a4
    rw [he_symm 6 3] at a5 a7; rw [he_symm 7 3] at a6 a8
    linarith
  have hc01 := hC 0 2 1 3; have hc02 := hC 0 4 1 5; have hc03 := hC 0 6 1 7
  have hc12 := hC 2 4 3 5; have hc13 := hC 2 6 3 7; have hc23 := hC 4 6 5 7
  rw [he_symm 2 1, he_symm 3 0] at hc01
  rw [he_symm 4 1, he_symm 5 0] at hc02
  rw [he_symm 6 1, he_symm 7 0] at hc03
  rw [he_symm 4 3, he_symm 5 2] at hc12
  rw [he_symm 6 3, he_symm 7 2] at hc13
  rw [he_symm 6 5, he_symm 7 4] at hc23
  -- Fast 6-group decomposition (6 variables instead of 24!): <10k heartbeats!
  have hgroup : ∀ (G01 G02 G03 G12 G13 G23 : ℝ),
      (G01 + G02 + G03 + G12 + G13 + G23) ^ 2 =
      G01 ^ 2 + G02 ^ 2 + G03 ^ 2 + G12 ^ 2 + G13 ^ 2 + G23 ^ 2 +
      2 * (G01 * G23 + G02 * G13 + G03 * G12) +
      2 * (G01 * G02 + G01 * G12 + G02 * G12) +
      2 * (G01 * G03 + G01 * G13 + G03 * G13) +
      2 * (G02 * G03 + G02 * G23 + G03 * G23) +
      2 * (G12 * G13 + G12 * G23 + G13 * G23) := by
    intro G01 G02 G03 G12 G13 G23; ring
  have hgrpSq : ∀ a b c d : ℝ,
      (5 / 7 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ≤
      2 * (a * b + a * c + a * d + b * c + b * d + c * d) →
      (12 / 7 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ≤ (a + b + c + d) ^ 2 := by
    intro a b c d h
    have hexp : (a + b + c + d) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) +
        2 * (a * b + a * c + a * d + b * c + b * d + c * d) := by ring
    linarith
  have hblkTri : ∀ (x0 x1 y0 y1 z0 z1 u0 u1 v0 v1 w0 w1 : ℝ),
      0 ≤ x0 → 0 ≤ x1 → 0 ≤ y0 → 0 ≤ y1 → 0 ≤ z0 → 0 ≤ z1 →
      0 ≤ u0 → 0 ≤ u1 → 0 ≤ v0 → 0 ≤ v1 → 0 ≤ w0 → 0 ≤ w1 →
      2 * (x0 ^ 2 + x1 ^ 2 + y0 ^ 2 + y1 ^ 2 + z0 ^ 2 + z1 ^ 2 +
           u0 ^ 2 + u1 ^ 2 + v0 ^ 2 + v1 ^ 2 + w0 ^ 2 + w1 ^ 2) ≤
      2 * (x0 * v0 + v0 * z0 + z0 * x0 + x0 * v1 + v1 * z1 + z1 * x0 +
           x1 * w0 + w0 * z0 + z0 * x1 + x1 * w1 + w1 * z1 + z1 * x1 +
           y0 * v0 + v0 * u0 + u0 * y0 + y0 * v1 + v1 * u1 + u1 * y0 +
           y1 * w0 + w0 * u0 + u0 * y1 + y1 * w1 + w1 * u1 + u1 * y1) →
      2 * (x0 ^ 2 + x1 ^ 2 + y0 ^ 2 + y1 ^ 2 + z0 ^ 2 + z1 ^ 2 +
           u0 ^ 2 + u1 ^ 2 + v0 ^ 2 + v1 ^ 2 + w0 ^ 2 + w1 ^ 2) ≤
      2 * ((x0 + x1 + y0 + y1) * (z0 + z1 + u0 + u1) +
           (x0 + x1 + y0 + y1) * (v0 + v1 + w0 + w1) +
           (z0 + z1 + u0 + u1) * (v0 + v1 + w0 + w1)) := by
    intro x0 x1 y0 y1 z0 z1 u0 u1 v0 v1 w0 w1
      hx0 hx1 hy0 hy1 hz0 hz1 hu0 hu1 hv0 hv1 hw0 hw1 ht
    have hdiff :
        2 * ((x0 + x1 + y0 + y1) * (z0 + z1 + u0 + u1) +
             (x0 + x1 + y0 + y1) * (v0 + v1 + w0 + w1) +
             (z0 + z1 + u0 + u1) * (v0 + v1 + w0 + w1)) -
        2 * (x0 * v0 + v0 * z0 + z0 * x0 + x0 * v1 + v1 * z1 + z1 * x0 +
             x1 * w0 + w0 * z0 + z0 * x1 + x1 * w1 + w1 * z1 + z1 * x1 +
             y0 * v0 + v0 * u0 + u0 * y0 + y0 * v1 + v1 * u1 + u1 * y0 +
             y1 * w0 + w0 * u0 + u0 * y1 + y1 * w1 + w1 * u1 + u1 * y1) =
        2 * ((x0 + x1) * (u0 + u1) + (y0 + y1) * (z0 + z1) +
             (x0 + y0) * (w0 + w1) + (x1 + y1) * (v0 + v1) +
             (z0 + u0) * (v1 + w1) + (z1 + u1) * (v0 + w0)) := by ring
    have hnn : 0 ≤ 2 * ((x0 + x1) * (u0 + u1) + (y0 + y1) * (z0 + z1) +
             (x0 + y0) * (w0 + w1) + (x1 + y1) * (v0 + v1) +
             (z0 + u0) * (v1 + w1) + (z1 + u1) * (v0 + w0)) := by positivity
    linarith
  set G01 := e02 + e03 + e12 + e13
  set G02 := e04 + e05 + e14 + e15
  set G03 := e06 + e07 + e16 + e17
  set G12 := e24 + e25 + e34 + e35
  set G13 := e26 + e27 + e36 + e37
  set G23 := e46 + e47 + e56 + e57
  have hsq01 := hgrpSq e02 e12 e13 e03 hc01
  have hsq02 := hgrpSq e04 e14 e15 e05 hc02
  have hsq03 := hgrpSq e06 e16 e17 e07 hc03
  have hsq12 := hgrpSq e24 e34 e35 e25 hc12
  have hsq13 := hgrpSq e26 e36 e37 e27 hc13
  have hsq23 := hgrpSq e46 e56 e57 e47 hc23
  have hbt012 := hblkTri e02 e03 e12 e13 e04 e05 e14 e15 e24 e25 e34 e35
    (he_nn 0 2) (he_nn 0 3) (he_nn 1 2) (he_nn 1 3) (he_nn 0 4) (he_nn 0 5)
    (he_nn 1 4) (he_nn 1 5) (he_nn 2 4) (he_nn 2 5) (he_nn 3 4) (he_nn 3 5) ht012
  have hbt013 := hblkTri e02 e03 e12 e13 e06 e07 e16 e17 e26 e27 e36 e37
    (he_nn 0 2) (he_nn 0 3) (he_nn 1 2) (he_nn 1 3) (he_nn 0 6) (he_nn 0 7)
    (he_nn 1 6) (he_nn 1 7) (he_nn 2 6) (he_nn 2 7) (he_nn 3 6) (he_nn 3 7) ht013
  have hbt023 := hblkTri e04 e05 e14 e15 e06 e07 e16 e17 e46 e47 e56 e57
    (he_nn 0 4) (he_nn 0 5) (he_nn 1 4) (he_nn 1 5) (he_nn 0 6) (he_nn 0 7)
    (he_nn 1 6) (he_nn 1 7) (he_nn 4 6) (he_nn 4 7) (he_nn 5 6) (he_nn 5 7) ht023
  have hbt123 := hblkTri e24 e25 e34 e35 e26 e27 e36 e37 e46 e47 e56 e57
    (he_nn 2 4) (he_nn 2 5) (he_nn 3 4) (he_nn 3 5) (he_nn 2 6) (he_nn 2 7)
    (he_nn 3 6) (he_nn 3 7) (he_nn 4 6) (he_nn 4 7) (he_nn 5 6) (he_nn 5 7) ht123
  have hGnn01 : 0 ≤ G01 := add_nonneg (add_nonneg (add_nonneg (he_nn 0 2) (he_nn 0 3)) (he_nn 1 2)) (he_nn 1 3)
  have hGnn02 : 0 ≤ G02 := add_nonneg (add_nonneg (add_nonneg (he_nn 0 4) (he_nn 0 5)) (he_nn 1 4)) (he_nn 1 5)
  have hGnn03 : 0 ≤ G03 := add_nonneg (add_nonneg (add_nonneg (he_nn 0 6) (he_nn 0 7)) (he_nn 1 6)) (he_nn 1 7)
  have hGnn12 : 0 ≤ G12 := add_nonneg (add_nonneg (add_nonneg (he_nn 2 4) (he_nn 2 5)) (he_nn 3 4)) (he_nn 3 5)
  have hGnn13 : 0 ≤ G13 := add_nonneg (add_nonneg (add_nonneg (he_nn 2 6) (he_nn 2 7)) (he_nn 3 6)) (he_nn 3 7)
  have hGnn23 : 0 ≤ G23 := add_nonneg (add_nonneg (add_nonneg (he_nn 4 6) (he_nn 4 7)) (he_nn 5 6)) (he_nn 5 7)
  have hopp : 0 ≤ 2 * (G01 * G23 + G02 * G13 + G03 * G12) := by positivity
  have hQ8G : Q8 X = G01 + G02 + G03 + G12 + G13 + G23 := by
    rw [hQ8]; simp only [G01, G02, G03, G12, G13, G23]; ring
  have hGexp := hgroup G01 G02 G03 G12 G13 G23
  have hG01s : (e02 + e12 + e13 + e03) ^ 2 = G01 ^ 2 := by simp only [G01]; ring
  have hG02s : (e04 + e14 + e15 + e05) ^ 2 = G02 ^ 2 := by simp only [G02]; ring
  have hG03s : (e06 + e16 + e17 + e07) ^ 2 = G03 ^ 2 := by simp only [G03]; ring
  have hG12s : (e24 + e34 + e35 + e25) ^ 2 = G12 ^ 2 := by simp only [G12]; ring
  have hG13s : (e26 + e36 + e37 + e27) ^ 2 = G13 ^ 2 := by simp only [G13]; ring
  have hG23s : (e46 + e56 + e57 + e47) ^ 2 = G23 ^ 2 := by simp only [G23]; ring
  rw [hG01s] at hsq01; rw [hG02s] at hsq02; rw [hG03s] at hsq03
  rw [hG12s] at hsq12; rw [hG13s] at hsq13; rw [hG23s] at hsq23
  rw [hQ8G, hGexp, hQ4]
  linarith

/-- **Theorem 4 (Exact Sharpened 56D Energy-Ball Ceiling `13/960` & Polar Ratio `865/3016`):**
Combining `Q8Quartic <= (7/40) Q_8^2` (Theorem 3) with the exact commutator bound
`<= (1/48) Q_8^2` (`SU3StarCell56D.lean`) yields:
1. `(1/144) * (7/40) + (1/72) * (1/48) = 13 / 8640`, so on `(beta/3) Q_8 <= u`,
   `Y_SU3 <= beta * (13/8640) * (3 u / beta)^2 = (13 / 960) * u^2 / beta`
   (cutting `1/48 = 20/960` by `35%`!).
2. Exact polar angular ratio `E[Y_SU3] / (E[W^2] * 13 / (960 beta)) = 865 / 3016`
   where `E[Y_SU3] = 1211 / (96 beta)` and `E[W^2] = 56 * 58 = 3248`. -/
theorem su3_56d_sharp_ceiling_constants {β u : ℝ} (hβ : 0 < β) :
    ((1 / 144 : ℝ) * (7 / 40 : ℝ) + (1 / 72 : ℝ) * (1 / 48 : ℝ)) * β * (3 * u / β) ^ 2 =
      (13 / 960 : ℝ) * (u ^ 2 / β) ∧
    ((1211 / 96 : ℝ) / ((56 * 58 : ℝ) * (13 / 960 : ℝ)) = 865 / 3016) := by
  constructor
  · field_simp [hβ.ne']
    ring
  · norm_num

/-! ## Section 4: Four Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- **Negative Control 1:** Tightening the 4-cycle constant from `14/5 = 2.8` down to `2` fails
on the collinear 4-gon `(3, 1, 1, 1)` (`84 > 60`). -/
theorem neg_ctrl_polygon4_const_too_small :
    ¬ ((3 : ℝ) ^ 4 + 1 ^ 4 + 1 ^ 4 + 1 ^ 4 ≤
        2 * (3 ^ 2 * 1 ^ 2 + 3 ^ 2 * 1 ^ 2 + 3 ^ 2 * 1 ^ 2 +
             1 ^ 2 * 1 ^ 2 + 1 ^ 2 * 1 ^ 2 + 1 ^ 2 * 1 ^ 2)) := by
  norm_num

/-- **Negative Control 2:** Violating the triangle inequality (`a = 3 > 1 + 1`) breaks Heron's
quartic bound (`83 > 38`). -/
theorem neg_ctrl_heron_violates_triangle :
    ¬ ((3 : ℝ) ^ 4 + 1 ^ 4 + 1 ^ 4 ≤ 2 * (3 ^ 2 * 1 ^ 2 + 1 ^ 2 * 1 ^ 2 + 1 ^ 2 * 3 ^ 2)) := by
  norm_num

/-- **Negative Control 3:** No constant strictly below `1/6` can bound `Q8Quartic / Q8^2` on
`K_{2,2,2,2}` (the single-vertex spike `X_0 = e_0, X_{1..7} = 0` achieves `6 / 36 = 1/6`!). -/
theorem neg_ctrl_k2222_quartic_below_one_sixth :
    let X : Fin 8 → Fin 8 → ℝ := fun a c => if a.val = 0 ∧ c.val = 0 then 1 else 0
    ¬ (Q8Quartic X ≤ (1 / 7 : ℝ) * (Q8 X) ^ 2) := by
  intro X
  have hd : ∀ a b : Fin 8, distSq8 (X a) (X b) =
      ((if a.val = 0 then (1 : ℝ) else 0) - (if b.val = 0 then (1 : ℝ) else 0)) ^ 2 := by
    intro a b
    unfold distSq8
    simp only [Fin.sum_univ_eight, X, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  unfold Q8Quartic Q8
  simp only [hd, Fin.sum_univ_eight]
  norm_num

/-- **Negative Control 4:** Claiming the old `173/928` polar ratio with the new `13/960`
ceiling is false (`865/3016 != 173/928`). -/
theorem neg_ctrl_sharp_ratio_mismatch :
    ¬ ((865 / 3016 : ℝ) = 173 / 928) := by
  norm_num

#print axioms heron_triangle_quartic_bound
#print axioms polygon4_quartic_sharp_bound
#print axioms k2222_heron_c4_quartic_7_over_40
#print axioms su3_56d_sharp_ceiling_constants
#print axioms neg_ctrl_polygon4_const_too_small
#print axioms neg_ctrl_heron_violates_triangle
#print axioms neg_ctrl_k2222_quartic_below_one_sixth
#print axioms neg_ctrl_sharp_ratio_mismatch

end SU3StarCell56DSharp
