import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- The finite parts of the wave calculation. No theorem about zeros or
   convergence of the full explicit formula is assumed or established. -/
namespace PrimeWaves
open Real Finset
noncomputable section

/-- Every ordinate is an input to this identity. -/
def contribution (x t : ℝ) : ℂ :=
  Complex.exp (((1 : ℂ) / 2 + t * Complex.I) * Real.log x) /
    ((1 : ℂ) / 2 + t * Complex.I)

def q (x t : ℝ) : ℝ :=
  -2 * √x * ((1/2) * Real.cos (t * Real.log x) +
    t * Real.sin (t * Real.log x)) / (1/4 + t*t)

theorem denominator (t : ℝ) : 0 < 1/4 + t*t := by nlinarith [sq_nonneg t]

theorem half (x : ℝ) (h : 0 < x) :
    Real.exp (Real.log x / 2) = √x := by
  have he : Real.exp (Real.log x / 2) * Real.exp (Real.log x / 2) = x := by
    rw [← exp_add, add_halves, exp_log h]
  nlinarith [Real.sqrt_nonneg x, Real.mul_self_sqrt h.le,
    Real.exp_pos (Real.log x / 2)]

theorem component (x t : ℝ) (h : 0 < x) :
    -2 * (contribution x t).re = q x t := by
  unfold contribution q
  rw [Complex.div_re, Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, zero_div, sub_zero, add_zero, zero_add]
  rw [show (1:ℝ) / 2 * Real.log x = Real.log x / 2 by ring, half x h]
  ring

theorem pair (x t : ℝ) (h : 0 < x) :
    -((contribution x t).re + (contribution x (-t)).re) = q x t := by
  have a := component x t h
  have b := component x (-t) h
  have same : q x (-t) = q x t := by simp [q, neg_mul, Real.cos_neg, Real.sin_neg]
  rw [same] at b
  linarith

/-- Constants cancel at the endpoints, regardless of the cutoff. -/
theorem subtraction (x y c : ℝ) (s : Finset ℕ) (t : ℕ → ℝ) :
    (y - c + ∑ i ∈ s, q y (t i)) - (x - c + ∑ i ∈ s, q x (t i))
      = y - x + ∑ i ∈ s, (q y (t i) - q x (t i)) := by
  rw [Finset.sum_sub_distrib]
  ring

/-- The weighted staircase changes by the weight assigned to the new integer. -/
theorem jump (a : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), a i) - (∑ i ∈ range n, a i) = a n := by
  rw [sum_range_succ]
  ring

/-- Half the smallest positive weight separates the two cases if
    the error is strictly less than half log two. This is sufficient only. -/
theorem threshold (y z : ℝ) (hy : y = 0 ∨ Real.log 2 ≤ y)
    (hz : |z-y| < Real.log 2 / 2) : Real.log 2 / 2 < z ↔ y ≠ 0 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨a,b⟩ := abs_lt.mp hz
  rcases hy with hy | hy
  · simp [hy, show ¬ Real.log 2 / 2 < z by linarith]
  · exact iff_of_true (by linarith) (by linarith)

/-- A specific denominator in the eta calculation is bounded away from zero. -/
theorem eta_safe (r c s : ℝ) (h : c^2 + s^2 = 1) (hr : r^2 = 2)
    (hp : 0 ≤ r) : (4:ℝ)/25 < (1-r*c)^2 + (r*s)^2 := by
  have hc : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hb : r < 71/50 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc hp, congrArg (fun x : ℝ => r^2*x) h]

/-- The exact denominator for any nonempty block of cutoffs is positive. -/
theorem block_denominator (m : ℕ) (h : 0 < m) : (0:ℝ) < (m : ℝ) := by
  exact_mod_cast h

/-- A finite average can be evaluated as an explicitly weighted sum.
    The coefficient of observation i counts the truncations that contain it. -/
theorem average (a : ℕ → ℝ) (m : ℕ) (hm : 0 < m) :
    (∑ k ∈ range m, ∑ i ∈ range (m + k + 1), a i) / (m:ℝ) =
      (∑ i ∈ range (2*m), ((min m (2*m-i) : ℕ) : ℝ) * a i) / (m:ℝ) := by
  have full : ∀ k ∈ range m, (∑ i ∈ range (m+k+1), a i) =
      ∑ i ∈ range (2*m), if i < m + k + 1 then a i else 0 := by
    intro k hk
    simp only [mem_range] at hk
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_range,mem_filter]
    omega
  rw [sum_congr rfl full, sum_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have heq : (range m).filter (fun k => i < m + k + 1) = Ico (i-m) m := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [heq, Nat.card_Ico, show m - (i-m) = min m (2*m-i) by omega]

def power (n : ℕ) : Prop := ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p^k = n

theorem distinct_divisors (n : ℕ) (two : 2 ∣ n) (three : 3 ∣ n) : ¬ power n := by
  rintro ⟨p,k,hp,_,hk⟩
  rw [← hk] at two three
  have h2 := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp
    (Nat.prime_two.dvd_of_dvd_pow two)
  have h3 := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp
    (Nat.prime_three.dvd_of_dvd_pow three)
  omega

theorem two_cases : ¬ power 4092 ∧ power 4096 :=
  ⟨distinct_divisors _ (by decide) (by decide), 2, 12, Nat.prime_two, by decide, by decide⟩

/-- The two integer scores are checked against the saved rows by WaveAudit.
    This implication is about those scores. It does not analyse a tail. -/
theorem cut_impossible (cut : ℝ) :
    ¬ ((cut < 2157196550 ↔ power 4092) ∧ (cut < 793891209 ↔ power 4096)) := by
  rintro ⟨a,b⟩
  have h := b.mpr two_cases.2
  exact two_cases.1 (a.mp (by linarith))

#print axioms distinct_divisors
#print axioms two_cases
#print axioms cut_impossible
#print axioms denominator
#print axioms half
#print axioms component
#print axioms pair
#print axioms subtraction
#print axioms jump
#print axioms threshold
#print axioms eta_safe
#print axioms block_denominator
#print axioms average
end
end PrimeWaves
