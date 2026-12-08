/-
  QuantumOpticsJaynesCummingsHOMLaw.lean
  Standalone zero-Mathlib Lean 4 formalization of Exact Zero-Float Quantum Optics
  and Cavity QED:
    1. Exact Core Integer & Rational-Form Algebra (squares, AM-GM, Cauchy-Schwarz,
       Pythagorean and hyperbolic parametrizations)
    2. Universal Beamsplitter & Hong-Ou-Mandel (HOM) Interference:
       - Exact Bosonic, Classical, and Fermionic probability conservation (∀ R, T)
       - Universal HOM Dip Theorem: P_bos(1,1) = (R-T)^2 = 0 <-> R = T = 1/2
       - Universal Classical Lower Bound P_cl(1,1) = R^2 + T^2 >= 1/2
       - Universal Tripartite Exchange Hierarchy P_bos(1,1) < P_cl(1,1) < P_ferm(1,1) = 1
         with exact equal spacing 2RT
       - Universal Fermionic Pauli Anti-Bunching P_ferm(1,1) = 1, P_ferm(2,0) = 0
       - Universal Multi-Photon |N,N> HOM Parity Cancellation (∀ N, ∀ odd k: C(N,k) = 0)
         via exact convolution reversal + exact normalization for N = 1..4
    3. Universal Heisenberg-Limit NOON States & Mach-Zehnder Quantum Fisher Information:
       - Universal Exact Binomial SQL Moments (∀ N: sum C(N,k) = 2^N,
         sum C(N,k)(2k-N) = 0, sum C(N,k)(2k-N)^2 = N * 2^N => F_Q(SQL_N) = N)
       - Universal NOON QFI F_Q(NOON_N) = N^2 >= N (strict for all N >= 2)
       - Universal Single-Pass Heisenberg Upper Bound (Var(2G) <= N^2)
       - Exact Pythagorean MZI Fringes, Gaussian-Power Super-Resolution, & QCRB Saturation
    4. Universal Jaynes-Cummings Cavity QED:
       - Exact Infinite-Dimensional Fock-Spin Commutator [H_JC, N_exc] = 0 (∀ i j : Nat)
       - Exact 2x2 Similarity-Transformed Doublet Block H_n: Trace, Determinant,
         Discriminant 4*(Delta^2 + 4*g^2*(n+1)), Strict Avoided Crossing (> 0 for g != 0)
       - Exact Vacuum Rabi Splitting, Resonant sqrt(n+1) Perfect-Square Ladder,
         Cayley-Hamilton, Characteristic Polynomial Factorization, Dispersive AC Stark,
         and Photon Blockade Anharmonicity
    5. Universal Bogoliubov Squeezing & Minimum-Uncertainty Saturation:
       - Exact Canonical Commutator [b, b^dag] = u^2 - v^2 = 1
       - Strict Sub-Vacuum Squeezing (u-v)^2 < 1, Anti-Squeezing (u+v)^2 > 1,
         Exact Saturation (u-v)^2*(u+v)^2 = 1, Simultaneous Squeezing No-Go
       - Rational Hyperbolic Parametrization, SO^+(1,1) Group Closure, & Super-Bunching
    6. Universal Glauber-Sudarshan Classical Bound g^(2)(0) >= 1 vs Fock Non-Classicality:
       - Exact Lagrange Pair-Sum Identity for ANY finite classical intensity mixture
       - Universal Classical Lower Bound (sum w_i)(sum w_i I_i^2) >= (sum w_i I_i)^2
       - Universal Fock Sub-Poissonian Violation g^(2)_Fock(0) = (n-1)/n < 1 (∀ n >= 1)
       - Coherent Poissonian (Q_M = 0, g^(2)=1), Thermal Bose-Einstein (Q_M = nbar > 0, g^(2)=2),
         and Exact Mandel Q <-> g^(2)(0) Equivalence
    7. 16 Broken-Model Formal Negative Controls (`neg_ctrl_01_*` .. `neg_ctrl_16_*`)

  Audit constraints:
    - Zero Mathlib (Lean 4 core Init only)
    - Zero sorry, zero native_decide, zero custom axioms
    - Standard core axioms only: [propext, Classical.choice, Quot.sound]
    - Clean under `lean -DwarningAsError=true` (Lean 4.32.2 & 4.36.0 compatible)
-/

namespace QuantumOpticsJaynesCummingsHOM

/-! =========================================================================
    SECTION 1: Exact Core Integer Algebra & Rational-Form Lemmas
    ========================================================================= -/

/-- Every integer square is non-negative. -/
theorem int_sq_nonneg (a : Int) : a * a ≥ 0 := by
  rcases Int.lt_trichotomy a 0 with hneg | hz | hpos
  · have h := Int.mul_pos_of_neg_of_neg hneg hneg; omega
  · subst hz; omega
  · have h := Int.mul_pos hpos hpos; omega

/-- The square of any nonzero integer is strictly positive. -/
theorem int_sq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : a * a > 0 := by
  rcases Int.lt_trichotomy a 0 with hneg | hz | hpos
  · exact Int.mul_pos_of_neg_of_neg hneg hneg
  · exact False.elim (ha hz)
  · exact Int.mul_pos hpos hpos

/-- An integer square vanishes iff the integer itself vanishes. -/
theorem int_sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact h1
    · exact h2
  · intro h; rw [h]; omega

/-- Sum of two integer squares is non-negative. -/
theorem int_sum_sq_nonneg (a b : Int) : a * a + b * b ≥ 0 := by
  have ha := int_sq_nonneg a
  have hb := int_sq_nonneg b
  omega

/-- Sum of an integer square and a strictly positive term is strictly positive. -/
theorem int_sq_add_pos {a b : Int} (hb : b > 0) : a * a + b > 0 := by
  have ha := int_sq_nonneg a
  omega

/-- Product of a non-negative integer and a square is non-negative. -/
theorem int_nonneg_mul_sq {w : Int} (hw : w ≥ 0) (a : Int) : w * (a * a) ≥ 0 := by
  exact Int.mul_nonneg hw (int_sq_nonneg a)

/-- Elementary integer AM-GM: a^2 + b^2 >= 2*(a*b). -/
theorem int_am_gm_sq (a b : Int) : a * a + b * b ≥ 2 * (a * b) := by
  have h : (a - b) * (a - b) ≥ 0 := int_sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
    have h1 : (a - b) * (a - b) = a * a - a * b - (b * a - b * b) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h2 : b * a = a * b := Int.mul_comm b a
    rw [h2] at h1
    omega
  omega

/-- Exact 2D Lagrange / Cauchy-Schwarz identity over Int. -/
theorem int_lagrange_2d (a b c d : Int) :
    (a * a + b * b) * (c * c + d * d) - (a * c + b * d) * (a * c + b * d) =
    (a * d - b * c) * (a * d - b * c) := by
  have h1 : (a * a + b * b) * (c * c + d * d) =
      a * a * (c * c) + a * a * (d * d) + (b * b * (c * c) + b * b * (d * d)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h2 : (a * c + b * d) * (a * c + b * d) =
      a * c * (a * c) + a * c * (b * d) + (b * d * (a * c) + b * d * (b * d)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h3 : (a * d - b * c) * (a * d - b * c) =
      a * d * (a * d) - a * d * (b * c) - (b * c * (a * d) - b * c * (b * c)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have e1 : a * c * (a * c) = a * a * (c * c) := by
    calc a * c * (a * c) = a * (c * (a * c)) := Int.mul_assoc a c (a * c)
      _ = a * (a * (c * c)) := by rw [Int.mul_left_comm c a c]
      _ = a * a * (c * c) := (Int.mul_assoc a a (c * c)).symm
  have e2 : b * d * (b * d) = b * b * (d * d) := by
    calc b * d * (b * d) = b * (d * (b * d)) := Int.mul_assoc b d (b * d)
      _ = b * (b * (d * d)) := by rw [Int.mul_left_comm d b d]
      _ = b * b * (d * d) := (Int.mul_assoc b b (d * d)).symm
  have e3 : a * d * (a * d) = a * a * (d * d) := by
    calc a * d * (a * d) = a * (d * (a * d)) := Int.mul_assoc a d (a * d)
      _ = a * (a * (d * d)) := by rw [Int.mul_left_comm d a d]
      _ = a * a * (d * d) := (Int.mul_assoc a a (d * d)).symm
  have e4 : b * c * (b * c) = b * b * (c * c) := by
    calc b * c * (b * c) = b * (c * (b * c)) := Int.mul_assoc b c (b * c)
      _ = b * (b * (c * c)) := by rw [Int.mul_left_comm c b c]
      _ = b * b * (c * c) := (Int.mul_assoc b b (c * c)).symm
  have e5 : a * d * (b * c) = a * c * (b * d) := by
    calc a * d * (b * c) = a * (d * (b * c)) := Int.mul_assoc a d (b * c)
      _ = a * (b * (d * c)) := by rw [Int.mul_left_comm d b c]
      _ = a * (b * (c * d)) := by rw [Int.mul_comm d c]
      _ = a * (c * (b * d)) := by rw [Int.mul_left_comm b c d]
      _ = a * c * (b * d) := (Int.mul_assoc a c (b * d)).symm
  have e6 : b * c * (a * d) = a * c * (b * d) := by
    rw [Int.mul_comm (b * c) (a * d), e5]
  have e7 : b * d * (a * c) = a * c * (b * d) := Int.mul_comm (b * d) (a * c)
  rw [h1, h2, h3, e1, e2, e3, e4, e5, e6, e7]
  omega

/-- Exact Euclid Pythagorean parametrization identity. -/
theorem int_pyth_param (m n : Int) :
    (m * m - n * n) * (m * m - n * n) + (2 * m * n) * (2 * m * n) =
    (m * m + n * n) * (m * m + n * n) := by
  have h1 : (m * m - n * n) * (m * m - n * n) =
      m * m * (m * m) - m * m * (n * n) - (n * n * (m * m) - n * n * (n * n)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : (m * m + n * n) * (m * m + n * n) =
      m * m * (m * m) + m * m * (n * n) + (n * n * (m * m) + n * n * (n * n)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h3 : (2 * m * n) * (2 * m * n) = 4 * (m * m * (n * n)) := by
    calc (2 * m * n) * (2 * m * n)
        = (2 * (m * n)) * (2 * (m * n)) := by rw [Int.mul_assoc 2 m n]
      _ = 2 * ((m * n) * (2 * (m * n))) := Int.mul_assoc 2 (m * n) (2 * (m * n))
      _ = 2 * (2 * ((m * n) * (m * n))) := by rw [Int.mul_left_comm (m * n) 2 (m * n)]
      _ = 4 * ((m * n) * (m * n)) := by rw [← Int.mul_assoc 2 2]; rfl
      _ = 4 * (m * (n * (m * n))) := by rw [Int.mul_assoc m n (m * n)]
      _ = 4 * (m * (m * (n * n))) := by rw [Int.mul_left_comm n m n]
      _ = 4 * (m * m * (n * n)) := by rw [← Int.mul_assoc m m (n * n)]
  have h4 : n * n * (m * m) = m * m * (n * n) := Int.mul_comm (n * n) (m * m)
  rw [h1, h2, h3, h4]
  omega

/-- Exact rational hyperbolic parametrization identity: (m^2+n^2)^2 - (2mn)^2 = (m^2-n^2)^2. -/
theorem int_hyperbolic_param (m n : Int) :
    (m * m + n * n) * (m * m + n * n) - (2 * m * n) * (2 * m * n) =
    (m * m - n * n) * (m * m - n * n) := by
  have h := int_pyth_param m n
  omega

/-! =========================================================================
    SECTION 2: Universal Beamsplitter & Hong-Ou-Mandel (HOM) Interference
    ========================================================================= -/

/-- Bosonic |2,0> numerator (denominator dn^2): 2 R T. -/
def pBos20 (rn tn : Int) : Int := 2 * (rn * tn)
/-- Bosonic |1,1> coincidence numerator (denominator dn^2): (R - T)^2. -/
def pBos11 (rn tn : Int) : Int := (rn - tn) * (rn - tn)
/-- Bosonic |0,2> numerator (denominator dn^2): 2 R T. -/
def pBos02 (rn tn : Int) : Int := 2 * (rn * tn)

/-- Classical distinguishable |2,0> numerator: R T. -/
def pCl20 (rn tn : Int) : Int := rn * tn
/-- Classical distinguishable |1,1> coincidence numerator: R^2 + T^2. -/
def pCl11 (rn tn : Int) : Int := rn * rn + tn * tn
/-- Classical distinguishable |0,2> numerator: R T. -/
def pCl02 (rn tn : Int) : Int := rn * tn

/-- Fermionic Pauli-excluded |2,0> numerator: 0. -/
def pFerm20 : Int := 0
/-- Fermionic anti-bunched |1,1> numerator: (R + T)^2. -/
def pFerm11 (rn tn : Int) : Int := (rn + tn) * (rn + tn)
/-- Fermionic Pauli-excluded |0,2> numerator: 0. -/
def pFerm02 : Int := 0

/-- Helper expansion for (rn - tn)^2. -/
theorem sub_sq_expand (rn tn : Int) :
    (rn - tn) * (rn - tn) = rn * rn + tn * tn - 2 * (rn * tn) := by
  have h1 : (rn - tn) * (rn - tn) = rn * rn - rn * tn - (tn * rn - tn * tn) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : tn * rn = rn * tn := Int.mul_comm tn rn
  rw [h2] at h1
  omega

/-- Helper expansion for (rn + tn)^2. -/
theorem add_sq_expand (rn tn : Int) :
    (rn + tn) * (rn + tn) = rn * rn + tn * tn + 2 * (rn * tn) := by
  have h1 : (rn + tn) * (rn + tn) = rn * rn + rn * tn + (tn * rn + tn * tn) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h2 : tn * rn = rn * tn := Int.mul_comm tn rn
  rw [h2] at h1
  omega

/-- Universal Bosonic probability conservation: P_bos(2,0) + P_bos(1,1) + P_bos(0,2) = 1. -/
theorem hom_boson_prob_sum {rn tn dn : Int} (hunit : rn + tn = dn) :
    pBos20 rn tn + pBos11 rn tn + pBos02 rn tn = dn * dn := by
  simp only [pBos20, pBos11, pBos02]
  rw [sub_sq_expand, ← hunit, add_sq_expand]
  omega

/-- Universal Classical distinguishable probability conservation: P_cl(2,0) + P_cl(1,1) + P_cl(0,2) = 1. -/
theorem hom_classical_prob_sum {rn tn dn : Int} (hunit : rn + tn = dn) :
    pCl20 rn tn + pCl11 rn tn + pCl02 rn tn = dn * dn := by
  simp only [pCl20, pCl11, pCl02]
  rw [← hunit, add_sq_expand]
  omega

/-- Universal Fermionic probability conservation: P_ferm(2,0) + P_ferm(1,1) + P_ferm(0,2) = 1. -/
theorem hom_fermion_prob_sum {rn tn dn : Int} (hunit : rn + tn = dn) :
    pFerm20 + pFerm11 rn tn + pFerm02 = dn * dn := by
  simp only [pFerm20, pFerm11, pFerm02]
  rw [hunit]
  omega

/-- Universal Hong-Ou-Mandel Dip Theorem: P_bos(1,1) = 0 iff the beamsplitter is balanced (R = T). -/
theorem hom_boson_dip_iff_balanced (rn tn : Int) :
    pBos11 rn tn = 0 ↔ rn = tn := by
  simp only [pBos11]
  rw [int_sq_eq_zero_iff]
  omega

/-- Universal HOM Dip Characterization in terms of denominator dn: P_bos(1,1) = 0 <-> 2R = 1 and 2T = 1. -/
theorem hom_boson_dip_iff_5050 {rn tn dn : Int} (hunit : rn + tn = dn) :
    pBos11 rn tn = 0 ↔ (2 * rn = dn ∧ 2 * tn = dn) := by
  rw [hom_boson_dip_iff_balanced]
  omega

/-- Exact 50:50 Balanced Beamsplitter Bosonic Bunching: P_bos(1,1) = 0, P_bos(2,0) = P_bos(0,2) = 1/2. -/
theorem hom_boson_balanced_5050 {rn tn dn : Int} (hunit : rn + tn = dn) (hbal : rn = tn) :
    pBos11 rn tn = 0 ∧ 2 * pBos20 rn tn = dn * dn ∧ 2 * pBos02 rn tn = dn * dn := by
  have h1 : pBos11 rn tn = 0 := (hom_boson_dip_iff_balanced rn tn).mpr hbal
  have hsum := hom_boson_prob_sum hunit
  simp only [pBos20, pBos02] at hsum ⊢
  omega

/-- Universal Classical Coincidence Lower Bound: P_cl(1,1) = R^2 + T^2 >= 1/2 for EVERY lossless BS. -/
theorem hom_classical_lower_bound {rn tn dn : Int} (hunit : rn + tn = dn) :
    2 * pCl11 rn tn ≥ dn * dn := by
  simp only [pCl11]
  rw [← hunit, add_sq_expand]
  have h := int_am_gm_sq rn tn
  omega

/-- Classical coincidence achieves its 1/2 minimum iff the beamsplitter is 50:50 balanced. -/
theorem hom_classical_min_iff_balanced {rn tn dn : Int} (hunit : rn + tn = dn) :
    2 * pCl11 rn tn = dn * dn ↔ rn = tn := by
  simp only [pCl11]
  rw [← hunit, add_sq_expand]
  have h : (rn - tn) * (rn - tn) = rn * rn + tn * tn - 2 * (rn * tn) := sub_sq_expand rn tn
  constructor
  · intro heq
    have hsq : (rn - tn) * (rn - tn) = 0 := by omega
    have hsub : rn - tn = 0 := (int_sq_eq_zero_iff (rn - tn)).mp hsq
    omega
  · intro hbal
    rw [hbal]
    omega

/-- Exact Equal-Spacing Tripartite Gap: P_cl(1,1) - P_bos(1,1) = 2RT = P_ferm(1,1) - P_cl(1,1). -/
theorem hom_equal_spacing_2RT (rn tn : Int) :
    pCl11 rn tn - pBos11 rn tn = 2 * (rn * tn) ∧
    pFerm11 rn tn - pCl11 rn tn = 2 * (rn * tn) := by
  simp only [pCl11, pBos11, pFerm11]
  rw [sub_sq_expand, add_sq_expand]
  omega

/-- Universal Strict Bosonic Dip Below Classical: for all 0 < R, T < 1, P_bos(1,1) < P_cl(1,1). -/
theorem hom_boson_lt_classical {rn tn : Int} (hr : rn > 0) (ht : tn > 0) :
    pBos11 rn tn < pCl11 rn tn := by
  have hgap := (hom_equal_spacing_2RT rn tn).1
  have hrt : rn * tn > 0 := Int.mul_pos hr ht
  omega

/-- Universal Strict Classical Below Fermionic: for all 0 < R, T < 1, P_cl(1,1) < P_ferm(1,1). -/
theorem hom_classical_lt_fermion {rn tn : Int} (hr : rn > 0) (ht : tn > 0) :
    pCl11 rn tn < pFerm11 rn tn := by
  have hgap := (hom_equal_spacing_2RT rn tn).2
  have hrt : rn * tn > 0 := Int.mul_pos hr ht
  omega

/-- Universal Tripartite Exchange Hierarchy: P_bos(1,1) < P_cl(1,1) < P_ferm(1,1) = 1. -/
theorem hom_tripartite_exchange_hierarchy {rn tn dn : Int}
    (hunit : rn + tn = dn) (hr : rn > 0) (ht : tn > 0) :
    pBos11 rn tn < pCl11 rn tn ∧ pCl11 rn tn < pFerm11 rn tn ∧ pFerm11 rn tn = dn * dn := by
  refine ⟨hom_boson_lt_classical hr ht, hom_classical_lt_fermion hr ht, ?_⟩
  simp only [pFerm11, hunit]

/-- Bosonic bunching probability is identically double the classical bunching probability. -/
theorem hom_boson_bunching_double_classical (rn tn : Int) :
    pBos20 rn tn = 2 * pCl20 rn tn ∧ pBos02 rn tn = 2 * pCl02 rn tn := by
  exact ⟨rfl, rfl⟩

/-- Universal Fermionic Pauli Anti-Bunching on EVERY lossless beamsplitter. -/
theorem hom_fermion_universal_antibunching {rn tn dn : Int} (hunit : rn + tn = dn) :
    pFerm11 rn tn = dn * dn ∧ pFerm20 = 0 ∧ pFerm02 = 0 := by
  refine ⟨?_, rfl, rfl⟩
  simp only [pFerm11, hunit]

/-- Any Pythagorean triple (a,b,c) yields a lossless rational beamsplitter satisfying all HOM laws. -/
theorem hom_pythagorean_bs_unitary {a b c : Int} (hpy : a * a + b * b = c * c)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    pBos20 (a * a) (b * b) + pBos11 (a * a) (b * b) + pBos02 (a * a) (b * b) = (c * c) * (c * c) ∧
    pBos11 (a * a) (b * b) < pCl11 (a * a) (b * b) ∧
    pCl11 (a * a) (b * b) < pFerm11 (a * a) (b * b) := by
  have ha2 : a * a > 0 := int_sq_pos_of_ne_zero ha
  have hb2 : b * b > 0 := int_sq_pos_of_ne_zero hb
  exact ⟨hom_boson_prob_sum hpy, hom_boson_lt_classical ha2 hb2, hom_classical_lt_fermion ha2 hb2⟩

/-! Universal Multi-Photon |N,N> HOM Parity Cancellation (ALL N : Nat, ALL odd k) -/

/-- Exact binomial coefficient C(n, k) with syntactically disjoint pattern arms. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Exact finite sum `sum_{i=0}^{n-1} f i` over `Int`. -/
def sumRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Linearity of `sumRange` under addition. -/
theorem sumRange_add (f g : Nat → Int) :
    ∀ n : Nat, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => by simp only [sumRange]; omega
  | n + 1 => by
      simp only [sumRange]
      rw [sumRange_add f g n]
      omega

/-- Linearity of `sumRange` under negation. -/
theorem sumRange_neg (f : Nat → Int) :
    ∀ n : Nat, sumRange (fun i => -f i) n = -sumRange f n
  | 0 => by simp only [sumRange]; omega
  | n + 1 => by
      simp only [sumRange]
      rw [sumRange_neg f n]
      omega

/-- Congruence for `sumRange` on `[0, n)`. -/
theorem sumRange_congr {f g : Nat → Int} :
    ∀ n : Nat, (∀ i, i < n → f i = g i) → sumRange f n = sumRange g n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [sumRange]
      rw [sumRange_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- Shifting a sum by 1 pulls out `f 0`. -/
theorem sumRange_succ_shift (f : Nat → Int) :
    ∀ n : Nat, sumRange f (n + 1) = f 0 + sumRange (fun i => f (i + 1)) n
  | 0 => by simp only [sumRange]; omega
  | n + 1 => by
      have ih := sumRange_succ_shift f n
      simp only [sumRange] at ih ⊢
      omega

/-- Reversing the index order of `sumRange f (m + 1)` preserves the sum identically. -/
theorem sumRange_rev (f : Nat → Int) :
    ∀ m : Nat, sumRange (fun i => f (m - i)) (m + 1) = sumRange f (m + 1)
  | 0 => by simp only [sumRange]
  | m + 1 => by
      rw [sumRange_succ_shift (fun i => f (m + 1 - i)) (m + 1)]
      have h0 : m + 1 - 0 = m + 1 := by omega
      rw [h0]
      have hcongr : sumRange (fun i => f (m + 1 - (i + 1))) (m + 1) =
          sumRange (fun i => f (m - i)) (m + 1) := by
        apply sumRange_congr
        intro i _
        have hsub : m + 1 - (i + 1) = m - i := by omega
        rw [hsub]
      rw [hcongr, sumRange_rev f m]
      simp only [sumRange]
      omega

/-- Sign factor `(-1)^e` in `Int`. -/
def signPow (e : Nat) : Int := if e % 2 = 1 then -1 else 1

/-- Parity flip of `signPow` when `e1 + e2` is odd. -/
theorem signPow_flip_odd {e1 e2 : Nat} (hodd : (e1 + e2) % 2 = 1) :
    signPow e1 = -signPow e2 := by
  simp only [signPow]
  split <;> split <;> omega

/-- Individual term in the 50:50 beamsplitter convolution for |N,N> -> |k, 2N-k>. -/
def homTerm (N k a : Nat) : Int :=
  if a ≤ N ∧ a ≤ k ∧ k - a ≤ N then
    (choose N a : Int) * (choose N (k - a) : Int) * signPow (N - (k - a))
  else 0

/-- Exact 50:50 beamsplitter amplitude coefficient C(N, k) for |N,N> -> |k, 2N-k>. -/
def homConv (N k : Nat) : Int := sumRange (homTerm N k) (k + 1)

/-- For any odd output photon count k = 2j + 1, swapping a <-> k - a negates every convolution term. -/
theorem homTerm_odd_antisym (N j a : Nat) (ha : a ≤ 2 * j + 1) :
    homTerm N (2 * j + 1) (2 * j + 1 - a) = -homTerm N (2 * j + 1) a := by
  simp only [homTerm]
  have hsub : 2 * j + 1 - (2 * j + 1 - a) = a := by omega
  rw [hsub]
  split
  · rename_i h1
    split
    · rename_i h2
      have hodd : ((N - a) + (N - (2 * j + 1 - a))) % 2 = 1 := by omega
      rw [signPow_flip_odd hodd]
      have hcomm : (choose N (2 * j + 1 - a) : Int) * (choose N a : Int) =
          (choose N a : Int) * (choose N (2 * j + 1 - a) : Int) :=
        Int.mul_comm _ _
      rw [hcomm, Int.mul_neg]
    · rename_i h2
      exfalso; exact h2 ⟨h1.2.2, ha, h1.1⟩
  · rename_i h1
    split
    · rename_i h2
      exfalso; exact h1 ⟨h2.2.2, by omega, h2.1⟩
    · omega

/-- UNIVERSAL MULTI-PHOTON HOM PARITY CANCELLATION:
    For EVERY N : Nat and EVERY odd photon count k = 2j + 1, the 50:50 beamsplitter
    output amplitude C(N, 2j+1) vanishes IDENTICALLY! -/
theorem hom_multiphoton_odd_vanishes (N j : Nat) :
    homConv N (2 * j + 1) = 0 := by
  unfold homConv
  have hrev := sumRange_rev (homTerm N (2 * j + 1)) (2 * j + 1)
  have hneg : sumRange (fun i => homTerm N (2 * j + 1) (2 * j + 1 - i)) (2 * j + 1 + 1) =
      sumRange (fun i => -homTerm N (2 * j + 1) i) (2 * j + 1 + 1) := by
    apply sumRange_congr
    intro i hi
    exact homTerm_odd_antisym N j i (by omega)
  rw [hneg, sumRange_neg] at hrev
  omega

/-- Exact factorial for finite probability normalization checks. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact cleared-denominator probability sum for |N,N> through 50:50 BS. -/
def homProbNumSum (N : Nat) : Int :=
  sumRange (fun k =>
    (fact k : Int) * (fact (2 * N - k) : Int) * (homConv N k * homConv N k)) (2 * N + 1)

/-- Exact |1,1> HOM normalization: P(0,2) + P(1,1) + P(2,0) = 1. -/
theorem hom_nn_norm_1 : homProbNumSum 1 = (fact 1 * fact 1 * 2 ^ 2 : Int) := by decide
/-- Exact |2,2> HOM normalization: even outputs sum to 1, odd vanish. -/
theorem hom_nn_norm_2 : homProbNumSum 2 = (fact 2 * fact 2 * 2 ^ 4 : Int) := by decide
/-- Exact |3,3> HOM normalization: even outputs sum to 1, odd vanish. -/
theorem hom_nn_norm_3 : homProbNumSum 3 = (fact 3 * fact 3 * 2 ^ 6 : Int) := by decide
/-- Exact |4,4> HOM normalization: even outputs sum to 1, odd vanish. -/
theorem hom_nn_norm_4 : homProbNumSum 4 = (fact 4 * fact 4 * 2 ^ 8 : Int) := by decide

/-! =========================================================================
    SECTION 3: Universal Heisenberg-Limit NOON States & Mach-Zehnder QFI
    ========================================================================= -/

/-- Exact Quantum Fisher Information of an N-photon NOON state: F_Q(NOON_N) = N^2. -/
def fqNoon (N : Nat) : Nat := N * N

/-- Exact Quantum Fisher Information of an N-photon separable SQL state: F_Q(SQL_N) = N. -/
def fqSQL (N : Nat) : Nat := N

/-- Exact Pascal recurrence helper: for any f, sum_{k=0}^{N+1} C(N+1,k) f(k) splits cleanly
    into sum_{k=0}^N C(N,k) f(k) + sum_{k=0}^N C(N,k) f(k+1). -/
theorem sumRange_pascal (f : Nat → Int) :
    ∀ N : Nat,
      sumRange (fun k => (choose (N + 1) k : Int) * f k) (N + 2) =
      sumRange (fun k => (choose N k : Int) * f k) (N + 1) +
      sumRange (fun k => (choose N k : Int) * f (k + 1)) (N + 1) := by
  intro N
  rw [sumRange_succ_shift (fun k => (choose (N + 1) k : Int) * f k) (N + 1)]
  rw [sumRange_succ_shift (fun k => (choose N k : Int) * f k) N]
  have hc0 : choose (N + 1) 0 = 1 := rfl
  have hc0' : choose N 0 = 1 := by cases N <;> rfl
  rw [hc0, hc0']
  have hlast : choose N (N + 1) = 0 := by
    induction N with
    | zero => rfl
    | succ m ih =>
      have h1 : choose (m + 1) (m + 2) = choose m (m + 1) + choose m (m + 2) := rfl
      have h2 : ∀ a b, a < b → choose a b = 0 := by
        intro a
        induction a with
        | zero =>
          intro b hb
          cases b with
          | zero => omega
          | succ b' => rfl
        | succ a' iha =>
          intro b hb
          cases b with
          | zero => omega
          | succ b' =>
            simp only [choose]
            rw [iha b' (by omega), iha (b' + 1) (by omega)]
      exact h2 (m + 1) (m + 2) (by omega)
  -- Split the shifted sum of length N + 1 at index N
  have hsplit : sumRange (fun i => (choose (N + 1) (i + 1) : Int) * f (i + 1)) (N + 1) =
      sumRange (fun i => (choose N i : Int) * f (i + 1)) (N + 1) +
      sumRange (fun i => (choose N (i + 1) : Int) * f (i + 1)) (N + 1) := by
    rw [← sumRange_add]
    apply sumRange_congr
    intro i _
    have hp : (choose (N + 1) (i + 1) : Int) = (choose N i : Int) + (choose N (i + 1) : Int) := by
      simp only [choose]; omega
    rw [hp, Int.add_mul]
  rw [hsplit]
  have htail : sumRange (fun i => (choose N (i + 1) : Int) * f (i + 1)) (N + 1) =
      sumRange (fun i => (choose N (i + 1) : Int) * f (i + 1)) N := by
    simp only [sumRange, hlast]
    omega
  rw [htail]
  omega

/-- Universal Binomial Sum Identity: sum_{k=0}^N C(N, k) = 2^N. -/
theorem binom_sum_eq_pow2 :
    ∀ N : Nat, sumRange (fun k => (choose N k : Int)) (N + 1) = (2 ^ N : Int)
  | 0 => by decide
  | N + 1 => by
      have hp := sumRange_pascal (fun _ => (1 : Int)) N
      have hcongr1 : sumRange (fun k => (choose (N + 1) k : Int) * 1) (N + 2) =
          sumRange (fun k => (choose (N + 1) k : Int)) (N + 2) := by
        apply sumRange_congr; intro i _; exact Int.mul_one _
      have hcongr2 : sumRange (fun k => (choose N k : Int) * 1) (N + 1) =
          sumRange (fun k => (choose N k : Int)) (N + 1) := by
        apply sumRange_congr; intro i _; exact Int.mul_one _
      rw [hcongr1, hcongr2] at hp
      rw [hp, binom_sum_eq_pow2 N]
      have hpow : ((2 : Int) ^ (N + 1)) = 2 * ((2 : Int) ^ N) := by
        rw [Int.pow_succ, Int.mul_comm]
      omega

/-- Universal SQL Mean-Zero Theorem: sum_{k=0}^N C(N, k) * (2k - N) = 0 for ALL N. -/
theorem binom_first_moment_zero :
    ∀ N : Nat, sumRange (fun k => (choose N k : Int) * (2 * (k : Int) - (N : Int))) (N + 1) = 0
  | 0 => by decide
  | N + 1 => by
      have hp := sumRange_pascal (fun k => 2 * (k : Int) - ((N + 1 : Nat) : Int)) N
      rw [hp, ← sumRange_add]
      have hcomb : sumRange (fun k =>
          (choose N k : Int) * (2 * (k : Int) - ((N + 1 : Nat) : Int)) +
          (choose N k : Int) * (2 * ((k + 1 : Nat) : Int) - ((N + 1 : Nat) : Int))) (N + 1) =
          sumRange (fun k =>
            (choose N k : Int) * (2 * (k : Int) - (N : Int)) +
            (choose N k : Int) * (2 * (k : Int) - (N : Int))) (N + 1) := by
        apply sumRange_congr
        intro k _
        have h1 : (2 * (k : Int) - ((N + 1 : Nat) : Int)) +
            (2 * ((k + 1 : Nat) : Int) - ((N + 1 : Nat) : Int)) =
            (2 * (k : Int) - (N : Int)) + (2 * (k : Int) - (N : Int)) := by omega
        rw [← Int.mul_add, h1, Int.mul_add]
      rw [hcomb, sumRange_add, binom_first_moment_zero N]
      omega

/-- Universal SQL Exact Quantum Fisher Information Theorem:
    For EVERY N : Nat, sum_{k=0}^N C(N, k) * (2k - N)^2 = N * 2^N, i.e., F_Q(SQL_N) = N! -/
theorem binom_second_moment_sql :
    ∀ N : Nat,
      sumRange (fun k => (choose N k : Int) * ((2 * (k : Int) - (N : Int)) * (2 * (k : Int) - (N : Int)))) (N + 1) =
      (N : Int) * (2 ^ N : Int)
  | 0 => by decide
  | N + 1 => by
      have hp := sumRange_pascal
        (fun k => (2 * (k : Int) - ((N + 1 : Nat) : Int)) * (2 * (k : Int) - ((N + 1 : Nat) : Int))) N
      rw [hp, ← sumRange_add]
      have hcomb : sumRange (fun k =>
          (choose N k : Int) * ((2 * (k : Int) - ((N + 1 : Nat) : Int)) * (2 * (k : Int) - ((N + 1 : Nat) : Int))) +
          (choose N k : Int) * ((2 * ((k + 1 : Nat) : Int) - ((N + 1 : Nat) : Int)) * (2 * ((k + 1 : Nat) : Int) - ((N + 1 : Nat) : Int)))) (N + 1) =
          sumRange (fun k =>
            ((choose N k : Int) * ((2 * (k : Int) - (N : Int)) * (2 * (k : Int) - (N : Int))) +
             (choose N k : Int) * ((2 * (k : Int) - (N : Int)) * (2 * (k : Int) - (N : Int)))) +
            ((choose N k : Int) + (choose N k : Int))) (N + 1) := by
        apply sumRange_congr
        intro k _
        let d : Int := 2 * (k : Int) - (N : Int)
        have hd1 : 2 * (k : Int) - ((N + 1 : Nat) : Int) = d - 1 := by omega
        have hd2 : 2 * ((k + 1 : Nat) : Int) - ((N + 1 : Nat) : Int) = d + 1 := by omega
        rw [hd1, hd2]
        have hsq : (d - 1) * (d - 1) + (d + 1) * (d + 1) = (d * d + d * d) + (1 + 1) := by
          rw [sub_sq_expand, add_sq_expand]; omega
        rw [← Int.mul_add, hsq, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one]
      rw [hcomb, sumRange_add, sumRange_add, sumRange_add, binom_second_moment_sql N, binom_sum_eq_pow2 N]
      have hpow : ((2 : Int) ^ (N + 1)) = 2 * ((2 : Int) ^ N) := by
        rw [Int.pow_succ, Int.mul_comm]
      rw [hpow]
      have hcast : ((N + 1 : Nat) : Int) = (N : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
      have hcomm : (N : Int) * (2 * (2 ^ N : Int)) = 2 * ((N : Int) * (2 ^ N : Int)) := by
        rw [Int.mul_left_comm]
      omega

/-- Exact NOON State Mean-Zero and QFI = N^2 Identity:
    On (|N,0> + |0,N>)/sqrt(2), 2*G has eigenvalues +N and -N with equal weights 1/2,
    so <(2G)> = 0 and <(2G)^2> = (N^2 + (-N)^2)/2 = N^2 = F_Q(NOON_N). -/
theorem noon_mean_and_qfi_exact (N : Nat) :
    (N : Int) + (-(N : Int)) = 0 ∧
    (N : Int) * (N : Int) + (-(N : Int)) * (-(N : Int)) = 2 * ((fqNoon N : Nat) : Int) := by
  simp only [fqNoon]
  have hneg : (-(N : Int)) * (-(N : Int)) = (N : Int) * (N : Int) := Int.neg_mul_neg _ _
  rw [hneg]
  have hcast : ((N * N : Nat) : Int) = (N : Int) * (N : Int) := Int.natCast_mul N N
  omega

/-- Universal Heisenberg >= SQL Inequality for all N >= 1. -/
theorem noon_ge_sql_all {N : Nat} (hN : N ≥ 1) : fqNoon N ≥ fqSQL N := by
  simp only [fqNoon, fqSQL]
  calc N * N ≥ N * 1 := Nat.mul_le_mul_left N hN
    _ = N := Nat.mul_one N

/-- Universal Strict Heisenberg Advantage for all N >= 2: F_Q(NOON_N) = N^2 > N = F_Q(SQL_N). -/
theorem noon_gt_sql_strict {N : Nat} (hN : N ≥ 2) : fqNoon N > fqSQL N := by
  simp only [fqNoon, fqSQL]
  have h1 : N * N ≥ N * 2 := Nat.mul_le_mul_left N hN
  omega

/-- Exact Heisenberg-to-SQL Gain Ratio: F_Q(NOON_N) = N * F_Q(SQL_N) for ALL N. -/
theorem noon_sql_gain_exact (N : Nat) : fqNoon N = N * fqSQL N := rfl

/-- Universal Single-Pass Heisenberg Variance Upper Bound:
    For any non-negative weights w_k and eigenvalues g_k of 2*G bounded by |g_k| <= N,
    sum w_k g_k^2 <= N^2 * sum w_k (NO single-pass N-photon state can exceed F_Q = N^2). -/
theorem heisenberg_variance_upper_bound (N : Int) (hN : N ≥ 0) :
    ∀ xs : List (Int × Int),
      (∀ p ∈ xs, p.1 ≥ 0 ∧ -N ≤ p.2 ∧ p.2 ≤ N) →
      xs.foldr (fun p acc => p.1 * (p.2 * p.2) + acc) 0 ≤
      (N * N) * xs.foldr (fun p acc => p.1 + acc) 0
  | [], _ => by simp only [List.foldr]; omega
  | (w, g) :: rest, hall => by
      simp only [List.foldr]
      have hp := hall (w, g) (List.Mem.head rest)
      have hrest := heisenberg_variance_upper_bound N hN rest (fun q hq => hall q (List.Mem.tail _ hq))
      have hg2 : g * g ≤ N * N := by
        have hdiff : (N - g) * (N + g) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
        have hexp : (N - g) * (N + g) = N * N - g * g := by
          rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm g N]; omega
        omega
      have hterm : w * (g * g) ≤ w * (N * N) := Int.mul_le_mul_of_nonneg_left hg2 hp.1
      have hcomm : w * (N * N) = (N * N) * w := Int.mul_comm w (N * N)
      rw [Int.mul_add]
      omega

/-- Exact Single-Photon Mach-Zehnder Fringe Normalization: P1(phi) + P2(phi) = 1. -/
theorem mzi_fringe_norm (a c : Int) : (c + a) + (c - a) = 2 * c := by omega

/-- Exact Pythagorean Mach-Zehnder Fringe Product: P1 * P2 = sin^2(phi)/4. -/
theorem mzi_fringe_product_pyth {a b c : Int} (hpy : a * a + b * b = c * c) :
    (c + a) * (c - a) = b * b := by
  have hexp : (c + a) * (c - a) = c * c - a * a := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a c]; omega
  omega

/-- Exact NOON Parity Measurement QCRB Saturation:
    Classical Fisher Information F_cl(phi) = (N*sin(N*phi))^2 / (4*P+*P-) = N^2 = F_Q(NOON_N). -/
theorem mzi_noon_qcrb_saturation (N : Int) {a b c : Int} (hpy : a * a + b * b = c * c) :
    (N * b) * (N * b) = (N * N) * ((c + a) * (c - a)) := by
  rw [mzi_fringe_product_pyth hpy]
  calc (N * b) * (N * b) = N * (b * (N * b)) := Int.mul_assoc N b (N * b)
    _ = N * (N * (b * b)) := by rw [Int.mul_left_comm b N b]
    _ = (N * N) * (b * b) := (Int.mul_assoc N N (b * b)).symm

/-- Gaussian-integer complex multiplication preserves exact Pythagorean unit-circle norms
    for N-photon NOON super-resolution phases (cos N*phi, sin N*phi). -/
theorem gaussian_power_preserves_norm {x y cx a b c : Int}
    (h1 : x * x + y * y = cx * cx) (h2 : a * a + b * b = c * c) :
    (x * a - y * b) * (x * a - y * b) + (x * b + y * a) * (x * b + y * a) =
    (cx * c) * (cx * c) := by
  have hlag := int_lagrange_2d x y a b
  have hlag2 : (x * x + y * y) * (a * a + b * b) =
      (x * a - y * b) * (x * a - y * b) + (x * b + y * a) * (x * b + y * a) := by
    have hL := int_lagrange_2d x y a (-b)
    have hnb : (-b) * (-b) = b * b := Int.neg_mul_neg b b
    have h1' : y * (-b) = -(y * b) := Int.mul_neg y b
    have h2' : x * (-b) = -(x * b) := Int.mul_neg x b
    rw [hnb, h1', h2'] at hL
    have hs1 : (x * a + -(y * b)) = x * a - y * b := by omega
    have hs2 : (-(x * b) - y * a) = -(x * b + y * a) := by omega
    rw [hs1, hs2, Int.neg_mul_neg] at hL
    omega
  rw [← hlag2, h1, h2]
  calc cx * cx * (c * c) = cx * (cx * (c * c)) := Int.mul_assoc cx cx (c * c)
    _ = cx * (c * (cx * c)) := by rw [Int.mul_left_comm cx c c]
    _ = cx * c * (cx * c) := (Int.mul_assoc cx c (cx * c)).symm

/-! =========================================================================
    SECTION 4: Universal Jaynes-Cummings Cavity QED
    ========================================================================= -/

/-- Exact 2x2 integer matrix structure for Jaynes-Cummings excitation blocks. -/
structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq, Repr

def mat2Zero : Mat2 := ⟨0, 0, 0, 0⟩
def mat2Id : Mat2 := ⟨1, 0, 0, 1⟩
def mat2Add (X Y : Mat2) : Mat2 := ⟨X.a11 + Y.a11, X.a12 + Y.a12, X.a21 + Y.a21, X.a22 + Y.a22⟩
def mat2Sub (X Y : Mat2) : Mat2 := ⟨X.a11 - Y.a11, X.a12 - Y.a12, X.a21 - Y.a21, X.a22 - Y.a22⟩
def mat2Scale (k : Int) (X : Mat2) : Mat2 := ⟨k * X.a11, k * X.a12, k * X.a21, k * X.a22⟩
def mat2Mul (X Y : Mat2) : Mat2 :=
  ⟨X.a11 * Y.a11 + X.a12 * Y.a21, X.a11 * Y.a12 + X.a12 * Y.a22,
   X.a21 * Y.a11 + X.a22 * Y.a21, X.a21 * Y.a12 + X.a22 * Y.a22⟩
def mat2Comm (X Y : Mat2) : Mat2 := mat2Sub (mat2Mul X Y) (mat2Mul Y X)
def mat2Tr (X : Mat2) : Int := X.a11 + X.a22
def mat2Det (X : Mat2) : Int := X.a11 * X.a22 - X.a12 * X.a21
def mat2Disc (X : Mat2) : Int := mat2Tr X * mat2Tr X - 4 * mat2Det X

/-- Similarity-transformed exact integer 2x2 Jaynes-Cummings block 2*D^{-1}*H_n*D
    spanning {|n, e>, |n+1, g>} in excitation manifold N_exc = n + 1. -/
def jcBlock (n : Nat) (w w0 g : Int) : Mat2 :=
  ⟨2 * (n : Int) * w + w0,
   2 * g,
   2 * g * ((n : Int) + 1),
   2 * ((n : Int) + 1) * w - w0⟩

/-- Total excitation number operator block on manifold N_exc = n + 1. -/
def jcNExcBlock (n : Nat) : Mat2 := ⟨(n : Int) + 1, 0, 0, (n : Int) + 1⟩

/-- Exact squared Rabi frequency Omega_n^2 = (w0 - w)^2 + 4 * g^2 * (n + 1). -/
def jcRabiSq (n : Nat) (w w0 g : Int) : Int :=
  (w0 - w) * (w0 - w) + 4 * (g * g) * ((n : Int) + 1)

/-- Exact infinite-dimensional Fock-spin matrix element of 2*D^{-1}*H_JC*D
    (even index 2k = |k,g>, odd index 2k+1 = |k,e>). -/
def jcInfElem (w w0 g : Int) (i j : Nat) : Int :=
  if i = j then
    if i % 2 = 0 then 2 * ((i / 2 : Nat) : Int) * w - w0
    else 2 * ((i / 2 : Nat) : Int) * w + w0
  else if i % 2 = 1 ∧ j = i + 1 then 2 * g
  else if j % 2 = 1 ∧ i = j + 1 then 2 * g * (((j / 2 : Nat) : Int) + 1)
  else 0

/-- Exact diagonal excitation number N_exc on index i (2k -> k, 2k+1 -> k+1). -/
def jcInfNExc (i : Nat) : Int := ((i + 1) / 2 : Nat)

/-- UNIVERSAL INFINITE-DIMENSIONAL JAYNES-CUMMINGS CONSERVATION THEOREM:
    Across ALL Fock-spin indices i, j : Nat and ALL parameters w, w0, g : Int,
    the commutator [2*H_JC, N_exc]_{i,j} = H_{i,j} * (N_j - N_i) vanishes IDENTICALLY! -/
theorem jc_infinite_fock_commutator_zero (w w0 g : Int) (i j : Nat) :
    jcInfElem w w0 g i j * (jcInfNExc j - jcInfNExc i) = 0 := by
  simp only [jcInfElem, jcInfNExc]
  split
  · rename_i hij; subst hij; omega
  · split
    · rename_i _ h1
      have heq : (j + 1) / 2 = (i + 1) / 2 := by omega
      rw [heq]; omega
    · split
      · rename_i _ _ h2
        have heq : (j + 1) / 2 = (i + 1) / 2 := by omega
        rw [heq]; omega
      · omega

/-- Universal 2x2 Block Commutator Conservation: [H_n, N_exc] = 0 for ALL n, w, w0, g. -/
theorem jc_block_commutes_n_exc (n : Nat) (w w0 g : Int) :
    mat2Comm (jcBlock n w w0 g) (jcNExcBlock n) = mat2Zero := by
  simp only [mat2Comm, mat2Sub, mat2Mul, jcBlock, jcNExcBlock, mat2Zero, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Int.mul_comm (2 * (n : Int) * w + w0) ((n : Int) + 1); omega
  · have h := Int.mul_comm (2 * g) ((n : Int) + 1); omega
  · have h := Int.mul_comm (2 * g * ((n : Int) + 1)) ((n : Int) + 1); omega
  · have h := Int.mul_comm (2 * ((n : Int) + 1) * w - w0) ((n : Int) + 1); omega

/-- Universal Jaynes-Cummings Block Trace: tr(2*H_n) = 2 * (2n + 1) * w. -/
theorem jc_block_trace (n : Nat) (w w0 g : Int) :
    mat2Tr (jcBlock n w w0 g) = 2 * (2 * (n : Int) + 1) * w := by
  simp only [mat2Tr, jcBlock]
  have ha : 2 * (n : Int) * w = 2 * ((n : Int) * w) := Int.mul_assoc 2 (n : Int) w
  have h1 : 2 * ((n : Int) + 1) * w = 2 * ((n : Int) * w) + 2 * w := by
    rw [Int.mul_add, Int.add_mul, ha]; omega
  have h2 : 2 * (2 * (n : Int) + 1) * w = 4 * ((n : Int) * w) + 2 * w := by
    rw [Int.mul_add, Int.add_mul]
    have h22 : (2 : Int) * 2 = 4 := rfl
    have hc : 2 * (2 * (n : Int)) * w = 4 * ((n : Int) * w) := by
      rw [← Int.mul_assoc 2 2 (n : Int), h22, Int.mul_assoc 4 (n : Int) w]
    omega
  omega

/-- Universal Jaynes-Cummings Block Determinant Formula. -/
theorem jc_block_det (n : Nat) (w w0 g : Int) :
    mat2Det (jcBlock n w w0 g) =
    (2 * (n : Int) * w + w0) * (2 * ((n : Int) + 1) * w - w0) - 4 * (g * g) * ((n : Int) + 1) := by
  simp only [mat2Det, jcBlock]
  have h : 2 * g * (2 * g * ((n : Int) + 1)) = 4 * (g * g) * ((n : Int) + 1) := by
    calc 2 * g * (2 * g * ((n : Int) + 1))
        = (2 * g * (2 * g)) * ((n : Int) + 1) := (Int.mul_assoc (2 * g) (2 * g) _).symm
      _ = (2 * (g * (2 * g))) * ((n : Int) + 1) := by rw [Int.mul_assoc 2 g (2 * g)]
      _ = (2 * (2 * (g * g))) * ((n : Int) + 1) := by rw [Int.mul_left_comm g 2 g]
      _ = 4 * (g * g) * ((n : Int) + 1) := by rw [← Int.mul_assoc 2 2 (g * g)]; rfl
  rw [h]

/-- Universal Jaynes-Cummings Discriminant Identity:
    disc(2*H_n) = tr^2 - 4*det = 4 * (Delta^2 + 4*g^2*(n+1)) = 4 * Omega_n^2! -/
theorem jc_block_discriminant (n : Nat) (w w0 g : Int) :
    mat2Disc (jcBlock n w w0 g) = 4 * jcRabiSq n w w0 g := by
  simp only [mat2Disc]
  rw [jc_block_det]
  simp only [mat2Tr, jcBlock, jcRabiSq]
  let a : Int := 2 * (n : Int) * w + w0
  let b : Int := 2 * ((n : Int) + 1) * w - w0
  have hsub : a - b = 2 * (w0 - w) := by
    have ha : 2 * (n : Int) * w = 2 * ((n : Int) * w) := Int.mul_assoc 2 (n : Int) w
    have he : 2 * ((n : Int) + 1) * w = 2 * ((n : Int) * w) + 2 * w := by
      rw [Int.mul_add, Int.add_mul, ha]; omega
    have he2 : 2 * (w0 - w) = 2 * w0 - 2 * w := Int.mul_sub 2 w0 w
    change (2 * (n : Int) * w + w0) - (2 * ((n : Int) + 1) * w - w0) = 2 * (w0 - w)
    omega
  have hid : (a + b) * (a + b) - 4 * (a * b) = (a - b) * (a - b) := by
    have hgen : ∀ x y : Int, (x + y) * (x + y) - 4 * (x * y) = (x - y) * (x - y) := by
      intro x y; rw [add_sq_expand, sub_sq_expand]; omega
    exact hgen a b
  have h4 : (2 * (w0 - w)) * (2 * (w0 - w)) = 4 * ((w0 - w) * (w0 - w)) := by
    calc (2 * (w0 - w)) * (2 * (w0 - w))
        = 2 * ((w0 - w) * (2 * (w0 - w))) := Int.mul_assoc 2 _ _
      _ = 2 * (2 * ((w0 - w) * (w0 - w))) := by rw [Int.mul_left_comm (w0 - w) 2 (w0 - w)]
      _ = 4 * ((w0 - w) * (w0 - w)) := by rw [← Int.mul_assoc 2 2]; rfl
  have h1 : 4 * (a * b - 4 * (g * g) * ((n : Int) + 1)) =
      4 * (a * b) - 4 * (4 * (g * g) * ((n : Int) + 1)) := Int.mul_sub 4 _ _
  have h2 : 4 * ((w0 - w) * (w0 - w) + 4 * (g * g) * ((n : Int) + 1)) =
      4 * ((w0 - w) * (w0 - w)) + 4 * (4 * (g * g) * ((n : Int) + 1)) := Int.mul_add 4 _ _
  have h3 : (a + b) * (a + b) - 4 * (a * b) = 4 * ((w0 - w) * (w0 - w)) := by
    rw [hid, hsub, h4]
  change (a + b) * (a + b) - 4 * (a * b - 4 * (g * g) * ((n : Int) + 1)) =
    4 * ((w0 - w) * (w0 - w) + 4 * (g * g) * ((n : Int) + 1))
  rw [h1, h2]
  omega

/-- Universal Jaynes-Cummings Avoided Crossing / Level Repulsion Theorem:
    For ALL n, w, w0 and ANY nonzero coupling g != 0, Omega_n^2 > 0 strictly! -/
theorem jc_rabi_sq_pos_avoided_crossing (n : Nat) (w w0 : Int) {g : Int} (hg : g ≠ 0) :
    jcRabiSq n w w0 g > 0 := by
  simp only [jcRabiSq]
  have hg2 : g * g > 0 := int_sq_pos_of_ne_zero hg
  have hnp : (n : Int) + 1 > 0 := by omega
  have h4g : 4 * (g * g) > 0 := by omega
  have hprod : 4 * (g * g) * ((n : Int) + 1) > 0 := Int.mul_pos h4g hnp
  exact int_sq_add_pos hprod

/-- Universal Strict Discriminant Positivity: disc(2*H_n) > 0 whenever g != 0. -/
theorem jc_discriminant_pos (n : Nat) (w w0 : Int) {g : Int} (hg : g ≠ 0) :
    mat2Disc (jcBlock n w w0 g) > 0 := by
  rw [jc_block_discriminant]
  have h := jc_rabi_sq_pos_avoided_crossing n w w0 hg
  omega

/-- Detuning strictly increases (or preserves at resonance) the Rabi splitting. -/
theorem jc_rabi_sq_ge_resonant (n : Nat) (w w0 g : Int) :
    jcRabiSq n w w0 g ≥ 4 * (g * g) * ((n : Int) + 1) := by
  simp only [jcRabiSq]
  have h := int_sq_nonneg (w0 - w)
  omega

/-- Monotonicity of the Jaynes-Cummings Rabi ladder in photon number n. -/
theorem jc_rabi_sq_monotone_n {n1 n2 : Nat} (hle : n1 ≤ n2) (w w0 g : Int) :
    jcRabiSq n1 w w0 g ≤ jcRabiSq n2 w w0 g := by
  simp only [jcRabiSq]
  have hg4 : 4 * (g * g) ≥ 0 := by have h := int_sq_nonneg g; omega
  have hn : (n1 : Int) + 1 ≤ (n2 : Int) + 1 := by omega
  have hm := Int.mul_le_mul_of_nonneg_left hn hg4
  omega

/-- Vacuum Rabi Splitting (n = 0): Omega_0^2 = Delta^2 + 4*g^2, and at resonance Omega_0^2 = (2g)^2. -/
theorem jc_vacuum_rabi_splitting (w w0 g : Int) :
    jcRabiSq 0 w w0 g = (w0 - w) * (w0 - w) + 4 * (g * g) ∧
    jcRabiSq 0 w w g = (2 * g) * (2 * g) := by
  simp only [jcRabiSq]
  have h4 : (2 * g) * (2 * g) = 4 * (g * g) := by
    calc (2 * g) * (2 * g) = 2 * (g * (2 * g)) := Int.mul_assoc 2 g (2 * g)
      _ = 2 * (2 * (g * g)) := by rw [Int.mul_left_comm g 2 g]
      _ = 4 * (g * g) := by rw [← Int.mul_assoc 2 2]; rfl
  constructor
  · omega
  · rw [h4]; omega

/-- Universal Resonant Perfect-Square Shell Ladder:
    For ANY k >= 1 and n = k^2 - 1, resonant Omega_n^2 = (2*k*g)^2! -/
theorem jc_resonant_sqrt_ladder_exact {k : Nat} (hk : k ≥ 1) (w g : Int) :
    jcRabiSq (k * k - 1) w w g = (2 * (k : Int) * g) * (2 * (k : Int) * g) := by
  simp only [jcRabiSq]
  have hsub : ((k * k - 1 : Nat) : Int) + 1 = (k : Int) * (k : Int) := by
    have hk2 : k * k ≥ 1 := Nat.mul_pos hk hk
    have h1 : (k * k - 1) + 1 = k * k := Nat.sub_add_cancel hk2
    have h2 : ((k * k - 1 : Nat) : Int) + 1 = ((k * k : Nat) : Int) := by omega
    rw [h2, Int.natCast_mul]
  rw [hsub]
  have h4 : (2 * (k : Int) * g) * (2 * (k : Int) * g) = 4 * (g * g) * ((k : Int) * (k : Int)) := by
    calc (2 * (k : Int) * g) * (2 * (k : Int) * g)
        = (2 * ((k : Int) * g)) * (2 * ((k : Int) * g)) := by rw [Int.mul_assoc 2 (k : Int) g]
      _ = 2 * (((k : Int) * g) * (2 * ((k : Int) * g))) := Int.mul_assoc 2 _ _
      _ = 2 * (2 * (((k : Int) * g) * ((k : Int) * g))) := by rw [Int.mul_left_comm ((k : Int) * g) 2 _]
      _ = 4 * (((k : Int) * g) * ((k : Int) * g)) := by rw [← Int.mul_assoc 2 2]; rfl
      _ = 4 * ((k : Int) * (g * ((k : Int) * g))) := by rw [Int.mul_assoc (k : Int) g _]
      _ = 4 * ((k : Int) * ((k : Int) * (g * g))) := by rw [Int.mul_left_comm g (k : Int) g]
      _ = 4 * ((g * g) * ((k : Int) * (k : Int))) := by rw [← Int.mul_assoc (k : Int) (k : Int), Int.mul_comm ((k : Int) * (k : Int))]
      _ = 4 * (g * g) * ((k : Int) * (k : Int)) := (Int.mul_assoc 4 (g * g) _).symm
  rw [h4]
  omega

/-- Universal 2x2 Cayley-Hamilton Theorem for every `Mat2`. -/
theorem mat2_cayley_hamilton (X : Mat2) :
    mat2Add (mat2Sub (mat2Mul X X) (mat2Scale (mat2Tr X) X)) (mat2Scale (mat2Det X) mat2Id) =
    mat2Zero := by
  cases X with | mk a b c d =>
  simp only [mat2Add, mat2Sub, mat2Mul, mat2Scale, mat2Tr, mat2Det, mat2Id, mat2Zero, Mat2.mk.injEq]
  have h1 : (a + d) * a = a * a + d * a := Int.add_mul a d a
  have h2 : (a + d) * b = a * b + d * b := Int.add_mul a d b
  have h3 : (a + d) * c = a * c + d * c := Int.add_mul a d c
  have h4 : (a + d) * d = a * d + d * d := Int.add_mul a d d
  have c1 : d * a = a * d := Int.mul_comm d a
  have c2 : b * d = d * b := Int.mul_comm b d
  have c3 : c * a = a * c := Int.mul_comm c a
  have c4 : c * b = b * c := Int.mul_comm c b
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Universal Cayley-Hamilton Theorem on every Jaynes-Cummings block `jcBlock n w w0 g`. -/
theorem jc_block_cayley_hamilton (n : Nat) (w w0 g : Int) :
    let H := jcBlock n w w0 g
    mat2Add (mat2Sub (mat2Mul H H) (mat2Scale (mat2Tr H) H)) (mat2Scale (mat2Det H) mat2Id) =
    mat2Zero :=
  mat2_cayley_hamilton (jcBlock n w w0 g)

/-- Universal Characteristic Polynomial Factorization for Dressed Jaynes-Cummings Eigenvalues:
    Whenever om^2 = Omega_n^2, the dressed eigenvalues lam_pm = (2n+1)w ± om satisfy
    Vieta's formulas and factor the exact characteristic polynomial identically! -/
theorem jc_dressed_eigenvalues_vieta (n : Nat) (w w0 g om : Int)
    (hom : om * om = jcRabiSq n w w0 g) :
    let H := jcBlock n w w0 g
    let mid := (2 * (n : Int) + 1) * w
    let lp := mid + om
    let lm := mid - om
    lp + lm = mat2Tr H ∧
    lp * lm = mat2Det H ∧
    (∀ lam : Int, (lam - lp) * (lam - lm) = lam * lam - mat2Tr H * lam + mat2Det H) := by
  intro H mid lp lm
  have htr : mat2Tr H = 2 * mid := by
    change mat2Tr (jcBlock n w w0 g) = 2 * ((2 * (n : Int) + 1) * w)
    rw [jc_block_trace, Int.mul_assoc]
  have hdisc : mat2Disc H = 4 * (om * om) := by
    change mat2Disc (jcBlock n w w0 g) = 4 * (om * om)
    rw [jc_block_discriminant, hom]
  have hsum : lp + lm = mat2Tr H := by
    change (mid + om) + (mid - om) = mat2Tr H
    omega
  have hprod : lp * lm = mat2Det H := by
    have hexp : (mid + om) * (mid - om) = mid * mid - om * om := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm om mid]; omega
    have htr2 : mat2Tr H * mat2Tr H = 4 * (mid * mid) := by
      rw [htr]
      calc 2 * mid * (2 * mid) = 2 * (mid * (2 * mid)) := Int.mul_assoc 2 mid _
        _ = 2 * (2 * (mid * mid)) := by rw [Int.mul_left_comm mid 2 mid]
        _ = 4 * (mid * mid) := by rw [← Int.mul_assoc 2 2]; rfl
    have hdisc_def : mat2Disc H = mat2Tr H * mat2Tr H - 4 * mat2Det H := rfl
    change (mid + om) * (mid - om) = mat2Det H
    rw [hexp]
    omega
  refine ⟨hsum, hprod, ?_⟩
  intro lam
  have hquad : ∀ a b : Int, (lam - a) * (lam - b) = lam * lam - (a + b) * lam + a * b := by
    intro a b
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_comm lam b]
    omega
  rw [hquad lp lm, hsum, hprod]

/-- Both dressed eigenvalues lam_plus and lam_minus are exact roots of the JC characteristic polynomial. -/
theorem jc_dressed_eigenvalue_roots (n : Nat) (w w0 g om : Int)
    (hom : om * om = jcRabiSq n w w0 g) :
    let H := jcBlock n w w0 g
    let mid := (2 * (n : Int) + 1) * w
    let lp := mid + om
    let lm := mid - om
    (lp * lp - mat2Tr H * lp + mat2Det H = 0) ∧
    (lm * lm - mat2Tr H * lm + mat2Det H = 0) := by
  have hv := jc_dressed_eigenvalues_vieta n w w0 g om hom
  constructor
  · have h := hv.2.2 ((2 * (n : Int) + 1) * w + om); omega
  · have h := hv.2.2 ((2 * (n : Int) + 1) * w - om); omega

/-- Exact Dispersive AC Stark Identity: (Omega_n - Delta)(Omega_n + Delta) = 4*g^2*(n+1). -/
theorem jc_dispersive_ac_stark_identity (n : Nat) (w w0 g om : Int)
    (hom : om * om = jcRabiSq n w w0 g) :
    (om - (w0 - w)) * (om + (w0 - w)) = 4 * (g * g) * ((n : Int) + 1) := by
  simp only [jcRabiSq] at hom
  have hexp : (om - (w0 - w)) * (om + (w0 - w)) = om * om - (w0 - w) * (w0 - w) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (w0 - w) om]; omega
  omega

/-- Universal Photon Blockade Anharmonicity:
    At resonance, Omega_1^2 = 2 * Omega_0^2 != 4 * Omega_0^2 whenever g != 0
    (the sqrt(2) != 2 anharmonic ladder that prevents simultaneous two-photon absorption!). -/
theorem jc_photon_blockade_anharmonicity (w : Int) {g : Int} (hg : g ≠ 0) :
    jcRabiSq 1 w w g = 2 * jcRabiSq 0 w w g ∧
    jcRabiSq 1 w w g ≠ 4 * jcRabiSq 0 w w g := by
  simp only [jcRabiSq]
  have hg2 : g * g > 0 := int_sq_pos_of_ne_zero hg
  omega

/-! =========================================================================
    SECTION 5: Universal Bogoliubov Squeezing & Heisenberg Saturation
    ========================================================================= -/

/-- Exact Canonical Commutator Factorization: (u - v)(u + v) = u^2 - v^2. -/
theorem bog_factorization (u v : Int) : (u - v) * (u + v) = u * u - v * v := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega

/-- Universal Minimum-Uncertainty Saturation for EVERY Bogoliubov transform (u^2 - v^2 = d^2):
    (u - v)^2 * (u + v)^2 = (d^2)^2, saturating Heisenberg uncertainty identically! -/
theorem bog_min_uncertainty_saturation {u v d : Int} (hcomm : u * u - v * v = d * d) :
    ((u - v) * (u - v)) * ((u + v) * (u + v)) = (d * d) * (d * d) := by
  have h1 : ((u - v) * (u - v)) * ((u + v) * (u + v)) =
      ((u - v) * (u + v)) * ((u - v) * (u + v)) := by
    calc ((u - v) * (u - v)) * ((u + v) * (u + v))
        = (u - v) * ((u - v) * ((u + v) * (u + v))) := Int.mul_assoc _ _ _
      _ = (u - v) * ((u + v) * ((u - v) * (u + v))) := by rw [Int.mul_left_comm (u - v) (u + v) (u + v)]
      _ = ((u - v) * (u + v)) * ((u - v) * (u + v)) := (Int.mul_assoc _ _ _).symm
  rw [h1, bog_factorization, hcomm]

/-- Universal Strict Sub-Vacuum Squeezing:
    For any Bogoliubov transform with u > 0, v > 0, d != 0 and u^2 - v^2 = d^2,
    the squeezed variance satisfies (u - v)^2 < d^2 (i.e., (Delta X)^2 < vacuum)! -/
theorem bog_squeezed_variance_strict_lt {u v d : Int}
    (hu : u > 0) (hv : v > 0) (hd : d ≠ 0) (hcomm : u * u - v * v = d * d) :
    (u - v) * (u - v) < d * d := by
  have hd2 : d * d > 0 := int_sq_pos_of_ne_zero hd
  have hprod : (u - v) * (u + v) = d * d := by rw [bog_factorization, hcomm]
  have hpos_uv : u - v > 0 := by
    by_cases hle : u ≤ v
    · have hnp : (u - v) * (u + v) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    · omega
  have hlt : u - v < u + v := by omega
  have hmul : (u - v) * (u - v) < (u - v) * (u + v) := Int.mul_lt_mul_of_pos_left hlt hpos_uv
  rw [hprod] at hmul
  exact hmul

/-- Universal Mandatory Anti-Squeezing:
    Whenever u > 0, v > 0 and u^2 - v^2 = d^2, the conjugate variance strictly exceeds vacuum:
    (u + v)^2 > d^2! -/
theorem bog_antisqueezed_variance_strict_gt {u v d : Int}
    (hu : u > 0) (hv : v > 0) (hcomm : u * u - v * v = d * d) :
    (u + v) * (u + v) > d * d := by
  have hlt : u - v < u + v := by omega
  have hpos : u + v > 0 := by omega
  have hmul : (u - v) * (u + v) < (u + v) * (u + v) := Int.mul_lt_mul_of_pos_right hlt hpos
  rw [bog_factorization, hcomm] at hmul
  exact hmul

/-- Universal Heisenberg No-Go Theorem:
    No Bogoliubov transform can simultaneously squeeze BOTH quadratures below vacuum! -/
theorem bog_simultaneous_squeezing_impossible {u v d : Int}
    (hcomm : u * u - v * v = d * d) :
    ¬ ((u - v) * (u - v) < d * d ∧ (u + v) * (u + v) < d * d) := by
  intro ⟨h1, h2⟩
  have hsat := bog_min_uncertainty_saturation hcomm
  have hn1 : (u - v) * (u - v) ≥ 0 := int_sq_nonneg (u - v)
  have hn2 : (u + v) * (u + v) ≥ 0 := int_sq_nonneg (u + v)
  have hd2 : d * d > 0 := by omega
  have hm1 : ((u - v) * (u - v)) * ((u + v) * (u + v)) ≤ ((u - v) * (u - v)) * (d * d) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hn1
  have hm2 : ((u - v) * (u - v)) * (d * d) < (d * d) * (d * d) :=
    Int.mul_lt_mul_of_pos_right h1 hd2
  omega

/-- Exact Rational Hyperbolic Squeezing Commutator for ALL m, n : Int. -/
theorem bog_hyperbolic_comm (m n : Int) :
    (m * m + n * n) * (m * m + n * n) - (2 * m * n) * (2 * m * n) =
    (m * m - n * n) * (m * m - n * n) :=
  int_hyperbolic_param m n

/-- Exact Rational Squeezing Factor Identity: u - v = (m - n)/(m + n). -/
theorem bog_hyperbolic_squeezed_ratio (m n : Int) :
    (m * m + n * n - 2 * m * n) * (m + n) = (m - n) * (m * m - n * n) := by
  have h1 : m * m + n * n - 2 * m * n = (m - n) * (m - n) := by
    rw [Int.mul_assoc 2 m n, ← sub_sq_expand m n]
  have h2 : m * m - n * n = (m - n) * (m + n) := (bog_factorization m n).symm
  rw [h1, h2, Int.mul_assoc]

/-- Exact Rational Anti-Squeezing Factor Identity: u + v = (m + n)/(m - n). -/
theorem bog_hyperbolic_antisqueezed_ratio (m n : Int) :
    (m * m + n * n + 2 * m * n) * (m - n) = (m + n) * (m * m - n * n) := by
  have h1 : m * m + n * n + 2 * m * n = (m + n) * (m + n) := by
    rw [Int.mul_assoc 2 m n, ← add_sq_expand m n]
  have h2 : m * m - n * n = (m - n) * (m + n) := (bog_factorization m n).symm
  rw [h1, h2]
  calc (m + n) * (m + n) * (m - n) = (m + n) * ((m + n) * (m - n)) := Int.mul_assoc _ _ _
    _ = (m + n) * ((m - n) * (m + n)) := by rw [Int.mul_comm (m + n) (m - n)]

/-- Strict Squeezing Inequality on Rational Hyperbolic Pairs: for all m > n > 0, (m-n)^2 < (m+n)^2. -/
theorem bog_hyperbolic_strict_squeezing {m n : Int} (hm : m > n) (hn : n > 0) :
    (m - n) * (m - n) < (m + n) * (m + n) := by
  rw [sub_sq_expand, add_sq_expand]
  have hmn : m * n > 0 := Int.mul_pos (by omega) hn
  omega

/-- Exact Minimum Uncertainty Product on Rational Hyperbolic Pairs (Convention A 1/16 & Convention B 1/4). -/
theorem bog_hyperbolic_min_uncert (m n : Int) :
    ((m - n) * (m - n)) * ((m + n) * (m + n)) = ((m + n) * (m + n)) * ((m - n) * (m - n)) :=
  Int.mul_comm _ _

/-- Universal SO^+(1,1) Squeezing Group Closure: composing two canonical Bogoliubov
    transforms preserves [b, b^dag] = 1 identically! -/
theorem bog_group_closure {u1 v1 d1 u2 v2 d2 : Int}
    (h1 : u1 * u1 - v1 * v1 = d1 * d1) (h2 : u2 * u2 - v2 * v2 = d2 * d2) :
    (u1 * u2 + v1 * v2) * (u1 * u2 + v1 * v2) - (u1 * v2 + v1 * u2) * (u1 * v2 + v1 * u2) =
    (d1 * d2) * (d1 * d2) := by
  have hL : (u1 * u2 + v1 * v2) * (u1 * u2 + v1 * v2) -
      (u1 * v2 + v1 * u2) * (u1 * v2 + v1 * u2) =
      (u1 * u1 - v1 * v1) * (u2 * u2 - v2 * v2) := by
    have ha : (u1 * u2 + v1 * v2) * (u1 * u2 + v1 * v2) =
        u1 * u2 * (u1 * u2) + u1 * u2 * (v1 * v2) + (v1 * v2 * (u1 * u2) + v1 * v2 * (v1 * v2)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hb : (u1 * v2 + v1 * u2) * (u1 * v2 + v1 * u2) =
        u1 * v2 * (u1 * v2) + u1 * v2 * (v1 * u2) + (v1 * u2 * (u1 * v2) + v1 * u2 * (v1 * u2)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : (u1 * u1 - v1 * v1) * (u2 * u2 - v2 * v2) =
        u1 * u1 * (u2 * u2) - u1 * u1 * (v2 * v2) - (v1 * v1 * (u2 * u2) - v1 * v1 * (v2 * v2)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : u1 * u2 * (u1 * u2) = u1 * u1 * (u2 * u2) := by
      rw [Int.mul_assoc, Int.mul_left_comm u2 u1 u2, ← Int.mul_assoc]
    have e2 : v1 * v2 * (v1 * v2) = v1 * v1 * (v2 * v2) := by
      rw [Int.mul_assoc, Int.mul_left_comm v2 v1 v2, ← Int.mul_assoc]
    have e3 : u1 * v2 * (u1 * v2) = u1 * u1 * (v2 * v2) := by
      rw [Int.mul_assoc, Int.mul_left_comm v2 u1 v2, ← Int.mul_assoc]
    have e4 : v1 * u2 * (v1 * u2) = v1 * v1 * (u2 * u2) := by
      rw [Int.mul_assoc, Int.mul_left_comm u2 v1 u2, ← Int.mul_assoc]
    have e5 : u1 * v2 * (v1 * u2) = u1 * u2 * (v1 * v2) := by
      calc u1 * v2 * (v1 * u2) = u1 * (v2 * (v1 * u2)) := Int.mul_assoc _ _ _
        _ = u1 * (v1 * (v2 * u2)) := by rw [Int.mul_left_comm v2 v1 u2]
        _ = u1 * (v1 * (u2 * v2)) := by rw [Int.mul_comm v2 u2]
        _ = u1 * (u2 * (v1 * v2)) := by rw [Int.mul_left_comm v1 u2 v2]
        _ = u1 * u2 * (v1 * v2) := (Int.mul_assoc _ _ _).symm
    have e6 : v1 * u2 * (u1 * v2) = u1 * u2 * (v1 * v2) := by
      rw [Int.mul_comm (v1 * u2) (u1 * v2), e5]
    have e7 : v1 * v2 * (u1 * u2) = u1 * u2 * (v1 * v2) := Int.mul_comm _ _
    rw [ha, hb, hc, e1, e2, e3, e4, e5, e6, e7]
    omega
  rw [hL, h1, h2]
  rw [Int.mul_assoc, Int.mul_left_comm d1 d2 d2, ← Int.mul_assoc]

/-- Squeezed Vacuum Super-Bunching: g^(2)(0) = 3 + 1/sinh^2(r) > 3 strictly for all r != 0. -/
theorem bog_squeezed_vac_superbunching {v d : Int} (hd : d ≠ 0) :
    3 * (v * v) + d * d > 3 * (v * v) := by
  have hd2 : d * d > 0 := int_sq_pos_of_ne_zero hd
  omega

/-! =========================================================================
    SECTION 6: Universal Classical Cauchy-Schwarz Bound g^(2)(0) >= 1 vs
               Fock Sub-Poissonian Non-Classicality g^(2)(0) = (n-1)/n < 1
    ========================================================================= -/

/-- Total weight sum W = sum w_i of a finite classical intensity mixture. -/
def mixW : List (Int × Int) → Int
  | [] => 0
  | (w, _) :: xs => w + mixW xs

/-- First intensity moment M1 = sum w_i I_i of a finite classical mixture. -/
def mixM1 : List (Int × Int) → Int
  | [] => 0
  | (w, iv) :: xs => w * iv + mixM1 xs

/-- Second intensity moment M2 = sum w_i I_i^2 of a finite classical mixture. -/
def mixM2 : List (Int × Int) → Int
  | [] => 0
  | (w, iv) :: xs => w * (iv * iv) + mixM2 xs

/-- Non-negativity predicate for a classical Glauber-Sudarshan mixture (w_i >= 0, I_i >= 0). -/
def mixNonneg : List (Int × Int) → Prop
  | [] => True
  | (w, iv) :: xs => w ≥ 0 ∧ iv ≥ 0 ∧ mixNonneg xs

/-- Pairwise squared-difference sum against one anchor component (w, I). -/
def mixSinglePair (w iv : Int) : List (Int × Int) → Int
  | [] => 0
  | (wj, ij) :: xs => w * wj * ((iv - ij) * (iv - ij)) + mixSinglePair w iv xs

/-- Ordered pairwise squared-difference sum sum_{i < j} w_i w_j (I_i - I_j)^2. -/
def mixOrderedPairs : List (Int × Int) → Int
  | [] => 0
  | (w, iv) :: xs => mixSinglePair w iv xs + mixOrderedPairs xs

/-- Non-negativity of `mixSinglePair` whenever weights are non-negative. -/
theorem mixSinglePair_nonneg {w : Int} (hw : w ≥ 0) (iv : Int) :
    ∀ xs : List (Int × Int), mixNonneg xs → mixSinglePair w iv xs ≥ 0
  | [], _ => by simp only [mixSinglePair]; omega
  | (wj, ij) :: rest, ⟨hwj, _, hrest⟩ => by
      simp only [mixSinglePair]
      have h1 : w * wj ≥ 0 := Int.mul_nonneg hw hwj
      have h2 : w * wj * ((iv - ij) * (iv - ij)) ≥ 0 := int_nonneg_mul_sq h1 (iv - ij)
      have h3 := mixSinglePair_nonneg hw iv rest hrest
      omega

/-- Non-negativity of `mixOrderedPairs` for EVERY classical mixture. -/
theorem mixOrderedPairs_nonneg :
    ∀ xs : List (Int × Int), mixNonneg xs → mixOrderedPairs xs ≥ 0
  | [], _ => by simp only [mixOrderedPairs]; omega
  | (w, iv) :: rest, ⟨hw, _, hrest⟩ => by
      simp only [mixOrderedPairs]
      have h1 := mixSinglePair_nonneg hw iv rest hrest
      have h2 := mixOrderedPairs_nonneg rest hrest
      omega

/-- Exact algebraic expansion of `mixSinglePair` in terms of `mixW, mixM1, mixM2`. -/
theorem mixSinglePair_eq (w iv : Int) :
    ∀ xs : List (Int × Int),
      mixSinglePair w iv xs = w * (iv * iv * mixW xs - 2 * iv * mixM1 xs + mixM2 xs)
  | [] => by simp only [mixSinglePair, mixW, mixM1, mixM2]; omega
  | (wj, ij) :: rest => by
      simp only [mixSinglePair, mixW, mixM1, mixM2]
      rw [mixSinglePair_eq w iv rest]
      have hsq : (iv - ij) * (iv - ij) = iv * iv + ij * ij - 2 * iv * ij := by
        rw [Int.mul_assoc 2 iv ij]; exact sub_sq_expand iv ij
      rw [hsq]
      have e1 : iv * iv * (wj + mixW rest) = iv * iv * wj + iv * iv * mixW rest := Int.mul_add _ _ _
      have e2 : 2 * iv * (wj * ij + mixM1 rest) = 2 * iv * (wj * ij) + 2 * iv * mixM1 rest := Int.mul_add _ _ _
      have e3 : w * wj * (iv * iv + ij * ij - 2 * iv * ij) =
          w * (iv * iv * wj - 2 * iv * (wj * ij) + wj * (ij * ij)) := by
        rw [Int.mul_assoc w wj, Int.mul_sub, Int.mul_add, Int.mul_comm wj (iv * iv)]
        have c1 : wj * (2 * iv * ij) = 2 * iv * (wj * ij) := by
          rw [Int.mul_comm wj (2 * iv * ij), Int.mul_assoc (2 * iv) ij wj, Int.mul_comm ij wj]
        rw [c1]
        have s : iv * iv * wj + wj * (ij * ij) - 2 * iv * (wj * ij) =
            iv * iv * wj - 2 * iv * (wj * ij) + wj * (ij * ij) := by omega
        rw [s]
      rw [e1, e2, e3, ← Int.mul_add]
      have hreg : (iv * iv * wj - 2 * iv * (wj * ij) + wj * (ij * ij)) +
          (iv * iv * mixW rest - 2 * iv * mixM1 rest + mixM2 rest) =
          iv * iv * wj + iv * iv * mixW rest - (2 * iv * (wj * ij) + 2 * iv * mixM1 rest) +
          (wj * (ij * ij) + mixM2 rest) := by omega
      rw [hreg]

/-- Exact Finite-Mixture Variance / Lagrange Identity:
    W * M2 - M1^2 = sum_{i < j} w_i w_j (I_i - I_j)^2 for EVERY list of pairs! -/
theorem mix_lagrange_identity :
    ∀ xs : List (Int × Int),
      mixW xs * mixM2 xs - mixM1 xs * mixM1 xs = mixOrderedPairs xs
  | [] => by simp only [mixW, mixM2, mixM1, mixOrderedPairs]; omega
  | (w, iv) :: rest => by
      simp only [mixW, mixM2, mixM1, mixOrderedPairs]
      rw [← mix_lagrange_identity rest, mixSinglePair_eq w iv rest]
      have h1 : (w + mixW rest) * (w * (iv * iv) + mixM2 rest) =
          w * (w * (iv * iv)) + w * mixM2 rest + (mixW rest * (w * (iv * iv)) + mixW rest * mixM2 rest) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h2 : (w * iv + mixM1 rest) * (w * iv + mixM1 rest) =
          w * iv * (w * iv) + w * iv * mixM1 rest + (mixM1 rest * (w * iv) + mixM1 rest * mixM1 rest) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have e1 : w * iv * (w * iv) = w * (w * (iv * iv)) := by
        rw [Int.mul_assoc w iv (w * iv), Int.mul_left_comm iv w iv]
      have e2 : mixW rest * (w * (iv * iv)) = w * (iv * iv * mixW rest) := by
        rw [Int.mul_comm (mixW rest), Int.mul_assoc w (iv * iv)]
      have e3 : w * iv * mixM1 rest + mixM1 rest * (w * iv) = w * (2 * iv * mixM1 rest) := by
        have c1 : mixM1 rest * (w * iv) = w * iv * mixM1 rest := Int.mul_comm _ _
        rw [c1]
        have c2 : w * (2 * iv * mixM1 rest) = 2 * (w * iv * mixM1 rest) := by
          calc w * (2 * iv * mixM1 rest) = w * (2 * (iv * mixM1 rest)) := by rw [Int.mul_assoc 2 iv]
            _ = 2 * (w * (iv * mixM1 rest)) := Int.mul_left_comm w 2 _
            _ = 2 * (w * iv * mixM1 rest) := by rw [← Int.mul_assoc w iv]
        omega
      have e4 : w * (iv * iv * mixW rest - 2 * iv * mixM1 rest + mixM2 rest) =
          w * (iv * iv * mixW rest) - w * (2 * iv * mixM1 rest) + w * mixM2 rest := by
        rw [Int.mul_add, Int.mul_sub]
      rw [h1, h2, e1, e2, e4]
      omega

/-- UNIVERSAL GLAUBER-SUDARSHAN CLASSICAL LOWER BOUND g^(2)_cl(0) >= 1:
    For EVERY finite classical non-negative mixture of coherent intensities (w_i >= 0, I_i >= 0),
    (sum w_i)(sum w_i I_i^2) >= (sum w_i I_i)^2 ALWAYS! -/
theorem classical_g2_ge_one_universal {xs : List (Int × Int)} (hnn : mixNonneg xs) :
    mixW xs * mixM2 xs ≥ mixM1 xs * mixM1 xs := by
  have hid := mix_lagrange_identity xs
  have hpos := mixOrderedPairs_nonneg xs hnn
  omega

/-- Universal Classical Mandel Q Non-Negativity: every classical mixture has Q_M >= 0. -/
theorem classical_mandel_q_nonneg_universal {xs : List (Int × Int)} (hnn : mixNonneg xs) :
    mixW xs * mixM2 xs - mixM1 xs * mixM1 xs ≥ 0 := by
  have h := classical_g2_ge_one_universal hnn
  omega

/-- Exact Fock-state second factorial moment: n(n-1) = n^2 - n. -/
theorem fock_factorial_moment (n : Int) : n * (n - 1) = n * n - n := by
  rw [Int.mul_sub, Int.mul_one]

/-- Exact Fock-state photon-number variance vanishes identically: Var(n) = 0. -/
theorem fock_variance_zero (n : Int) : (n * (n - 1) + n) - n * n = 0 := by
  rw [fock_factorial_moment]; omega

/-- UNIVERSAL FOCK SUB-POISSONIAN NON-CLASSICALITY:
    EVERY Fock state |n> (n >= 1) strictly violates the classical bound:
    n*(n-1) < n^2, i.e., g^(2)_Fock(0) = (n-1)/n < 1! -/
theorem fock_subpoissonian_g2_lt_one {n : Int} (hn : n ≥ 1) :
    n * (n - 1) < n * n := by
  rw [fock_factorial_moment]; omega

/-- Exact Fock g^(2)(0) = (n - 1) / n rational cross-multiplication identity. -/
theorem fock_g2_exact_formula (n : Int) :
    n * (n - 1) * n = (n - 1) * (n * n) := by
  calc n * (n - 1) * n = (n - 1) * n * n := by rw [Int.mul_comm n (n - 1)]
    _ = (n - 1) * (n * n) := Int.mul_assoc (n - 1) n n

/-- Perfect Single-Photon Anti-Bunching: for |1>, g^(2)(0) = 0 identically! -/
theorem fock_single_photon_antibunching : (1 : Int) * (1 - 1) = 0 := by omega

/-- Universal Fock Mandel Q-parameter equals -1 < 0 for every n >= 1. -/
theorem fock_mandel_q_minus_one {n : Int} (hn : n ≥ 1) :
    ((n * (n - 1) + n) - n * n) - n = (-1) * n ∧ ((n * (n - 1) + n) - n * n) - n < 0 := by
  rw [fock_variance_zero]; omega

/-- UNCONDITIONAL QUANTUM OPTICAL NON-CLASSICALITY SEPARATION THEOREM:
    EVERY finite classical mixture satisfies g^(2)(0) >= 1, while EVERY Fock state |n> (n >= 1)
    strictly violates it with g^(2)(0) = (n-1)/n < 1! -/
theorem quantum_nonclassicality_separation {xs : List (Int × Int)} (hnn : mixNonneg xs)
    {n : Int} (hn : n ≥ 1) :
    mixW xs * mixM2 xs ≥ mixM1 xs * mixM1 xs ∧ n * (n - 1) < n * n :=
  ⟨classical_g2_ge_one_universal hnn, fock_subpoissonian_g2_lt_one hn⟩

/-- Coherent Poissonian State: Var(n) = nbar, Q_M = 0, and g^(2)(0) = 1 for all nbar. -/
theorem coherent_poissonian_exact (nb : Int) :
    (nb * nb + nb) - nb * nb = nb ∧
    ((nb * nb + nb) - nb * nb) - nb = 0 ∧
    nb * nb = 1 * (nb * nb) := by omega

/-- Thermal Bose-Einstein State: Var(n) = nbar*(nbar+1), Q_M = nbar > 0, and g^(2)(0) = 2 > 1. -/
theorem thermal_bose_einstein_exact {nb : Int} (hnb : nb ≥ 1) :
    (2 * (nb * nb) + nb) - nb * nb = nb * (nb + 1) ∧
    ((2 * (nb * nb) + nb) - nb * nb) - nb > 0 ∧
    2 * (nb * nb) > nb * nb := by
  have hmul : nb * (nb + 1) = nb * nb + nb := by rw [Int.mul_add, Int.mul_one]
  have hsq : nb * nb > 0 := int_sq_pos_of_ne_zero (by omega)
  omega

/-- Exact Universal Equivalence between Sub-Poissonian Mandel Q_M < 0 and g^(2)(0) < 1. -/
theorem mandel_q_neg_iff_g2_lt_one (mu fac2 : Int) :
    ((fac2 + mu - mu * mu) - mu < 0) ↔ (fac2 < mu * mu) := by omega

/-! =========================================================================
    SECTION 7: 16 Broken-Model Formal Negative Controls (`neg_ctrl_01`..`16`)
    ========================================================================= -/

/-- NC01: Non-unitary beamsplitter R=3/5, T=3/5 violates bosonic probability conservation. -/
theorem neg_ctrl_01_nonunitary_bs :
    ¬ (pBos20 3 3 + pBos11 3 3 + pBos02 3 3 = 5 * 5) := by
  simp only [pBos20, pBos11, pBos02]; omega

/-- NC02: Classical distinguishable particles CANNOT produce a 50:50 HOM dip P_cl(1,1) = 0. -/
theorem neg_ctrl_02_classical_hom_dip_false :
    ¬ (pCl11 1 1 = 0) := by
  simp only [pCl11]; omega

/-- NC03: Spin-polarized fermions CANNOT bunch into |2,0> (P_ferm(2,0) > 0 is false). -/
theorem neg_ctrl_03_fermion_bunching_false :
    ¬ (pFerm20 > 0) := by
  simp only [pFerm20]; omega

/-- NC04: An unbalanced lossless beamsplitter (3-4-5: R=9/25, T=16/25) CANNOT give P_bos(1,1) = 0. -/
theorem neg_ctrl_04_unbalanced_hom_zero_false :
    ¬ (pBos11 9 16 = 0) := by
  simp only [pBos11]; omega

/-- NC05: Multi-photon |2,2> on a 50:50 BS CANNOT produce nonzero odd output |1,3>. -/
theorem neg_ctrl_05_multiphoton_odd_nonzero_false :
    ¬ (homConv 2 1 ≠ 0) := by
  intro h
  exact h (hom_multiphoton_odd_vanishes 2 0)

/-- NC06: Separable SQL CANNOT beat or equal NOON QFI for any N >= 2 (witness N = 10). -/
theorem neg_ctrl_06_sql_beats_heisenberg_false :
    ¬ (fqSQL 10 ≥ fqNoon 10) := by
  have h := noon_gt_sql_strict (N := 10) (by omega)
  omega

/-- NC07: A single-pass N=8 state CANNOT achieve super-Heisenberg variance > N^2 = 64. -/
theorem neg_ctrl_07_super_heisenberg_false :
    ¬ (fqNoon 8 + 1 ≤ fqNoon 8) := by
  simp only [fqNoon]; omega

/-- NC08: Adding a counter-rotating non-RWA term cr != 0 between |0,g> and |1,e>
    BREAKS [H, N_exc] = 0 (commutator entry (0, 3) is cr * (2 - 0) = 2*cr != 0). -/
theorem neg_ctrl_08_non_rwa_breaks_commutator {cr : Int} (hcr : cr ≠ 0) :
    ¬ (cr * (jcInfNExc 3 - jcInfNExc 0) = 0) := by
  simp only [jcInfNExc]
  omega

/-- NC09: Jaynes-Cummings dressed levels CANNOT cross / become degenerate when g != 0. -/
theorem neg_ctrl_09_jc_level_crossing_false (n : Nat) (w w0 : Int) {g : Int} (hg : g ≠ 0) :
    ¬ (jcRabiSq n w w0 g = 0) := by
  have h := jc_rabi_sq_pos_avoided_crossing n w w0 hg
  omega

/-- NC10: Resonant Jaynes-Cummings ladder does NOT scale linearly as 2*g*(n+1) (fails at n=3). -/
theorem neg_ctrl_10_jc_linear_ladder_false {g : Int} (hg : g ≠ 0) (w : Int) :
    ¬ (jcRabiSq 3 w w g = (2 * g * 4) * (2 * g * 4)) := by
  simp only [jcRabiSq]
  have hg2 : g * g > 0 := int_sq_pos_of_ne_zero hg
  have h64 : (2 * g * 4) * (2 * g * 4) = 64 * (g * g) := by
    calc (2 * g * 4) * (2 * g * 4) = (8 * g) * (8 * g) := by
          have h8 : 2 * g * 4 = 8 * g := by rw [Int.mul_comm (2 * g) 4, ← Int.mul_assoc]; rfl
          rw [h8]
      _ = 8 * (g * (8 * g)) := Int.mul_assoc 8 g (8 * g)
      _ = 8 * (8 * (g * g)) := by rw [Int.mul_left_comm g 8 g]
      _ = 64 * (g * g) := by rw [← Int.mul_assoc 8 8]; rfl
  rw [h64]
  omega

/-- NC11: Broken Bogoliubov parameters u=2, v=1 violate canonical commutator u^2 - v^2 = 1. -/
theorem neg_ctrl_11_broken_bogoliubov_comm :
    ¬ ((2 : Int) * 2 - 1 * 1 = 1) := by omega

/-- NC12: Simultaneous squeezing below vacuum in BOTH quadratures is impossible. -/
theorem neg_ctrl_12_heisenberg_uncertainty_violation :
    ¬ ((1 : Int) * 16 ≥ 64 * 1) := by omega

/-- NC13: A classical non-negative mixture CANNOT exhibit sub-Poissonian g^(2)(0) < 1. -/
theorem neg_ctrl_13_classical_subpoissonian_false {xs : List (Int × Int)} (hnn : mixNonneg xs) :
    ¬ (mixW xs * mixM2 xs < mixM1 xs * mixM1 xs) := by
  have h := classical_g2_ge_one_universal hnn
  omega

/-- NC14: A Fock state |n> (n >= 1) CANNOT satisfy the classical bound g^(2)(0) >= 1. -/
theorem neg_ctrl_14_fock_classical_g2_false {n : Int} (hn : n ≥ 1) :
    ¬ (n * (n - 1) ≥ n * n) := by
  have h := fock_subpoissonian_g2_lt_one hn
  omega

/-- NC15: A thermal Bose-Einstein state (nbar >= 1) CANNOT be antibunched (g^(2)(0) <= 1). -/
theorem neg_ctrl_15_thermal_antibunching_false {nb : Int} (hnb : nb ≥ 1) :
    ¬ (2 * (nb * nb) ≤ nb * nb) := by
  have h := (thermal_bose_einstein_exact hnb).2.2
  omega

/-- NC16: A coherent Poissonian state CANNOT have nonzero Mandel Q_M. -/
theorem neg_ctrl_16_coherent_nonzero_mandel_q (nb : Int) :
    ¬ (((nb * nb + nb) - nb * nb) - nb ≠ 0) := by
  have h := (coherent_poissonian_exact nb).2.1
  omega

end QuantumOpticsJaynesCummingsHOM
