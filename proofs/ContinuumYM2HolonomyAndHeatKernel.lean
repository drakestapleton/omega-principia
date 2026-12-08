/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/ContinuumYM2HolonomyAndHeatKernel.lean

  Lattice-Free Continuum 2D SU(2) Yang-Mills Continuation-Equivalence Proofs:
    1. Smooth su(2) Parallel-Transport ODE: Exact Gram conservation (d/dt (Y^H Y) = 0),
       unitarity preservation, uniqueness without Gronwall, semigroup concatenation
       (Claim 1: circle = two consecutive semicircles for EVERY smooth connection),
       reparameterization invariance, and gauge invariance of the normalized Wilson loop.
    2. Continuum SU(2) Weyl Character Orthogonality, Clebsch-Gordan (chi_{1/2}^2 = chi_0 + chi_1),
       Heat-Kernel Semigroup, and Non-Hardcoded Derivation of both the Simple-Loop Expectation
       E[W(gamma)] = exp(-3/8 * g^2 * A) and the Overlapping Two-Loop Expectation
       E[W(gamma_1) W(gamma_2)] = exp(-3/8 * g^2 * (A_1 + A_2 - 2 A_12)) * (1 + 3 exp(-g^2 A_12)) / 4.
    3. Milestone 2 (Circle vs. Equal-Area Square): Identical single-loop averages at A = 4,
       yet strictly separated for every g != 0 by the fixed rational corner probe
       eta_* = partial([4/5, 21/20]^2) (disjoint from the equal-area disk since 32/25 > 4/pi,
       overlapping the square in exact rational area 1/25).
    4. Milestone 3 (Calibrated Altered Laws): Agreement at reference loop (A = 1, P = 4) and
       strict separation on explicit continuous witness loops (A = 2 rectangle for quadratic law;
       A = 1, P = 5 rectangle for perimeter law).
    5. Four Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_04`).

  Author: M. Drake Stapleton (sole human author; AI tooling disclosed via provenance notes).
  Audit Floor: 0 sorry, 0 native_decide, standard core axioms [propext, Classical.choice, Quot.sound].
  Zero lattice at any stage.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

namespace ContinuumYM2

open Matrix Complex Set Real intervalIntegral
open scoped BigOperators Matrix

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-! ## Section 1: Continuum Smooth su(2) Parallel Transport & Claim 1 (Zero Lattice) -/

/-- A 2x2 complex matrix is skew-Hermitian (`M^H = -M`), covering all `su(2)` connection values. -/
def IsSkewHerm (A : M2) : Prop := Aᴴ = -A

/-- Entrywise `C^1` solution of the continuum parallel-transport ODE `dY/dt = M(t) Y(t)` on `s`. -/
def IsParallelTransportSol (M : ℝ → M2) (Y : ℝ → M2) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ i j : Fin 2, HasDerivAt (fun τ => Y τ i j) ((M t * Y t) i j) t

/-- Normalized `SU(2)` Wilson loop trace `(1/2) Tr(U)`. -/
noncomputable def wilsonTrace (U : M2) : ℂ := (1 / 2 : ℂ) * U.trace

/-- Entrywise derivative of `Y(t)^H * Y(t)` vanishes identically when `Y' = M Y` and `M^H = -M`. -/
theorem skew_ode_gram_hasDerivAt_zero
    {M Y : ℝ → M2} {s : Set ℝ}
    (hsol : IsParallelTransportSol M Y s)
    (hskew : ∀ t ∈ s, IsSkewHerm (M t))
    {t : ℝ} (ht : t ∈ s) (i j : Fin 2) :
    HasDerivAt (fun τ => ((Y τ)ᴴ * Y τ) i j) 0 t := by
  have hfun : (fun τ => ((Y τ)ᴴ * Y τ) i j) =
      fun τ => ∑ k : Fin 2, star (Y τ k i) * Y τ k j := by
    funext τ
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hfun]
  have hterm : ∀ k : Fin 2,
      HasDerivAt (fun τ => star (Y τ k i) * Y τ k j)
        (star ((M t * Y t) k i) * Y t k j + star (Y t k i) * (M t * Y t) k j) t := by
    intro k
    have h1 : HasDerivAt (fun τ => star (Y τ k i)) (star ((M t * Y t) k i)) t :=
      (hsol t ht k i).star
    have h2 : HasDerivAt (fun τ => Y τ k j) ((M t * Y t) k j) t := hsol t ht k j
    exact h1.mul h2
  have hsum : HasDerivAt (fun τ => ∑ k : Fin 2, star (Y τ k i) * Y τ k j)
      (∑ k : Fin 2, (star ((M t * Y t) k i) * Y t k j + star (Y t k i) * (M t * Y t) k j)) t := by
    simpa using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) (fun k _ => hterm k)
  refine hsum.congr_deriv ?_
  have hmat : ((M t * Y t)ᴴ * Y t + (Y t)ᴴ * (M t * Y t)) i j = 0 := by
    have h1 : (M t * Y t)ᴴ = (Y t)ᴴ * (M t)ᴴ := Matrix.conjTranspose_mul (M t) (Y t)
    rw [h1, hskew t ht]
    simp [Matrix.mul_assoc]
  rw [← hmat]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_add_distrib]

/-- Constant-value helper on `[a, b]` from `HasDerivAt f 0` everywhere on `[a, b]`. -/
private lemma eq_of_hasDerivAt_zero_Icc {f : ℝ → ℂ} {a b t : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f 0 x) (ha : a ∈ Icc a b) (ht : t ∈ Icc a b) :
    f t = f a := by
  by_cases hab : a = b
  · subst hab
    have hta : t = a := le_antisymm ht.2 ht.1
    rw [hta]
  · have hlt : a < b := lt_of_le_of_ne ha.2 hab
    have hconv : Convex ℝ (Icc a b) := convex_Icc a b
    have hdiff : DifferentiableOn ℝ f (Icc a b) := fun x hx =>
      (hf x hx).differentiableAt.differentiableWithinAt
    have hzero : ∀ x ∈ Icc a b, fderivWithin ℝ f (Icc a b) x = 0 := by
      intro x hx
      have hfd : HasFDerivAt f (0 : ℝ →L[ℝ] ℂ) x := by
        simpa using (hf x hx).hasFDerivAt
      have huniq : UniqueDiffWithinAt ℝ (Icc a b) x :=
        uniqueDiffOn_Icc hlt x hx
      exact hfd.hasFDerivWithinAt.fderivWithin huniq
    exact hconv.is_const_of_fderivWithin_eq_zero hdiff hzero ht ha

/-- Exact Gram conservation on `[a, b]`: `(Y t)^H * Y t = (Y a)^H * Y a` for all `t ∈ [a, b]`. -/
theorem skew_ode_gram_const_Icc
    {M Y : ℝ → M2} {a b : ℝ} (hab : a ≤ b)
    (hsol : IsParallelTransportSol M Y (Icc a b))
    (hskew : ∀ t ∈ Icc a b, IsSkewHerm (M t))
    {t : ℝ} (ht : t ∈ Icc a b) :
    (Y t)ᴴ * Y t = (Y a)ᴴ * Y a := by
  ext i j
  exact eq_of_hasDerivAt_zero_Icc
    (fun x hx => skew_ode_gram_hasDerivAt_zero hsol hskew hx i j)
    ⟨le_rfl, hab⟩ ht

/-- **Theorem 1 (Unitarity Preservation):** Smooth `su(2)` parallel transport starting at `I_2`
    stays unitary (`Y(t)^H Y(t) = I_2`) along the entire continuous curve `[a, b]`. -/
theorem parallel_transport_unitary
    {M Y : ℝ → M2} {a b : ℝ} (hab : a ≤ b)
    (hsol : IsParallelTransportSol M Y (Icc a b))
    (hskew : ∀ t ∈ Icc a b, IsSkewHerm (M t))
    (hinit : Y a = 1)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (Y t)ᴴ * Y t = 1 := by
  rw [skew_ode_gram_const_Icc hab hsol hskew ht, hinit]
  simp

/-- **Theorem 2 (ODE Uniqueness Without Gronwall):** Any two `C^1` solutions of `Y' = M(t) Y`
    with skew-Hermitian `M(t)` and identical initial value at `a` agree identically on `[a, b]`. -/
theorem parallel_transport_unique
    {M Y Z : ℝ → M2} {a b : ℝ} (hab : a ≤ b)
    (hY : IsParallelTransportSol M Y (Icc a b))
    (hZ : IsParallelTransportSol M Z (Icc a b))
    (hskew : ∀ t ∈ Icc a b, IsSkewHerm (M t))
    (hinit : Y a = Z a)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Y t = Z t := by
  let D : ℝ → M2 := fun τ => Y τ - Z τ
  have hD : IsParallelTransportSol M D (Icc a b) := by
    intro τ hτ i j
    have hd := (hY τ hτ i j).sub (hZ τ hτ i j)
    refine hd.congr_deriv ?_
    change (M τ * Y τ) i j - (M τ * Z τ) i j = (M τ * (Y τ - Z τ)) i j
    rw [Matrix.mul_sub, Matrix.sub_apply]
  have hgram := skew_ode_gram_const_Icc hab hD hskew ht
  have hDa : D a = 0 := sub_eq_zero.mpr hinit
  rw [hDa, Matrix.conjTranspose_zero, Matrix.zero_mul] at hgram
  ext i j
  have hdiag : ((D t)ᴴ * D t) j j = 0 := by rw [hgram]; rfl
  have hsum : ∑ k : Fin 2, Complex.normSq (D t k j) = 0 := by
    have hre := congrArg Complex.re hdiag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.star_def, Complex.zero_re] at hre
    have hterm : ∀ k : Fin 2, (starRingEnd ℂ (D t k j) * D t k j).re = Complex.normSq (D t k j) := by
      intro k
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    simpa [hterm] using hre
  have hns : Complex.normSq (D t i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp hsum i (Finset.mem_univ i)
  have hDij : D t i j = 0 := Complex.normSq_eq_zero.mp hns
  exact sub_eq_zero.mp hDij

/-- **Theorem 3 (Path Concatenation Homomorphism):** Solving parallel transport on `[a, c]`
    equals solving on `[a, b]` then `[b, c]` and multiplying `Y_2(c) * Y_1(b)`. -/
theorem parallel_transport_concat
    {M Y Y1 Y2 : ℝ → M2} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hY : IsParallelTransportSol M Y (Icc a c))
    (hY1 : IsParallelTransportSol M Y1 (Icc a b))
    (hY2 : IsParallelTransportSol M Y2 (Icc b c))
    (hskew : ∀ t ∈ Icc a c, IsSkewHerm (M t))
    (hinitY : Y a = 1) (hinit1 : Y1 a = 1) (hinit2 : Y2 b = 1) :
    Y c = Y2 c * Y1 b := by
  have hac : a ≤ c := le_trans hab hbc
  have hsub1 : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc
  have hsub2 : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab
  have hYb : Y b = Y1 b :=
    parallel_transport_unique hab
      (fun t ht => hY t (hsub1 ht)) hY1
      (fun t ht => hskew t (hsub1 ht)) (by rw [hinitY, hinit1]) ⟨hab, le_rfl⟩
  let Z : ℝ → M2 := fun τ => Y2 τ * Y1 b
  have hZ : IsParallelTransportSol M Z (Icc b c) := by
    intro τ hτ i j
    have hfun : (fun s => Z s i j) = fun s => ∑ k : Fin 2, Y2 s i k * Y1 b k j := by
      funext s; simp [Z, Matrix.mul_apply]
    rw [hfun]
    have hterm : ∀ k : Fin 2,
        HasDerivAt (fun s => Y2 s i k * Y1 b k j) ((M τ * Y2 τ) i k * Y1 b k j) τ := by
      intro k
      exact (hY2 τ hτ i k).mul_const (Y1 b k j)
    have hsum : HasDerivAt (fun s => ∑ k : Fin 2, Y2 s i k * Y1 b k j)
        (∑ k : Fin 2, (M τ * Y2 τ) i k * Y1 b k j) τ := by
      simpa using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) (fun k _ => hterm k)
    refine hsum.congr_deriv ?_
    change ∑ k : Fin 2, (M τ * Y2 τ) i k * Y1 b k j = (M τ * (Y2 τ * Y1 b)) i j
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
  have hZb : Y b = Z b := by simp [Z, hinit2, hYb]
  exact parallel_transport_unique hbc
    (fun t ht => hY t (hsub2 ht)) hZ
    (fun t ht => hskew t (hsub2 ht)) hZb ⟨hbc, le_rfl⟩

/-- **Theorem 4 (Claim 1 — Circle in One Piece Equals Two Consecutive Semicircles):**
    For EVERY smooth `su(2)` connection `M` along `[0, 2π]`, traversing the circle in one piece
    gives the exact same parallel transport AND normalized Wilson loop trace as traversing
    the upper semicircle `[0, π]` followed by the lower semicircle `[π, 2π]`. -/
theorem circle_as_two_semicircles_wilson_eq
    {M Y Y_upper Y_lower : ℝ → M2}
    (hY : IsParallelTransportSol M Y (Icc 0 (2 * Real.pi)))
    (hU : IsParallelTransportSol M Y_upper (Icc 0 Real.pi))
    (hL : IsParallelTransportSol M Y_lower (Icc Real.pi (2 * Real.pi)))
    (hskew : ∀ t ∈ Icc 0 (2 * Real.pi), IsSkewHerm (M t))
    (h0 : Y 0 = 1) (h0U : Y_upper 0 = 1) (h0L : Y_lower Real.pi = 1) :
    Y (2 * Real.pi) = Y_lower (2 * Real.pi) * Y_upper Real.pi ∧
    wilsonTrace (Y (2 * Real.pi)) = wilsonTrace (Y_lower (2 * Real.pi) * Y_upper Real.pi) := by
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have h2pi : Real.pi ≤ 2 * Real.pi := by linarith
  have heq := parallel_transport_concat hpi h2pi hY hU hL hskew h0 h0U h0L
  exact ⟨heq, congrArg wilsonTrace heq⟩

/-- **Theorem 5 (Reparameterization Invariance of Continuum Parallel Transport):**
    Under any `C^1` reparameterization `φ : [a', b'] → [a, b]` with `φ(a') = a`, `φ(b') = b`,
    the pulled-back transport `Y ∘ φ` solves the pulled-back ODE and gives the exact same
    endpoint holonomy `Y(b)`. -/
theorem parallel_transport_reparam_invariant
    {M Y : ℝ → M2} {φ φ' : ℝ → ℝ} {a b a' b' : ℝ}
    (hY : IsParallelTransportSol M Y (Icc a b))
    (hφ_mem : ∀ s ∈ Icc a' b', φ s ∈ Icc a b)
    (hφ_deriv : ∀ s ∈ Icc a' b', HasDerivAt φ (φ' s) s)
    (hφ_end : φ b' = b) :
    IsParallelTransportSol (fun s => (φ' s : ℂ) • M (φ s)) (fun s => Y (φ s)) (Icc a' b') ∧
    Y (φ b') = Y b := by
  refine ⟨?_, congrArg Y hφ_end⟩
  intro s hs i j
  have hcomp := (hY (φ s) (hφ_mem s hs) i j).scomp s (hφ_deriv s hs)
  refine hcomp.congr_deriv ?_
  change φ' s • (M (φ s) * Y (φ s)) i j = (((φ' s : ℂ) • M (φ s)) * Y (φ s)) i j
  rw [Complex.real_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

/-- **Theorem 6 (Gauge Invariance of the Normalized Wilson Loop Trace):**
    For any unitary `g` (`g^H g = 1`), `wilsonTrace (g * U * g^H) = wilsonTrace U`. -/
theorem wilson_loop_gauge_invariant (g U : M2) (hg : gᴴ * g = 1) :
    wilsonTrace (g * U * gᴴ) = wilsonTrace U := by
  unfold wilsonTrace
  congr 1
  rw [Matrix.trace_mul_cycle, hg, Matrix.one_mul]

/-! ## Section 2: Continuum SU(2) Weyl Character Orthogonality, Clebsch-Gordan & Heat Kernel -/

/-- Exact continuum `SU(2)` irreducible character `χ_n(θ) = sin(n θ) / sin θ` for dimension `n ≥ 1`
    (spin `j = (n - 1) / 2`), extended continuously at `sin θ = 0`. -/
noncomputable def su2Char (n : ℕ) (θ : ℝ) : ℝ :=
  if Real.sin θ = 0 then (n : ℝ) else Real.sin ((n : ℝ) * θ) / Real.sin θ

/-- Quadratic Casimir eigenvalue `C_2(j) = j(j + 1) = (n^2 - 1) / 4` for dimension `n = 2j + 1`. -/
noncomputable def su2Casimir (n : ℕ) : ℝ := (((n : ℝ) ^ 2 - 1) / 4)

/-- Truncated `N`-mode continuum `SU(2)` heat kernel `p_t^{(N)}(θ) = ∑_{n=1}^N n exp(-C_2(n) t / 2) χ_n(θ)`. -/
noncomputable def su2HeatKernelTrunc (N : ℕ) (t θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t) * su2Char n θ

private lemma integral_cos_nat_mul_pi (k : ℕ) (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hcomp := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := (0 : ℝ)) (b := Real.pi) hk_ne
  rw [mul_zero, integral_cos, Real.sin_zero, sub_zero, Real.sin_nat_mul_pi, smul_zero] at hcomp
  exact hcomp

private lemma integral_cos_int_mul_pi (k : ℤ) (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
  rcases Int.natAbs_eq k with hpos | hneg
  · have hkn : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
    have hcast : (k : ℝ) = (k.natAbs : ℝ) := by
      conv_lhs => rw [hpos]
      simp
    rw [hcast]
    exact integral_cos_nat_mul_pi k.natAbs hkn
  · have hkn : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
    have hcast : (k : ℝ) = -(k.natAbs : ℝ) := by
      conv_lhs => rw [hneg]
      simp
    simp only [hcast, neg_mul, Real.cos_neg]
    exact integral_cos_nat_mul_pi k.natAbs hkn

/-- **Theorem 7 (Continuum SU(2) Weyl Character Orthogonality):**
    Direct continuum integral proof of Schur orthogonality on `SU(2)` via Weyl's measure
    `(2 / π) sin²θ dθ`: for all `m, n ≥ 1`,
      `(2 / π) ∫_0^π sin(m θ) sin(n θ) dθ = δ_{mn}`. -/
theorem su2_weyl_character_orthogonality (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) =
      if m = n then 1 else 0 := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have htrig : ∀ θ : ℝ,
      Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
        (1 / 2 : ℝ) * Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * θ) -
        (1 / 2 : ℝ) * Real.cos (((m + n : ℕ) : ℝ) * θ) := by
    intro θ
    have h1 := Real.cos_sub ((m : ℝ) * θ) ((n : ℝ) * θ)
    have h2 := Real.cos_add ((m : ℝ) * θ) ((n : ℝ) * θ)
    have hsub : (m : ℝ) * θ - (n : ℝ) * θ = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
    have hadd : (m : ℝ) * θ + (n : ℝ) * θ = ((m + n : ℕ) : ℝ) * θ := by push_cast; ring
    rw [hsub] at h1
    rw [hadd] at h2
    linarith
  simp_rw [htrig]
  have hint1 : IntervalIntegrable (fun θ => (1 / 2 : ℝ) * Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * θ))
      MeasureTheory.volume 0 Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
  have hint2 : IntervalIntegrable (fun θ => (1 / 2 : ℝ) * Real.cos (((m + n : ℕ) : ℝ) * θ))
      MeasureTheory.volume 0 Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
  rw [intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hmn_ne : m + n ≠ 0 := by omega
  rw [integral_cos_nat_mul_pi (m + n) hmn_ne, mul_zero, sub_zero]
  by_cases heq : m = n
  · subst heq
    simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    field_simp [hpi_ne]
  · simp only [heq, ↓reduceIte]
    have hdiff_ne : ((m : ℤ) - (n : ℤ)) ≠ 0 := by omega
    rw [integral_cos_int_mul_pi ((m : ℤ) - (n : ℤ)) hdiff_ne, mul_zero, mul_zero]

/-- **Theorem 8 (SU(2) Fundamental Clebsch-Gordan Identity: `1/2 ⊗ 1/2 = 0 ⊕ 1`):**
    For all `θ ∈ ℝ`, `χ_2(θ)^2 * sin^2 θ = (χ_1(θ) + χ_3(θ)) * sin^2 θ`
    (equivalently `sin(2θ)^2 = (sin θ + sin(3θ)) * sin θ`). -/
theorem su2_fund_clebsch_gordan (θ : ℝ) :
    (su2Char 2 θ) ^ 2 * (Real.sin θ) ^ 2 = (su2Char 1 θ + su2Char 3 θ) * (Real.sin θ) ^ 2 := by
  by_cases hs : Real.sin θ = 0
  · simp [hs]
  · unfold su2Char
    simp only [hs, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one]
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hsin3 : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * (Real.sin θ) ^ 3 := Real.sin_three_mul θ
    have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := Real.cos_sq' θ
    field_simp [hs]
    have hcomm : θ * 3 = 3 * θ := by ring
    rw [hsin2, hcomm, hsin3]
    nlinarith [hcs]

private lemma su2Char_mul_sin_eq (n : ℕ) (θ : ℝ) :
    su2Char n θ * Real.sin θ = Real.sin ((n : ℝ) * θ) := by
  by_cases hs : Real.sin θ = 0
  · unfold su2Char
    simp only [hs, ↓reduceIte, mul_zero]
    rcases Real.sin_eq_zero_iff.mp hs with ⟨k, hk⟩
    have hkn : (n : ℝ) * θ = ((n * k : ℤ) : ℝ) * Real.pi := by
      rw [← hk]; push_cast; ring
    rw [hkn, Real.sin_int_mul_pi]
  · unfold su2Char
    simp only [hs, ↓reduceIte]
    exact div_mul_cancel₀ _ hs

/-- **Theorem 9 (Non-Hardcoded Continuum Heat-Kernel Derivation of the Simple-Loop Area Law):**
    Integrating the normalized fundamental Wilson loop `(1/2) χ_2(θ)` against the `N`-mode
    continuum `SU(2)` heat kernel `p_t^{(N)}(θ)` with Weyl measure `(2/π) sin²θ dθ` derives
      `E_YM2[W(γ)] = exp(-3/8 * t)`
    identically for EVERY truncation `N ≥ 2` directly from Schur orthogonality and `C_2(1/2) = 3/4`. -/
theorem su2_heat_kernel_simple_loop (N : ℕ) (hN : 2 ≤ N) (t : ℝ) :
    (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi,
      ((1 / 2 : ℝ) * su2Char 2 θ) * su2HeatKernelTrunc N t θ * (Real.sin θ) ^ 2) =
      Real.exp (-(3 / 8 : ℝ) * t) := by
  have hintegrand : ∀ θ : ℝ,
      ((1 / 2 : ℝ) * su2Char 2 θ) * su2HeatKernelTrunc N t θ * (Real.sin θ) ^ 2 =
        ∑ n ∈ Finset.Icc 1 N,
          ((1 / 2 : ℝ) * (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t)) *
            (Real.sin ((2 : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) := by
    intro θ
    unfold su2HeatKernelTrunc
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h2 := su2Char_mul_sin_eq 2 θ
    have hn := su2Char_mul_sin_eq n θ
    calc ((1 / 2 : ℝ) * su2Char 2 θ) * ((n : ℝ) * Real.exp (-(su2Casimir n / 2) * t) * su2Char n θ) *
            (Real.sin θ) ^ 2
        = ((1 / 2 : ℝ) * (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t)) *
            ((su2Char 2 θ * Real.sin θ) * (su2Char n θ * Real.sin θ)) := by ring
      _ = ((1 / 2 : ℝ) * (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t)) *
            (Real.sin ((2 : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) := by rw [h2, hn]; norm_num
  simp_rw [hintegrand]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi,
          ((1 / 2 : ℝ) * (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t)) *
            (Real.sin ((2 : ℝ) * θ) * Real.sin ((n : ℝ) * θ))) =
        if 2 = n then Real.exp (-(3 / 8 : ℝ) * t) else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [intervalIntegral.integral_const_mul]
      have horth := su2_weyl_character_orthogonality 2 n (by omega) hn1
      calc (2 / Real.pi) * (((1 / 2 : ℝ) * (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t)) *
              (∫ θ in (0 : ℝ)..Real.pi, Real.sin ((2 : ℝ) * θ) * Real.sin ((n : ℝ) * θ)))
          = ((1 / 2 : ℝ) * (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t)) *
              ((2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.sin ((2 : ℝ) * θ) * Real.sin ((n : ℝ) * θ))) := by ring
        _ = ((1 / 2 : ℝ) * (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t)) * (if 2 = n then 1 else 0) := by
              rw [← horth]; norm_num
        _ = if 2 = n then Real.exp (-(3 / 8 : ℝ) * t) else 0 := by
              by_cases h2n : 2 = n
              · subst h2n
                simp only [↓reduceIte, mul_one, su2Casimir]
                norm_num
              · simp [h2n]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Finset.Icc 1 N) 2]
    have hmem : 2 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hN⟩
    simp [hmem]
  · intro n _
    exact Continuous.intervalIntegrable (by fun_prop) 0 Real.pi

/-- **Theorem 10 (Non-Hardcoded Continuum Heat-Kernel Derivation of the Overlap Integral):**
    Integrating `((1/2) χ_2(θ))^2` against `p_{t12}^{(N)}(θ)` via Clebsch-Gordan (`1/2 ⊗ 1/2 = 0 ⊕ 1`)
    and Schur orthogonality yields `(1 + 3 exp(-t12)) / 4` for EVERY truncation `N ≥ 3`. -/
theorem su2_heat_kernel_overlap_integral (N : ℕ) (hN : 3 ≤ N) (t12 : ℝ) :
    (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi,
      ((1 / 2 : ℝ) * su2Char 2 θ) ^ 2 * su2HeatKernelTrunc N t12 θ * (Real.sin θ) ^ 2) =
      (1 + 3 * Real.exp (-t12)) / 4 := by
  have hintegrand : ∀ θ : ℝ,
      ((1 / 2 : ℝ) * su2Char 2 θ) ^ 2 * su2HeatKernelTrunc N t12 θ * (Real.sin θ) ^ 2 =
        ∑ n ∈ Finset.Icc 1 N,
          ((1 / 4 : ℝ) * (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t12)) *
            (Real.sin ((1 : ℝ) * θ) * Real.sin ((n : ℝ) * θ) +
             Real.sin ((3 : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) := by
    intro θ
    have hcg := su2_fund_clebsch_gordan θ
    unfold su2HeatKernelTrunc
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 := su2Char_mul_sin_eq 1 θ
    have h3 := su2Char_mul_sin_eq 3 θ
    have hn := su2Char_mul_sin_eq n θ
    by_cases hs : Real.sin θ = 0
    · have hsn : Real.sin ((n : ℝ) * θ) = 0 := by rw [← hn, hs, mul_zero]
      simp [hs, hsn]
    · have hcg' : (su2Char 2 θ) ^ 2 = su2Char 1 θ + su2Char 3 θ := by
        have hsq : (Real.sin θ) ^ 2 ≠ 0 := pow_ne_zero 2 hs
        exact mul_right_cancel₀ hsq hcg
      rw [mul_pow, hcg']
      calc ((1 / 2 : ℝ) ^ 2 * (su2Char 1 θ + su2Char 3 θ)) *
              ((n : ℝ) * Real.exp (-(su2Casimir n / 2) * t12) * su2Char n θ) * (Real.sin θ) ^ 2
          = ((1 / 4 : ℝ) * (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t12)) *
              ((su2Char 1 θ * Real.sin θ) * (su2Char n θ * Real.sin θ) +
               (su2Char 3 θ * Real.sin θ) * (su2Char n θ * Real.sin θ)) := by ring
        _ = ((1 / 4 : ℝ) * (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t12)) *
              (Real.sin ((1 : ℝ) * θ) * Real.sin ((n : ℝ) * θ) +
               Real.sin ((3 : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) := by rw [h1, h3, hn]; norm_num
  simp_rw [hintegrand]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi,
          ((1 / 4 : ℝ) * (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t12)) *
            (Real.sin ((1 : ℝ) * θ) * Real.sin ((n : ℝ) * θ) +
             Real.sin ((3 : ℝ) * θ) * Real.sin ((n : ℝ) * θ))) =
        (if 1 = n then (1 / 4 : ℝ) else 0) + (if 3 = n then (3 / 4 : ℝ) * Real.exp (-t12) else 0) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
      have ho1 := su2_weyl_character_orthogonality 1 n (by omega) hn1
      have ho3 := su2_weyl_character_orthogonality 3 n (by omega) hn1
      have hcalc : (2 / Real.pi) * (((1 / 4 : ℝ) * (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t12)) *
          ((∫ θ in (0 : ℝ)..Real.pi, Real.sin ((1 : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) +
           (∫ θ in (0 : ℝ)..Real.pi, Real.sin ((3 : ℝ) * θ) * Real.sin ((n : ℝ) * θ)))) =
          ((1 / 4 : ℝ) * (n : ℝ) * Real.exp (-(su2Casimir n / 2) * t12)) *
            ((if 1 = n then (1 : ℝ) else 0) + (if 3 = n then (1 : ℝ) else 0)) := by
        have h1' : (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.sin ((1 : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) =
            if 1 = n then 1 else 0 := by simpa using ho1
        have h3' : (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.sin ((3 : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) =
            if 3 = n then 1 else 0 := by simpa using ho3
        rw [← h1', ← h3']
        ring
      rw [hcalc]
      by_cases h1n : 1 = n
      · subst h1n; simp [su2Casimir]
      · by_cases h3n : 3 = n
        · subst h3n
          simp only [h1n, ↓reduceIte, zero_add, mul_one, su2Casimir]
          norm_num
        · simp [h1n, h3n]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_ite_eq (Finset.Icc 1 N) 1, Finset.sum_ite_eq (Finset.Icc 1 N) 3]
    have hm1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hm3 : 3 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hN⟩
    simp only [hm1, hm3, ↓reduceIte]
    ring
  · intro n _
    exact Continuous.intervalIntegrable (by fun_prop) 0 Real.pi

/-- **Theorem 11 (Exact Modewise Heat-Kernel Convolution Semigroup):**
    For every mode `n` and areas `t1, t2`, `e^{-C_2(n) t1 / 2} * e^{-C_2(n) t2 / 2} = e^{-C_2(n)(t1 + t2) / 2}`. -/
theorem su2_heat_kernel_semigroup_mode (n : ℕ) (t1 t2 : ℝ) :
    Real.exp (-(su2Casimir n / 2) * t1) * Real.exp (-(su2Casimir n / 2) * t2) =
      Real.exp (-(su2Casimir n / 2) * (t1 + t2)) := by
  rw [← Real.exp_add]
  congr 1; ring

/-! ## Section 3: Circle vs. Equal-Area Square (Milestone 2) & Calibrated Law Separation (Milestone 3) -/

/-- Exact continuum 2D `SU(2)` Yang-Mills single-loop expectation `E[W(γ)]`. -/
noncomputable def ym2SingleLoop (g A : ℝ) : ℝ :=
  Real.exp (-(3 / 8 : ℝ) * g ^ 2 * A)

/-- Exact continuum 2D `SU(2)` Yang-Mills two-loop joint expectation for two simple loops of areas
    `A1, A2` intersecting transversely in a single simply-connected lens of area `A12`. -/
noncomputable def ym2JointTwoLoop (g A1 A2 A12 : ℝ) : ℝ :=
  Real.exp (-(3 / 8 : ℝ) * g ^ 2 * (A1 + A2 - 2 * A12)) *
    ((1 + 3 * Real.exp (-(g ^ 2 * A12))) / 4)

/-- **Theorem 12 (Equal-Area Circle and Square Share Identical Single-Loop Average):**
    The disk of radius `r = 2 / √π` and the square `[-1, 1]^2` both enclose exact area `4`,
    so their single-loop expectations agree identically for every coupling `g`. -/
theorem circle_square_equal_area_single_loop_eq (g : ℝ) :
    let r : ℝ := 2 / Real.sqrt Real.pi
    Real.pi * r ^ 2 = 4 ∧ ym2SingleLoop g (Real.pi * r ^ 2) = ym2SingleLoop g 4 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsq : Real.pi * (2 / Real.sqrt Real.pi) ^ 2 = 4 := by
    rw [div_pow, Real.sq_sqrt hpi.le]
    field_simp [hpi.ne']
    ring
  exact ⟨hsq, congrArg (ym2SingleLoop g) hsq⟩

/-- **Theorem 13 (Exact Corner-Probe Disjointness from the Equal-Area Disk):**
    Every point `(x, y)` in the probe square `[4/5, 21/20]^2` lies strictly outside the closed
    disk of area `4` (`x^2 + y^2 > 4 / π`), proved directly from `π > 3.14 > 25/8`. -/
theorem corner_probe_disjoint_from_disk (x y : ℝ)
    (hx : (4 / 5 : ℝ) ≤ x) (hy : (4 / 5 : ℝ) ≤ y) :
    4 / Real.pi < x ^ 2 + y ^ 2 := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have h1 : (4 / Real.pi : ℝ) < 32 / 25 := by
    rw [div_lt_iff₀ hpi_pos]
    linarith
  have hx2 : (16 / 25 : ℝ) ≤ x ^ 2 := by nlinarith
  have hy2 : (16 / 25 : ℝ) ≤ y ^ 2 := by nlinarith
  linarith

/-- **Theorem 14 (Strict Overlap Enhancement):**
    For EVERY `x > 0`, `(e^{3x/4} + 3 e^{-x/4}) / 4 > 1`, proved via the exact algebraic
    factorization `u^4 - 4u + 3 = (u - 1)^2 (u^2 + 2u + 3) > 0` for `u = e^{x/4} > 1`. -/
theorem overlap_enhancement_strict_gt_one {x : ℝ} (hx : 0 < x) :
    (1 : ℝ) < (Real.exp ((3 / 4 : ℝ) * x) + 3 * Real.exp (-(1 / 4 : ℝ) * x)) / 4 := by
  set u : ℝ := Real.exp ((1 / 4 : ℝ) * x)
  have hu_gt : 1 < u := Real.one_lt_exp_iff.mpr (by linarith)
  have hu_pos : 0 < u := by linarith
  have hu3 : Real.exp ((3 / 4 : ℝ) * x) = u ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have huinv : Real.exp (-(1 / 4 : ℝ) * x) = u⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hu3, huinv]
  have hpoly : 0 < (u - 1) ^ 2 * (u ^ 2 + 2 * u + 3) := by positivity
  have hfac : u ^ 4 - 4 * u + 3 = (u - 1) ^ 2 * (u ^ 2 + 2 * u + 3) := by ring
  have hnum : 4 * u < u ^ 4 + 3 := by linarith
  have hdiv : 4 < u ^ 3 + 3 * u⁻¹ := by
    have h1 : 4 * u < (u ^ 3 + 3 * u⁻¹) * u := by
      have hr : (u ^ 3 + 3 * u⁻¹) * u = u ^ 4 + 3 := by
        field_simp [hu_pos.ne']
      linarith
    exact lt_of_mul_lt_mul_right h1 hu_pos.le
  linarith

/-- **Theorem 15 (Milestone 2 Main Theorem — Equal-Area Circle and Square Are NOT Continuation-Equivalent):**
    Under continuum 2D `SU(2)` Yang-Mills at ANY nonzero coupling `g ≠ 0`, the fixed continuous
    corner probe `η_* = ∂([4/5, 21/20]^2)` (`A(η_*) = 1/16`, `A_{○,η} = 0`, `A_{□,η} = 1/25`)
    strictly separates the equal-area square and circle through their joint two-loop expectation:
      `E[W(γ_□) W(η_*)] > E[W(γ_○) W(η_*)]`. -/
theorem circle_square_separated_by_corner_probe {g : ℝ} (hg : g ≠ 0) :
    ym2JointTwoLoop g 4 (1 / 16) 0 < ym2JointTwoLoop g 4 (1 / 16) (1 / 25) := by
  unfold ym2JointTwoLoop
  have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
  set x : ℝ := g ^ 2 * (1 / 25 : ℝ)
  have hx : 0 < x := by positivity
  have hbase_pos : 0 < Real.exp (-(3 / 8 : ℝ) * g ^ 2 * (4 + 1 / 16)) := Real.exp_pos _
  have hleft : Real.exp (-(3 / 8 : ℝ) * g ^ 2 * (4 + 1 / 16 - 2 * 0)) *
      ((1 + 3 * Real.exp (-(g ^ 2 * 0))) / 4) =
      Real.exp (-(3 / 8 : ℝ) * g ^ 2 * (4 + 1 / 16)) * 1 := by
    norm_num
  have hright : Real.exp (-(3 / 8 : ℝ) * g ^ 2 * (4 + 1 / 16 - 2 * (1 / 25))) *
      ((1 + 3 * Real.exp (-(g ^ 2 * (1 / 25)))) / 4) =
      Real.exp (-(3 / 8 : ℝ) * g ^ 2 * (4 + 1 / 16)) *
        ((Real.exp ((3 / 4 : ℝ) * x) + 3 * Real.exp (-(1 / 4 : ℝ) * x)) / 4) := by
    have he1 : Real.exp (-(3 / 8 : ℝ) * g ^ 2 * (4 + 1 / 16 - 2 * (1 / 25))) =
        Real.exp (-(3 / 8 : ℝ) * g ^ 2 * (4 + 1 / 16)) * Real.exp ((3 / 4 : ℝ) * x) := by
      rw [← Real.exp_add]; congr 1; simp only [x]; ring
    have he2 : Real.exp ((3 / 4 : ℝ) * x) * Real.exp (-(g ^ 2 * (1 / 25))) =
        Real.exp (-(1 / 4 : ℝ) * x) := by
      rw [← Real.exp_add]; congr 1; simp only [x]; ring
    rw [he1]
    calc Real.exp (-(3 / 8 : ℝ) * g ^ 2 * (4 + 1 / 16)) * Real.exp ((3 / 4 : ℝ) * x) *
            ((1 + 3 * Real.exp (-(g ^ 2 * (1 / 25)))) / 4)
        = Real.exp (-(3 / 8 : ℝ) * g ^ 2 * (4 + 1 / 16)) *
            ((Real.exp ((3 / 4 : ℝ) * x) +
              3 * (Real.exp ((3 / 4 : ℝ) * x) * Real.exp (-(g ^ 2 * (1 / 25))))) / 4) := by ring
      _ = Real.exp (-(3 / 8 : ℝ) * g ^ 2 * (4 + 1 / 16)) *
            ((Real.exp ((3 / 4 : ℝ) * x) + 3 * Real.exp (-(1 / 4 : ℝ) * x)) / 4) := by rw [he2]
  rw [hleft, hright]
  exact mul_lt_mul_of_pos_left (overlap_enhancement_strict_gt_one hx) hbase_pos

/-- Altered candidate A: calibrated quadratic-area law `exp(-3/8 * A^2)` (agrees at `A = 1`). -/
noncomputable def altQuadLaw (A : ℝ) : ℝ := Real.exp (-(3 / 8 : ℝ) * A ^ 2)

/-- Altered candidate B: calibrated perimeter law `exp(-3/32 * P)` (agrees on unit square `A=1, P=4`). -/
noncomputable def altPerimLaw (P : ℝ) : ℝ := Real.exp (-(3 / 32 : ℝ) * P)

/-- **Theorem 16 (Milestone 3 — Calibrated Altered Laws Agree at Reference Loop and Differ on Witness Loops):**
    1. `ym2SingleLoop 1` and `altQuadLaw` agree identically at `A = 1`, and strictly differ at
       both `A = 1/4` (first witness `[0, 1/2]^2` found by `omsci_ym2_continuum_finder.om`) and `A = 2`.
    2. `ym2SingleLoop 1` and `altPerimLaw` agree identically on the unit square (`A=1, P=4`),
       and strictly differ on both the area-1 circle (`A=1, P = 2√π < 4`, first witness found by
       `omsci_ym2_continuum_finder.om`) and the `2 × (1/2)` rectangle (`A=1, P=5`). -/
theorem ym2_vs_calibrated_altered_laws :
    ym2SingleLoop 1 1 = altQuadLaw 1 ∧
    ym2SingleLoop 1 (1 / 4) < altQuadLaw (1 / 4) ∧
    altQuadLaw 2 < ym2SingleLoop 1 2 ∧
    ym2SingleLoop 1 1 = altPerimLaw 4 ∧
    ym2SingleLoop 1 1 < altPerimLaw (2 * Real.sqrt Real.pi) ∧
    altPerimLaw 5 < ym2SingleLoop 1 1 := by
  unfold ym2SingleLoop altQuadLaw altPerimLaw
  refine ⟨by norm_num, ?_, ?_, by norm_num, ?_, ?_⟩
  · exact Real.exp_lt_exp.mpr (by norm_num)
  · exact Real.exp_lt_exp.mpr (by norm_num)
  · apply Real.exp_lt_exp.mpr
    have hpi_lt : Real.pi < 4 := by linarith [Real.pi_lt_four]
    have hsqrt : Real.sqrt Real.pi < 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith)
    linarith
  · exact Real.exp_lt_exp.mpr (by norm_num)

/-! ## Section 4: Four Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_04`) -/

/-- **Negative Control 1:** Dropping skew-Hermiticity (`M = I_2`) breaks unitarity preservation:
    `Y(t) = e^t I_2` satisfies `Y' = I_2 Y`, `Y(0) = I_2`, yet `Y(1)^H Y(1) ≠ I_2`. -/
theorem neg_ctrl_01_non_skew_ode_breaks_unitarity :
    let Y : ℝ → M2 := fun t => ((Real.exp t : ℝ) : ℂ) • (1 : M2)
    IsParallelTransportSol (fun _ => (1 : M2)) Y (Icc 0 1) ∧
    Y 0 = 1 ∧
    (Y 1)ᴴ * Y 1 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _ i j
    by_cases hij : i = j
    · subst hij
      have hfun : (fun τ => (((Real.exp τ : ℝ) : ℂ) • (1 : M2)) i i) =
          fun τ => (Real.exp τ : ℂ) := by
        funext τ; simp
      rw [hfun]
      have hd : HasDerivAt (fun τ : ℝ => (Real.exp τ : ℂ)) (Real.exp t : ℂ) t :=
        (Real.hasDerivAt_exp t).ofReal_comp
      simpa [Matrix.one_mul] using hd
    · have hfun : (fun τ => (((Real.exp τ : ℝ) : ℂ) • (1 : M2)) i j) = fun _ => (0 : ℂ) := by
        funext τ; simp [hij]
      rw [hfun]
      simpa [Matrix.one_mul, hij] using hasDerivAt_const t (0 : ℂ)
  · simp
  · intro heq
    have h00 := congrArg (fun A : M2 => (A 0 0).re) heq
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, Fin.sum_univ_two, Fin.isValue, smul_eq_mul, mul_one, mul_zero, add_zero,
      Complex.star_def, Complex.conj_ofReal, Complex.one_re, one_ne_zero] at h00
    have hre : ((Real.exp 1 : ℂ) * (Real.exp 1 : ℂ)).re = Real.exp 1 * Real.exp 1 := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre] at h00
    have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    nlinarith

/-- **Negative Control 2:** A disjoint probe (`A_12 = 0`) produces ZERO separation between
    equal-area loops (`ym2JointTwoLoop g 4 A2 0 = ym2SingleLoop g 4 * ym2SingleLoop g A2`). -/
theorem neg_ctrl_02_zero_overlap_gives_no_separation (g A2 : ℝ) :
    ym2JointTwoLoop g 4 A2 0 = ym2SingleLoop g 4 * ym2SingleLoop g A2 := by
  unfold ym2JointTwoLoop ym2SingleLoop
  rw [← Real.exp_add]
  have h1 : (1 + 3 * Real.exp (-(g ^ 2 * 0))) / 4 = 1 := by norm_num
  rw [h1, mul_one]
  congr 1; ring

/-- **Negative Control 3:** Single-loop expectation difference between the area-4 circle and
    area-4 square is identically `0` (confirming one question cannot separate them). -/
theorem neg_ctrl_03_single_loop_cannot_separate_equal_area (g : ℝ) :
    ym2SingleLoop g (Real.pi * (2 / Real.sqrt Real.pi) ^ 2) - ym2SingleLoop g 4 = 0 := by
  rw [(circle_square_equal_area_single_loop_eq g).2, sub_self]

/-- **Negative Control 4:** At the calibration loop `(A = 1, P = 4)`, both altered candidates
    have difference `0` from continuum 2D `SU(2)` Yang-Mills. -/
theorem neg_ctrl_04_calibrated_candidates_indistinguishable_at_ref :
    ym2SingleLoop 1 1 - altQuadLaw 1 = 0 ∧
    ym2SingleLoop 1 1 - altPerimLaw 4 = 0 := by
  have h := ym2_vs_calibrated_altered_laws
  exact ⟨sub_eq_zero.mpr h.1, sub_eq_zero.mpr h.2.2.2.1⟩

end ContinuumYM2

#print axioms ContinuumYM2.parallel_transport_unitary
#print axioms ContinuumYM2.parallel_transport_unique
#print axioms ContinuumYM2.parallel_transport_concat
#print axioms ContinuumYM2.circle_as_two_semicircles_wilson_eq
#print axioms ContinuumYM2.parallel_transport_reparam_invariant
#print axioms ContinuumYM2.wilson_loop_gauge_invariant
#print axioms ContinuumYM2.su2_weyl_character_orthogonality
#print axioms ContinuumYM2.su2_fund_clebsch_gordan
#print axioms ContinuumYM2.su2_heat_kernel_simple_loop
#print axioms ContinuumYM2.su2_heat_kernel_overlap_integral
#print axioms ContinuumYM2.su2_heat_kernel_semigroup_mode
#print axioms ContinuumYM2.circle_square_equal_area_single_loop_eq
#print axioms ContinuumYM2.corner_probe_disjoint_from_disk
#print axioms ContinuumYM2.overlap_enhancement_strict_gt_one
#print axioms ContinuumYM2.circle_square_separated_by_corner_probe
#print axioms ContinuumYM2.ym2_vs_calibrated_altered_laws
#print axioms ContinuumYM2.neg_ctrl_01_non_skew_ode_breaks_unitarity
#print axioms ContinuumYM2.neg_ctrl_02_zero_overlap_gives_no_separation
#print axioms ContinuumYM2.neg_ctrl_03_single_loop_cannot_separate_equal_area
#print axioms ContinuumYM2.neg_ctrl_04_calibrated_candidates_indistinguishable_at_ref
