-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Mathlib

/-!
# A finite-size (Knabe-type) spectral-gap criterion for sums of projections

Operator-level bridge candidate (PRINCIPIA Phase 4).

Motivation.  For a lattice Gibbs measure `μ` (in particular the Wilson measure on any finite
lattice), the single-link heat-bath conditional expectations `E_ℓ` are orthogonal projections on
`L²(μ)`.  With `P_ℓ = 1 - E_ℓ` the heat-bath generator `H = Σ_ℓ P_ℓ` is a *frustration-free* sum
of projections: `H ≥ 0`, `ker H` = constants.  `E_ℓ` and `E_ℓ'` commute unless `ℓ, ℓ'` share a
plaquette.  A spectral gap of `H` uniform in the volume is a uniform Poincaré inequality, which
yields exponential clustering and hence a transfer-operator gap on the FULL slice Hilbert space
(via `DenseDecayBridge`).  This file proves the abstract finite-size criteria, which reduce the
volume-uniform gap to a gap computation on ONE finite block:

* `pair_criterion`  : if every pair satisfies `2⟪P_i x, P_j x⟫ ≥ -c_ij (‖P_i x‖² + ‖P_j x‖²)`
                      (equivalently the two-term generator `P_i + P_j` has gap `≥ 1 - c_ij`)
                      and `Σ_j c_ij ≤ κ`, then `‖H x‖² ≥ (1 - κ) ⟪x, H x⟫`.
                      This is an `L²` Dobrushin condition; it allows infinite-range couplings.
* `block_criterion` : if blocks `B_α` each have local gap `γ`, every index lies in exactly `m`
                      blocks, and every pair `i ≠ j` satisfies
                      `n_ij ⟪P_i x, P_j x⟫ ≤ m₂ ⟪P_i x, P_j x⟫` (`n_ij` = number of blocks
                      containing both), then `m₂ ‖H x‖² ≥ (m₂ - m + γ m) ⟪x, H x⟫`, i.e. gap
                      `≥ 1 - (m/m₂)(1 - γ)` (`gap_of_block_criterion`).  The pair hypothesis
                      means: EXACTLY `m₂` blocks for pairs whose inner product can have either
                      sign (non-commuting projections), AT MOST `m₂` for pairs whose inner
                      product is nonnegative (commuting projections).  That commuting
                      projections give a nonnegative inner product is not formalized here.
                      For a chain with blocks of `n` consecutive sites this is Knabe's threshold
                      `γ_n > 1/n`.
* `gap_on_range`    : `‖H y‖² ≥ g ⟪y, H y⟫` for all `y` (with `H` symmetric, `H ≥ 0`) implies
                      `⟪x, H x⟫ ≥ g ‖x‖²` for every `x` in the range of `H`.
* `neg_ctrl_kappa_one_no_gap`, `pair_bound_attained` : at `κ = 1` no positive gap follows, and
                      the bound `1 - κ` is attained in the equality case.

These are theorems about abstract families of vectors/operators in a real inner product space.
Their application to the `SU(3)` Wilson measure requires verifying the local hypothesis
(a finite-volume, worst-boundary-condition computation); that verification is NOT done here.
-/

set_option autoImplicit false

open Finset

namespace Principia.KnabeGibbsBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Vector-level inequalities -/

omit [DecidableEq ι] in
/-- `‖Σ p_i‖² = Σ_i Σ_j ⟪p_i, p_j⟫`. -/
theorem norm_sq_sum (p : ι → E) :
    ‖∑ i, p i‖ ^ 2 = ∑ i, ∑ j, inner ℝ (p i) (p j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  exact Finset.sum_congr rfl (fun i _ => inner_sum _ _ _)

/-- **Pair criterion (`L²` Dobrushin / Knabe-2), vector form.**
Let `p_i` be vectors with pairwise angle control
`2⟪p_i, p_j⟫ ≥ -c_ij (‖p_i‖² + ‖p_j‖²)` for `i ≠ j`, with `c` symmetric, zero on the diagonal,
and row sums `≤ κ`.  Then `‖Σ p_i‖² ≥ (1 - κ) Σ ‖p_i‖²`. -/
theorem pair_criterion_vec (p : ι → E) (c : ι → ι → ℝ) (κ : ℝ)
    (hsymm : ∀ i j, c i j = c j i) (hdiag : ∀ i, c i i = 0)
    (hrow : ∀ i, ∑ j, c i j ≤ κ)
    (hpair : ∀ i j, i ≠ j → -(c i j) * (‖p i‖ ^ 2 + ‖p j‖ ^ 2) ≤ 2 * inner ℝ (p i) (p j)) :
    (1 - κ) * ∑ i, ‖p i‖ ^ 2 ≤ ‖∑ i, p i‖ ^ 2 := by
  rw [norm_sq_sum]
  -- termwise lower bound valid for all (i, j), including the diagonal
  have hterm : ∀ i j, (if i = j then ‖p i‖ ^ 2 else 0) - c i j / 2 * (‖p i‖ ^ 2 + ‖p j‖ ^ 2)
      ≤ inner ℝ (p i) (p j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, hdiag, real_inner_self_eq_norm_sq]
      simp
    · rw [if_neg hij]
      have := hpair i j hij
      linarith
  have hsum : ∑ i, ∑ j, ((if i = j then ‖p i‖ ^ 2 else 0) - c i j / 2 * (‖p i‖ ^ 2 + ‖p j‖ ^ 2))
      ≤ ∑ i, ∑ j, inner ℝ (p i) (p j) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
  refine le_trans ?_ hsum
  -- evaluate the left-hand double sum
  have hA : ∑ i, ∑ j, (if i = j then ‖p i‖ ^ 2 else 0) = ∑ i, ‖p i‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp
  have hB : ∑ i, ∑ j, c i j / 2 * ‖p i‖ ^ 2 = ∑ i, (∑ j, c i j) / 2 * ‖p i‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_div, Finset.sum_mul]
  have hC : ∑ i, ∑ j, c i j / 2 * ‖p j‖ ^ 2 = ∑ i, (∑ j, c i j) / 2 * ‖p i‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by rw [hsymm i j])
  have hsplit : ∑ i, ∑ j, ((if i = j then ‖p i‖ ^ 2 else 0) - c i j / 2 * (‖p i‖ ^ 2 + ‖p j‖ ^ 2))
      = ∑ i, ‖p i‖ ^ 2 - 2 * ∑ i, (∑ j, c i j) / 2 * ‖p i‖ ^ 2 := by
    have : ∀ i j, ((if i = j then ‖p i‖ ^ 2 else 0) - c i j / 2 * (‖p i‖ ^ 2 + ‖p j‖ ^ 2))
        = (if i = j then ‖p i‖ ^ 2 else 0) - c i j / 2 * ‖p i‖ ^ 2 - c i j / 2 * ‖p j‖ ^ 2 := by
      intro i j; ring
    simp_rw [this, Finset.sum_sub_distrib]
    rw [hA, hB, hC]; ring
  rw [hsplit]
  have hk : ∑ i, (∑ j, c i j) / 2 * ‖p i‖ ^ 2 ≤ ∑ i, κ / 2 * ‖p i‖ ^ 2 :=
    Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hrow i) (by norm_num)) (sq_nonneg _))
  have hk' : ∑ i, κ / 2 * ‖p i‖ ^ 2 = κ / 2 * ∑ i, ‖p i‖ ^ 2 := by rw [Finset.mul_sum]
  nlinarith [hk, hk']

/-- **Block criterion (Knabe-`n`), vector form.**
Blocks `B α ⊆ ι`.  Suppose
* local gap: `γ Σ_{i ∈ B α} ‖p_i‖² ≤ ‖Σ_{i ∈ B α} p_i‖²` for every block;
* every index lies in exactly `m` blocks;
* every ordered pair `i ≠ j` lies in at most `m₂` blocks, and either in exactly `m₂` blocks or
  `⟪p_i, p_j⟫ ≥ 0` (the "commuting pair" case).
Then `m₂ ‖Σ p_i‖² ≥ (m₂ - m + γ m) Σ ‖p_i‖²`. -/
theorem block_criterion_vec {α : Type*} [Fintype α] (p : ι → E) (B : α → Finset ι)
    (γ : ℝ) (m m₂ : ℕ)
    (hlocal : ∀ a, γ * ∑ i ∈ B a, ‖p i‖ ^ 2 ≤ ‖∑ i ∈ B a, p i‖ ^ 2)
    (hm : ∀ i, (univ.filter (fun a => i ∈ B a)).card = m)
    (hpairs : ∀ i j, i ≠ j →
      ((univ.filter (fun a => i ∈ B a ∧ j ∈ B a)).card : ℝ) * inner ℝ (p i) (p j)
        ≤ (m₂ : ℝ) * inner ℝ (p i) (p j)) :
    ((m₂ : ℝ) - m + γ * m) * ∑ i, ‖p i‖ ^ 2 ≤ (m₂ : ℝ) * ‖∑ i, p i‖ ^ 2 := by
  classical
  set n : ι → ι → ℕ := fun i j => (univ.filter (fun a => i ∈ B a ∧ j ∈ B a)).card with hn
  -- Σ_a ‖Σ_{i∈B a} p_i‖² = Σ_i Σ_j n i j ⟪p_i, p_j⟫
  have hblock : ∑ a, ‖∑ i ∈ B a, p i‖ ^ 2 = ∑ i, ∑ j, (n i j : ℝ) * inner ℝ (p i) (p j) := by
    have h1 : ∀ a, ‖∑ i ∈ B a, p i‖ ^ 2
        = ∑ i, ∑ j, (if i ∈ B a ∧ j ∈ B a then inner ℝ (p i) (p j) else 0) := by
      intro a
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ B a)]
      have hz : ∑ i ∈ univ.filter (fun i => ¬ i ∈ B a),
          ∑ j, (if i ∈ B a ∧ j ∈ B a then inner ℝ (p i) (p j) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j _ => ?_))
        have : ¬ i ∈ B a := (Finset.mem_filter.mp hi).2
        simp [this]
      rw [hz, add_zero]
      have hfil : univ.filter (fun i => i ∈ B a) = B a := by ext i; simp
      rw [hfil]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [inner_sum]
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => j ∈ B a)]
      have hz2 : ∑ j ∈ univ.filter (fun j => ¬ j ∈ B a),
          (if i ∈ B a ∧ j ∈ B a then inner ℝ (p i) (p j) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have : ¬ j ∈ B a := (Finset.mem_filter.mp hj).2
        simp [this]
      rw [hz2, add_zero]
      have hfil2 : univ.filter (fun j => j ∈ B a) = B a := by ext j; simp
      rw [hfil2]
      exact Finset.sum_congr rfl (fun j hj => by simp [hi, hj])
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hn]
    simp only [Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _ => by split_ifs <;> simp)
  -- Σ_a Σ_{i∈B a} ‖p_i‖² = m Σ_i ‖p_i‖²
  have hcount : ∑ a, ∑ i ∈ B a, ‖p i‖ ^ 2 = (m : ℝ) * ∑ i, ‖p i‖ ^ 2 := by
    have h1 : ∀ a, ∑ i ∈ B a, ‖p i‖ ^ 2 = ∑ i, (if i ∈ B a then ‖p i‖ ^ 2 else 0) := by
      intro a; rw [Finset.sum_ite_mem]; simp
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hm i, Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _ => by split_ifs <;> simp)
  have hnii : ∀ i, n i i = m := by
    intro i; rw [hn]; simp only [and_self]; exact hm i
  -- termwise: n i j ⟪p_i,p_j⟫ ≤ m₂ ⟪p_i,p_j⟫ + [i=j] (m - m₂) ‖p_i‖²
  have hterm : ∀ i j, (n i j : ℝ) * inner ℝ (p i) (p j)
      ≤ (m₂ : ℝ) * inner ℝ (p i) (p j) + (if i = j then ((m : ℝ) - m₂) * ‖p i‖ ^ 2 else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, hnii, real_inner_self_eq_norm_sq]
      ring_nf
      exact le_refl _
    · rw [if_neg hij, add_zero]
      exact hpairs i j hij
  have hsum : ∑ i, ∑ j, (n i j : ℝ) * inner ℝ (p i) (p j)
      ≤ ∑ i, ∑ j, ((m₂ : ℝ) * inner ℝ (p i) (p j)
          + (if i = j then ((m : ℝ) - m₂) * ‖p i‖ ^ 2 else 0)) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
  have hrhs : ∑ i, ∑ j, ((m₂ : ℝ) * inner ℝ (p i) (p j)
        + (if i = j then ((m : ℝ) - m₂) * ‖p i‖ ^ 2 else 0))
      = (m₂ : ℝ) * ‖∑ i, p i‖ ^ 2 + ((m : ℝ) - m₂) * ∑ i, ‖p i‖ ^ 2 := by
    simp_rw [Finset.sum_add_distrib]
    rw [norm_sq_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
    · exact Finset.sum_congr rfl (fun i _ => by simp)
  have hloc : γ * ((m : ℝ) * ∑ i, ‖p i‖ ^ 2) ≤ ∑ a, ‖∑ i ∈ B a, p i‖ ^ 2 := by
    rw [← hcount, Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => hlocal a)
  rw [hblock] at hloc
  rw [hrhs] at hsum
  nlinarith [hloc, hsum]

/-! ## Operator-level consequences -/

/-- A symmetric idempotent (orthogonal projection), stated on inner products. -/
structure IsProj (P : E →L[ℝ] E) : Prop where
  symm : ∀ x y : E, inner ℝ (P x) y = inner ℝ x (P y)
  idem : ∀ x : E, P (P x) = P x

theorem IsProj.inner_self {P : E →L[ℝ] E} (hP : IsProj P) (x : E) :
    inner ℝ x (P x) = ‖P x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hP.symm, hP.idem]

omit [DecidableEq ι] in
/-- The quadratic form of `H = Σ P_i` is `Σ ‖P_i x‖²`. -/
theorem inner_sum_proj (P : ι → E →L[ℝ] E) (hP : ∀ i, IsProj (P i)) (x : E) :
    inner ℝ x (∑ i, P i x) = ∑ i, ‖P i x‖ ^ 2 := by
  rw [inner_sum]
  exact Finset.sum_congr rfl (fun i _ => (hP i).inner_self x)

/-- **Pair criterion, operator form.**  `‖H x‖² ≥ (1 - κ) ⟪x, H x⟫` for `H = Σ P_i`. -/
theorem pair_criterion (P : ι → E →L[ℝ] E) (hP : ∀ i, IsProj (P i)) (c : ι → ι → ℝ) (κ : ℝ)
    (hsymm : ∀ i j, c i j = c j i) (hdiag : ∀ i, c i i = 0) (hrow : ∀ i, ∑ j, c i j ≤ κ)
    (hpair : ∀ x i j, i ≠ j →
      -(c i j) * (‖P i x‖ ^ 2 + ‖P j x‖ ^ 2) ≤ 2 * inner ℝ (P i x) (P j x)) (x : E) :
    (1 - κ) * inner ℝ x (∑ i, P i x) ≤ ‖∑ i, P i x‖ ^ 2 := by
  rw [inner_sum_proj P hP x]
  exact pair_criterion_vec (fun i => P i x) c κ hsymm hdiag hrow (hpair x)

/-- Cauchy–Schwarz for a positive symmetric form, in the shape needed below:
`‖H y‖⁴ ≤ ⟪y, H y⟫ · ⟪H y, H (H y)⟫`. -/
theorem form_cauchy_schwarz (H : E →L[ℝ] E) (hsymm : ∀ x y : E, inner ℝ (H x) y = inner ℝ x (H y))
    (hpos : ∀ x : E, 0 ≤ inner ℝ x (H x)) (y : E) :
    (‖H y‖ ^ 2) ^ 2 ≤ inner ℝ y (H y) * inner ℝ (H y) (H (H y)) := by
  have hquad : ∀ t : ℝ, 0 ≤ inner ℝ (H y) (H (H y)) * (t * t) + 2 * ‖H y‖ ^ 2 * t + inner ℝ y (H y) := by
    intro t
    have h := hpos (y + t • H y)
    have e1 : inner ℝ y (H (H y)) = ‖H y‖ ^ 2 := by
      rw [← hsymm, real_inner_self_eq_norm_sq]
    have e2 : inner ℝ (H y) (H y) = ‖H y‖ ^ 2 := real_inner_self_eq_norm_sq _
    have expand : inner ℝ (y + t • H y) (H (y + t • H y))
        = inner ℝ (H y) (H (H y)) * (t * t) + 2 * ‖H y‖ ^ 2 * t + inner ℝ y (H y) := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, e1, e2]
      simp only [conj_trivial]
      ring
    rwa [expand] at h
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith [hd]

/-- **Gap on the range.**  If `H` is symmetric, `H ≥ 0`, and `g ⟪y, H y⟫ ≤ ‖H y‖²` for all `y`
(i.e. `H² ≥ g H`), then `g ‖x‖² ≤ ⟪x, H x⟫` for every `x = H y` in the range of `H`:
the spectrum of `H` on the complement of its kernel lies in `[g, ∞)`. -/
theorem gap_on_range (H : E →L[ℝ] E) (hsymm : ∀ x y : E, inner ℝ (H x) y = inner ℝ x (H y))
    (hpos : ∀ x : E, 0 ≤ inner ℝ x (H x)) {g : ℝ}
    (hsq : ∀ y : E, g * inner ℝ y (H y) ≤ ‖H y‖ ^ 2) (y : E) :
    g * ‖H y‖ ^ 2 ≤ inner ℝ (H y) (H (H y)) := by
  have hcs := form_cauchy_schwarz H hsymm hpos y
  have ha : 0 ≤ inner ℝ (H y) (H (H y)) := hpos (H y)
  have hn : 0 ≤ ‖H y‖ ^ 2 := sq_nonneg _
  rcases eq_or_lt_of_le hn with h0 | hpos'
  · rw [← h0, mul_zero]; exact ha
  · by_cases hg : g ≤ 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hg hn) ha
    · rw [not_le] at hg
      have h1 := hsq y
      -- (‖Hy‖²)² ≤ ⟪y,Hy⟫ a ≤ (‖Hy‖²/g) a
      have h2 : g * (‖H y‖ ^ 2) ^ 2 ≤ ‖H y‖ ^ 2 * inner ℝ (H y) (H (H y)) := by
        calc g * (‖H y‖ ^ 2) ^ 2 ≤ g * (inner ℝ y (H y) * inner ℝ (H y) (H (H y))) :=
              mul_le_mul_of_nonneg_left hcs hg.le
          _ = (g * inner ℝ y (H y)) * inner ℝ (H y) (H (H y)) := by ring
          _ ≤ ‖H y‖ ^ 2 * inner ℝ (H y) (H (H y)) := mul_le_mul_of_nonneg_right h1 ha
      have h3 : ‖H y‖ ^ 2 * (g * ‖H y‖ ^ 2) ≤ ‖H y‖ ^ 2 * inner ℝ (H y) (H (H y)) := by
        calc ‖H y‖ ^ 2 * (g * ‖H y‖ ^ 2) = g * (‖H y‖ ^ 2) ^ 2 := by ring
          _ ≤ _ := h2
      exact le_of_mul_le_mul_left h3 hpos'

/-- **Finite-size gap theorem (pair form).**  Under the pair hypothesis with `Σ_j c_ij ≤ κ`,
the frustration-free generator `H = Σ_i P_i` has spectral gap `≥ 1 - κ` above its kernel:
`(1 - κ) ‖H y‖² ≤ ⟪H y, H (H y)⟫` for all `y`. -/
theorem gap_of_pair_criterion (P : ι → E →L[ℝ] E) (hP : ∀ i, IsProj (P i)) (c : ι → ι → ℝ)
    (κ : ℝ) (hsymm : ∀ i j, c i j = c j i) (hdiag : ∀ i, c i i = 0) (hrow : ∀ i, ∑ j, c i j ≤ κ)
    (hpair : ∀ x i j, i ≠ j →
      -(c i j) * (‖P i x‖ ^ 2 + ‖P j x‖ ^ 2) ≤ 2 * inner ℝ (P i x) (P j x)) (y : E) :
    (1 - κ) * ‖(∑ i, P i) y‖ ^ 2 ≤ inner ℝ ((∑ i, P i) y) ((∑ i, P i) ((∑ i, P i) y)) := by
  have happ : ∀ x : E, (∑ i, P i) x = ∑ i, P i x := fun x => by
    simp
  refine gap_on_range (∑ i, P i) ?_ ?_ ?_ y
  · intro x z
    rw [happ, happ, sum_inner, inner_sum]
    exact Finset.sum_congr rfl (fun i _ => (hP i).symm x z)
  · intro x
    rw [happ, inner_sum_proj P hP x]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  · intro x
    rw [happ]
    exact pair_criterion P hP c κ hsymm hdiag hrow hpair x

/-- **Block criterion, operator form.**  `m₂ ‖H x‖² ≥ (m₂ - m + γ m) ⟪x, H x⟫` for `H = Σ P_i`,
given a local gap `γ` on every block, every index in exactly `m` blocks, and the pair-count
hypothesis `n_ij ⟪P_i x, P_j x⟫ ≤ m₂ ⟪P_i x, P_j x⟫`. -/
theorem block_criterion {α : Type*} [Fintype α] (P : ι → E →L[ℝ] E) (hP : ∀ i, IsProj (P i))
    (B : α → Finset ι) (γ : ℝ) (m m₂ : ℕ)
    (hlocal : ∀ x a, γ * ∑ i ∈ B a, ‖P i x‖ ^ 2 ≤ ‖∑ i ∈ B a, P i x‖ ^ 2)
    (hm : ∀ i, (univ.filter (fun a => i ∈ B a)).card = m)
    (hpairs : ∀ x i j, i ≠ j →
      ((univ.filter (fun a => i ∈ B a ∧ j ∈ B a)).card : ℝ) * inner ℝ (P i x) (P j x)
        ≤ (m₂ : ℝ) * inner ℝ (P i x) (P j x)) (x : E) :
    ((m₂ : ℝ) - m + γ * m) * inner ℝ x (∑ i, P i x) ≤ (m₂ : ℝ) * ‖∑ i, P i x‖ ^ 2 := by
  rw [inner_sum_proj P hP x]
  exact block_criterion_vec (fun i => P i x) B γ m m₂ (hlocal x) hm (hpairs x)

/-- **Spectral gap from the block criterion.**  With `m₂ > 0`, on the range of `H = Σ P_i`:
`⟪H y, H (H y)⟫ ≥ ((m₂ - m + γ m)/m₂) ‖H y‖²`, i.e. gap `≥ 1 - (m/m₂)(1 - γ)`. -/
theorem gap_of_block_criterion {α : Type*} [Fintype α] (P : ι → E →L[ℝ] E)
    (hP : ∀ i, IsProj (P i)) (B : α → Finset ι) (γ : ℝ) (m m₂ : ℕ) (hm₂ : 0 < m₂)
    (hlocal : ∀ x a, γ * ∑ i ∈ B a, ‖P i x‖ ^ 2 ≤ ‖∑ i ∈ B a, P i x‖ ^ 2)
    (hm : ∀ i, (univ.filter (fun a => i ∈ B a)).card = m)
    (hpairs : ∀ x i j, i ≠ j →
      ((univ.filter (fun a => i ∈ B a ∧ j ∈ B a)).card : ℝ) * inner ℝ (P i x) (P j x)
        ≤ (m₂ : ℝ) * inner ℝ (P i x) (P j x)) (y : E) :
    (((m₂ : ℝ) - m + γ * m) / m₂) * ‖(∑ i, P i) y‖ ^ 2
      ≤ inner ℝ ((∑ i, P i) y) ((∑ i, P i) ((∑ i, P i) y)) := by
  have happ : ∀ x : E, (∑ i, P i) x = ∑ i, P i x := fun x => by
    simp
  have hm₂' : (0 : ℝ) < m₂ := by exact_mod_cast hm₂
  refine gap_on_range (∑ i, P i) ?_ ?_ ?_ y
  · intro x z
    rw [happ, happ, sum_inner, inner_sum]
    exact Finset.sum_congr rfl (fun i _ => (hP i).symm x z)
  · intro x
    rw [happ, inner_sum_proj P hP x]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  · intro x
    rw [happ]
    have h := block_criterion P hP B γ m m₂ hlocal hm hpairs x
    rw [div_mul_eq_mul_div, div_le_iff₀ hm₂']
    linarith

/-! ## Negative controls: sharpness -/

/-- **Negative control (κ = 1 admits zero gap).**  In `ℝ`, `p₁ = 1`, `p₂ = -1` satisfy the pair
hypothesis with `c₁₂ = 1` (row sum `κ = 1`), yet `‖p₁ + p₂‖² = 0 < Σ‖p_i‖² = 2`.  So no positive
gap can be concluded at `κ = 1`: the condition `κ < 1` cannot be relaxed. -/
theorem neg_ctrl_kappa_one_no_gap :
    let p : Fin 2 → ℝ := ![1, -1]
    (-(1 : ℝ) * (‖p 0‖ ^ 2 + ‖p 1‖ ^ 2) ≤ 2 * inner ℝ (p 0) (p 1)) ∧
    ‖∑ i, p i‖ ^ 2 = 0 ∧ ∑ i, ‖p i‖ ^ 2 = 2 := by
  intro p
  refine ⟨?_, ?_, ?_⟩
  · simp [p]; norm_num
  · simp [p, Fin.sum_univ_two]
  · simp [p, Fin.sum_univ_two]; norm_num

/-- **Equality case of the pair bound.**  If two vectors of equal norm meet the pair hypothesis
with equality at constant `c` (i.e. `⟪p, q⟫ = -c ‖p‖²`: they sit at angle `arccos(-c)`), then the
conclusion of the pair criterion holds with EQUALITY at `κ = c`:
`‖p + q‖² = (1 - c)(‖p‖² + ‖q‖²)`.  So for such a pair the gap bound `1 - κ` cannot be improved.
(`c = 1` is the configuration of `neg_ctrl_kappa_one_no_gap`.) -/
theorem pair_bound_attained (p q : E) (c : ℝ) (hn : ‖p‖ = ‖q‖)
    (hpq : inner ℝ p q = -c * ‖p‖ ^ 2) :
    (-c * (‖p‖ ^ 2 + ‖q‖ ^ 2) = 2 * inner ℝ p q) ∧
      ‖p + q‖ ^ 2 = (1 - c) * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
  constructor
  · rw [hpq, ← hn]; ring
  · rw [norm_add_sq_real, hpq, ← hn]; ring

end Principia.KnabeGibbsBridge

#print axioms Principia.KnabeGibbsBridge.pair_criterion_vec
#print axioms Principia.KnabeGibbsBridge.block_criterion_vec
#print axioms Principia.KnabeGibbsBridge.pair_criterion
#print axioms Principia.KnabeGibbsBridge.form_cauchy_schwarz
#print axioms Principia.KnabeGibbsBridge.gap_on_range
#print axioms Principia.KnabeGibbsBridge.gap_of_pair_criterion
#print axioms Principia.KnabeGibbsBridge.neg_ctrl_kappa_one_no_gap
#print axioms Principia.KnabeGibbsBridge.block_criterion
#print axioms Principia.KnabeGibbsBridge.gap_of_block_criterion
#print axioms Principia.KnabeGibbsBridge.pair_bound_attained
