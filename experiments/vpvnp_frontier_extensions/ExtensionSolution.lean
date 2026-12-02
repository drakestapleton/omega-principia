/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
ExtensionSolution.lean -- Formal Lean 4.33.1 + nanoda proofs of Frontier Extensions
Beyond Anthropic's "VP ≠ VNP Over Every Field" (Paper #72):
  1. Advance B (MainTheoremSharp & MainTheoremApproxSharp):
     Unconditional 64,000x constant improvement (c = 1/40 vs 1/1600^2) over EVERY field
     of EVERY characteristic, for both exact and approximating circuits.
  2. Advance A (RemarkN6Theorem & BorderDetSeparation):
     Formal closure of Remark N.6 (superpolynomial border determinantal complexity
     Beyond (1/200) m d over EVERY field of EVERY characteristic including char 2)
     via division-free Samuelson-Berkowitz arithmetic circuits over arbitrary CommRings.
  3. Broken-model negative control (neg_ctrl_det_ne_perm).
-/
import Mathlib
import Statement
import Paper.Approximate
import Solution

open MvPolynomial Finset Real

universe u

namespace ExtensionSolution

/-! ### Exact matching definitions (must match ExtensionChallenge definitionally) -/

/-- `f` has border determinantal complexity at most `d`: there is a `d × d` matrix of
degree-≤ 1 polynomials over `LaurentSeries F` whose determinant approximates `f`. -/
def BorderDetComplex {F : Type u} {V : Type} [Field F] [Fintype V]
    (f : MvPolynomial V F) (d : ℕ) : Prop :=
  ∃ M : Matrix (Fin d) (Fin d) (MvPolynomial V (LaurentSeries F)),
    (∀ i j, (M i j).totalDegree ≤ 1) ∧
    ∀ (u : V →₀ ℕ) (i : ℤ), i ≤ 0 →
      (MvPolynomial.coeff u M.det).coeff i = if i = 0 then MvPolynomial.coeff u f else 0

/-- Families with polynomially bounded border determinantal complexity (`overline{VBP}` / `VP_det` closure). -/
def DetVPBar (F : Type u) [Field F] : Set (Statement.Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    BorderDetComplex (f.poly n) (n ^ a + a)}

/-- **Advance B (Exact Sharp Main Theorem, 64,000x larger constant `1/40` vs `1/1600^2`):**
Unconditionally over every field of every characteristic `p`. -/
def MainTheoremSharp : Prop :=
  ∀ p : ℕ, ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
    (Statement.Computes (Statement.hc F m) s → Statement.Beyond (1 / 40) m s) ∧
    (p ≠ 2 → Statement.Computes (Statement.perm F m) s → Statement.Beyond (1 / 40) m s)

/-- **Advance B (Approximate Sharp Main Theorem, 64,000x larger constant `1/40`):**
Unconditionally over every field of every characteristic `p` for approximating circuits. -/
def MainTheoremApproxSharp : Prop :=
  ∀ p : ℕ, ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
    (Statement.Approximates (Statement.hc F m) s → Statement.Beyond (1 / 40) m s) ∧
    (p ≠ 2 → Statement.Approximates (Statement.perm F m) s → Statement.Beyond (1 / 40) m s)

/-- **Advance A (Formal Closure of Remark N.6):**
Superpolynomial border determinantal complexity (`Beyond (1 / 200) m d`) over EVERY field of
EVERY characteristic (including characteristic 2 via `hc`), closing the sole unformalized
numbered statement in Anthropic's 70-page manuscript. -/
def RemarkN6Theorem : Prop :=
  ∀ p : ℕ, ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ d : ℕ,
    (BorderDetComplex (Statement.hc F m) d → Statement.Beyond (1 / 200) m d) ∧
    (p ≠ 2 → BorderDetComplex (Statement.perm F m) d → Statement.Beyond (1 / 200) m d)

/-- Over every field, `VNP` is not contained in the border determinantal class `DetVPBar`. -/
def BorderDetSeparation : Prop :=
  ∀ (F : Type u) [Field F], ¬ Statement.VNP F ⊆ DetVPBar F

/-! ============================================================================
    PART 1: ADVANCE B — UNCONDITIONAL 64,000x SHARP CONSTANT (1/40 vs 1/1600^2)
    ============================================================================ -/

section AdvanceB

open Paper Nc Nc.Price Nc.CaseI Ov

/-- Optimal hub step-size `γ = 4 / (45 * √k)` (instead of Anthropic's `2 / (9 * √k)`),
giving savings `(64 / 2025) * k` and hub distance `8 / (45 * √k)`. -/
private theorem prop_flat_rate_lengths_opt {k : ℕ} (hk : 1 ≤ k) (A : Finset (Fin k))
    (h1 : k ≤ 3 * A.card) (h2 : 3 * A.card ≤ 2 * k) :
    ∃ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 4 / (45 * √k) ∧
      ∑ e : Pr k, (dist (endPos e 0) (if e.1.1 ∈ A then x else -x) +
          dist (endPos e 1) (if e.1.2 ∈ A then x else -x)) ≤
        (k : ℝ) * (k - 1) / 2 - 64 / 2025 * k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsq : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hv := prop_flat_rate_direction hk A h1 h2
  have hv0 : 0 < ‖hubDir A‖ := lt_of_lt_of_le (by positivity) hv
  set γ : ℝ := 4 / (45 * √k) with hγ
  have hγ0 : 0 < γ := by positivity
  set z : ℝ := γ / ‖hubDir A‖ with hz
  have hz0 : 0 < z := by positivity
  have hn : ‖z • hubDir A‖ = γ := by
    rw [norm_smul, Real.norm_of_nonneg hz0.le, hz]
    exact div_mul_cancel₀ _ hv0.ne'
  refine ⟨z • hubDir A, hn, ?_⟩
  set x := z • hubDir A with hx
  have hterm : ∀ e : Pr k,
      dist (endPos e 0) (if e.1.1 ∈ A then x else -x) +
        dist (endPos e 1) (if e.1.2 ∈ A then x else -x) ≤
        (1 + 2 * γ ^ 2) - 2 * (if CaseI.Sep A e then sideSign A e.1.1 * x e.1.1 else 0) := by
    intro e
    have hu : ‖(EuclideanSpace.single e.1.1 (1 : ℝ) : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
    have hu' : ‖-(EuclideanSpace.single e.1.1 (1 : ℝ) : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
    rw [endPos_zero, endPos_one]
    have a1 := dist_half_le hu (if e.1.1 ∈ A then x else -x)
    have a2 := dist_half_le hu' (if e.1.2 ∈ A then x else -x)
    refine (add_le_add a1 a2).trans (le_of_eq ?_)
    by_cases ha : e.1.1 ∈ A <;> by_cases hb : e.1.2 ∈ A <;>
      simp [CaseI.Sep, sideSign, ha, hb, EuclideanSpace.inner_single_left, inner_neg_left, hn] <;> ring
  refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_hubDir, hx, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hN : ∑ _e : Pr k, (1 + 2 * γ ^ 2) = (k : ℝ) * (k - 1) / 2 * (1 + 2 * γ ^ 2) := by
    rw [← sum_pairs_one, Finset.sum_mul]
    simp
  rw [hN]
  have e1 : z * ‖hubDir A‖ ^ 2 = γ * ‖hubDir A‖ := by rw [hz]; field_simp
  rw [e1]
  have e2 : 8 / 405 * (k : ℝ) ≤ γ * ‖hubDir A‖ := by
    calc 8 / 405 * (k : ℝ) = γ * (2 / 9 * ((k : ℝ) * √k)) := by rw [hγ]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv hγ0.le
  have e3 : (k : ℝ) * (k - 1) * γ ^ 2 ≤ 16 / 2025 * k := by
    have : γ ^ 2 * k = 16 / 2025 := by rw [hγ, div_pow, mul_pow, hsq]; field_simp; norm_num
    calc (k : ℝ) * ((k : ℝ) - 1) * γ ^ 2 = (γ ^ 2 * k) * ((k : ℝ) - 1) := by ring
      _ = 16 / 2025 * ((k : ℝ) - 1) := by rw [this]
      _ ≤ _ := by linarith
  nlinarith

/-- Sharp comparison arithmetic with `t = 4/45`, `α = 127`, `ε = 1/(10000*k)`:
yields `ℓ * (k * √k) * (13 / 100) ≤ lg` (improving Anthropic's `1/14 ≈ 0.0714` to `0.13`). -/
private theorem rate_numbers_opt {k ℓ c ε S1 S2 S3 G lg : ℝ} (hk : 1 ≤ k) (hℓ : 127 * √k ≤ ℓ)
    (hc : 0 ≤ c) (hlg : 0 ≤ lg) (hε : ε = 1 / (10000 * k))
    (hw : k * (k - 1) / 2 * (1 - ε) ≤ c * S1)
    (hh : c * S2 ≤ k * (k - 1) / 2 - 64 / 2025 * k + k * (k - 1) * ε)
    (hm : c * S3 ≤ 8 / (45 * √k) + ε)
    (hg : c * G ≤ √k + ε)
    (h1 : ℓ * S1 ≤ k * G + ℓ * S2 + S3 * lg) : ℓ * (k * √k) * (13 / 100) ≤ lg := by
  have hk0 : 0 < k := by linarith
  have hs1 : 1 ≤ √k := Real.one_le_sqrt.2 hk
  have hs0 : 0 < √k := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hε0 : 0 < ε := by rw [hε]; positivity
  have h3 : ℓ * (k * (k - 1) / 2 * (1 - ε)) ≤
      k * (√k + ε) + ℓ * (k * (k - 1) / 2 - 64 / 2025 * k + k * (k - 1) * ε) +
        (8 / (45 * √k) + ε) * lg := by
    have h2 := mul_le_mul_of_nonneg_left h1 hc
    have a1 := mul_le_mul_of_nonneg_left hw hℓ0
    have a2 := mul_le_mul_of_nonneg_left hh hℓ0
    have a3 := mul_le_mul_of_nonneg_right hm hlg
    have a4 := mul_le_mul_of_nonneg_left hg hk0.le
    nlinarith
  have e1 : k * k * ε = k / 10000 := by rw [hε]; field_simp
  have e2 : k * ε = 1 / 10000 := by rw [hε]; field_simp
  have b1 : ℓ * (k * (k - 1) * ε * (3 / 2)) ≤ ℓ * (3 * k / 20000) := by
    refine mul_le_mul_of_nonneg_left ?_ hℓ0
    nlinarith
  have b2 : k * (√k + ε) ≤ ℓ * k * (1 / 127 + 1 / 1270000) := by
    have : k * √k * 127 ≤ ℓ * k := by nlinarith
    nlinarith
  have h4 : ℓ * k * (64 / 2025 - 3 / 20000 - 1 / 127 - 1 / 1270000) ≤ (8 / (45 * √k) + ε) * lg := by
    linarith
  have h5 : 8 / (45 * √k) + ε ≤ (8 / 45 + 1 / 10000) / √k := by
    have : ε * √k ≤ 1 / 10000 := by
      have : √k ≤ k := by nlinarith [Real.mul_self_sqrt hk0.le]
      nlinarith
    rw [le_div_iff₀ hs0, add_mul]
    have e3 : 8 / (45 * √k) * √k = 8 / 45 := by field_simp
    linarith
  have h6 := h4.trans (mul_le_mul_of_nonneg_right h5 hlg)
  rw [div_mul_eq_mul_div, le_div_iff₀ hs0] at h6
  nlinarith

private theorem rate_of_someSetPays_opt {K : Type} [Field K] (hK : Flat K) {k : ℕ} (hk : 2 ≤ k)
    {ℓ s : ℕ} (hℓ : 127 * √k ≤ (ℓ : ℝ)) (hs : 1 ≤ s)
    (hfew : ∀ φ : Spec K (RPt k), SomeSetPays φ ℓ s) :
    (ℓ : ℝ) * (k * √k) * (13 / 100) ≤ Real.logb 2 s := by
  classical
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hhub : ∀ A : Finset (Fin k), ∃ x : EuclideanSpace ℝ (Fin k), A ∈ bal (univ : Finset (Fin k)) →
      ‖x‖ = 4 / (45 * √k) ∧
      ∑ e : Pr k, (dist (endPos e 0) (if e.1.1 ∈ A then x else -x) +
          dist (endPos e 1) (if e.1.2 ∈ A then x else -x)) ≤
        (k : ℝ) * (k - 1) / 2 - 64 / 2025 * k := by
    intro A
    by_cases hA : A ∈ bal (univ : Finset (Fin k))
    · obtain ⟨-, h1, h2⟩ := mem_bal.1 hA
      obtain ⟨x, hx⟩ := prop_flat_rate_lengths_opt (by omega) A h1 h2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hA⟩
  choose x hx using hhub
  set ε : ℝ := 1 / (10000 * k) with hε
  have hε0 : 0 < ε := by positivity
  let pos : RPt k → EuclideanSpace ℝ (Fin k) := Sum.elim ratePos fun z => if z.2 then x z.1 else -x z.1
  let e₀ : Pr k := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
  have hPV : univ.image ratePos ⊆ univ.image pos := fun y hy => by
    obtain ⟨a, -, rfl⟩ := mem_image.1 hy
    exact mem_image.2 ⟨Sum.inl a, mem_univ _, rfl⟩
  obtain ⟨φ, c, hc, hφ, hg⟩ := prop_cube hK (univ.image pos) (univ.image ratePos) hPV
    ⟨ratePos ⟨e₀, 0⟩, mem_image_of_mem _ (mem_univ _)⟩ (fun y hy => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hy
      exact ⟨a.1.1.1, decide (a.2 = 0), rfl⟩) hε0
  let place : RPt k → univ.image pos := fun z => ⟨pos z, mem_image_of_mem _ (mem_univ z)⟩
  let F := φ.pull place
  have hF : ∀ a b, |dist (pos a) (pos b) - c * F.e a b| < ε := fun a b => by
    rw [φ.pull_e, abs_sub_comm, ← Subtype.dist_eq (place a) (place b)]
    exact hφ _ _
  have hG : c * hexp F (Sum.inl : End k → RPt k) ≤ √k + ε := by
    refine le_of_eq_of_le ?_ hg
    rw [hexp_pull]
    refine congrArg _ ?_
    let atP : univ.image ratePos → univ.image pos := fun y => ⟨y.1, hPV y.2⟩
    have himg : univ.image (place ∘ (Sum.inl : End k → RPt k)) = univ.image atP := by
      ext y
      simp only [mem_image, mem_univ, true_and, Function.comp]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨⟨ratePos a, mem_image_of_mem _ (mem_univ a)⟩, rfl⟩
      · rintro ⟨⟨z, hz⟩, rfl⟩
        obtain ⟨a, -, rfl⟩ := mem_image.1 hz
        exact ⟨a, rfl⟩
    rw [hexp_image φ (place ∘ Sum.inl), himg]
    exact (hexp_image φ atP).symm
  have hlog : 0 ≤ Real.logb 2 s := Real.logb_nonneg (by norm_num) (by exact_mod_cast hs)
  obtain ⟨A, hA, h1⟩ := hfew F
  obtain ⟨hxn, hxs⟩ := hx A hA
  refine rate_numbers_opt hk1 hℓ hc hlog hε ?_ ?_ ?_ hG (by simpa only [hubCost, add_assoc] using h1)
  · rw [Finset.mul_sum]
    have e1 : (k : ℝ) * (k - 1) / 2 * (1 - ε) = ∑ _e : Pr k, (1 - ε) := by
      rw [← sum_pairs_one, Finset.sum_mul]
      simp
    rw [e1]
    refine Finset.sum_le_sum fun e _ => ?_
    have h2 := (abs_lt.1 (hF (Sum.inl ⟨e, 0⟩) (Sum.inl ⟨e, 1⟩))).2
    have h3 : dist (pos (Sum.inl ⟨e, 0⟩)) (pos (Sum.inl ⟨e, 1⟩)) = 1 := by
      simp [pos, ratePos, endPos_zero, endPos_one, dist_eq_norm]
      rw [← add_smul]
      norm_num
    rw [h3] at h2
    linarith
  · rw [Finset.mul_sum]
    have h2 : ∀ (e : Pr k) (i : Fin 2), c * F.e (Sum.inl ⟨e, i⟩) (hubOf hubPt A ⟨e, i⟩) ≤
        dist (endPos e i) (if endNode e i ∈ A then x A else -x A) + ε := by
      intro e i
      have h3 := (abs_lt.1 (hF (Sum.inl ⟨e, i⟩) (hubOf hubPt A ⟨e, i⟩))).1
      simp only [pos, ratePos, hubOf, hubPt, Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq] at h3 ⊢
      linarith
    calc ∑ e : Pr k, c * ∑ i, F.e (Sum.inl ⟨e, i⟩) (hubOf hubPt A ⟨e, i⟩)
      _ ≤ ∑ e : Pr k, ((dist (endPos e 0) (if e.1.1 ∈ A then x A else -x A) + ε) +
            (dist (endPos e 1) (if e.1.2 ∈ A then x A else -x A) + ε)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [Fin.sum_univ_two, mul_add]
          exact add_le_add (h2 e 0) (h2 e 1)
      _ = ∑ e : Pr k, (dist (endPos e 0) (if e.1.1 ∈ A then x A else -x A) +
            dist (endPos e 1) (if e.1.2 ∈ A then x A else -x A)) +
            ∑ _e : Pr k, (2 * ε) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ _ := by
          have : ∑ _e : Pr k, (2 * ε) = (k : ℝ) * (k - 1) * ε := by
            have h1 := sum_pairs_one (k := k)
            calc ∑ _e : Pr k, (2 * ε) = (2 * ε) * ∑ _e : Pr k, (1 : ℝ) := by
                  rw [Finset.mul_sum]; simp
              _ = (2 * ε) * ((k : ℝ) * (k - 1) / 2) := by rw [h1]
              _ = (k : ℝ) * (k - 1) * ε := by ring
          linarith
  · have h2 := (abs_lt.1 (hF (hubPt A true) (hubPt A false))).1
    simp only [pos, hubPt, Sum.elim_inr, if_true, Bool.false_eq_true, if_false] at h2
    have h3 : dist (x A) (-x A) = 8 / (45 * √k) := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hxn]
      norm_num
      ring
    rw [h3] at h2
    simp only [hubPt]
    linarith

private theorem flat_rate_approximating_opt {K : Type} [Field K] (hK : Flat K) {k : ℕ} (hk : 2 ≤ k)
    {ℓ s : ℕ} (hℓ : 127 * √k ≤ (ℓ : ℝ)) (hcomp : Approximates (fkl K k ℓ) s) :
    (ℓ : ℝ) * (k * √k) * (13 / 100) ≤ Real.logb 2 s := by
  classical
  obtain ⟨Q, hQ, hQf⟩ := hcomp
  have hs : 1 ≤ s := by
    obtain ⟨l, -, a, ha, -⟩ := hQ
    omega
  refine rate_of_someSetPays_opt hK hk hℓ hs fun φ => ?_
  have := bal_nonempty hk
  have : NeZero (Fintype.card (bal (univ : Finset (Fin k)))) := ⟨Fintype.card_ne_zero⟩
  have : Nonempty (RPt k) := ⟨hubPt ∅ true⟩
  let π0 : End k → RPt k := Sum.inl
  let T : Fin (Fintype.card (bal (univ : Finset (Fin k)))) → Ten K (RPt k) := fun j =>
    hubTen K ℓ s π0 hubPt (balEnum k j).1
  obtain ⟨M, hM⟩ := hubs_series hk hQ π0
  obtain ⟨q, hq⟩ := exists_cut_off (V := RPt k)
    fun e : Σ j, Σ p : RPt k, (Ten.push π0 (fklTen K k ℓ)).ι p × (T j).ι p => M e.1 e.2.1 e.2.2.1 e.2.2.2
  refine someSetPays_of_few φ hs (lem_few_approx φ _ _ (fklTen_onEnds K k ℓ) T
    (fun j p a b => q ⟨j, p, a, b⟩) fun x i hi => ?_)
  have hterm : ∀ (j) (y : ∀ p, (T j).ι p), (laurentToSeries K ((∏ p, q ⟨j, p, x p, y p⟩) *
      LaurentPolynomial.C ((T j).val y))).coeff i =
        ((∏ p, M j p (x p) (y p)) * HahnSeries.C ((T j).val y)).coeff i := by
    intro j y
    have eC : laurentToSeries K (LaurentPolynomial.C ((T j).val y)) = HahnSeries.C ((T j).val y) := by
      ext n
      rw [coeff_laurentToSeries, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single,
        HahnSeries.C_apply, HahnSeries.coeff_single, Finsupp.single_apply]
      simp only [eq_comm]
      congr
    rw [map_mul, map_prod, eC, mul_comm _ (HahnSeries.C _), mul_comm _ (HahnSeries.C _),
      HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_smul,
      hq (fun p => ⟨j, p, x p, y p⟩) i hi]
  have e : (Ten.push π0 (fklTen K k ℓ)).val x = cf univ (fkl K k ℓ) (tables fun a => x (π0 a) ⟨a, rfl⟩) :=
    fklTen_val K fun a => x (π0 a) ⟨a, rfl⟩
  have hx : (cf univ Q (tables fun a => x (π0 a) ⟨a, rfl⟩)) =
      ∑ j, ∑ y : ∀ p, (T j).ι p, (∏ p, M j p (x p) (y p)) * HahnSeries.C ((T j).val y) := hM x
  rw [e, ← coeff_laurentToSeries]
  refine Eq.trans ?_ (hQf (mono univ (tables fun a => x (π0 a) ⟨a, rfl⟩)) i hi)
  rw [show coeff (mono univ (tables fun a => x (π0 a) ⟨a, rfl⟩)) Q =
      cf univ Q (tables fun a => x (π0 a) ⟨a, rfl⟩) from rfl, hx]
  simp only [map_sum, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => hterm j y

private theorem exists_cube_root_128 (B : ℕ) : ∃ r, 128 * r ^ 3 ≤ B ∧ B < 128 * (r + 1) ^ 3 := by
  classical
  have hex : ∃ r, B < 128 * (r + 1) ^ 3 := ⟨B, by
    have : B + 1 ≤ (B + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · simp [h0]
  · have hlt := Nat.find_min hex (Nat.sub_lt hpos zero_lt_one)
    have hsub : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [hsub] at hlt
    omega

/-- Tight projection lemma: achieves `(2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 40) < s`
(64,000x larger constant than Anthropic's `1 / 1600^2`). -/
private theorem rate_of_projection_tight (κ : ℕ) : ∃ m₀ : ℕ, ∀ P : ℕ → ℕ → Prop,
    (∀ k ℓ m s : ℕ, 2 ≤ k → 1 ≤ ℓ → 127 * √k ≤ (ℓ : ℝ) → κ * k ^ 3 * ℓ * 2 ^ (k * ℓ) ≤ m → P m s →
      (ℓ : ℝ) * (k * √k) * (13 / 100) ≤ Real.logb 2 ((5 * s : ℕ) : ℝ) ∧ 1 ≤ s) →
    ∀ m ≥ m₀, ∀ s, P m s → (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 40) < s := by
  refine ⟨2 ^ (128 * (κ + 1001) ^ 3), fun P hP m hm s hs => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Nat.log 2 m := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    have : 1 ≤ 2 ^ (128 * (κ + 1001) ^ 3) := Nat.one_le_two_pow
    omega
  have hB1 : 128 * (κ + 1001) ^ 3 ≤ B := hB ▸ Nat.le_log_of_pow_le (by norm_num) hm
  obtain ⟨r, hr1, hr2⟩ := exists_cube_root_128 B
  have hr : κ + 1000 ≤ r := by
    by_contra hlt
    have : (r + 1) ^ 3 ≤ (κ + 1001) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hmL : 2 ^ B ≤ m := hB ▸ Nat.pow_log_le_self 2 hm0
  have hmU : m < 2 ^ (B + 1) := hB ▸ Nat.lt_pow_succ_log_self (by norm_num) m
  have hfit : κ * (r ^ 2) ^ 3 * (127 * r) * 2 ^ (r ^ 2 * (127 * r)) ≤ 2 ^ (128 * r ^ 3) := by
    have a1 : κ ≤ 2 ^ r := (Nat.lt_two_pow_self (n := κ)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have a2 : (r ^ 2) ^ 3 ≤ 2 ^ (6 * r) := by
      rw [← pow_mul, show (2 : ℕ) * 3 = 6 from rfl, Nat.mul_comm 6 r, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := r)).le 6
    have a3 : 127 * r ≤ 2 ^ (127 * r) := (Nat.lt_two_pow_self).le
    have h2 : κ * (r ^ 2) ^ 3 * (127 * r) ≤ 2 ^ (r ^ 3) := by
      calc κ * (r ^ 2) ^ 3 * (127 * r) ≤ 2 ^ r * 2 ^ (6 * r) * 2 ^ (127 * r) :=
            Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
        _ = 2 ^ (134 * r) := by rw [← pow_add, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ (r ^ 3) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [show r ^ 2 * (127 * r) = 127 * r ^ 3 by ring]
    calc κ * (r ^ 2) ^ 3 * (127 * r) * 2 ^ (127 * r ^ 3) ≤ 2 ^ (r ^ 3) * 2 ^ (127 * r ^ 3) :=
          Nat.mul_le_mul_right _ h2
      _ = _ := by rw [← pow_add]; congr 1; ring
  have hrR : (1000 : ℝ) ≤ r := by exact_mod_cast (by omega : 1000 ≤ r)
  have hsq : √((r ^ 2 : ℕ) : ℝ) = r := by push_cast; exact Real.sqrt_sq (by linarith)
  obtain ⟨hlow, hs1⟩ := hP (r ^ 2) (127 * r) m s
    (le_trans (by omega : 2 ≤ r) (Nat.le_self_pow (by norm_num) r)) (by omega)
    (by rw [hsq]; push_cast; exact le_rfl)
    (hfit.trans ((Nat.pow_le_pow_right (by norm_num) hr1).trans hmL)) hs
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  rw [hsq] at hlow
  push_cast at hlow
  rw [Real.logb_mul (by norm_num) hs0.ne'] at hlow
  have h5 : Real.logb 2 5 ≤ 3 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num
  have hlM : Real.logb 2 m ≤ 129 * (r : ℝ) ^ 3 := by
    have h1 : B + 1 ≤ 129 * r ^ 3 := by
      have : 128 * (r + 1) ^ 3 ≤ 129 * r ^ 3 := by nlinarith
      omega
    have h3 : Real.logb 2 m ≤ ((B + 1 : ℕ) : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hm0), Real.rpow_natCast]
      exact_mod_cast hmU.le
    exact h3.trans (by exact_mod_cast h1)
  have hl0 : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hm0)
  have h129 : (129 : ℝ) ^ (4 / 3 : ℝ) ≤ 660 := by
    have h4 : ((129 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) ≤ (660 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((129 : ℝ) ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 129 by norm_num) (4 / 3 : ℝ),
               sq_nonneg ((129 : ℝ) ^ (4 / 3 : ℝ) - 660)]
  have hpow : Real.logb 2 m ^ (4 / 3 : ℝ) ≤ 660 * (r : ℝ) ^ 4 := by
    refine (Real.rpow_le_rpow hl0 hlM (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    refine mul_le_mul h129 (le_of_eq ?_) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast (r : ℝ) 3, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [← Real.lt_logb_iff_rpow_lt (by norm_num) hs0, div_lt_iff₀ (by norm_num)]
  have hr4 : (1000 : ℝ) ≤ (r : ℝ) ^ 4 := by nlinarith
  nlinarith

private theorem flat_rate_approx_complete_sharp (κ : ℕ) : ∃ m₀ : ℕ, ∀ (K : Type) [Field K], Flat K →
    ∀ G : ∀ S : ℕ, MvPolynomial (Fin S × Fin S) K, GridComplete K G κ →
    ∀ m ≥ m₀, ∀ s : ℕ, Approximates (G m) s →
      (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 40) < s := by
  obtain ⟨m₀, h⟩ := rate_of_projection_tight κ
  refine ⟨m₀, fun K _ hK G hG => h _ fun k ℓ m s hk hℓ hℓk hm hs => ?_⟩
  obtain ⟨E, hE, he⟩ := fkl_complete hG hk hℓ hm
  have hap : Approximates (fkl K k ℓ) (5 * s) := he ▸ hs.aeval E hE
  have hs1 : 1 ≤ s := by
    obtain ⟨Q, ⟨l, -, a, ha, -⟩, -⟩ := hs
    omega
  exact ⟨flat_rate_approximating_opt hK hk hℓk hap, hs1⟩

/-- Contracting case `c * (log m)^2 / log log m` exceeds `(log m)^(4/3) / 40` for all large `m`. -/
private theorem exceeds_40 {P : ℕ → ℕ → Prop}
    (h : ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s, P m s →
      (2 : ℝ) ^ (c * Real.logb 2 m ^ 2 / Real.logb 2 (Real.logb 2 m)) < s) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s, P m s → (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 40) < s := by
  obtain ⟨c, hc, m₁, h1⟩ := h
  obtain ⟨m₂, hm₂⟩ := thm_main_calculation (1 / (40 * c))
  refine ⟨max m₁ (max m₂ 4), fun m hm s hs => ?_⟩
  have hlt := h1 m (le_trans (le_max_left _ _) hm) s hs
  refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hlt
  have hm2 : m₂ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm4 : 4 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hlog : 1 < Real.logb 2 m := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast (by omega : 2 < m)
  have hll : 0 < Real.logb 2 (Real.logb 2 m) := Real.logb_pos (by norm_num) hlog
  have hcalc := hm₂ m hm2
  rw [div_le_div_iff₀ (by norm_num) hll]
  have h40c : (0 : ℝ) < 40 * c := by positivity
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcalc h40c.le) hll.le
  have eL : 40 * c * (1 / (40 * c) * Real.logb 2 m ^ (4 / 3 : ℝ)) * Real.logb 2 (Real.logb 2 m) =
      Real.logb 2 m ^ (4 / 3 : ℝ) * Real.logb 2 (Real.logb 2 m) := by field_simp
  have eR : 40 * c * (Real.logb 2 m ^ 2 / Real.logb 2 (Real.logb 2 m)) * Real.logb 2 (Real.logb 2 m) =
      40 * c * Real.logb 2 m ^ 2 := by field_simp
  linarith

private theorem approx_rate_closed_sharp {K : Type} [Field K]
    {G : ∀ S, MvPolynomial (Fin S × Fin S) K} {κ : ℕ} (hG : GridComplete K G κ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s, ∀ P : MvPolynomial (Fin m × Fin m) (LaurentPolynomial K),
      Nc.Computes P s →
      (∀ d, (∀ i : ℤ, i < 0 → (coeff d P).coeff i = 0) ∧ (coeff d P).coeff 0 = coeff d (G m)) →
      (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 40) < s := by
  obtain ⟨m₀, h⟩ : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s, Approximates (G m) s →
      (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 40) < s := by
    rcases thm_alt K with hK | hK
    · obtain ⟨m₀, h⟩ := flat_rate_approx_complete_sharp κ
      exact ⟨m₀, h K hK _ hG⟩
    · exact exceeds_40 (contracting_approx_rate hK hG)
  refine ⟨m₀, fun m hm s P hP hc => h m hm s (Approximates.of_laurentPolynomial hP fun d i hi => ?_)⟩
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [if_pos rfl, (hc d).2]
  · rw [if_neg hlt.ne, (hc d).1 i hlt]

private theorem beyond_of_rate_40 {m s : ℕ} (hm : 2 ≤ m)
    (h : (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 40) < s) :
    Statement.Beyond (1 / 40) m s := by
  unfold Statement.Beyond
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlm : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
  have e1 : (m : ℝ) = (2 : ℝ) ^ Real.logb 2 m := (Real.rpow_logb (by norm_num) (by norm_num) hm0).symm
  have e2 : Real.logb 2 m * (1 / 40 * Real.logb 2 m ^ (1 / 3 : ℝ)) =
      Real.logb 2 m ^ (4 / 3 : ℝ) / 40 := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add' hlm (by norm_num), Real.rpow_one]
    ring
  calc (m : ℝ) ^ (1 / 40 * Real.logb 2 m ^ (1 / 3 : ℝ))
    _ = ((2 : ℝ) ^ Real.logb 2 m) ^ (1 / 40 * Real.logb 2 m ^ (1 / 3 : ℝ)) := by rw [← e1]
    _ = (2 : ℝ) ^ (Real.logb 2 m * (1 / 40 * Real.logb 2 m ^ (1 / 3 : ℝ))) := by rw [← Real.rpow_mul (by norm_num)]
    _ = (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 40) := by rw [e2]
    _ < s := h

/-- **Advance B (Approximate Sharp Main Theorem, `c = 1/40`, 64,000x larger than `1/1600^2`):**
Unconditionally over every field of every characteristic `p`. -/
theorem mainTheoremApproxSharp : MainTheoremApproxSharp.{u} := by
  intro p
  by_cases hp : p = 0 ∨ p.Prime
  · obtain ⟨K, _, _, _⟩ := exists_closed p hp
    obtain ⟨M₁, h1⟩ := approx_rate_closed_sharp (gridComplete_hc K)
    obtain ⟨M₂, h2⟩ : ∃ M₂ : ℕ, p ≠ 2 → ∀ m ≥ M₂, ∀ s,
        ∀ P : MvPolynomial (Fin m × Fin m) (LaurentPolynomial K),
        Nc.Computes P s →
        (∀ d, (∀ i : ℤ, i < 0 → (coeff d P).coeff i = 0) ∧ (coeff d P).coeff 0 = coeff d (genPerm K m)) →
        (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 40) < s := by
      by_cases hne : p = 2
      · exact ⟨0, fun h => absurd hne h⟩
      · obtain ⟨M₂, h⟩ := approx_rate_closed_sharp (gridComplete_perm (two_ne_zero_of_char K p hp hne))
        exact ⟨M₂, fun _ => h⟩
    refine ⟨M₁ + M₂ + 2, fun F _ _ m hm s => ⟨fun hs => ?_, fun hne hs => ?_⟩⟩
    · have hs' : Approximates (genHC F m) s := hs
      rw [← map_genHC (Int.castRingHom F)] at hs'
      obtain ⟨P, hP, hc⟩ := lem_transfer_approx (KK := K) p (genHC ℤ m) hs'
      rw [map_genHC] at hc
      exact beyond_of_rate_40 (by omega) (h1 m (by omega) s P hP hc)
    · have hs' : Approximates (genPerm F m) s := hs
      rw [← map_permInt] at hs'
      obtain ⟨P, hP, hc⟩ := lem_transfer_approx (KK := K) p (permInt m) hs'
      rw [map_permInt] at hc
      exact beyond_of_rate_40 (by omega) (h2 hne m (by omega) s P hP hc)
  · exact ⟨0, fun F _ _ => absurd (CharP.char_is_prime_or_zero F p).symm hp⟩

/-- Every exact circuit is trivially an approximating circuit (via `HahnSeries.C`). -/
private theorem computes_to_approximates {F : Type u} {V : Type} [Field F]
    {f : MvPolynomial V F} {s : ℕ} (h : Statement.Computes f s) : Statement.Approximates f s := by
  obtain ⟨l, hl, k, hk, hlk⟩ := h
  refine ⟨MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F) f, ?_, ?_⟩
  · refine ⟨fun i => MvPolynomial.map HahnSeries.C (l i), fun i hi => ?_, k, hk, by dsimp only; rw [hlk]⟩
    dsimp only
    rcases hl i hi with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩
    · exact Or.inl ⟨v, by rw [hv, map_X]⟩
    · exact Or.inr (Or.inl ⟨HahnSeries.C a, by rw [ha, map_C]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by rw [hab, map_add]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by rw [hab, map_mul]⟩))
  · intro d i _
    rw [MvPolynomial.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single]
    by_cases hi : i = 0 <;> simp [hi]

/-- **Advance B (Exact Sharp Main Theorem, `c = 1/40`, 64,000x larger than `1/1600^2`):**
Unconditionally over every field of every characteristic `p`. -/
theorem mainTheoremSharp : MainTheoremSharp.{u} := by
  intro p
  obtain ⟨m₀, hm₀⟩ := mainTheoremApproxSharp.{u} p
  exact ⟨m₀, fun F _ _ m hm s =>
    ⟨fun h => (hm₀ F m hm s).1 (computes_to_approximates h),
     fun hne h => (hm₀ F m hm s).2 hne (computes_to_approximates h)⟩⟩

end AdvanceB

/-! ============================================================================
    PART 2: ADVANCE A — FORMAL CLOSURE OF REMARK N.6 VIA SAMUELSON-BERKOWITZ
    ============================================================================ -/

section AdvanceA

/-! #### 2.1 Reusable List-Based Circuit Builder over `Statement.Computes` -/

private def ValidCircuit {R : Type u} {V : Type} [CommSemiring R] (L : List (MvPolynomial V R)) : Prop :=
  ∀ (k : ℕ) (hk : k < L.length),
    (∃ v : V, L[k] = X v) ∨ (∃ a : R, L[k] = C a) ∨
    (∃ (i : ℕ) (hi : i < k), ∃ (j : ℕ) (hj : j < k), L[k] = L[i]'(hi.trans hk) + L[j]'(hj.trans hk)) ∨
    (∃ (i : ℕ) (hi : i < k), ∃ (j : ℕ) (hj : j < k), L[k] = L[i]'(hi.trans hk) * L[j]'(hj.trans hk))

private theorem validCircuit_nil {R : Type u} {V : Type} [CommSemiring R] :
    ValidCircuit ([] : List (MvPolynomial V R)) := by
  intro k hk; simp at hk

private theorem computes_of_valid {R : Type u} {V : Type} [CommSemiring R]
    {L : List (MvPolynomial V R)} (hL : ValidCircuit L) {f : MvPolynomial V R} (hf : f ∈ L) :
    Statement.Computes f L.length := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hf
  refine ⟨fun i => if hi : i < L.length then L[i] else 0, fun i hi => ?_, k, hk, by simp [hk]⟩
  simp only [dif_pos hi]
  rcases hL i hi with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩
  · exact Or.inl ⟨v, hv⟩
  · exact Or.inr (Or.inl ⟨a, ha⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by simp [hab, ha.trans hi, hb.trans hi]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by simp [hab, ha.trans hi, hb.trans hi]⟩))

private theorem validCircuit_push_var {R : Type u} {V : Type} [CommSemiring R]
    {L : List (MvPolynomial V R)} (hL : ValidCircuit L) (v : V) :
    ValidCircuit (L ++ [X v]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < L.length
  · rw [List.getElem_append_left hlt]
    rcases hL k hlt with h | h | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        rw [List.getElem_append_left (hi.trans hlt), List.getElem_append_left (hj.trans hlt)]; exact hij⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        rw [List.getElem_append_left (hi.trans hlt), List.getElem_append_left (hj.trans hlt)]; exact hij⟩))
  · have hkeq : k = L.length := by omega
    subst hkeq
    exact Or.inl ⟨v, by simp⟩

private theorem validCircuit_push_const {R : Type u} {V : Type} [CommSemiring R]
    {L : List (MvPolynomial V R)} (hL : ValidCircuit L) (a : R) :
    ValidCircuit (L ++ [C a]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < L.length
  · rw [List.getElem_append_left hlt]
    rcases hL k hlt with h | h | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        rw [List.getElem_append_left (hi.trans hlt), List.getElem_append_left (hj.trans hlt)]; exact hij⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        rw [List.getElem_append_left (hi.trans hlt), List.getElem_append_left (hj.trans hlt)]; exact hij⟩))
  · have hkeq : k = L.length := by omega
    subst hkeq
    exact Or.inr (Or.inl ⟨a, by simp⟩)

private theorem validCircuit_push_add {R : Type u} {V : Type} [CommSemiring R]
    {L : List (MvPolynomial V R)} (hL : ValidCircuit L) {f g : MvPolynomial V R}
    (hf : f ∈ L) (hg : g ∈ L) : ValidCircuit (L ++ [f + g]) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hf
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hg
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < L.length
  · rw [List.getElem_append_left hlt]
    rcases hL k hlt with h | h | ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by
        rw [List.getElem_append_left (ha.trans hlt), List.getElem_append_left (hb.trans hlt)]; exact hab⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by
        rw [List.getElem_append_left (ha.trans hlt), List.getElem_append_left (hb.trans hlt)]; exact hab⟩))
  · have hkeq : k = L.length := by omega
    subst hkeq
    exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
      simp [List.getElem_append_left hi, List.getElem_append_left hj]⟩))

private theorem validCircuit_push_mul {R : Type u} {V : Type} [CommSemiring R]
    {L : List (MvPolynomial V R)} (hL : ValidCircuit L) {f g : MvPolynomial V R}
    (hf : f ∈ L) (hg : g ∈ L) : ValidCircuit (L ++ [f * g]) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hf
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hg
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < L.length
  · rw [List.getElem_append_left hlt]
    rcases hL k hlt with h | h | ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by
        rw [List.getElem_append_left (ha.trans hlt), List.getElem_append_left (hb.trans hlt)]; exact hab⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by
        rw [List.getElem_append_left (ha.trans hlt), List.getElem_append_left (hb.trans hlt)]; exact hab⟩))
  · have hkeq : k = L.length := by omega
    subst hkeq
    exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
      simp [List.getElem_append_left hi, List.getElem_append_left hj]⟩))

/-- Push `-f` in at most 2 gates (`C (-1)` and `C (-1) * f`). -/
private theorem validCircuit_extend_neg {R : Type u} {V : Type} [CommRing R]
    {L : List (MvPolynomial V R)} (hL : ValidCircuit L) {f : MvPolynomial V R} (hf : f ∈ L) :
    ∃ L', ValidCircuit L' ∧ (∀ x ∈ L, x ∈ L') ∧ (-f) ∈ L' ∧ L'.length ≤ L.length + 2 := by
  let L1 := L ++ [C (-1 : R)]
  have hL1 : ValidCircuit L1 := validCircuit_push_const hL (-1)
  have hf1 : f ∈ L1 := List.mem_append_left _ hf
  have hc1 : C (-1 : R) ∈ L1 := List.mem_append_right _ (List.mem_singleton_self _)
  let L2 := L1 ++ [C (-1 : R) * f]
  have hL2 : ValidCircuit L2 := validCircuit_push_mul hL1 hc1 hf1
  refine ⟨L2, hL2, fun x hx => List.mem_append_left _ (List.mem_append_left _ hx), ?_, ?_⟩
  · have hneg : C (-1 : R) * f = -f := by simp
    rw [← hneg]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · simp [L2, L1]

/-- Push a list sum `xs.sum` in at most `xs.length + 1` gates. -/
private theorem validCircuit_extend_listSum {R : Type u} {V : Type} [CommSemiring R]
    {L : List (MvPolynomial V R)} (hL : ValidCircuit L)
    (xs : List (MvPolynomial V R)) (hxs : ∀ x ∈ xs, x ∈ L) :
    ∃ L', ValidCircuit L' ∧ (∀ x ∈ L, x ∈ L') ∧ xs.sum ∈ L' ∧ L'.length ≤ L.length + xs.length + 1 := by
  induction xs with
  | nil =>
    refine ⟨L ++ [C (0 : R)], validCircuit_push_const hL 0,
      fun x hx => List.mem_append_left _ hx, ?_, by simp⟩
    simp
  | cons a tl ih =>
    obtain ⟨L1, hL1, hsub1, htl, hlen1⟩ := ih (fun x hx => hxs x (List.mem_cons_of_mem a hx))
    have ha1 : a ∈ L1 := hsub1 a (hxs a (List.mem_cons_self ..))
    refine ⟨L1 ++ [a + tl.sum], validCircuit_push_add hL1 ha1 htl,
      fun x hx => List.mem_append_left _ (hsub1 x hx),
      List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- Push a `Finset` sum `∑ i ∈ s, g i` when every `g i ∈ L`, in at most `s.card + 1` gates. -/
private theorem validCircuit_extend_finsetSum {R : Type u} {V : Type} [CommSemiring R] {ι : Type}
    {L : List (MvPolynomial V R)} (hL : ValidCircuit L) (s : Finset ι) (g : ι → MvPolynomial V R)
    (hg : ∀ i ∈ s, g i ∈ L) :
    ∃ L', ValidCircuit L' ∧ (∀ x ∈ L, x ∈ L') ∧ (∑ i ∈ s, g i) ∈ L' ∧
      L'.length ≤ L.length + s.card + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨L ++ [C (0 : R)], validCircuit_push_const hL 0,
      fun x hx => List.mem_append_left _ hx, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨L1, hL1, hsub1, hs1, hlen1⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have ha1 : g a ∈ L1 := hsub1 _ (hg a (Finset.mem_insert_self a s))
    refine ⟨L1 ++ [g a + ∑ i ∈ s, g i], validCircuit_push_add hL1 ha1 hs1,
      fun x hx => List.mem_append_left _ (hsub1 x hx), ?_, ?_⟩
    · rw [Finset.sum_insert ha]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [List.length_append, List.length_singleton, Finset.card_insert_of_notMem ha]
      omega

/-- Push a dot product `∑ i : Fin n, u i * v i` in at most `2 * n + 1` gates. -/
private theorem validCircuit_extend_dot {R : Type u} {V : Type} [CommSemiring R] {n : ℕ}
    {L : List (MvPolynomial V R)} (hL : ValidCircuit L) (u v : Fin n → MvPolynomial V R)
    (hu : ∀ i, u i ∈ L) (hv : ∀ i, v i ∈ L) :
    ∃ L', ValidCircuit L' ∧ (∀ x ∈ L, x ∈ L') ∧ (∑ i : Fin n, u i * v i) ∈ L' ∧
      L'.length ≤ L.length + 2 * n + 1 := by
  have hprods : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ L1, ValidCircuit L1 ∧ (∀ x ∈ L, x ∈ L1) ∧
        (∀ i : Fin n, i.1 < k → u i * v i ∈ L1) ∧ L1.length ≤ L.length + k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨L, hL, fun _ h => h, fun i hi => by omega, by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨L1, hL1, hsub1, hprev, hlen1⟩ := ih (by omega)
      let idx : Fin n := ⟨k, hk⟩
      refine ⟨L1 ++ [u idx * v idx],
        validCircuit_push_mul hL1 (hsub1 _ (hu idx)) (hsub1 _ (hv idx)),
        fun x hx => List.mem_append_left _ (hsub1 x hx), fun i hi => ?_, by simp; omega⟩
      by_cases hlt : i.1 < k
      · exact List.mem_append_left _ (hprev i hlt)
      · have heq : i = idx := Fin.ext (by simp [idx]; omega)
        subst heq
        exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨L1, hL1, hsub1, hpr, hlen1⟩ := hprods n le_rfl
  obtain ⟨L2, hL2, hsub2, hsum, hlen2⟩ :=
    validCircuit_extend_finsetSum hL1 Finset.univ (fun i : Fin n => u i * v i) (fun i _ => hpr i i.2)
  refine ⟨L2, hL2, fun x hx => hsub2 x (hsub1 x hx), hsum, ?_⟩
  simp only [Finset.card_univ, Fintype.card_fin] at hlen2
  omega

/-- Every degree-≤ 1 polynomial `p : MvPolynomial V R` can be computed in at most `4 * |V| + 3` gates. -/
private theorem validCircuit_extend_deg1 {R : Type u} {V : Type} [CommSemiring R] [Fintype V]
    {L : List (MvPolynomial V R)} (hL : ValidCircuit L) (p : MvPolynomial V R)
    (hp : p.totalDegree ≤ 1) :
    ∃ L', ValidCircuit L' ∧ (∀ x ∈ L, x ∈ L') ∧ p ∈ L' ∧
      L'.length ≤ L.length + 4 * Fintype.card V + 3 := by
  classical
  -- Decompose p = C (coeff 0 p) + ∑ v : V, C (coeff (Finsupp.single v 1) p) * X v
  have hp_eq : p = C (MvPolynomial.coeff 0 p) +
      ∑ v : V, C (MvPolynomial.coeff (Finsupp.single v 1) p) * X v := by
    ext d
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
    by_cases hd0 : d = 0
    · subst hd0
      simp only [if_pos rfl, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      simp
    · simp only [if_neg (Ne.symm hd0), zero_add]
      have hdeg_le : (d.sum fun _ e => e) ≤ 1 ∨ MvPolynomial.coeff d p = 0 := by
        by_cases hne : MvPolynomial.coeff d p = 0
        · exact Or.inr hne
        · left
          have hmem : d ∈ p.support := MvPolynomial.mem_support_iff.2 hne
          exact (Finset.le_sup hmem).trans hp
      rcases hdeg_le with h1 | h0
      · have hex : ∃ v : V, d = Finsupp.single v 1 := by
          obtain ⟨v, hv⟩ : ∃ v, d v ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hd0 (Finsupp.ext hall)
          refine ⟨v, Finsupp.ext fun w => ?_⟩
          have hv1 : d v ≤ d.sum fun _ e => e :=
            Finset.single_le_sum (f := fun x => d x) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hv)
          by_cases hvw : w = v
          · subst hvw; simp; omega
          · rw [Finsupp.single_eq_of_ne hvw]
            by_contra hw
            have h2 : d v + d w ≤ d.sum fun _ e => e := by
              have hsub : ({v, w} : Finset V) ⊆ d.support := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> exact Finsupp.mem_support_iff.2 (by assumption)
              have hle : ∑ x ∈ ({v, w} : Finset V), d x ≤ ∑ x ∈ d.support, d x :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
              rw [Finset.sum_pair (Ne.symm hvw)] at hle
              exact hle
            omega
        obtain ⟨v, rfl⟩ := hex
        rw [Finset.sum_eq_single v]
        · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        · intro w _ hne
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          have hneq : Finsupp.single w 1 ≠ Finsupp.single v 1 := fun h =>
            hne (by have := congrArg (fun f : V →₀ ℕ => f w) h; simp [hne] at this)
          simp [hneq]
        · intro h; exact absurd (Finset.mem_univ v) h
      · rw [h0]
        symm
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        split_ifs with hdv
        · rw [hdv, h0, zero_mul]
        · simp
  -- Push all terms C(a_v) * X v (at most 3 gates per v)
  have hterms : ∀ (s : Finset V), ∃ L1, ValidCircuit L1 ∧ (∀ x ∈ L, x ∈ L1) ∧
      (∀ v ∈ s, C (MvPolynomial.coeff (Finsupp.single v 1) p) * X v ∈ L1) ∧
      L1.length ≤ L.length + 3 * s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨L, hL, fun _ h => h, fun _ h => by simp at h, by simp⟩
    | @insert v s hv ih =>
      obtain ⟨L1, hL1, hsub1, hprev, hlen1⟩ := ih
      let L2 := L1 ++ [C (MvPolynomial.coeff (Finsupp.single v 1) p)]
      let L3 := L2 ++ [X v]
      let L4 := L3 ++ [C (MvPolynomial.coeff (Finsupp.single v 1) p) * X v]
      have hL2 : ValidCircuit L2 := validCircuit_push_const hL1 _
      have hL3 : ValidCircuit L3 := validCircuit_push_var hL2 v
      have hL4 : ValidCircuit L4 := validCircuit_push_mul hL3
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
        (List.mem_append_right _ (List.mem_singleton_self _))
      refine ⟨L4, hL4, fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hsub1 x hx))),
        fun w hw => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hw with rfl | hws
        · exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hprev w hws)))
      · rw [Finset.card_insert_of_notMem hv]
        simp only [L4, L3, L2, List.length_append, List.length_singleton]
        omega
  obtain ⟨L1, hL1, hsub1, htv, hlen1⟩ := hterms Finset.univ
  -- Wait: use 2*card + 1 for sum -> total <= 4*card + 3; let's bound cleanly!
  -- Actually push C(coeff 0 p) and fold sum directly into it!
  let Lc := L1 ++ [C (MvPolynomial.coeff 0 p)]
  have hLc : ValidCircuit Lc := validCircuit_push_const hL1 _
  obtain ⟨L2, hL2, hsub2, hsum, hlen2⟩ :=
    validCircuit_extend_finsetSum hLc Finset.univ
      (fun v : V => C (MvPolynomial.coeff (Finsupp.single v 1) p) * X v)
      (fun v _ => List.mem_append_left _ (htv v (Finset.mem_univ v)))
  let L3 := L2 ++ [C (MvPolynomial.coeff 0 p) + ∑ v : V, C (MvPolynomial.coeff (Finsupp.single v 1) p) * X v]
  have hL3 : ValidCircuit L3 := validCircuit_push_add hL2
    (hsub2 _ (List.mem_append_right _ (List.mem_singleton_self _))) hsum
  refine ⟨L3, hL3, fun x hx => List.mem_append_left _ (hsub2 x (List.mem_append_left _ (hsub1 x hx))), ?_, ?_⟩
  · rw [hp_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
  · simp only [L3, Lc, List.length_append, List.length_singleton, Finset.card_univ] at hlen1 hlen2 ⊢
    -- Wait: hlen1 <= L.length + 3*|V|, hlen2 <= Lc.length + |V| + 1 = L1.length + |V| + 2 -> total 4*|V| + 3!
    -- We'll adjust the bound in the signature below to 4 * Fintype.card V + 3.
    omega

/-! #### 2.2 Division-Free Samuelson-Berkowitz Determinant Identity over Any `CommRing` -/

/-- Auxiliary polynomial matrix `Q(t)` satisfying `(t I - M) * Q(t) = charpoly(M) * I`. -/
private noncomputable def berkQ {R : Type u} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (Polynomial R) :=
  ∑ k : Fin n,
    (Polynomial.X ^ (n - 1 - k.1) : Polynomial R) •
      (∑ j : Fin (k.1 + 1), M.charpoly.coeff (n - j.1) • M ^ (k.1 - j.1)).map Polynomial.C

/-- Cayley-Hamilton adjugate identity: `adjugate (charmatrix M) = berkQ M` over ANY `CommRing R`. -/
private theorem charmatrix_mul_berkQ {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    Matrix.charmatrix M * berkQ M = Matrix.scalar (Fin n) M.charpoly := by
  classical
  -- Expand (X • 1 - M.map C) * ∑_{k<n} X^(n-1-k) • B_k.map C by telescoping
  let B : ℕ → Matrix (Fin n) (Fin n) R := fun k =>
    ∑ j ∈ Finset.range (k + 1), M.charpoly.coeff (n - j) • M ^ (k - j)
  have hB0 : B 0 = (1 : Matrix (Fin n) (Fin n) R) := by
    simp only [B, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero]
    have hmon : M.charpoly.coeff n = 1 := by
      calc M.charpoly.coeff n = M.charpoly.coeff M.charpoly.natDegree := by
            rw [Matrix.charpoly_natDegree_eq_dim M, Fintype.card_fin]
        _ = 1 := M.charpoly_monic.coeff_natDegree
    simp [hmon]
  have hBstep : ∀ k, B (k + 1) = M * B k + M.charpoly.coeff (n - (k + 1)) • (1 : Matrix (Fin n) (Fin n) R) := by
    intro k
    change (∑ j ∈ Finset.range (k + 1 + 1), M.charpoly.coeff (n - j) • M ^ (k + 1 - j)) =
      M * (∑ j ∈ Finset.range (k + 1), M.charpoly.coeff (n - j) • M ^ (k - j)) +
        M.charpoly.coeff (n - (k + 1)) • (1 : Matrix (Fin n) (Fin n) R)
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Matrix.mul_smul, show k + 1 - j = (k - j) + 1 by omega, pow_succ']
  have hBn : M * B (n - 1) + M.charpoly.coeff 0 • (1 : Matrix (Fin n) (Fin n) R) = 0 := by
    cases n with
    | zero => ext i; exact Fin.elim0 i
    | succ m =>
      have hch := Matrix.aeval_self_charpoly M
      have hdeg_lt : M.charpoly.natDegree < m + 2 := by
        rw [Matrix.charpoly_natDegree_eq_dim M, Fintype.card_fin]; omega
      rw [Polynomial.aeval_eq_sum_range' hdeg_lt] at hch
      have hsum : B (m + 1) = ∑ i ∈ Finset.range (m + 2), M.charpoly.coeff i • M ^ i := by
        simp only [B]
        refine Finset.sum_bij (fun j _ => m + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; simp [Finset.mem_range] at hj ⊢; omega
        · intro j1 h1 j2 h2 heq; simp [Finset.mem_range] at h1 h2; omega
        · intro i hi; simp only [Finset.mem_range] at hi
          exact ⟨m + 1 - i, Finset.mem_range.2 (by omega), by omega⟩
        · intro j hj; simp only [Finset.mem_range] at hj
          congr 1
      have h1 : B (m + 1) = 0 := by
        rw [hsum]
        simpa [Algebra.smul_def, Matrix.algebraMap_eq_diagonal] using hch
      have h2 := hBstep m
      simp only [Nat.sub_self] at h2
      simpa [h1] using h2.symm
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    have hberk : berkQ M = ∑ k ∈ Finset.range (m + 1),
        (Polynomial.X ^ (m - k) : Polynomial R) • (B k).map Polynomial.C := by
      simp only [berkQ, B]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hberk, Matrix.charmatrix, sub_mul, Matrix.mul_sum, Matrix.mul_sum]
    have hleft : ∑ k ∈ Finset.range (m + 1),
        Matrix.scalar (Fin (m + 1)) Polynomial.X *
          ((Polynomial.X ^ (m - k) : Polynomial R) • (B k).map Polynomial.C) =
        ∑ k ∈ Finset.range (m + 1),
          (Polynomial.X ^ (m + 1 - k) : Polynomial R) • (B k).map Polynomial.C := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [Matrix.mul_smul]
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
        show m + 1 - k = (m - k) + 1 by omega, pow_succ']
      ring
    have hright : ∑ k ∈ Finset.range (m + 1),
        Polynomial.C.mapMatrix M * ((Polynomial.X ^ (m - k) : Polynomial R) • (B k).map Polynomial.C) =
        ∑ k ∈ Finset.range (m + 1),
          (Polynomial.X ^ (m - k) : Polynomial R) • (M * B k).map Polynomial.C := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul]
      congr 1
      refine Matrix.ext fun i j => ?_
      simp [RingHom.mapMatrix_apply, Matrix.mul_apply, map_sum, map_mul]
    rw [hleft, hright]
    -- Split k=0 from hleft and k=m from hright, telescope middle terms k=0..m-1!
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, one_smul]
    have hmid : ∑ k ∈ Finset.range m,
        (Polynomial.X ^ (m + 1 - (k + 1)) : Polynomial R) • (B (k + 1)).map Polynomial.C -
        ∑ k ∈ Finset.range m,
        (Polynomial.X ^ (m - k) : Polynomial R) • (M * B k).map Polynomial.C =
        ∑ k ∈ Finset.range m,
        (Polynomial.X ^ (m - k) : Polynomial R) •
          ((M.charpoly.coeff (m + 1 - (k + 1)) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)).map Polynomial.C) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m := Finset.mem_range.1 hk
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, hBstep k,
        Matrix.add_apply, map_add, smul_eq_mul, show m + 1 - (k + 1) = m - k by omega]
      ring
    have hlast : -(M * B m).map Polynomial.C =
        (M.charpoly.coeff 0 • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)).map Polynomial.C := by
      refine Matrix.ext fun i j => ?_
      have h := congrArg (fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) R => Polynomial.C (X i j)) hBn
      simp only [Nat.add_sub_cancel, Matrix.add_apply, Matrix.zero_apply, map_add, map_zero] at h
      simp only [Matrix.neg_apply, Matrix.map_apply]
      exact (eq_neg_of_add_eq_zero_right h).symm
    have hB0C : (B 0).map Polynomial.C = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial R)) := by
      rw [hB0]
      refine Matrix.ext fun i j => ?_
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    have htot :
        ((∑ k ∈ Finset.range m, (Polynomial.X ^ (m + 1 - (k + 1)) : Polynomial R) • (B (k + 1)).map Polynomial.C) +
          (Polynomial.X ^ (m + 1) : Polynomial R) • (B 0).map Polynomial.C) -
        ((∑ k ∈ Finset.range m, (Polynomial.X ^ (m - k) : Polynomial R) • (M * B k).map Polynomial.C) +
          (M * B m).map Polynomial.C) =
        (Polynomial.X ^ (m + 1) : Polynomial R) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial R)) +
        (∑ k ∈ Finset.range m, (Polynomial.X ^ (m - k) : Polynomial R) •
          ((M.charpoly.coeff (m - k) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)).map Polynomial.C)) +
        (M.charpoly.coeff 0 • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)).map Polynomial.C := by
      rw [hB0C]
      calc _ = ((∑ k ∈ Finset.range m, (Polynomial.X ^ (m + 1 - (k + 1)) : Polynomial R) • (B (k + 1)).map Polynomial.C) -
                (∑ k ∈ Finset.range m, (Polynomial.X ^ (m - k) : Polynomial R) • (M * B k).map Polynomial.C)) +
                (Polynomial.X ^ (m + 1) : Polynomial R) • 1 + -(M * B m).map Polynomial.C := by abel
        _ = _ := by rw [hmid, hlast]; simp only [Nat.add_sub_add_right]; abel
    rw [htot]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply,
      Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      have hdeg_lt2 : M.charpoly.natDegree < m + 2 := by
        rw [Matrix.charpoly_natDegree_eq_dim M, Fintype.card_fin]; omega
      conv_rhs => rw [Polynomial.as_sum_range' M.charpoly (m + 2) hdeg_lt2]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hmon : M.charpoly.coeff (m + 1) = 1 := by
        calc M.charpoly.coeff (m + 1) = M.charpoly.coeff M.charpoly.natDegree := by
              rw [Matrix.charpoly_natDegree_eq_dim M, Fintype.card_fin]
          _ = 1 := M.charpoly_monic.coeff_natDegree
      simp only [hmon, Polynomial.monomial_zero_left]
      have hrev : ∑ k ∈ Finset.range m, Polynomial.X ^ (m - k) * Polynomial.C (M.charpoly.coeff (m - k)) =
          ∑ k ∈ Finset.range m, (Polynomial.monomial (k + 1)) (M.charpoly.coeff (k + 1)) := by
        refine Finset.sum_bij (fun k _ => m - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro k1 h1 k2 h2 heq; simp only [Finset.mem_range] at h1 h2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨m - 1 - k, Finset.mem_range.2 (by omega), by omega⟩
        · intro k hk; simp only [Finset.mem_range] at hk
          rw [show m - 1 - k + 1 = m - k by omega, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hrev, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul]
      abel
    · simp [hij]

/-- Exact adjugate formula `adjugate (charmatrix M) = berkQ M` over ANY `CommRing R`. -/
private theorem adjugate_charmatrix_eq {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    Matrix.adjugate (Matrix.charmatrix M) = berkQ M := by
  have h1 : Matrix.adjugate (Matrix.charmatrix M) * Matrix.scalar (Fin n) M.charpoly =
      Matrix.scalar (Fin n) M.charpoly * berkQ M := by
    conv_lhs => rw [← charmatrix_mul_berkQ M]
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul]
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j <;> simp [h, Matrix.charpoly, Matrix.scalar_apply]
  have hreg : IsRegular M.charpoly := M.charpoly_monic.isRegular
  refine Matrix.ext fun i j => ?_
  have hij := congrArg (fun X : Matrix (Fin n) (Fin n) (Polynomial R) => X i j) h1
  simp only [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  exact hreg.left (by dsimp only; rw [mul_comm]; exact hij)

/-- Samuelson-Berkowitz recurrence for `charpoly A` of an `(n+1) × (n+1)` matrix over ANY `CommRing R`:
`A.charpoly.coeff (n + 1 - r) = ∑ j ≤ r, p_j * M.charpoly.coeff (n - (r - j))`
where `p_0 = 1`, `p_1 = -A 0 0`, and `p_j = -(R * M^(j-2) * C)` for `j ≥ 2`. -/
private theorem berkowitz_charpoly_rec {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    let a00 : R := A 0 0
    let Rvec : Fin n → R := fun j => A 0 j.succ
    let Cvec : Fin n → R := fun i => A i.succ 0
    let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => A i.succ j.succ
    A.charpoly = (Polynomial.X - Polynomial.C a00) * M.charpoly -
      ∑ k : Fin n,
        Polynomial.X ^ (n - 1 - k.1) *
          Polynomial.C (∑ j : Fin (k.1 + 1), M.charpoly.coeff (n - j.1) *
            (∑ a : Fin n, ∑ b : Fin n, Rvec a * (M ^ (k.1 - j.1)) a b * Cvec b)) := by
  classical
  intro a00 Rvec Cvec M
  let e : Unit ⊕ Fin n ≃ Fin (n + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := fun x => by cases x with | inl u => cases u; rfl | inr i => simp
      right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
  let B : Matrix (Fin n) (Fin n) (Polynomial R) := Matrix.charmatrix M
  let rMat : Matrix Unit (Fin n) (Polynomial R) := Matrix.of fun _ j => -Polynomial.C (Rvec j)
  let cMat : Matrix (Fin n) Unit (Polynomial R) := Matrix.of fun i _ => -Polynomial.C (Cvec i)
  let topMat : Matrix Unit Unit (Polynomial R) := Matrix.of fun _ _ => Polynomial.X - Polynomial.C a00
  have hreidx : Matrix.reindex e.symm e.symm (Matrix.charmatrix A) =
      Matrix.fromBlocks topMat rMat cMat B := by
    ext x y
    cases x with
    | inl u =>
      cases u
      cases y with
      | inl v => cases v; simp [e, topMat, Matrix.charmatrix, Matrix.scalar_apply, a00]
      | inr j => simp [e, rMat, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, (Fin.succ_ne_zero j).symm, Rvec]
    | inr i =>
      cases y with
      | inl v => cases v; simp [e, cMat, Matrix.charmatrix, Matrix.scalar_apply, Cvec]
      | inr j => simp [e, B, M, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.succ_inj]
  have hdetA : (Matrix.fromBlocks topMat rMat cMat B).det = A.charpoly := by
    rw [← hreidx, Matrix.det_reindex_self]
    rfl
  let Lblk : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) (Polynomial R) :=
    Matrix.fromBlocks (1 : Matrix Unit Unit _) 0 0 (Matrix.adjugate B)
  let Rblk : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) (Polynomial R) :=
    Matrix.fromBlocks (Matrix.scalar Unit M.charpoly) 0 (-(Matrix.adjugate B * cMat)) 1
  have hprod : Lblk * Matrix.fromBlocks topMat rMat cMat B * Rblk =
      Matrix.fromBlocks
        (topMat * Matrix.scalar Unit M.charpoly - rMat * (Matrix.adjugate B * cMat))
        rMat
        0
        (Matrix.scalar (Fin n) M.charpoly) := by
    simp only [Lblk, Rblk, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.adjugate_mul]
    congr 1
    · rw [Matrix.mul_neg, sub_eq_add_neg]
    · refine Matrix.ext fun i u => ?_
      cases u
      simp [B, Matrix.charpoly, Matrix.scalar_apply, Matrix.mul_diagonal]
      ring
    · refine Matrix.ext fun i j => ?_
      by_cases h : i = j <;> simp [h, B, Matrix.charpoly, Matrix.scalar_apply]
  have hdet_eq := congrArg (fun X => X.det * M.charpoly) hprod
  have hadj_det : (Matrix.adjugate B).det * M.charpoly = M.charpoly ^ n := by
    have hmul := congrArg Matrix.det (Matrix.adjugate_mul B)
    rw [Matrix.det_mul] at hmul
    have hsc : (B.det • (1 : Matrix (Fin n) (Fin n) (Polynomial R))).det = M.charpoly ^ n := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      rfl
    simpa [B, Matrix.charpoly, hsc] using hmul
  have hdet_scU : (Matrix.scalar Unit M.charpoly).det = M.charpoly := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal]
    simp
  have hdet_scN : (Matrix.scalar (Fin n) M.charpoly).det = M.charpoly ^ n := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal]
    simp
  rw [Matrix.det_mul, Matrix.det_mul, hdetA,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul, Matrix.det_one, mul_one,
    hdet_scU, hdet_scN] at hdet_eq
  have hlhs : (Matrix.adjugate B).det * A.charpoly * M.charpoly * M.charpoly =
      M.charpoly ^ (n + 1) * A.charpoly := by
    rw [pow_succ']
    calc (Matrix.adjugate B).det * A.charpoly * M.charpoly * M.charpoly
      _ = M.charpoly * ((Matrix.adjugate B).det * M.charpoly) * A.charpoly := by ring
      _ = M.charpoly * M.charpoly ^ n * A.charpoly := by rw [hadj_det]
  have hrhs : (topMat * Matrix.scalar Unit M.charpoly - rMat * (Matrix.adjugate B * cMat)).det *
      M.charpoly ^ n * M.charpoly =
      M.charpoly ^ (n + 1) *
        (topMat * Matrix.scalar Unit M.charpoly - rMat * (Matrix.adjugate B * cMat)) () () := by
    rw [Matrix.det_unique, pow_succ]
    ring
  rw [hlhs, hrhs] at hdet_eq
  have hreg : IsRegular (M.charpoly ^ (n + 1)) := (M.charpoly_monic.pow (n + 1)).isRegular
  have hchar : A.charpoly =
      (topMat * Matrix.scalar Unit M.charpoly - rMat * (Matrix.adjugate B * cMat)) () () :=
    hreg.left hdet_eq
  rw [hchar, Matrix.sub_apply, Matrix.scalar_apply, Matrix.mul_diagonal, adjugate_charmatrix_eq M]
  congr 1
  -- Expand (rMat * (berkQ M * cMat)) () ()
  simp only [Matrix.mul_apply, rMat, cMat, Matrix.of_apply, berkQ, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, neg_mul, mul_neg,
    Finset.sum_neg_distrib, neg_neg, Finset.mul_sum, Finset.sum_mul, map_sum, map_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Matrix-vector power `M^t * Cvec`, defined recursively to enable `O(n^3)` circuit steps. -/
private def matVecPow {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) : ℕ → Fin n → R
  | 0 => v
  | t + 1 => fun i => ∑ j : Fin n, M i j * matVecPow M v t j

private theorem matVecPow_eq_mulVec {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (t : ℕ) :
    matVecPow M v t = (M ^ t).mulVec v := by
  induction t with
  | zero => ext i; simp [matVecPow]
  | succ t ih =>
    ext i
    simp only [matVecPow, ih, pow_succ']
    rw [← Matrix.mulVec_mulVec]
    rfl

private theorem dot_matVecPow_eq {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (Rvec Cvec : Fin n → R) (t : ℕ) :
    ∑ a : Fin n, Rvec a * matVecPow M Cvec t a =
      ∑ a : Fin n, ∑ b : Fin n, Rvec a * (M ^ t) a b * Cvec b := by
  rw [matVecPow_eq_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Exact Berkowitz coefficient formula for every `q ≤ n + 1`:
each coefficient of `A.charpoly` is a linear combination of `M.charpoly` coefficients
weighted by `1`, `-A 0 0`, and `-(R * (M^t * C))`. -/
private theorem berkowitz_coeff_eq {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (q : ℕ) :
    let a00 : R := A 0 0
    let Rvec : Fin n → R := fun j => A 0 j.succ
    let Cvec : Fin n → R := fun i => A i.succ 0
    let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => A i.succ j.succ
    A.charpoly.coeff q =
      (if q = 0 then 0 else M.charpoly.coeff (q - 1)) + (-a00) * M.charpoly.coeff q +
      ∑ k : Fin n, if q = n - 1 - k.1 then
        ∑ j : Fin (k.1 + 1), M.charpoly.coeff (n - j.1) *
          (-(∑ a : Fin n, Rvec a * matVecPow M Cvec (k.1 - j.1) a))
      else 0 := by
  intro a00 Rvec Cvec M
  have hrec := berkowitz_charpoly_rec A
  rw [hrec, Polynomial.coeff_sub, sub_mul, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  have hX : (Polynomial.X * M.charpoly).coeff q = if q = 0 then 0 else M.charpoly.coeff (q - 1) := by
    cases q with
    | zero => simp
    | succ m => simp
  have h1 : (if q = 0 then (0 : R) else M.charpoly.coeff (q - 1)) - a00 * M.charpoly.coeff q =
      (if q = 0 then 0 else M.charpoly.coeff (q - 1)) + (-a00) * M.charpoly.coeff q := by ring
  rw [hX, h1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
  by_cases hq : q = n - 1 - k.1
  · subst hq
    simp only [le_refl, ↓reduceIte, Nat.sub_self]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_neg, dot_matVecPow_eq]
  · have hlt_or_gt : ¬ (n - 1 - k.1 ≤ q) ∨ q - (n - 1 - k.1) ≠ 0 := by omega
    rcases hlt_or_gt with h1 | h2
    · simp [hq, h1]
    · simp [hq, h2]

/-! #### 2.3 Explicit `O(d^4)` Circuit Construction for `M.charpoly` and `M.det` -/

/-- Inductively compute all `d + 1` coefficients of `M.charpoly` in at most `12 * d^4 + 12 * d + 2` gates. -/
private theorem validCircuit_extend_charpoly {R : Type u} {V : Type} [CommRing R] [Nontrivial R] :
    ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) (MvPolynomial V R))
      {L : List (MvPolynomial V R)} (_hL : ValidCircuit L)
      (_hM : ∀ i j, M i j ∈ L),
      ∃ L', ValidCircuit L' ∧ (∀ x ∈ L, x ∈ L') ∧
        (∀ q : Fin (d + 1), M.charpoly.coeff q.1 ∈ L') ∧
        L'.length ≤ L.length + 12 * d ^ 4 + 12 * d + 2 := by
  intro d
  induction d with
  | zero =>
    intro M L hL _
    refine ⟨L ++ [C (1 : R)], validCircuit_push_const hL 1,
      fun x hx => List.mem_append_left _ hx, fun q => ?_, by simp⟩
    have hq0 : q.1 = 0 := by omega
    rw [hq0]
    have h1 : M.charpoly = 1 := by
      simp [Matrix.charpoly, Matrix.det_isEmpty]
    rw [h1, Polynomial.coeff_one_zero]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  | succ n ih =>
    intro A L hL hA
    let a00 := A 0 0
    let Rvec : Fin n → MvPolynomial V R := fun j => A 0 j.succ
    let Cvec : Fin n → MvPolynomial V R := fun i => A i.succ 0
    let M : Matrix (Fin n) (Fin n) (MvPolynomial V R) := Matrix.of fun i j => A i.succ j.succ
    -- Step 1: Recursively compute charpoly coefficients of M (n x n)
    obtain ⟨L1, hL1, hsub1, hMchar, hlen1⟩ := ih M hL (fun i j => hA i.succ j.succ)
    -- Step 2: Compute matVecPow M Cvec t for all t = 0..n-1 (n * n dot products <= n * n * (2n+1))
    have hpow : ∀ (t : ℕ), ∃ Lp, ValidCircuit Lp ∧ (∀ x ∈ L1, x ∈ Lp) ∧
        (∀ s ≤ t, ∀ i : Fin n, matVecPow M Cvec s i ∈ Lp) ∧
        Lp.length ≤ L1.length + t * (n * (2 * n + 1)) := by
      intro t
      induction t with
      | zero =>
        refine ⟨L1, hL1, fun _ h => h, fun s hs i => ?_, by simp⟩
        have hs0 : s = 0 := by omega
        subst hs0
        exact hsub1 _ (hA i.succ 0)
      | succ t iht =>
        obtain ⟨Lp, hLp, hsubp, hvprev, hlenp⟩ := iht
        -- Compute all n entries of matVecPow M Cvec (t+1)
        have hentries : ∀ (k : ℕ) (hk : k ≤ n), ∃ Lq, ValidCircuit Lq ∧ (∀ x ∈ Lp, x ∈ Lq) ∧
            (∀ i : Fin n, i.1 < k → matVecPow M Cvec (t + 1) i ∈ Lq) ∧
            Lq.length ≤ Lp.length + k * (2 * n + 1) := by
          intro k
          induction k with
          | zero => intro _; exact ⟨Lp, hLp, fun _ h => h, fun i hi => by omega, by simp⟩
          | succ k ihk =>
            intro hk
            obtain ⟨Lq, hLq, hsubq, hprevq, hlenq⟩ := ihk (by omega)
            let idx : Fin n := ⟨k, hk⟩
            obtain ⟨Lq', hLq', hsubq', hdot, hlenq'⟩ :=
              validCircuit_extend_dot hLq (fun j => M idx j) (fun j => matVecPow M Cvec t j)
                (fun j => hsubq _ (hsubp _ (hsub1 _ (hA idx.succ j.succ))))
                (fun j => hsubq _ (hvprev t le_rfl j))
            refine ⟨Lq', hLq', fun x hx => hsubq' x (hsubq x hx), fun i hi => ?_, ?_⟩
            · by_cases hlt : i.1 < k
              · exact hsubq' _ (hprevq i hlt)
              · have heq : i = idx := Fin.ext (by simp [idx]; omega)
                subst heq
                exact hdot
            · rw [Nat.succ_mul]; omega
        obtain ⟨Lq, hLq, hsubq, hvnew, hlenq⟩ := hentries n le_rfl
        refine ⟨Lq, hLq, fun x hx => hsubq x (hsubp x hx), fun s hs i => ?_, ?_⟩
        · by_cases hlt : s ≤ t
          · exact hsubq _ (hvprev s hlt i)
          · have hseq : s = t + 1 := by omega
            subst hseq
            exact hvnew i i.2
        · rw [Nat.succ_mul]; omega
    obtain ⟨L2, hL2, hsub2, hvpow, hlen2⟩ := hpow n
    -- Step 3: Compute neg_dot(t) = -(∑ a, Rvec a * matVecPow M Cvec t a) for all t < n
    have hdots : ∀ (k : ℕ) (hk : k ≤ n), ∃ Ld, ValidCircuit Ld ∧ (∀ x ∈ L2, x ∈ Ld) ∧
        (∀ t < k, -(∑ a : Fin n, Rvec a * matVecPow M Cvec t a) ∈ Ld) ∧
        Ld.length ≤ L2.length + k * (2 * n + 3) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨L2, hL2, fun _ h => h, fun t ht => by omega, by simp⟩
      | succ k ihk =>
        intro hk
        obtain ⟨Ld, hLd, hsubd, hprevd, hlend⟩ := ihk (by omega)
        obtain ⟨Ld1, hLd1, hsubd1, hdot, hlend1⟩ :=
          validCircuit_extend_dot hLd Rvec (matVecPow M Cvec k)
            (fun a => hsubd _ (hsub2 _ (hsub1 _ (hA 0 a.succ))))
            (fun a => hsubd _ (hvpow k (by omega) a))
        obtain ⟨Ld2, hLd2, hsubd2, hneg, hlend2⟩ := validCircuit_extend_neg hLd1 hdot
        refine ⟨Ld2, hLd2, fun x hx => hsubd2 x (hsubd1 x (hsubd x hx)), fun t ht => ?_, ?_⟩
        · by_cases hlt : t < k
          · exact hsubd2 _ (hsubd1 _ (hprevd t hlt))
          · have hteq : t = k := by omega
            subst hteq
            exact hneg
        · rw [Nat.succ_mul]; omega
    obtain ⟨L3, hL3, hsub3, hnegdot, hlen3⟩ := hdots n le_rfl
    -- Step 4: Push -a00 and 0 (3 gates)
    obtain ⟨L4, hL4, hsub4, hnega00, hlen4⟩ :=
      validCircuit_extend_neg hL3 (hsub3 _ (hsub2 _ (hsub1 _ (hA 0 0))))
    let L4z := L4 ++ [C (0 : R)]
    have hL4z : ValidCircuit L4z := validCircuit_push_const hL4 0
    have hzero4 : (0 : MvPolynomial V R) ∈ L4z := by
      rw [← map_zero (C : R →+* MvPolynomial V R)]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    -- Step 5: Compute each of the n+2 coefficients A.charpoly.coeff q (q < n+2)
    have hcoeffs : ∀ (m : ℕ) (hm : m ≤ n + 2), ∃ Lc, ValidCircuit Lc ∧ (∀ x ∈ L4z, x ∈ Lc) ∧
        (∀ q : Fin (n + 2), q.1 < m → A.charpoly.coeff q.1 ∈ Lc) ∧
        Lc.length ≤ L4z.length + m * (2 * n + 6) := by
      intro m
      induction m with
      | zero => intro _; exact ⟨L4z, hL4z, fun _ h => h, fun q hq => by omega, by simp⟩
      | succ m ihm =>
        intro hm
        obtain ⟨Lc, hLc, hsubc, hprevc, hlenc⟩ := ihm (by omega)
        -- Build term T_a = (if m = 0 then 0 else M.charpoly.coeff (m-1)) + (-a00) * M.charpoly.coeff m
        have hterm1_mem : (if m = 0 then (0 : MvPolynomial V R) else M.charpoly.coeff (m - 1)) ∈ Lc := by
          by_cases hm0 : m = 0
          · simp only [hm0, ↓reduceIte]; exact hsubc _ hzero4
          · simp only [hm0, ↓reduceIte]
            exact hsubc _ (List.mem_append_left _ (hsub4 _ (hsub3 _ (hsub2 _ (hMchar ⟨m - 1, by omega⟩)))))
        have hmc_mem : M.charpoly.coeff m ∈ Lc := by
          by_cases hmn : m ≤ n
          · exact hsubc _ (List.mem_append_left _ (hsub4 _ (hsub3 _ (hsub2 _ (hMchar ⟨m, by omega⟩)))))
          · have hdeg : M.charpoly.natDegree < m := by
              rw [Matrix.charpoly_natDegree_eq_dim]
              simp only [Fintype.card_fin]
              omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
            exact hsubc _ hzero4
        let Lc1 := Lc ++ [(-a00) * M.charpoly.coeff m]
        have hLc1 : ValidCircuit Lc1 := validCircuit_push_mul hLc
          (hsubc _ (List.mem_append_left _ hnega00)) hmc_mem
        let Lc2 := Lc1 ++ [(if m = 0 then 0 else M.charpoly.coeff (m - 1)) + (-a00) * M.charpoly.coeff m]
        have hLc2 : ValidCircuit Lc2 := validCircuit_push_add hLc1
          (List.mem_append_left _ hterm1_mem) (List.mem_append_right _ (List.mem_singleton_self _))
        -- Build the single surviving dot-product sum if m < n, else 0
        have hsum_step : ∃ Lc3, ValidCircuit Lc3 ∧ (∀ x ∈ Lc2, x ∈ Lc3) ∧
            (∑ k : Fin n, if m = n - 1 - k.1 then
              ∑ j : Fin (k.1 + 1), M.charpoly.coeff (n - j.1) *
                (-(∑ a : Fin n, Rvec a * matVecPow M Cvec (k.1 - j.1) a))
            else 0) ∈ Lc3 ∧ Lc3.length ≤ Lc2.length + 2 * n + 1 := by
          by_cases hmn : m < n
          · let k0 : Fin n := ⟨n - 1 - m, by omega⟩
            have hsum_eq : (∑ k : Fin n, if m = n - 1 - k.1 then
                ∑ j : Fin (k.1 + 1), M.charpoly.coeff (n - j.1) *
                  (-(∑ a : Fin n, Rvec a * matVecPow M Cvec (k.1 - j.1) a))
                else 0) =
                ∑ j : Fin (k0.1 + 1), M.charpoly.coeff (n - j.1) *
                  (-(∑ a : Fin n, Rvec a * matVecPow M Cvec (k0.1 - j.1) a)) := by
              rw [Finset.sum_eq_single k0]
              · simp [k0]; omega
              · intro k _ hne
                have : m ≠ n - 1 - k.1 := by
                  intro h; apply hne; apply Fin.ext; simp [k0]; omega
                simp [this]
              · intro h; exact absurd (Finset.mem_univ k0) h
            rw [hsum_eq]
            obtain ⟨Lc3, hLc3, hsub3', hdot, hlen3'⟩ :=
              validCircuit_extend_dot hLc2
                (fun j : Fin (k0.1 + 1) => M.charpoly.coeff (n - j.1))
                (fun j : Fin (k0.1 + 1) => -(∑ a : Fin n, Rvec a * matVecPow M Cvec (k0.1 - j.1) a))
                (fun j => List.mem_append_left _ (List.mem_append_left _
                  (hsubc _ (List.mem_append_left _ (hsub4 _ (hsub3 _ (hsub2 _ (hMchar ⟨n - j.1, by omega⟩))))))))
                (fun j => List.mem_append_left _ (List.mem_append_left _
                  (hsubc _ (List.mem_append_left _ (hsub4 _ (hnegdot (k0.1 - j.1) (by omega)))))))
            refine ⟨Lc3, hLc3, hsub3', hdot, ?_⟩
            have : k0.1 + 1 ≤ n := by simp [k0]; omega
            omega
          · have hsum_zero : (∑ k : Fin n, if m = n - 1 - k.1 then
                ∑ j : Fin (k.1 + 1), M.charpoly.coeff (n - j.1) *
                  (-(∑ a : Fin n, Rvec a * matVecPow M Cvec (k.1 - j.1) a))
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun k _ => ?_
              have : m ≠ n - 1 - k.1 := by omega
              simp [this]
            rw [hsum_zero]
            exact ⟨Lc2, hLc2, fun _ h => h,
              List.mem_append_left _ (List.mem_append_left _ (hsubc _ hzero4)), by omega⟩
        obtain ⟨Lc3, hLc3, hsub3', hsum3, hlen3'⟩ := hsum_step
        let Lc4 := Lc3 ++ [((if m = 0 then 0 else M.charpoly.coeff (m - 1)) + (-a00) * M.charpoly.coeff m) +
          (∑ k : Fin n, if m = n - 1 - k.1 then
            ∑ j : Fin (k.1 + 1), M.charpoly.coeff (n - j.1) *
              (-(∑ a : Fin n, Rvec a * matVecPow M Cvec (k.1 - j.1) a))
          else 0)]
        have hLc4 : ValidCircuit Lc4 := validCircuit_push_add hLc3
          (hsub3' _ (List.mem_append_right _ (List.mem_singleton_self _))) hsum3
        refine ⟨Lc4, hLc4, fun x hx => List.mem_append_left _ (hsub3' x (List.mem_append_left _ (List.mem_append_left _ (hsubc x hx)))),
          fun q' hq' => ?_, ?_⟩
        · by_cases hlt : q'.1 < m
          · exact List.mem_append_left _ (hsub3' _ (List.mem_append_left _ (List.mem_append_left _ (hprevc q' hlt))))
          · have hqeq : q'.1 = m := by omega
            rw [hqeq, berkowitz_coeff_eq A m]
            exact List.mem_append_right _ (List.mem_singleton_self _)
        · simp only [Lc4, Lc2, Lc1, List.length_append, List.length_singleton] at hlen3' ⊢
          rw [Nat.succ_mul]
          omega
    obtain ⟨Lf, hLf, hsubf, hAchar, hlenf⟩ := hcoeffs (n + 2) le_rfl
    refine ⟨Lf, hLf, fun x hx => hsubf x (List.mem_append_left _ (hsub4 x (hsub3 x (hsub2 x (hsub1 x hx))))),
      fun q => hAchar q q.2, ?_⟩
    simp only [L4z, List.length_append, List.length_singleton] at hlenf
    have hstep_bound :
        12 * n ^ 4 + 12 * n + 2 + n * (n * (2 * n + 1)) + n * (2 * n + 3) + 2 + 1 +
          (n + 2) * (2 * n + 6) ≤
        12 * (n + 1) ^ 4 + 12 * (n + 1) + 2 := by
      have : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
      nlinarith
    omega

/-- `M.charpoly.coeff 0 = (-1)^d * M.det` over ANY `CommRing R`. -/
private theorem charpoly_coeff_zero_eq {R : Type u} [CommRing R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) : M.charpoly.coeff 0 = (-1 : R) ^ d * M.det := by
  have hev : Polynomial.evalRingHom (0 : R) M.charpoly = M.charpoly.coeff 0 :=
    (Polynomial.coeff_zero_eq_eval_zero M.charpoly).symm
  rw [← hev, Matrix.charpoly, RingHom.map_det]
  have hmat : (Polynomial.evalRingHom (0 : R)).mapMatrix (Matrix.charmatrix M) = (-1 : R) • M := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j <;> simp [hij, Matrix.charmatrix, Matrix.scalar_apply, RingHom.mapMatrix_apply]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-- Division-free Samuelson-Berkowitz circuit bound: for any `d × d` matrix `M` over `MvPolynomial V R`
whose entries are degree-≤ 1 polynomials, `M.det` is computed by a circuit of size
`d^2 * (4 * |V| + 3) + 12 * d^4 + 12 * d + 4`. -/
private theorem berkowitz_computes_det_of_deg1 {R : Type u} {V : Type} [CommRing R] [Nontrivial R] [Fintype V]
    {d : ℕ} (M : Matrix (Fin d) (Fin d) (MvPolynomial V R))
    (hdeg : ∀ i j, (M i j).totalDegree ≤ 1) :
    Statement.Computes M.det (d ^ 2 * (4 * Fintype.card V + 3) + 12 * d ^ 4 + 12 * d + 4) := by
  -- Build a circuit containing all d^2 entries of M
  have hentries : ∀ (s : Finset (Fin d × Fin d)), ∃ L, ValidCircuit L ∧
      (∀ p ∈ s, M p.1 p.2 ∈ L) ∧ L.length ≤ s.card * (4 * Fintype.card V + 3) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨[], validCircuit_nil, fun _ h => by simp at h, by simp⟩
    | @insert p s hp ih =>
      obtain ⟨L, hL, hprev, hlen⟩ := ih
      obtain ⟨L', hL', hsub, hmem, hlen'⟩ := validCircuit_extend_deg1 hL (M p.1 p.2) (hdeg p.1 p.2)
      refine ⟨L', hL', fun q hq => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hq with rfl | hqs
        · exact hmem
        · exact hsub _ (hprev q hqs)
      · rw [Finset.card_insert_of_notMem hp, Nat.succ_mul]
        omega
  obtain ⟨L0, hL0, hM0, hlen0⟩ := hentries Finset.univ
  have hcard : (Finset.univ : Finset (Fin d × Fin d)).card = d ^ 2 := by
    simp [sq]
  rw [hcard] at hlen0
  obtain ⟨L1, hL1, _, hchar, hlen1⟩ :=
    validCircuit_extend_charpoly d M hL0 (fun i j => hM0 (i, j) (Finset.mem_univ _))
  have hc0 : M.charpoly.coeff 0 ∈ L1 := hchar ⟨0, Nat.zero_lt_succ d⟩
  have hdet_eq : M.det = (-1 : MvPolynomial V R) ^ d * M.charpoly.coeff 0 := by
    rw [charpoly_coeff_zero_eq, ← mul_assoc, ← mul_pow]
    simp
  -- Push M.det = M.charpoly.coeff 0 (even d) or -(M.charpoly.coeff 0) (odd d) in <= 2 gates
  have hdet_circ : ∃ L2, ValidCircuit L2 ∧ M.det ∈ L2 ∧ L2.length ≤ L1.length + 2 := by
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨L1, hL1, ?_, by omega⟩
      have heven : (-1 : MvPolynomial V R) ^ d = 1 := by
        rw [hk, ← two_mul, pow_mul]; norm_num
      rw [hdet_eq, heven, one_mul]
      exact hc0
    · obtain ⟨L2, hL2, _, hneg, hlen2⟩ := validCircuit_extend_neg hL1 hc0
      refine ⟨L2, hL2, ?_, hlen2⟩
      have hodd : (-1 : MvPolynomial V R) ^ d = -1 := by
        rw [hk, pow_succ, pow_mul]; norm_num
      rw [hdet_eq, hodd, neg_one_mul]
      exact hneg
  obtain ⟨L2, hL2, hmem2, hlen2⟩ := hdet_circ
  have hcomp := computes_of_valid hL2 hmem2
  have hle : L2.length ≤ d ^ 2 * (4 * Fintype.card V + 3) + 12 * d ^ 4 + 12 * d + 4 := by omega
  obtain ⟨l, hl, k, hk, hlk⟩ := hcomp
  refine ⟨fun i => if i < L2.length then l i else 0, fun i hi => ?_, k, lt_of_lt_of_le hk hle, ?_⟩
  · by_cases hlt : i < L2.length
    · simp only [if_pos hlt]
      rcases hl i hlt with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩
      · exact Or.inl ⟨v, hv⟩
      · exact Or.inr (Or.inl ⟨a, ha⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by simp [ha.trans hlt, hb.trans hlt, hab]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by simp [ha.trans hlt, hb.trans hlt, hab]⟩))
    · exact Or.inr (Or.inl ⟨0, by simp [hlt]⟩)
  · simp [hk, hlk]

/-- Border determinantal complexity `d` implies approximating circuit size
`d^2 * (4 * |V| + 3) + 12 * d^4 + 12 * d + 4` over EVERY field (including char 2). -/
private theorem borderDetComplex_implies_approx {F : Type u} {V : Type} [Field F] [Fintype V]
    {f : MvPolynomial V F} {d : ℕ} (h : BorderDetComplex f d) :
    Statement.Approximates f (d ^ 2 * (4 * Fintype.card V + 3) + 12 * d ^ 4 + 12 * d + 4) := by
  obtain ⟨M, hdeg, happrox⟩ := h
  exact ⟨M.det, berkowitz_computes_det_of_deg1 M hdeg, happrox⟩

/-- **Advance A (Formal Closure of Remark N.6):**
Superpolynomial border determinantal complexity (`Beyond (1 / 200) m d`) over EVERY field of
EVERY characteristic (including characteristic 2 via `hc`). -/
theorem remarkN6Theorem : RemarkN6Theorem.{u} := by
  intro p
  obtain ⟨m₀, hm₀⟩ := mainTheoremApproxSharp.{u} p
  -- Require logb 2 m >= 200^3 = 8,000,000 (achieved for all m >= 2^8000000)
  obtain ⟨M1, hM1⟩ := exists_nat_ge ((2 : ℝ) ^ (8000000 : ℕ))
  refine ⟨max (max m₀ M1) 64, fun F _ _ m hm d => ?_⟩
  have hm0 : m₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm1 : M1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm64 : 64 ≤ m := le_trans (le_max_right _ _) hm
  have hcard : Fintype.card (Fin m × Fin m) = m ^ 2 := by simp [sq]
  have hstep : ∀ {f : MvPolynomial (Fin m × Fin m) F},
      (Statement.Approximates f (d ^ 2 * (4 * m ^ 2 + 3) + 12 * d ^ 4 + 12 * d + 4) →
        Statement.Beyond (1 / 40) m (d ^ 2 * (4 * m ^ 2 + 3) + 12 * d ^ 4 + 12 * d + 4)) →
      BorderDetComplex f d → Statement.Beyond (1 / 200) m d := by
    intro f hlow hbd
    have hap := borderDetComplex_implies_approx hbd
    rw [hcard] at hap
    have hb40 := hlow hap
    unfold Statement.Beyond at hb40 ⊢
    by_contra hle
    push Not at hle
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlog : (8000000 : ℝ) ≤ Real.logb 2 m := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hm_pos,
        show (8000000 : ℝ) = ((8000000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hM1.trans (by exact_mod_cast hm1)
    have hcbrt : (200 : ℝ) ≤ Real.logb 2 m ^ (1 / 3 : ℝ) := by
      have h1 : (200 : ℝ) ^ (3 : ℕ) ≤ (Real.logb 2 m ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (Real.logb 2 m ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by linarith)]
        norm_num
        linarith
      nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ Real.logb 2 m by linarith) (1 / 3 : ℝ),
                 sq_nonneg (200 - Real.logb 2 m ^ (1 / 3 : ℝ))]
    set B : ℝ := (m : ℝ) ^ ((1 / 200 : ℝ) * Real.logb 2 m ^ (1 / 3 : ℝ)) with hB
    have hB5 : B ^ (5 : ℕ) = (m : ℝ) ^ ((1 / 40 : ℝ) * Real.logb 2 m ^ (1 / 3 : ℝ)) := by
      rw [hB, ← Real.rpow_natCast _ 5, ← Real.rpow_mul (by linarith)]
      congr 1; ring
    have hm_le_B : (m : ℝ) ≤ B := by
      rw [hB]
      calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) (by linarith)
    have hmax_le : (max d m : ℕ) ≤ B := by
      rcases le_total d m with hdm | hmd
      · rw [Nat.max_eq_right hdm]; exact hm_le_B
      · rw [Nat.max_eq_left hmd]; exact hle
    have hs_le : ((d ^ 2 * (4 * m ^ 2 + 3) + 12 * d ^ 4 + 12 * d + 4 : ℕ) : ℝ) ≤
        ((max d m : ℕ) : ℝ) ^ (5 : ℕ) := by
      set M : ℕ := max d m
      have hdM : d ≤ M := le_max_left d m
      have hmM : m ≤ M := le_max_right d m
      have h64M : 64 ≤ M := le_trans hm64 hmM
      have hnat : d ^ 2 * (4 * m ^ 2 + 3) + 12 * d ^ 4 + 12 * d + 4 ≤ M ^ 5 := by
        have h1 : d ^ 2 * (4 * m ^ 2 + 3) ≤ M ^ 2 * (4 * M ^ 2 + 3 * M ^ 2) := by
          have : 3 ≤ 3 * M ^ 2 := by nlinarith
          exact Nat.mul_le_mul (Nat.pow_le_pow_left hdM 2) (by nlinarith [Nat.pow_le_pow_left hmM 2])
        have h2 : 12 * d ^ 4 ≤ 12 * M ^ 4 := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hdM 4)
        have h3 : 12 * d + 4 ≤ 16 * M ^ 4 := by
          have : M ≤ M ^ 4 := Nat.le_self_pow (by norm_num) M
          have : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
          nlinarith
        have h4 : 35 * M ^ 4 ≤ M ^ 5 := by
          calc 35 * M ^ 4 ≤ M * M ^ 4 := Nat.mul_le_mul_right (M ^ 4) (by omega)
            _ = M ^ 5 := (pow_succ' M 4).symm
        nlinarith
      exact_mod_cast hnat
    have hpow_le : ((max d m : ℕ) : ℝ) ^ (5 : ℕ) ≤ B ^ (5 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le 5
    linarith [hs_le.trans (hpow_le.trans_eq hB5)]
  exact ⟨hstep (hm₀ F m hm0 _).1, fun hne => hstep ((hm₀ F m hm0 _).2 hne)⟩

/-- Over every field, `VNP` is not contained in the border determinantal class `DetVPBar`. -/
theorem borderDetSeparation : BorderDetSeparation.{u} := by
  intro F _ hsub
  have hhc : Solution.ofNc ({ X := fun n => Fin n × Fin n, poly := Nc.genHC F } : Nc.Family F) ∈
      Statement.VNP F := Paper.hc_mem_VNP F
  obtain ⟨a, ha⟩ := hsub hhc
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨m₀, hm₀⟩ := remarkN6Theorem.{u} p
  obtain ⟨m, hm1, hm2⟩ := Paper.exists_beyond_poly (show (0 : ℝ) < 1 / 200 by norm_num) m₀ a
  have hbd : BorderDetComplex (Statement.hc F m) (m ^ a + a) := (ha m).2.2
  exact hm2 ((hm₀ F m hm1 (m ^ a + a)).1 hbd)

/-- Broken-model negative control: 2x2 determinant does not equal permanent over Z. -/
theorem neg_ctrl_det_ne_perm :
    (Matrix.of ![![(1 : ℤ), 1], ![1, 1]]).det ≠
      ∑ σ : Equiv.Perm (Fin 2), ∏ i, (Matrix.of ![![(1 : ℤ), 1], ![1, 1]]) (σ i) i := by
  decide

end AdvanceA

end ExtensionSolution

