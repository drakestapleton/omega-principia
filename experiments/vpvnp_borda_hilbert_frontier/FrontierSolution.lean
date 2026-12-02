/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
FrontierSolution.lean -- Formal Lean 4.33.1 + nanoda proofs for Paper #74:
  Pillar 1: Dyadic Barycenter Theorem for hexp + Borda-Permutation Root-System Embedding
            of A_{k-1} (pvec) achieving c * hexp φ (pvec) ≤ √(3/2 * k) + ε.
  Pillar 2: Asymmetric Optimal Balanced Hubs + Tight Projection (pad = 1/8):
            - MainTheoremUltraSharp & MainTheoremApproxUltraSharp: c = 1/20 (128,000x vs 1/1600^2, 2x Paper #73)
            - RemarkN6UltraSharp: BorderDetComplex Beyond (1/80) m d (32,000x vs 1/1600^2, 2.5x Paper #73)
  Pillar 3: Exact Mat_2(F_2) Walsh-Fourier Sum-of-Squares Hilbert Contraction:
            - euclidean_mat2_contracts: D(2) ≤ √(3/2) D(1) for every Euclidean embedding
            - remarkD3_sharp_mu2: √rk(A - B) on Mat_2(F_2) is non-Euclidean (sharpening Remark D.3 to μ = 2)
            - hilbertian_forces_contracting_and_upgrade: AllPricesEuclidean2 K → Contracting K + 2^(c (log m)^2 / log log m) upgrade
            - neg_ctrl_rank_violates_hilbert_contraction: broken-model negative control
-/
import Mathlib
import Statement
import Paper.Approximate
import Solution

open MvPolynomial Finset

universe u

namespace FrontierSolution

/-! ### Exact matching definitions (must match FrontierChallenge definitionally) -/

/-- `f` has border determinantal complexity at most `d`: there is a `d × d` matrix of
degree-≤ 1 polynomials over `LaurentSeries F` whose determinant approximates `f`. -/
def BorderDetComplex {F : Type u} {V : Type} [Field F] [Fintype V]
    (f : MvPolynomial V F) (d : ℕ) : Prop :=
  ∃ M : Matrix (Fin d) (Fin d) (MvPolynomial V (LaurentSeries F)),
    (∀ i j, (M i j).totalDegree ≤ 1) ∧
    ∀ (u : V →₀ ℕ) (i : ℤ), i ≤ 0 →
      (MvPolynomial.coeff u M.det).coeff i = if i = 0 then MvPolynomial.coeff u f else 0

/-- Every price over `K` on `Mat_2(F_2)` embeds isometrically into some Euclidean space. -/
def AllPricesEuclidean2 (K : Type) [Field K] : Prop :=
  ∀ w : Nc.Flag.Mt 2 → Nc.Flag.Mt 2 → ℝ, Nc.Price.IsPrice K w →
    ∃ (d : ℕ) (f : Nc.Flag.Mt 2 → EuclideanSpace ℝ (Fin d)), ∀ a b, w a b = dist (f a) (f b)

/-- **Pillar 2 (Exact Ultra-Sharp Main Theorem, `c = 1/20`, 128,000x vs `1/1600^2`, 2x Paper #73):** -/
def MainTheoremUltraSharp : Prop :=
  ∀ p : ℕ, ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
    (Statement.Computes (Statement.hc F m) s → Statement.Beyond (1 / 20) m s) ∧
    (p ≠ 2 → Statement.Computes (Statement.perm F m) s → Statement.Beyond (1 / 20) m s)

/-- **Pillar 2 (Approximate Ultra-Sharp Main Theorem, `c = 1/20`, 128,000x vs `1/1600^2`):** -/
def MainTheoremApproxUltraSharp : Prop :=
  ∀ p : ℕ, ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
    (Statement.Approximates (Statement.hc F m) s → Statement.Beyond (1 / 20) m s) ∧
    (p ≠ 2 → Statement.Approximates (Statement.perm F m) s → Statement.Beyond (1 / 20) m s)

/-- **Pillar 2 (Ultra-Sharp Remark N.6, `c = 1/80`, 32,000x vs `1/1600^2`, 2.5x Paper #73):** -/
def RemarkN6UltraSharp : Prop :=
  ∀ p : ℕ, ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ d : ℕ,
    (BorderDetComplex (Statement.hc F m) d → Statement.Beyond (1 / 80) m d) ∧
    (p ≠ 2 → BorderDetComplex (Statement.perm F m) d → Statement.Beyond (1 / 80) m d)

/-! ============================================================================
    PART 1: PILLAR 1 — DYADIC BARYCENTER & BORDA-PERMUTATION ROOT-SYSTEM EMBEDDING
    ============================================================================ -/

section Pillar12

open Paper Nc Nc.Price Nc.CaseI Ov

/-- Binary midpoint tree of depth `m` averaging `2^m` maps `f : (Fin m → Bool) → I → E`. -/
private noncomputable def dyadicAvg {I : Type} {k : ℕ} :
    (m : ℕ) → ((Fin m → Bool) → I → EuclideanSpace ℝ (Fin k)) → I → EuclideanSpace ℝ (Fin k)
  | 0, f, i => f Fin.elim0 i
  | m + 1, f, i =>
      midpoint ℝ (dyadicAvg m (fun s => f (Fin.cons true s)) i)
                 (dyadicAvg m (fun s => f (Fin.cons false s)) i)

/-- The finite set of all intermediate Euclidean points appearing in the depth-`m` midpoint tree. -/
private noncomputable def dyadicPts {I : Type} [Fintype I] {k : ℕ} :
    (m : ℕ) → ((Fin m → Bool) → I → EuclideanSpace ℝ (Fin k)) → Finset (EuclideanSpace ℝ (Fin k))
  | 0, f => univ.image (f Fin.elim0)
  | m + 1, f =>
      univ.image (dyadicAvg (m + 1) f) ∪
        dyadicPts m (fun s => f (Fin.cons true s)) ∪
        dyadicPts m (fun s => f (Fin.cons false s))

private theorem dyadicAvg_mem_dyadicPts {I : Type} [Fintype I] {k : ℕ} :
    ∀ (m : ℕ) (f : (Fin m → Bool) → I → EuclideanSpace ℝ (Fin k)) (i : I),
      dyadicAvg m f i ∈ dyadicPts m f
  | 0, f, i => mem_image_of_mem _ (mem_univ i)
  | m + 1, f, i => mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))

private theorem dyadicAvg_eq_sum {I : Type} {k : ℕ} :
    ∀ (m : ℕ) (f : (Fin m → Bool) → I → EuclideanSpace ℝ (Fin k)) (i : I),
      dyadicAvg m f i = ((2 : ℝ) ^ m)⁻¹ • ∑ s : Fin m → Bool, f s i
  | 0, f, i => by
      simp only [dyadicAvg, pow_zero, inv_one, one_smul]
      rw [Fintype.sum_unique]
      congr 1
  | m + 1, f, i => by
      rw [dyadicAvg, midpoint_eq_smul_add, dyadicAvg_eq_sum m, dyadicAvg_eq_sum m]
      have hsplit : ∑ s : Fin (m + 1) → Bool, f s i =
          (∑ s : Fin m → Bool, f (Fin.cons true s) i) +
          (∑ s : Fin m → Bool, f (Fin.cons false s) i) := by
        let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun s => (s 0, fun j => s j.succ)
            left_inv := fun ⟨b, s⟩ => Prod.ext rfl (by ext j; simp)
            right_inv := fun s => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
        rfl
      rw [hsplit, ← smul_add, smul_smul, pow_succ, mul_inv, mul_comm ((2 : ℝ) ^ m)⁻¹, invOf_eq_inv]

/-- Induction over the depth-`m` binary midpoint tree using `Paper.hexp_convex`. -/
private theorem dyadicAvg_hexp_le {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin k))}
    (φ : Spec K V) {c δ εs D : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hφ : ∀ u v : V, |dist u.1 v.1 - c * φ.e u v| < δ)
    (hconv : ∀ a b m : I → V,
      (∀ i, dist (m i).1 (a i).1 ≤ dist (a i).1 (b i).1 / 2) →
      (∀ i, dist (m i).1 (b i).1 ≤ dist (a i).1 (b i).1 / 2) →
      c * hexp φ m ≤ (c * hexp φ a + c * hexp φ b) / 2 + εs) :
    ∀ (m : ℕ) (f : (Fin m → Bool) → I → EuclideanSpace ℝ (Fin k))
      (hsub : dyadicPts m f ⊆ V)
      (htwo : ∀ s, ∃ u v : V, dist u.1 v.1 ≤ D ∧ ∀ i, f s i = u.1 ∨ f s i = v.1),
      c * hexp φ (fun i => ⟨dyadicAvg m f i, hsub (dyadicAvg_mem_dyadicPts m f i)⟩) ≤
        D + δ + m * εs
  | 0, f, hsub, htwo => by
      obtain ⟨u, v, huv, hmem⟩ := htwo Fin.elim0
      have h1 : hexp φ (fun i => ⟨dyadicAvg 0 f i, hsub (dyadicAvg_mem_dyadicPts 0 f i)⟩) ≤ φ.e u v :=
        hexp_le_of_two φ _ u v fun i => by
          rcases hmem i with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
      have h2 := (abs_lt.1 (hφ u v)).1
      have h3 := mul_le_mul_of_nonneg_left h1 hc
      simp only [Nat.cast_zero, zero_mul, add_zero]
      linarith
  | m + 1, f, hsub, htwo => by
      let fT : (Fin m → Bool) → I → EuclideanSpace ℝ (Fin k) := fun s => f (Fin.cons true s)
      let fF : (Fin m → Bool) → I → EuclideanSpace ℝ (Fin k) := fun s => f (Fin.cons false s)
      have hsubT : dyadicPts m fT ⊆ V :=
        (subset_union_right.trans subset_union_left).trans hsub
      have hsubF : dyadicPts m fF ⊆ V := subset_union_right.trans hsub
      let a : I → V := fun i => ⟨dyadicAvg m fT i, hsubT (dyadicAvg_mem_dyadicPts m fT i)⟩
      let b : I → V := fun i => ⟨dyadicAvg m fF i, hsubF (dyadicAvg_mem_dyadicPts m fF i)⟩
      let mid : I → V := fun i => ⟨dyadicAvg (m + 1) f i, hsub (dyadicAvg_mem_dyadicPts (m + 1) f i)⟩
      have ha : ∀ i, dist (mid i).1 (a i).1 ≤ dist (a i).1 (b i).1 / 2 := fun i => by
        change dist (midpoint ℝ (a i).1 (b i).1) (a i).1 ≤ dist (a i).1 (b i).1 / 2
        rw [dist_midpoint_left, Real.norm_ofNat, div_eq_inv_mul]
      have hb : ∀ i, dist (mid i).1 (b i).1 ≤ dist (a i).1 (b i).1 / 2 := fun i => by
        change dist (midpoint ℝ (a i).1 (b i).1) (b i).1 ≤ dist (a i).1 (b i).1 / 2
        rw [dist_midpoint_right, Real.norm_ofNat, div_eq_inv_mul]
      have hstep := hconv a b mid ha hb
      have ihT := dyadicAvg_hexp_le φ hc hδ hφ hconv m fT hsubT (fun s => htwo (Fin.cons true s))
      have ihF := dyadicAvg_hexp_le φ hc hδ hφ hconv m fF hsubF (fun s => htwo (Fin.cons false s))
      push_cast
      linarith

/-- Sum of squared centered ramp coordinates `∑_{i=0}^{k-1} ((k-1)/2 - i)^2 = k(k^2 - 1)/12`. -/
private theorem sum_centered_sq (k : ℕ) :
    ∑ i : Fin k, (((k : ℝ) - 1) / 2 - (i : ℕ)) ^ 2 = (k : ℝ) * ((k : ℝ) ^ 2 - 1) / 12 := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have hshift : ∑ i : Fin n, ((((n + 1 : ℕ) : ℝ) - 1) / 2 - (i : ℕ)) ^ 2 =
          ∑ i : Fin n, (((n : ℝ) - 1) / 2 - (i : ℕ)) ^ 2 +
          ∑ i : Fin n, (((n : ℝ) - 1) / 2 - (i : ℕ)) +
          (n : ℝ) / 4 := by
        have hterm : ∀ i : Fin n, ((((n + 1 : ℕ) : ℝ) - 1) / 2 - (i : ℕ)) ^ 2 =
            (((n : ℝ) - 1) / 2 - (i : ℕ)) ^ 2 + (((n : ℝ) - 1) / 2 - (i : ℕ)) + 1 / 4 := by
          intro i; push_cast; ring
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      have hzero : ∑ i : Fin n, (((n : ℝ) - 1) / 2 - (i : ℕ)) = 0 := by
        have hrev : ∑ i : Fin n, ((i : ℕ) : ℝ) = ∑ i : Fin n, ((n - 1 - (i : ℕ) : ℕ) : ℝ) :=
          Fintype.sum_equiv (Fin.revPerm) _ _ fun i => by
            congr 1
            have : (Fin.revPerm i : ℕ) = n - (i : ℕ) - 1 := by simp [Fin.revPerm, Fin.rev]; omega
            omega
        have hpair : ∑ i : Fin n, (((i : ℕ) : ℝ) + ((n - 1 - (i : ℕ) : ℕ) : ℝ)) =
            (n : ℝ) * ((n : ℝ) - 1) := by
          cases n with
          | zero => simp
          | succ m =>
              have : ∀ i : Fin (m + 1), ((i : ℕ) : ℝ) + (((m + 1) - 1 - (i : ℕ) : ℕ) : ℝ) =
                  ((m + 1 : ℕ) : ℝ) - 1 := by
                intro i
                have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.1 i.2
                have : (m + 1) - 1 - (i : ℕ) = m - (i : ℕ) := by omega
                rw [this, Nat.cast_sub hi]
                push_cast; ring
              simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.sum_add_distrib, ← hrev] at hpair
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [hshift, ih, hzero]
      push_cast
      ring

/-- Sum of `|y - x|` over all pairs `x, y : Fin k` equals `k(k^2 - 1)/3`. -/
private theorem sum_abs_sub_fin (k : ℕ) :
    ∑ x : Fin k, ∑ y : Fin k, |((y : ℕ) : ℝ) - (x : ℕ)| = (k : ℝ) * ((k : ℝ) ^ 2 - 1) / 3 := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have h1 : ∀ x : Fin n, ∑ y : Fin (n + 1), |((y : ℕ) : ℝ) - ((x.castSucc : Fin (n + 1)) : ℕ)| =
          (∑ y : Fin n, |((y : ℕ) : ℝ) - (x : ℕ)|) + ((n : ℝ) - (x : ℕ)) := by
        intro x
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast x.2.le))]
      have h2 : ∑ y : Fin (n + 1), |((y : ℕ) : ℝ) - ((Fin.last n : Fin (n + 1)) : ℕ)| =
          ∑ y : Fin n, ((n : ℝ) - (y : ℕ)) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, sub_self, abs_zero, add_zero]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast y.2.le))]
      have hsum_id : ∑ x : Fin n, ((n : ℝ) - (x : ℕ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
        have : 2 * ∑ x : Fin n, ((x : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          clear ih h1 h2
          induction n with
          | zero => simp
          | succ m ihm =>
              rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; push_cast; linarith
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      simp only [h1, h2, Finset.sum_add_distrib, ih, hsum_id]
      push_cast
      ring

/-- Exact sum `∑_{π ∈ S_k} |π b - π a| = k! * (k + 1) / 3` for any `a ≠ b`. -/
private theorem sum_abs_perm {k : ℕ} (hk : 2 ≤ k) {a b : Fin k} (hab : a ≠ b) :
    ∑ π : Equiv.Perm (Fin k), |((π b : ℕ) : ℝ) - (π a : ℕ)| =
      (Nat.factorial k : ℝ) * ((k : ℝ) + 1) / 3 := by
  classical
  have hfib : ∀ p₁ p₂ : {p : Fin k × Fin k // p.1 ≠ p.2},
      (univ.filter fun π : Equiv.Perm (Fin k) => (π a, π b) = p₁.1).card =
      (univ.filter fun π : Equiv.Perm (Fin k) => (π a, π b) = p₂.1).card := by
    intro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩
    obtain ⟨τ, hτx, hτy⟩ : ∃ τ : Equiv.Perm (Fin k), τ x₁ = x₂ ∧ τ y₁ = y₂ := by
      let s1 : Equiv.Perm (Fin k) := Equiv.swap x₁ x₂
      let s2 : Equiv.Perm (Fin k) := Equiv.swap (s1 y₁) y₂
      refine ⟨s2 * s1, ?_, ?_⟩
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, s1, Equiv.swap_apply_left, s2]
        have hne1 : s1 y₁ ≠ x₂ := by
          intro heq
          have : y₁ = x₁ := s1.injective (heq.trans (Equiv.swap_apply_left x₁ x₂).symm)
          exact h₁ this.symm
        exact Equiv.swap_apply_of_ne_of_ne hne1.symm (show x₂ ≠ y₂ from h₂)
      · simp [s2]
    refine Finset.card_bij (fun π _ => τ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, Equiv.Perm.coe_mul, Function.comp_apply] at hπ ⊢
      exact ⟨by rw [hπ.1, hτx], by rw [hπ.2, hτy]⟩
    · intro π₁ _ π₂ _ heq
      exact mul_left_cancel heq
    · intro π hπ
      refine ⟨τ⁻¹ * π, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, Equiv.Perm.coe_mul, Function.comp_apply] at hπ ⊢
      exact ⟨by rw [hπ.1, ← hτx]; exact Equiv.symm_apply_apply τ x₁,
             by rw [hπ.2, ← hτy]; exact Equiv.symm_apply_apply τ y₁⟩
  have hcard_pairs : Fintype.card {p : Fin k × Fin k // p.1 ≠ p.2} = k * (k - 1) := by
    have hcompl : (univ.filter fun p : Fin k × Fin k => p.1 = p.2).card = k := by
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => mem_univ _) ?_ ?_ |>.trans (Fintype.card_fin k)
      · intro p₁ h₁ p₂ h₂ heq
        simp only [mem_filter, mem_univ, true_and] at h₁ h₂
        exact Prod.ext heq (h₁.symm.trans (heq.trans h₂))
      · intro x _
        exact ⟨(x, x), by simp, rfl⟩
    have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k × Fin k)))
      (p := fun p => p.1 = p.2)
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, hcompl] at htot
    rw [Fintype.card_subtype]
    have hflt_eq : (univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2) =
        (univ.filter fun p : Fin k × Fin k => ¬ p.1 = p.2) := rfl
    rw [hflt_eq]
    have : k * k = k + k * (k - 1) := by
      cases k with
      | zero => simp
      | succ m => simp [Nat.mul_succ]; ring
    omega
  let p0 : {p : Fin k × Fin k // p.1 ≠ p.2} := ⟨(a, b), hab⟩
  let fibCard : ℕ := (univ.filter fun π : Equiv.Perm (Fin k) => (π a, π b) = p0.1).card
  have hfib_mul : k * (k - 1) * fibCard = Nat.factorial k := by
    have hsum_fib : ∑ p : {p : Fin k × Fin k // p.1 ≠ p.2},
        (univ.filter fun π : Equiv.Perm (Fin k) => (π a, π b) = p.1).card =
        Fintype.card (Equiv.Perm (Fin k)) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext π; simp only [mem_biUnion, mem_univ, mem_filter, true_and, iff_true]
        exact ⟨⟨(π a, π b), fun h => hab (π.injective h)⟩, rfl⟩
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro π h₁ h₂
        simp only [mem_filter, mem_univ, true_and] at h₁ h₂
        exact hne (Subtype.ext (h₁.symm.trans h₂))
    have hconst : ∑ p : {p : Fin k × Fin k // p.1 ≠ p.2},
        (univ.filter fun π : Equiv.Perm (Fin k) => (π a, π b) = p.1).card =
        k * (k - 1) * fibCard := by
      rw [Finset.sum_congr rfl fun p _ => hfib p p0, Finset.sum_const, Finset.card_univ,
        hcard_pairs, smul_eq_mul]
    rw [hconst, Fintype.card_perm, Fintype.card_fin] at hsum_fib
    exact hsum_fib
  have hgrp : ∑ π : Equiv.Perm (Fin k), |((π b : ℕ) : ℝ) - (π a : ℕ)| =
      ∑ p : {p : Fin k × Fin k // p.1 ≠ p.2},
        (fibCard : ℝ) * |((p.1.2 : ℕ) : ℝ) - (p.1.1 : ℕ)| := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin k) =>
        (⟨(π a, π b), fun h => hab (π.injective h)⟩ : {p : Fin k × Fin k // p.1 ≠ p.2}))
        (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hval : ∀ π ∈ univ.filter (fun π : Equiv.Perm (Fin k) =>
        (⟨(π a, π b), fun h => hab (π.injective h)⟩ : {p : Fin k × Fin k // p.1 ≠ p.2}) = p),
        |((π b : ℕ) : ℝ) - (π a : ℕ)| = |((p.1.2 : ℕ) : ℝ) - (p.1.1 : ℕ)| := by
      intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ
      have hpeq : (π a, π b) = p.1 := congrArg Subtype.val hπ
      rw [show (p.1).1 = π a from (congrArg Prod.fst hpeq).symm,
          show (p.1).2 = π b from (congrArg Prod.snd hpeq).symm]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hflt : (univ.filter fun π : Equiv.Perm (Fin k) =>
        (⟨(π a, π b), fun h => hab (π.injective h)⟩ : {p : Fin k × Fin k // p.1 ≠ p.2}) = p).card = fibCard := by
      have : (univ.filter fun π : Equiv.Perm (Fin k) =>
          (⟨(π a, π b), fun h => hab (π.injective h)⟩ : {p : Fin k × Fin k // p.1 ≠ p.2}) = p) =
          univ.filter (fun π : Equiv.Perm (Fin k) => (π a, π b) = p.1) := by
        ext π; simp [Subtype.ext_iff]
      rw [this]
      exact hfib p p0
    rw [hflt]
  rw [hgrp, ← Finset.mul_sum]
  have hall : ∑ p : {p : Fin k × Fin k // p.1 ≠ p.2}, |((p.1.2 : ℕ) : ℝ) - (p.1.1 : ℕ)| =
      ∑ x : Fin k, ∑ y : Fin k, |((y : ℕ) : ℝ) - (x : ℕ)| := by
    have hsub : ∑ p : {p : Fin k × Fin k // p.1 ≠ p.2}, |((p.1.2 : ℕ) : ℝ) - (p.1.1 : ℕ)| =
        ∑ p ∈ (univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≠ p.2), |((p.2 : ℕ) : ℝ) - (p.1 : ℕ)| := by
      refine Finset.sum_bij (fun p _ => p.1) (fun p _ => by simp [p.2])
        (fun _ _ _ _ h => Subtype.ext h) (fun p hp => ⟨⟨p, by simp at hp; exact hp⟩, mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub, ← Fintype.sum_prod_type']
    refine Finset.sum_subset (subset_univ _) fun p _ hp => ?_
    simp only [mem_filter, mem_univ, true_and, not_not] at hp
    rw [hp, sub_self, abs_zero]
  rw [hall, sum_abs_sub_fin]
  have hfibR : (k : ℝ) * ((k : ℝ) - 1) * (fibCard : ℝ) = (Nat.factorial k : ℝ) := by
    have : ((k * (k - 1) * fibCard : ℕ) : ℝ) = (Nat.factorial k : ℝ) := by exact_mod_cast hfib_mul
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
    exact this
  rw [← hfibR]
  ring

/-- The Borda-permutation vector `v_π ∈ ℝ^k`: `(v_π)_a = 3/((k+1)√2) * ((k-1)/2 - π(a))`. -/
private noncomputable def bordaVec (k : ℕ) (π : Equiv.Perm (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun a => (3 / (((k : ℝ) + 1) * √2)) * (((k : ℝ) - 1) / 2 - (π a : ℕ))

private theorem dist_bordaVec_neg_le {k : ℕ} (hk : 2 ≤ k) (π : Equiv.Perm (Fin k)) :
    dist (bordaVec k π) (-(bordaVec k π)) ≤ √(3 / 2 * (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnorm_sq : ‖bordaVec k π‖ ^ 2 = (3 / 8 : ℝ) * (k : ℝ) * ((k : ℝ) - 1) / ((k : ℝ) + 1) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ a : Fin k, ‖bordaVec k π a‖ ^ 2 =
        (9 / (2 * ((k : ℝ) + 1) ^ 2)) * (((k : ℝ) - 1) / 2 - (π a : ℕ)) ^ 2 := by
      intro a
      simp only [bordaVec, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    simp only [hterm, ← Finset.mul_sum]
    have hperm : ∑ a : Fin k, (((k : ℝ) - 1) / 2 - (π a : ℕ)) ^ 2 =
        ∑ i : Fin k, (((k : ℝ) - 1) / 2 - (i : ℕ)) ^ 2 :=
      Fintype.sum_equiv π _ _ fun _ => rfl
    rw [hperm, sum_centered_sq]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, hnorm_sq]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  rw [mul_div_assoc', div_le_iff₀ hk1]
  nlinarith

/-- For `a ≠ b`, the Borda average over all `π ∈ S_k` equals `(k! : ℝ) • pvec a b` exactly. -/
private theorem sum_borda_eq_pvec {k : ℕ} (hk : 2 ≤ k) {a b : Fin k} (hab : a ≠ b) :
    ∑ π : Equiv.Perm (Fin k), (if π a < π b then (1 : ℝ) else -1) • bordaVec k π =
      (Nat.factorial k : ℝ) • pvec a b := by
  classical
  let sw : Equiv.Perm (Fin k) := Equiv.swap a b
  have hsw_a : ∀ π : Equiv.Perm (Fin k), (π * sw) a = π b := fun π => by simp [sw]
  have hsw_b : ∀ π : Equiv.Perm (Fin k), (π * sw) b = π a := fun π => by simp [sw]
  have hsw_sign : ∀ π : Equiv.Perm (Fin k),
      (if (π * sw) a < (π * sw) b then (1 : ℝ) else -1) = -(if π a < π b then (1 : ℝ) else -1) := by
    intro π
    rw [hsw_a, hsw_b]
    have hne : π a ≠ π b := fun h => hab (π.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le)]
    · rw [if_neg (not_lt.2 h.le), if_pos h]; norm_num
  have hsum_abs := sum_abs_perm hk hab
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hsq2 : √(2 : ℝ) ≠ 0 := by positivity
  ext c
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, bordaVec]
  by_cases hca : c = a
  · rw [hca]
    have hpair : 2 * ∑ π : Equiv.Perm (Fin k),
        (if π a < π b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - (π a : ℕ)) =
        ∑ π : Equiv.Perm (Fin k), |((π b : ℕ) : ℝ) - (π a : ℕ)| := by
      have hrev : ∑ π : Equiv.Perm (Fin k),
          (if π a < π b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - (π a : ℕ)) =
          ∑ π : Equiv.Perm (Fin k),
          (if (π * sw) a < (π * sw) b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - ((π * sw) a : ℕ)) :=
        (Fintype.sum_equiv (Equiv.mulRight sw)
          (fun π => (if (π * sw) a < (π * sw) b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - ((π * sw) a : ℕ)))
          (fun π => (if π a < π b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - (π a : ℕ)))
          fun _ => rfl).symm
      rw [two_mul]
      nth_rw 2 [hrev]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [hsw_sign, hsw_a]
      have hne : π a ≠ π b := fun h => hab (π.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · rw [if_pos h, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h.le))]; ring
      · rw [if_neg (not_lt.2 h.le), abs_of_neg (sub_neg.2 (by exact_mod_cast h))]; ring
    have hmul_sum : ∑ π : Equiv.Perm (Fin k),
        (if π a < π b then (1 : ℝ) else -1) *
          (3 / (((k : ℝ) + 1) * √2) * (((k : ℝ) - 1) / 2 - (π a : ℕ))) =
        3 / (((k : ℝ) + 1) * √2) *
          ∑ π : Equiv.Perm (Fin k), (if π a < π b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - (π a : ℕ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ => by ring
    rw [hmul_sum]
    have hpvec_a : pvec a b a = 1 / (2 * √2) := by
      simp [pvec, uvec, hab, PiLp.single_apply]
      ring
    rw [hpvec_a]
    have hlin : ∑ π : Equiv.Perm (Fin k), (if π a < π b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - (π a : ℕ)) =
        (Nat.factorial k : ℝ) * ((k : ℝ) + 1) / 6 := by linarith
    rw [hlin]
    field_simp
    ring
  · by_cases hcb : c = b
    · rw [hcb]
      have hpair : 2 * ∑ π : Equiv.Perm (Fin k),
          (if π a < π b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - (π b : ℕ)) =
          -(∑ π : Equiv.Perm (Fin k), |((π b : ℕ) : ℝ) - (π a : ℕ)|) := by
        have hrev : ∑ π : Equiv.Perm (Fin k),
            (if π a < π b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - (π b : ℕ)) =
            ∑ π : Equiv.Perm (Fin k),
            (if (π * sw) a < (π * sw) b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - ((π * sw) b : ℕ)) :=
          (Fintype.sum_equiv (Equiv.mulRight sw)
            (fun π => (if (π * sw) a < (π * sw) b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - ((π * sw) b : ℕ)))
            (fun π => (if π a < π b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - (π b : ℕ)))
            fun _ => rfl).symm
        rw [two_mul]
        nth_rw 2 [hrev]
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [hsw_sign, hsw_b]
        have hne : π a ≠ π b := fun h => hab (π.injective h)
        rcases lt_or_gt_of_ne hne with h | h
        · rw [if_pos h, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h.le))]; ring
        · rw [if_neg (not_lt.2 h.le), abs_of_neg (sub_neg.2 (by exact_mod_cast h))]; ring
      have hmul_sum : ∑ π : Equiv.Perm (Fin k),
          (if π a < π b then (1 : ℝ) else -1) *
            (3 / (((k : ℝ) + 1) * √2) * (((k : ℝ) - 1) / 2 - (π b : ℕ))) =
          3 / (((k : ℝ) + 1) * √2) *
            ∑ π : Equiv.Perm (Fin k), (if π a < π b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - (π b : ℕ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ => by ring
      rw [hmul_sum]
      have hpvec_b : pvec a b b = -(1 / (2 * √2)) := by
        simp [pvec, uvec, hab, Ne.symm hab, PiLp.single_apply]
        ring
      rw [hpvec_b]
      have hlin : ∑ π : Equiv.Perm (Fin k), (if π a < π b then (1 : ℝ) else -1) * (((k : ℝ) - 1) / 2 - (π b : ℕ)) =
          -((Nat.factorial k : ℝ) * ((k : ℝ) + 1) / 6) := by linarith
      rw [hlin]
      field_simp
      ring
    · have hpvec_c : pvec a b c = 0 := by
        simp [pvec, uvec, hca, hcb, PiLp.single_apply, Ne.symm hca, Ne.symm hcb]
      rw [hpvec_c, mul_zero]
      have hrev : ∑ π : Equiv.Perm (Fin k),
          (if π a < π b then (1 : ℝ) else -1) *
            (3 / (((k : ℝ) + 1) * √2) * (((k : ℝ) - 1) / 2 - (π c : ℕ))) =
          -(∑ π : Equiv.Perm (Fin k),
          (if π a < π b then (1 : ℝ) else -1) *
            (3 / (((k : ℝ) + 1) * √2) * (((k : ℝ) - 1) / 2 - (π c : ℕ)))) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun π => ?_
        have hswc : (π * sw) c = π c := by simp [sw, Equiv.swap_apply_of_ne_of_ne hca hcb]
        change (if π a < π b then (1 : ℝ) else -1) * (3 / (((k : ℝ) + 1) * √2) * (((k : ℝ) - 1) / 2 - (π c : ℕ))) =
          -((if (π * sw) a < (π * sw) b then (1 : ℝ) else -1) * (3 / (((k : ℝ) + 1) * √2) * (((k : ℝ) - 1) / 2 - ((π * sw) c : ℕ))))
        rw [hsw_sign, hswc]; ring
      linarith

/-- **Pillar 1 (Borda-Permutation Root-System Embedding Theorem):**
In the flat case, for any finite `V ⊆ ℝ^k` containing `lowerPos` (`pvec`), there exist a spectral
point `φ` on `V` and `c ≥ 0` matching Euclidean distances within `ε` and bounding
`c * hexp φ (lowerPos) ≤ √(3/2 * k) + ε`. -/
private theorem prop_borda_pvec {K : Type} [Field K] (hK : Flat K) {k : ℕ} (hk : 2 ≤ k)
    (V : Finset (EuclideanSpace ℝ (Fin k)))
    (hPV : univ.image (lowerPos (k := k)) ⊆ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : Spec K V) (c : ℝ), 0 ≤ c ∧ (∀ x y : V, |c * φ.e x y - dist x y| < ε) ∧
      c * hexp φ (fun e : End k => (⟨lowerPos e, hPV (mem_image_of_mem _ (mem_univ e))⟩ : V)) ≤
        √(3 / 2 * (k : ℝ)) + ε := by
  classical
  let N : ℕ := Nat.factorial k
  have hNpos : 0 < N := Nat.factorial_pos k
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  let nEnds : ℕ := Fintype.card (End k)
  let D : ℝ := √(3 / 2 * (k : ℝ))
  have hDpos : 0 < D := by positivity
  -- Choose M ≥ 1 so that (N / 2^M) * (D + 1) * (nEnds + 1) < ε / 4
  obtain ⟨M0, hM0⟩ := exists_nat_gt (4 * (N : ℝ) * (D + 1) * ((nEnds : ℝ) + 1) / ε)
  let M : ℕ := M0 + 1
  have h2M_gt : 4 * (N : ℝ) * (D + 1) * ((nEnds : ℝ) + 1) / ε < (2 : ℝ) ^ M := by
    have h1 : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self (n := M)
    have h2 : (M0 : ℝ) < M := by simp [M]
    linarith
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  -- Enumerate (Fin M → Bool) as Fin (2^M) and Equiv.Perm (Fin k) as Fin N
  let eB : (Fin M → Bool) ≃ Fin (2 ^ M) :=
    (Fintype.equivFin (Fin M → Bool)).trans (finCongr (by simp [Fintype.card_pi]))
  let ePerm : Equiv.Perm (Fin k) ≃ Fin N :=
    (Fintype.equivFin (Equiv.Perm (Fin k))).trans (finCongr (by simp [N, Fintype.card_perm, Fintype.card_fin]))
  let q : ℕ := 2 ^ M / N
  let r : ℕ := 2 ^ M % N
  have hqr : q * N + r = 2 ^ M := by
    have := Nat.div_add_mod (2 ^ M) N
    rw [mul_comm] at this
    exact this
  have hrlt : r < N := Nat.mod_lt _ hNpos
  -- Assign each leaf s : Fin M → Bool a permutation permOf s ∈ S_k:
  -- indices 0 .. q*N - 1 cover each permutation exactly q times; remainder r indices use 1.
  let permOf : (Fin M → Bool) → Equiv.Perm (Fin k) := fun s =>
    let idx := (eB s).1
    if idx < q * N then ePerm.symm ⟨idx % N, Nat.mod_lt _ hNpos⟩ else 1
  let leaf : (Fin M → Bool) → End k → EuclideanSpace ℝ (Fin k) := fun s e =>
    let π := permOf s
    let a := if e.2 = 0 then e.1.1.1 else e.1.1.2
    let b := if e.2 = 0 then e.1.1.2 else e.1.1.1
    (if π a < π b then (1 : ℝ) else -1) • bordaVec k π
  -- Distance between dyadicAvg M leaf e and lowerPos e is < ε / (4 * (nEnds + 1))
  have happrox : ∀ e : End k, dist (dyadicAvg M leaf e) (lowerPos e) < ε / (4 * ((nEnds : ℝ) + 1)) := by
    intro e
    let a := if e.2 = 0 then e.1.1.1 else e.1.1.2
    let b := if e.2 = 0 then e.1.1.2 else e.1.1.1
    have he2 : e.2 = 0 ∨ e.2 = 1 := by
      have := e.2.2; omega
    have hab : a ≠ b := by
      rcases he2 with h0 | h1
      · simp [a, b, h0]; exact e.1.2.ne
      · simp [a, b, h1]; exact e.1.2.ne'
    have hlow : lowerPos e = pvec a b := by
      rcases he2 with h0 | h1
      · simp [lowerPos, a, b, h0]
      · simp [lowerPos, a, b, h1]
    rw [dyadicAvg_eq_sum, hlow]
    -- Split ∑_{s : Fin M → Bool} leaf s e into the first q*N terms and the last r terms
    have hsum_leaf : ∑ s : Fin M → Bool, leaf s e =
        (q : ℝ) • ((N : ℝ) • pvec a b) +
        (r : ℝ) • ((if (1 : Equiv.Perm (Fin k)) a < (1 : Equiv.Perm (Fin k)) b then (1 : ℝ) else -1) • bordaVec k 1) := by
      rw [Fintype.sum_equiv eB _ (fun j : Fin (2 ^ M) => leaf (eB.symm j) e) (fun s => by simp)]
      let Smain : Finset (Fin (2 ^ M)) := univ.filter fun j => j.1 < q * N
      let Srem : Finset (Fin (2 ^ M)) := univ.filter fun j => ¬ j.1 < q * N
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin (2 ^ M) => j.1 < q * N)]
      congr 1
      · -- Smain: bijection Fin q × Equiv.Perm (Fin k) ≃ Smain via (t, π) ↦ t * N + ePerm π
        have hmain : ∑ j ∈ univ.filter (fun j : Fin (2 ^ M) => j.1 < q * N), leaf (eB.symm j) e =
            ∑ _t : Fin q, ∑ π : Equiv.Perm (Fin k),
              (if π a < π b then (1 : ℝ) else -1) • bordaVec k π := by
          rw [← Fintype.sum_prod_type']
          refine Finset.sum_bij (fun j hj => (⟨j.1 / N, ?_⟩, ePerm.symm ⟨j.1 % N, Nat.mod_lt _ hNpos⟩))
            (fun _ _ => mem_univ _) ?_ ?_ ?_
          · simp only [mem_filter, mem_univ, true_and] at hj
            exact Nat.div_lt_of_lt_mul (by linarith)
          · intro j₁ h₁ j₂ h₂ heq
            simp only [Prod.mk.injEq, Fin.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at heq
            rcases heq with ⟨hd, hm⟩
            have h1 := Nat.div_add_mod j₁.1 N
            have h2 := Nat.div_add_mod j₂.1 N
            exact Fin.ext (by rw [← h1, ← h2, hd, hm])
          · intro ⟨t, π⟩ _
            have hlt : t.1 * N + (ePerm π).1 < q * N := by
              have ht : t.1 + 1 ≤ q := t.2
              have hp : (ePerm π).1 < N := (ePerm π).2
              nlinarith
            have hlt2 : t.1 * N + (ePerm π).1 < 2 ^ M := by omega
            refine ⟨⟨t.1 * N + (ePerm π).1, hlt2⟩, by simp [hlt], ?_⟩
            refine Prod.ext (Fin.ext ?_) ?_
            · dsimp only
              rw [Nat.mul_comm t.1 N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt (ePerm π).2, add_zero]
            · apply ePerm.injective
              rw [Equiv.apply_symm_apply]
              apply Fin.ext
              dsimp only
              rw [Nat.mul_comm t.1 N, Nat.mul_add_mod, Nat.mod_eq_of_lt (ePerm π).2]
          · intro j hj
            simp only [mem_filter, mem_univ, true_and] at hj
            simp only [leaf, permOf, Equiv.apply_symm_apply, if_pos hj, a, b]
        rw [hmain, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          sum_borda_eq_pvec hk hab]
      · -- Srem: r identical copies of leaf at π = 1
        have hcard_rem : (univ.filter fun j : Fin (2 ^ M) => ¬ j.1 < q * N).card = r := by
          have hcard_main : (univ.filter fun j : Fin (2 ^ M) => j.1 < q * N).card = q * N := by
            refine Finset.card_bij (fun j hj => (⟨j.1, by simp at hj; exact hj⟩ : Fin (q * N)))
              (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using h))
              (fun x _ => ⟨⟨x.1, by omega⟩, by simp [x.2], rfl⟩) |>.trans (Fintype.card_fin _)
          have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ M))))
            (p := fun j => j.1 < q * N)
          simp only [card_univ, Fintype.card_fin, hcard_main] at htot
          omega
        have hconst : ∀ j ∈ univ.filter (fun j : Fin (2 ^ M) => ¬ j.1 < q * N),
            leaf (eB.symm j) e =
            (if (1 : Equiv.Perm (Fin k)) a < (1 : Equiv.Perm (Fin k)) b then (1 : ℝ) else -1) • bordaVec k 1 := by
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          simp only [leaf, permOf, Equiv.apply_symm_apply, if_neg hj, a, b]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_rem, ← Nat.cast_smul_eq_nsmul ℝ]
    -- Now bound ‖(2^M)⁻¹ • (q*N • pvec + r • v1) - pvec‖ = (r / 2^M) * ‖v1 - pvec‖
    rw [hsum_leaf, dist_eq_norm]
    set v1 := (if (1 : Equiv.Perm (Fin k)) a < (1 : Equiv.Perm (Fin k)) b then (1 : ℝ) else -1) • bordaVec k 1
    have hqrR : (q : ℝ) * (N : ℝ) + (r : ℝ) = (2 : ℝ) ^ M := by exact_mod_cast hqr
    have hdiff : ((2 : ℝ) ^ M)⁻¹ • ((q : ℝ) • ((N : ℝ) • pvec a b) + (r : ℝ) • v1) - pvec a b =
        ((r : ℝ) / (2 : ℝ) ^ M) • (v1 - pvec a b) := by
      rw [smul_smul, smul_add, smul_smul, smul_smul, smul_sub]
      have hcoef : ((2 : ℝ) ^ M)⁻¹ * ((q : ℝ) * (N : ℝ)) - 1 = -((r : ℝ) / (2 : ℝ) ^ M) := by
        field_simp; linarith
      calc (((2 : ℝ) ^ M)⁻¹ * ((q : ℝ) * (N : ℝ))) • pvec a b + (((2 : ℝ) ^ M)⁻¹ * (r : ℝ)) • v1 - pvec a b
        _ = (((2 : ℝ) ^ M)⁻¹ * ((q : ℝ) * (N : ℝ)) - 1) • pvec a b + ((r : ℝ) / (2 : ℝ) ^ M) • v1 := by
            rw [sub_smul, one_smul, div_eq_inv_mul]; abel
        _ = ((r : ℝ) / (2 : ℝ) ^ M) • v1 - ((r : ℝ) / (2 : ℝ) ^ M) • pvec a b := by
            rw [hcoef, neg_smul]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hv1_norm : ‖v1‖ ≤ D / 2 := by
      have h1 : ‖v1‖ = ‖bordaVec k 1‖ := by
        simp only [v1, norm_smul]; split_ifs <;> simp
      have h2 := dist_bordaVec_neg_le hk (1 : Equiv.Perm (Fin k))
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num)] at h2
      linarith
    have hpvec_norm : ‖pvec a b‖ = 1 / 2 := by
      rw [pvec, norm_smul, norm_uvec hab, Real.norm_of_nonneg (by norm_num), mul_one]
    have htri : ‖v1 - pvec a b‖ ≤ D + 1 := by
      calc ‖v1 - pvec a b‖ ≤ ‖v1‖ + ‖pvec a b‖ := norm_sub_le _ _
        _ ≤ D / 2 + 1 / 2 := add_le_add hv1_norm hpvec_norm.le
        _ ≤ D + 1 := by linarith
    have hr_le : (r : ℝ) ≤ N := by exact_mod_cast hrlt.le
    calc (r : ℝ) / (2 : ℝ) ^ M * ‖v1 - pvec a b‖
      _ ≤ (N : ℝ) / (2 : ℝ) ^ M * (D + 1) := by
          gcongr
      _ < ε / (4 * ((nEnds : ℝ) + 1)) := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ h2M_pos (by positivity)]
          have h2M' := (div_lt_iff₀ hε).1 h2M_gt
          nlinarith
  -- Assemble the extended finite set V' = V ∪ dyadicPts M leaf ∪ {±bordaVec k π}
  let bordaPts : Finset (EuclideanSpace ℝ (Fin k)) :=
    univ.image (bordaVec k) ∪ univ.image (fun π => -(bordaVec k π))
  let V' : Finset (EuclideanSpace ℝ (Fin k)) := V ∪ dyadicPts M leaf ∪ bordaPts
  have hsubV : V ⊆ V' := subset_union_left.trans subset_union_left
  have hsubD : dyadicPts M leaf ⊆ V' := subset_union_right.trans subset_union_left
  have hsubB : bordaPts ⊆ V' := subset_union_right
  let εstep : ℝ := ε / (4 * (M : ℝ))
  have hεstep : 0 < εstep := by positivity
  obtain ⟨δc, hδc, hconv⟩ := hexp_convex K (V := V') (End k) (fun u v => dist u.1 v.1) hεstep
  let δ : ℝ := min δc (ε / (4 * ((nEnds : ℝ) + 1)))
  have hδ0 : 0 < δ := lt_min hδc (by positivity)
  haveI : Nonempty V' := ⟨⟨bordaVec k 1, hsubB (mem_union_left _ (mem_image_of_mem _ (mem_univ 1)))⟩⟩
  obtain ⟨φ, c, hc0, hφ⟩ := (hK k V' fun x => x.1).exists_spec id hδ0
  have hφ' : ∀ u v : V', |dist u.1 v.1 - c * φ.e u v| < δ := fun u v => by
    simpa only [id] using hφ u v
  have havg_bound : c * hexp φ (fun e : End k => ⟨dyadicAvg M leaf e, hsubD (dyadicAvg_mem_dyadicPts M leaf e)⟩) ≤
      D + δ + (M : ℝ) * εstep := by
    refine dyadicAvg_hexp_le φ hc0 hδ0 hφ'
      (fun a b m ha hb => hconv φ c hc0 (fun u v => (hφ' u v).trans_le (min_le_left _ _)) a b m ha hb)
      M leaf hsubD fun s => ?_
    let π := permOf s
    refine ⟨⟨bordaVec k π, hsubB (mem_union_left _ (mem_image_of_mem _ (mem_univ π)))⟩,
            ⟨-(bordaVec k π), hsubB (mem_union_right _ (mem_image_of_mem _ (mem_univ π)))⟩,
            dist_bordaVec_neg_le hk π, fun e => ?_⟩
    simp only [leaf, π]
    split_ifs <;> first | exact Or.inl (one_smul _ _) | exact Or.inr (neg_one_smul _ _)
  -- Move from dyadicAvg M leaf to lowerPos using hexp_le_move
  let mTarget : End k → V' := fun e => ⟨lowerPos e, hsubV (hPV (mem_image_of_mem _ (mem_univ e)))⟩
  let mAvg : End k → V' := fun e => ⟨dyadicAvg M leaf e, hsubD (dyadicAvg_mem_dyadicPts M leaf e)⟩
  have hmove := hexp_le_move φ mTarget mAvg
  have hsum_move : ∑ e : End k, c * φ.e (mTarget e) (mAvg e) ≤ ε / 2 := by
    have hterm : ∀ e : End k, c * φ.e (mTarget e) (mAvg e) ≤ ε / (2 * ((nEnds : ℝ) + 1)) := by
      intro e
      have h1 := (abs_lt.1 (hφ' (mTarget e) (mAvg e))).1
      have h2 : dist (mTarget e).1 (mAvg e).1 < ε / (4 * ((nEnds : ℝ) + 1)) := by
        simpa [mTarget, mAvg, dist_comm] using happrox e
      have h3 : δ ≤ ε / (4 * ((nEnds : ℝ) + 1)) := min_le_right _ _
      have hhalf : ε / (4 * ((nEnds : ℝ) + 1)) + ε / (4 * ((nEnds : ℝ) + 1)) = ε / (2 * ((nEnds : ℝ) + 1)) := by
        field_simp; ring
      linarith
    refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    show (nEnds : ℝ) * (ε / (2 * ((nEnds : ℝ) + 1))) ≤ ε / 2
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let incl : V → V' := fun x => ⟨x.1, hsubV x.2⟩
  refine ⟨φ.pull incl, c, hc0, fun x y => ?_, ?_⟩
  · rw [φ.pull_e, abs_sub_comm, Subtype.dist_eq]
    exact (hφ' (incl x) (incl y)).trans_le ((min_le_right _ _).trans (by
      rw [div_le_iff₀ (by positivity)]; nlinarith))
  · have e1 : incl ∘ (fun e : End k => (⟨lowerPos e, hPV (mem_image_of_mem _ (mem_univ e))⟩ : V)) = mTarget := rfl
    rw [hexp_pull, e1]
    have h2 := mul_le_mul_of_nonneg_left hmove hc0
    rw [mul_add, Finset.mul_sum] at h2
    have hMe : (M : ℝ) * εstep = ε / 4 := by
      simp only [εstep]
      have hMne : (M : ℝ) ≠ 0 := by positivity
      field_simp
    have hδ_le : δ ≤ ε / 4 := (min_le_right _ _).trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    linarith

/-! ============================================================================
    PART 2: PILLAR 2 — ASYMMETRIC OPTIMAL HUBS & c = 1/20 (128,000x)
    ============================================================================ -/

/-- **Pillar 2 (Asymmetric Optimal Hubs for `pvec`):**
For any balanced `A ⊆ Fin k` (`s = |A|/k ∈ [1/3, 2/3]`), placing asymmetric hubs
`oP = +((1-s) * u / (√(s(1-s)) * √k)) • vhat` and `oM = -(s * u / (√(s(1-s)) * √k)) • vhat`
with `u = 17/120` cancels `s(1-s)` from the quadratic penalty and achieves:
  - `dist oP oM ≤ 3 * (17/120) / (√2 * √k)`
  - `∑_{e} (dist (pvec e.1 e.2) hub + dist (pvec e.2 e.1) hub) ≤ N - ((17/120)/√2 - (17/120)^2) * k`. -/
private theorem prop_pvec_asymmetric_hubs {k : ℕ} (hk : 2 ≤ k) (A : Finset (Fin k))
    (h1 : k ≤ 3 * A.card) (h2 : 3 * A.card ≤ 2 * k) :
    ∃ (oP oM : EuclideanSpace ℝ (Fin k)),
      dist oP oM ≤ 3 * (17 / 120 : ℝ) / (√2 * √k) ∧
      ∑ e : Pr k, (dist (lowerPos ⟨e, 0⟩) (if e.1.1 ∈ A then oP else oM) +
          dist (lowerPos ⟨e, 1⟩) (if e.1.2 ∈ A then oP else oM)) ≤
        (k : ℝ) * (k - 1) / 2 - ((17 / 120 : ℝ) / √2 - (17 / 120 : ℝ) ^ 2) * k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsk0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsqk : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hs1 : (k : ℝ) ≤ 3 * A.card := by exact_mod_cast h1
  have hs2 : 3 * (A.card : ℝ) ≤ 2 * k := by exact_mod_cast h2
  set s : ℝ := (A.card : ℝ) / k with hs_def
  have hApos : (0 : ℝ) < A.card := by linarith
  have hs_pos : 0 < s := by rw [hs_def]; positivity
  have h1ms_pos : 0 < 1 - s := by
    rw [hs_def, sub_pos, div_lt_one hk0]; linarith
  have hs_prod : 2 / 9 ≤ s * (1 - s) := by
    have : s * (1 - s) = (A.card : ℝ) * ((k : ℝ) - A.card) / (k : ℝ) ^ 2 := by
      rw [hs_def]; field_simp
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith
  have hsp_pos : 0 < s * (1 - s) := by linarith
  have hQeq : qnum A = s * (1 - s) * (k : ℝ) ^ 3 := by
    rw [qnum, hs_def]; field_simp
  have hQ0 : 0 < qnum A := by rw [hQeq]; positivity
  set u : ℝ := 17 / 120 with hu_def
  have hu0 : 0 < u := by positivity
  set ep : ℝ := (1 - s) * u / (√(s * (1 - s)) * √k) with hep_def
  set em : ℝ := s * u / (√(s * (1 - s)) * √k) with hem_def
  have hep0 : 0 < ep := by positivity
  have hem0 : 0 < em := by positivity
  set vhat : EuclideanSpace ℝ (Fin k) := (1 / √(qnum A)) • vvec A with hvhat_def
  have hvhat_norm : ‖vhat‖ = 1 := by
    have h3 : ‖vvec A‖ = √(qnum A) := by rw [← norm_vvec, Real.sqrt_sq (norm_nonneg _)]
    rw [hvhat_def, norm_smul, h3, Real.norm_of_nonneg (by positivity), one_div_mul_cancel (Real.sqrt_pos.2 hQ0).ne']
  set oP : EuclideanSpace ℝ (Fin k) := ep • vhat with hoP_def
  set oM : EuclideanSpace ℝ (Fin k) := -(em • vhat) with hoM_def
  have hoP_norm : ‖oP‖ = ep := by rw [hoP_def, norm_smul, hvhat_norm, mul_one, Real.norm_of_nonneg hep0.le]
  have hoM_norm : ‖oM‖ = em := by rw [hoM_def, norm_neg, norm_smul, hvhat_norm, mul_one, Real.norm_of_nonneg hem0.le]
  refine ⟨oP, oM, ?_, ?_⟩
  · -- Distance between hubs: dist oP oM = ep + em = u / (√(s(1-s)) * √k) ≤ 3 * u / (√2 * √k)
    have hdist : dist oP oM = ep + em := by
      rw [dist_eq_norm, hoP_def, hoM_def, sub_neg_eq_add, ← add_smul, norm_smul, hvhat_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]
    have hsum_e : ep + em = u / (√(s * (1 - s)) * √k) := by
      rw [hep_def, hem_def, ← add_div, ← add_mul]; ring
    rw [hdist, hsum_e]
    have hsqrt_lb : √2 / 3 ≤ √(s * (1 - s)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    have h1 : u / (√(s * (1 - s)) * √k) ≤ u / ((√2 / 3) * √k) := by
      refine div_le_div_of_nonneg_left hu0.le (by positivity) (mul_le_mul_of_nonneg_right hsqrt_lb hsk0.le)
    refine h1.trans (le_of_eq ?_)
    field_simp
  · -- Total length bound: rewrite ∑_{e : Pr k} via sum_pairs
    have hpair_eq : ∑ e : Pr k, (dist (lowerPos ⟨e, 0⟩) (if e.1.1 ∈ A then oP else oM) +
          dist (lowerPos ⟨e, 1⟩) (if e.1.2 ∈ A then oP else oM)) =
        ∑ a : Fin k, ∑ b : Fin k, if a = b then 0 else dist (pvec a b) (if a ∈ A then oP else oM) := by
      simpa only [lowerPos, Fin.isValue, if_true, one_ne_zero, if_false] using
        sum_pairs (fun a b => dist (pvec a b) (if a ∈ A then oP else oM))
    rw [hpair_eq]
    -- Apply dist_half_le to each (a, b) with a ≠ b
    have hterm : ∀ a b : Fin k, (if a = b then (0 : ℝ) else dist (pvec a b) (if a ∈ A then oP else oM)) ≤
        (if a = b then (0 : ℝ) else 1 / 2 + (if a ∈ A then ep ^ 2 else em ^ 2)) -
        (if a = b then (0 : ℝ) else (if a ∈ A then ep else em) / (√(qnum A) * √2) *
          (sg A a * (vvec A a - vvec A b))) := by
      intro a b
      by_cases hab : a = b
      · simp [hab]
      · simp only [if_neg hab, pvec]
        have h4 := dist_half_le (norm_uvec hab) (if a ∈ A then oP else oM)
        refine h4.trans (le_of_eq ?_)
        by_cases ha : a ∈ A
        · simp only [if_pos ha, hoP_def, hvhat_def, sg, real_inner_smul_right, inner_uvec]
          rw [← hoP_def, hoP_norm]
          ring
        · simp only [if_neg ha, hoM_def, hvhat_def, sg, inner_neg_right, real_inner_smul_right, inner_uvec]
          rw [← hoM_def, hoM_norm]
          ring
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b).trans ?_
    simp only [Finset.sum_sub_distrib]
    -- Part A: constant + quadratic sum
    have hconst_quad : ∑ a : Fin k, ∑ b : Fin k,
        (if a = b then (0 : ℝ) else 1 / 2 + (if a ∈ A then ep ^ 2 else em ^ 2)) =
        (k : ℝ) * (k - 1) / 2 + (k : ℝ) * (k - 1) * (s * ep ^ 2 + (1 - s) * em ^ 2) := by
      have hinner : ∀ a : Fin k, ∑ b : Fin k,
          (if a = b then (0 : ℝ) else 1 / 2 + (if a ∈ A then ep ^ 2 else em ^ 2)) =
          ((k : ℝ) - 1) * (1 / 2 + (if a ∈ A then ep ^ 2 else em ^ 2)) := by
        intro a
        have : ∀ b : Fin k, (if a = b then (0 : ℝ) else 1 / 2 + (if a ∈ A then ep ^ 2 else em ^ 2)) =
            (1 / 2 + (if a ∈ A then ep ^ 2 else em ^ 2)) -
            if a = b then (1 / 2 + (if a ∈ A then ep ^ 2 else em ^ 2)) else 0 := by
          intro b; split_ifs <;> ring
        simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, if_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      simp only [hinner, ← Finset.mul_sum]
      have hsum_a : ∑ a : Fin k, (1 / 2 + (if a ∈ A then ep ^ 2 else em ^ 2)) =
          (k : ℝ) / 2 + (A.card : ℝ) * ep ^ 2 + ((k : ℝ) - A.card) * em ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hflt1 : (univ.filter fun a : Fin k => a ∈ A).card = A.card := by
          congr 1; ext a; simp
        have hflt2 : ((univ.filter fun a : Fin k => a ∉ A).card : ℝ) = (k : ℝ) - A.card := by
          have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := fun a => a ∈ A)
          simp only [card_univ, Fintype.card_fin, hflt1] at htot
          have hle : A.card ≤ k := by
            have := Finset.card_le_univ A; simpa using this
          have hsub : (univ.filter fun a : Fin k => a ∉ A).card = k - A.card := by omega
          rw [hsub, Nat.cast_sub hle]
        rw [hflt1, hflt2]; ring
      rw [hsum_a, hs_def]
      field_simp
      ring
    -- Evaluate s * ep^2 + (1 - s) * em^2 = u^2 / k
    have hquad_exact : s * ep ^ 2 + (1 - s) * em ^ 2 = u ^ 2 / k := by
      rw [hep_def, hem_def, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hsp_pos.le, hsqk]
      have hne1 : s * (1 - s) ≠ 0 := hsp_pos.ne'
      have hne2 : (k : ℝ) ≠ 0 := hk0.ne'
      field_simp
      ring
    -- Part B: linear saving sum
    have hlin_exact : ∑ a : Fin k, ∑ b : Fin k,
        (if a = b then (0 : ℝ) else (if a ∈ A then ep else em) / (√(qnum A) * √2) *
          (sg A a * (vvec A a - vvec A b))) = u * (k : ℝ) / √2 := by
      -- Drop a = b condition since vvec A a - vvec A a = 0
      have hdrop : ∀ a b : Fin k,
          (if a = b then (0 : ℝ) else (if a ∈ A then ep else em) / (√(qnum A) * √2) *
            (sg A a * (vvec A a - vvec A b))) =
          (if a ∈ A then ep else em) / (√(qnum A) * √2) * (sg A a * (vvec A a - vvec A b)) := by
        intro a b; by_cases h : a = b
        · subst h; simp
        · simp [h]
      simp only [hdrop]
      -- For fixed a, ∑ b (vvec A a - vvec A b) = k * vvec A a (since ∑ b vvec A b = 0!)
      have hsum_vvec : ∑ b : Fin k, vvec A b = 0 := by
        have hflt1 : (univ.filter fun b : Fin k => b ∈ A).card = A.card := by congr 1; ext b; simp
        have hflt2 : ((univ.filter fun b : Fin k => b ∉ A).card : ℝ) = (k : ℝ) - A.card := by
          have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := fun b => b ∈ A)
          simp only [card_univ, Fintype.card_fin, hflt1] at htot
          have hle : A.card ≤ k := by have := Finset.card_le_univ A; simpa using this
          rw [show (univ.filter fun b : Fin k => b ∉ A).card = k - A.card by omega, Nat.cast_sub hle]
        simp only [vvec]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hflt1, hflt2]
        ring
      have hinner_lin : ∀ a : Fin k,
          ∑ b : Fin k, (if a ∈ A then ep else em) / (√(qnum A) * √2) * (sg A a * (vvec A a - vvec A b)) =
          (if a ∈ A then ep else em) / (√(qnum A) * √2) * (sg A a * ((k : ℝ) * vvec A a)) := by
        intro a
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_vvec, sub_zero]
      simp only [hinner_lin]
      -- Evaluate ∑ a over a ∈ A and a ∉ A
      have hval_a : ∀ a : Fin k,
          (if a ∈ A then ep else em) / (√(qnum A) * √2) * (sg A a * ((k : ℝ) * vvec A a)) =
          if a ∈ A then ep / (√(qnum A) * √2) * ((k : ℝ) * ((k : ℝ) - A.card))
          else em / (√(qnum A) * √2) * ((k : ℝ) * (A.card : ℝ)) := by
        intro a
        by_cases ha : a ∈ A
        · simp [ha, sg, vvec]
        · simp [ha, sg, vvec]
      simp only [hval_a, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      have hflt1 : (univ.filter fun a : Fin k => a ∈ A).card = A.card := by congr 1; ext a; simp
      have hflt2 : ((univ.filter fun a : Fin k => a ∉ A).card : ℝ) = (k : ℝ) - A.card := by
        have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := fun a => a ∈ A)
        simp only [card_univ, Fintype.card_fin, hflt1] at htot
        have hle : A.card ≤ k := by have := Finset.card_le_univ A; simpa using this
        rw [show (univ.filter fun a : Fin k => a ∉ A).card = k - A.card by omega, Nat.cast_sub hle]
      rw [hflt1, hflt2]
      have hsqrtQ : √(qnum A) = √(s * (1 - s)) * ((k : ℝ) * √k) := by
        rw [hQeq, Real.sqrt_mul hsp_pos.le,
          show (k : ℝ) ^ 3 = (k : ℝ) ^ 2 * (k : ℝ) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk0.le]
      have hAcard : (A.card : ℝ) = s * k := by
        rw [hs_def, div_mul_cancel₀ _ hk0.ne']
      rw [hAcard, hsqrtQ, hep_def, hem_def]
      have hne1 : √(s * (1 - s)) ≠ 0 := (Real.sqrt_pos.2 hsp_pos).ne'
      have hne2 : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.2 hk0).ne'
      have hne3 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      have hne4 : (k : ℝ) ≠ 0 := hk0.ne'
      have hsqsp : √(s * (1 - s)) ^ 2 = s * (1 - s) := Real.sq_sqrt hsp_pos.le
      have hterm1 : s * k * ((1 - s) * u / (√(s * (1 - s)) * √k) / (√(s * (1 - s)) * (k * √k) * √2) *
          (k * (k - s * k))) = (1 - s) * (u * k / √2) := by
        field_simp
        rw [hsqsp, hsqk]
        ring
      have hterm2 : (k - s * k) * (s * u / (√(s * (1 - s)) * √k) / (√(s * (1 - s)) * (k * √k) * √2) *
          (k * (s * k))) = s * (u * k / √2) := by
        field_simp
        rw [hsqsp, hsqk]
        ring
      rw [hterm1, hterm2]
      ring
    rw [hconst_quad, hquad_exact, hlin_exact]
    have hquad_le : (k : ℝ) * (k - 1) * (u ^ 2 / k) ≤ u ^ 2 * k := by
      have : (k : ℝ) * (k - 1) * (u ^ 2 / k) = u ^ 2 * (k - 1) := by field_simp
      rw [this]; nlinarith
    have hrewrite : (u / √2 - u ^ 2) * (k : ℝ) = u * k / √2 - u ^ 2 * k := by ring
    linarith

/-- Ultra-sharp comparison arithmetic with Borda `H = √(3/2)`, `u = 17/120`, `α = 61`, `ε = 1/(100000*k)`:
yields `ℓ * (k * √k) * (499 / 2500) ≤ lg` (0.1996 vs Paper #73's 0.13). -/
private theorem rate_numbers_ultra_sharp {k ℓ c ε S1 S2 S3 G lg : ℝ} (hk : 1 ≤ k) (hℓ : 61 * √k ≤ ℓ)
    (hc : 0 ≤ c) (hlg : 0 ≤ lg) (hε : ε = 1 / (100000 * k))
    (hw : k * (k - 1) / 2 * (1 - ε) ≤ c * S1)
    (hh : c * S2 ≤ k * (k - 1) / 2 - ((17 / 120 : ℝ) / √2 - (17 / 120 : ℝ) ^ 2) * k + k * (k - 1) * ε)
    (hm : c * S3 ≤ 3 * (17 / 120 : ℝ) / (√2 * √k) + ε)
    (hg : c * G ≤ √(3 / 2 * k) + ε)
    (h1 : ℓ * S1 ≤ k * G + ℓ * S2 + S3 * lg) : ℓ * (k * √k) * (499 / 2500) ≤ lg := by
  have hk0 : 0 < k := by linarith
  have hs1 : 1 ≤ √k := Real.one_le_sqrt.2 hk
  have hs0 : 0 < √k := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hε0 : 0 < ε := by rw [hε]; positivity
  -- Tight rational enclosures for √2 and √(3/2):
  -- 1.414213 < √2 < 1.414214  and  √(3/2) < 1.224745
  have hsq2_lo : (1414213 / 1000000 : ℝ) ≤ √2 := by
    refine Real.le_sqrt_of_sq_le ?_; norm_num
  have hsq2_hi : √2 ≤ (1414214 / 1000000 : ℝ) := by
    have : √(2 : ℝ) ^ 2 ≤ (1414214 / 1000000 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsq32_hi : √(3 / 2 : ℝ) ≤ (1224745 / 1000000 : ℝ) := by
    have : √(3 / 2 : ℝ) ^ 2 ≤ (1224745 / 1000000 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ)]
  have hsq32k : √(3 / 2 * k) ≤ (1224745 / 1000000 : ℝ) * √k := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right hsq32_hi hs0.le
  have h3 : ℓ * (k * (k - 1) / 2 * (1 - ε)) ≤
      k * ((1224745 / 1000000 : ℝ) * √k + ε) +
      ℓ * (k * (k - 1) / 2 - ((17 / 120 : ℝ) / √2 - (17 / 120 : ℝ) ^ 2) * k + k * (k - 1) * ε) +
      (3 * (17 / 120 : ℝ) / (√2 * √k) + ε) * lg := by
    have h2 : ℓ * (c * S1) ≤ k * (c * G) + ℓ * (c * S2) + (c * S3) * lg := by
      have h2' := mul_le_mul_of_nonneg_left h1 hc
      calc ℓ * (c * S1) = c * (ℓ * S1) := by ring
        _ ≤ c * (k * G + ℓ * S2 + S3 * lg) := h2'
        _ = k * (c * G) + ℓ * (c * S2) + (c * S3) * lg := by ring
    have a1 := mul_le_mul_of_nonneg_left hw hℓ0
    have a2 := mul_le_mul_of_nonneg_left hh hℓ0
    have a3 := mul_le_mul_of_nonneg_right hm hlg
    have a4 := mul_le_mul_of_nonneg_left (hg.trans (add_le_add hsq32k le_rfl)) hk0.le
    exact (a1.trans h2).trans (add_le_add (add_le_add a4 a2) a3)
  have e1 : k * k * ε = k / 100000 := by rw [hε]; field_simp
  have e2 : k * ε = 1 / 100000 := by rw [hε]; field_simp
  have b1 : ℓ * (k * (k - 1) * ε * (3 / 2)) ≤ ℓ * (3 * k / 200000) := by
    refine mul_le_mul_of_nonneg_left ?_ hℓ0
    have : k * (k - 1) * ε = k * k * ε - k * ε := by ring
    linarith only [this, e1, e2]
  have b2 : k * ((1224745 / 1000000 : ℝ) * √k + ε) ≤ ℓ * k * (1224745 / 61000000 + 1 / 6100000) := by
    have hkℓ : 61 * (k * √k) ≤ ℓ * k := by nlinarith only [hℓ, hk0]
    have h61 : (61 : ℝ) ≤ ℓ * k := by nlinarith only [hℓ, hk, hs1]
    have h1a : k * ((1224745 / 1000000 : ℝ) * √k) ≤ ℓ * k * (1224745 / 61000000) := by linarith only [hkℓ]
    have h2a : k * ε ≤ ℓ * k * (1 / 6100000) := by linarith only [e2, h61]
    linarith only [h1a, h2a]
  have h17_lo : (17 / 120 : ℝ) / (1414214 / 1000000) ≤ (17 / 120 : ℝ) / √2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2_hi
  have h17_hi : 3 * (17 / 120 : ℝ) / √2 ≤ 3 * (17 / 120 : ℝ) / (1414213 / 1000000) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2_lo
  have h4 : ℓ * k * ((17 / 120 : ℝ) / (1414214 / 1000000) - (17 / 120 : ℝ) ^ 2 -
      3 / 200000 - 1224745 / 61000000 - 1 / 6100000) ≤
      (3 * (17 / 120 : ℝ) / (√2 * √k) + ε) * lg := by
    have h17 : ℓ * k * ((17 / 120 : ℝ) / (1414214 / 1000000)) ≤ ℓ * k * ((17 / 120 : ℝ) / √2) := by
      gcongr
    linarith only [h3, b1, b2, h17]
  have h5 : 3 * (17 / 120 : ℝ) / (√2 * √k) + ε ≤
      (3 * (17 / 120 : ℝ) / (1414213 / 1000000) + 1 / 100000) / √k := by
    have hεk : ε * √k ≤ 1 / 100000 := by
      have hsk_le : √k ≤ k := by nlinarith only [hk, hs1, Real.mul_self_sqrt hk0.le]
      have h1a : ε * √k ≤ ε * k := mul_le_mul_of_nonneg_left hsk_le hε0.le
      linarith only [h1a, e2]
    rw [le_div_iff₀ hs0, add_mul]
    have e3 : 3 * (17 / 120 : ℝ) / (√2 * √k) * √k = 3 * (17 / 120 : ℝ) / √2 := by
      have : √(2 : ℝ) ≠ 0 := by positivity
      field_simp
    rw [e3]
    exact add_le_add h17_hi hεk
  have h6 := h4.trans (mul_le_mul_of_nonneg_right h5 hlg)
  rw [div_mul_eq_mul_div, le_div_iff₀ hs0] at h6
  have hnum_gt : (499 / 2500 : ℝ) * (3 * (17 / 120 : ℝ) / (1414213 / 1000000) + 1 / 100000) ≤
      (17 / 120 : ℝ) / (1414214 / 1000000) - (17 / 120 : ℝ) ^ 2 -
      3 / 200000 - 1224745 / 61000000 - 1 / 6100000 := by norm_num
  have hden_pos : (0 : ℝ) < 3 * (17 / 120 : ℝ) / (1414213 / 1000000) + 1 / 100000 := by norm_num
  have hmul : ℓ * (k * √k) * ((499 / 2500 : ℝ) * (3 * (17 / 120 : ℝ) / (1414213 / 1000000) + 1 / 100000)) ≤
      (3 * (17 / 120 : ℝ) / (1414213 / 1000000) + 1 / 100000) * lg := by
    have hlk : 0 ≤ ℓ * (k * √k) := by positivity
    have h7 := mul_le_mul_of_nonneg_left hnum_gt hlk
    have e7 : ℓ * (k * √k) * ((17 / 120 : ℝ) / (1414214 / 1000000) - (17 / 120 : ℝ) ^ 2 -
        3 / 200000 - 1224745 / 61000000 - 1 / 6100000) =
        ℓ * k * ((17 / 120 : ℝ) / (1414214 / 1000000) - (17 / 120 : ℝ) ^ 2 -
        3 / 200000 - 1224745 / 61000000 - 1 / 6100000) * √k := by ring
    linarith only [h6, h7, e7]
  have hmul2 : (3 * (17 / 120 : ℝ) / (1414213 / 1000000) + 1 / 100000) * (ℓ * (k * √k) * (499 / 2500)) ≤
      (3 * (17 / 120 : ℝ) / (1414213 / 1000000) + 1 / 100000) * lg := by linarith only [hmul]
  exact le_of_mul_le_mul_left hmul2 hden_pos

private theorem rate_of_someSetPays_ultra_sharp {K : Type} [Field K] (hK : Flat K) {k : ℕ} (hk : 2 ≤ k)
    {ℓ s : ℕ} (hℓ : 61 * √k ≤ (ℓ : ℝ)) (hs : 1 ≤ s)
    (hfew : ∀ φ : Spec K (RPt k), SomeSetPays φ ℓ s) :
    (ℓ : ℝ) * (k * √k) * (499 / 2500) ≤ Real.logb 2 s := by
  classical
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hhub : ∀ A : Finset (Fin k), ∃ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
      A ∈ bal (univ : Finset (Fin k)) →
      dist p.1 p.2 ≤ 3 * (17 / 120 : ℝ) / (√2 * √k) ∧
      ∑ e : Pr k, (dist (lowerPos ⟨e, 0⟩) (if e.1.1 ∈ A then p.1 else p.2) +
          dist (lowerPos ⟨e, 1⟩) (if e.1.2 ∈ A then p.1 else p.2)) ≤
        (k : ℝ) * (k - 1) / 2 - ((17 / 120 : ℝ) / √2 - (17 / 120 : ℝ) ^ 2) * k := by
    intro A
    by_cases hA : A ∈ bal (univ : Finset (Fin k))
    · obtain ⟨-, h1, h2⟩ := mem_bal.1 hA
      obtain ⟨oP, oM, hd, hl⟩ := prop_pvec_asymmetric_hubs hk A h1 h2
      exact ⟨(oP, oM), fun _ => ⟨hd, hl⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hA⟩
  choose hp hhub_spec using hhub
  set ε : ℝ := 1 / (100000 * k) with hε
  have hε0 : 0 < ε := by positivity
  let pos : RPt k → EuclideanSpace ℝ (Fin k) := Sum.elim lowerPos fun z => if z.2 then (hp z.1).1 else (hp z.1).2
  have hPV : univ.image (lowerPos (k := k)) ⊆ univ.image pos := fun y hy => by
    obtain ⟨a, -, rfl⟩ := mem_image.1 hy
    exact mem_image.2 ⟨Sum.inl a, mem_univ _, rfl⟩
  obtain ⟨φ, c, hc, hφ, hg⟩ := prop_borda_pvec hK hk (univ.image pos) hPV hε0
  let place : RPt k → univ.image pos := fun z => ⟨pos z, mem_image_of_mem _ (mem_univ z)⟩
  let F := φ.pull place
  have hF : ∀ a b, |dist (pos a) (pos b) - c * F.e a b| < ε := fun a b => by
    rw [φ.pull_e, abs_sub_comm, ← Subtype.dist_eq (place a) (place b)]
    exact hφ _ _
  have hG : c * hexp F (Sum.inl : End k → RPt k) ≤ √(3 / 2 * (k : ℝ)) + ε := by
    refine le_of_eq_of_le ?_ hg
    rw [hexp_pull]
    rfl
  have hlog : 0 ≤ Real.logb 2 s := Real.logb_nonneg (by norm_num) (by exact_mod_cast hs)
  obtain ⟨A, hA, h1⟩ := hfew F
  obtain ⟨hdist_hub, hxs⟩ := hhub_spec A hA
  refine rate_numbers_ultra_sharp hk1 hℓ hc hlog hε ?_ ?_ ?_ hG (by simpa only [hubCost, add_assoc] using h1)
  · rw [Finset.mul_sum]
    have e1 : (k : ℝ) * (k - 1) / 2 * (1 - ε) = ∑ _e : Pr k, (1 - ε) := by
      rw [← sum_pairs_one, Finset.sum_mul]; simp
    rw [e1]
    refine Finset.sum_le_sum fun e _ => ?_
    have h2 := (abs_lt.1 (hF (Sum.inl ⟨e, 0⟩) (Sum.inl ⟨e, 1⟩))).2
    have h3 : dist (pos (Sum.inl ⟨e, 0⟩)) (pos (Sum.inl ⟨e, 1⟩)) = 1 := by
      simp [pos, lowerPos, dist_pvec e.2.ne]
    rw [h3] at h2
    linarith
  · rw [Finset.mul_sum]
    have h2 : ∀ (e : Pr k) (i : Fin 2), c * F.e (Sum.inl ⟨e, i⟩) (hubOf hubPt A ⟨e, i⟩) ≤
        dist (lowerPos ⟨e, i⟩) (if endNode e i ∈ A then (hp A).1 else (hp A).2) + ε := by
      intro e i
      have h3 := (abs_lt.1 (hF (Sum.inl ⟨e, i⟩) (hubOf hubPt A ⟨e, i⟩))).1
      simp only [pos, hubOf, hubPt, Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq] at h3 ⊢
      linarith
    calc ∑ e : Pr k, c * ∑ i, F.e (Sum.inl ⟨e, i⟩) (hubOf hubPt A ⟨e, i⟩)
      _ ≤ ∑ e : Pr k, ((dist (lowerPos ⟨e, 0⟩) (if e.1.1 ∈ A then (hp A).1 else (hp A).2) + ε) +
            (dist (lowerPos ⟨e, 1⟩) (if e.1.2 ∈ A then (hp A).1 else (hp A).2) + ε)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [Fin.sum_univ_two, mul_add]
          exact add_le_add (h2 e 0) (h2 e 1)
      _ = ∑ e : Pr k, (dist (lowerPos ⟨e, 0⟩) (if e.1.1 ∈ A then (hp A).1 else (hp A).2) +
            dist (lowerPos ⟨e, 1⟩) (if e.1.2 ∈ A then (hp A).1 else (hp A).2)) +
            ∑ _e : Pr k, (2 * ε) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ _ := by
          have : ∑ _e : Pr k, (2 * ε) = (k : ℝ) * (k - 1) * ε := by
            have h1 := sum_pairs_one (k := k)
            calc ∑ _e : Pr k, (2 * ε) = (2 * ε) * ∑ _e : Pr k, (1 : ℝ) := by rw [Finset.mul_sum]; simp
              _ = (2 * ε) * ((k : ℝ) * (k - 1) / 2) := by rw [h1]
              _ = (k : ℝ) * (k - 1) * ε := by ring
          linarith
  · have h2 := (abs_lt.1 (hF (hubPt A true) (hubPt A false))).1
    simp only [pos, hubPt, Sum.elim_inr, if_true, Bool.false_eq_true, if_false] at h2
    simp only [hubPt]
    linarith [hdist_hub]

private theorem flat_rate_approximating_ultra_sharp {K : Type} [Field K] (hK : Flat K) {k : ℕ} (hk : 2 ≤ k)
    {ℓ s : ℕ} (hℓ : 61 * √k ≤ (ℓ : ℝ)) (hcomp : Approximates (fkl K k ℓ) s) :
    (ℓ : ℝ) * (k * √k) * (499 / 2500) ≤ Real.logb 2 s := by
  classical
  obtain ⟨Q, hQ, hQf⟩ := hcomp
  have hs : 1 ≤ s := by
    obtain ⟨l, -, a, ha, -⟩ := hQ; omega
  refine rate_of_someSetPays_ultra_sharp hK hk hℓ hs fun φ => ?_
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

private theorem exists_cube_root_489 (B8 : ℕ) : ∃ r, 489 * r ^ 3 ≤ B8 ∧ B8 < 489 * (r + 1) ^ 3 := by
  classical
  have hex : ∃ r, B8 < 489 * (r + 1) ^ 3 := ⟨B8, by
    have : B8 + 1 ≤ (B8 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · simp [h0]
  · have hlt := Nat.find_min hex (Nat.sub_lt hpos zero_lt_one)
    have hsub : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [hsub] at hlt
    omega

/-- Ultra-tight projection lemma (`pad = 1/8`): achieves
`(2 : ℝ) ^ ((502 / 10000 : ℝ) * Real.logb 2 m ^ (4 / 3 : ℝ)) < s` (strictly exceeding `1/20 = 500/10000`). -/
private theorem rate_of_projection_ultra_sharp (κ : ℕ) : ∃ m₀ : ℕ, ∀ P : ℕ → ℕ → Prop,
    (∀ k ℓ m s : ℕ, 2 ≤ k → 1 ≤ ℓ → 61 * √k ≤ (ℓ : ℝ) → κ * k ^ 3 * ℓ * 2 ^ (k * ℓ) ≤ m → P m s →
      (ℓ : ℝ) * (k * √k) * (499 / 2500) ≤ Real.logb 2 ((5 * s : ℕ) : ℝ) ∧ 1 ≤ s) →
    ∀ m ≥ m₀, ∀ s, P m s → (2 : ℝ) ^ ((502 / 10000 : ℝ) * Real.logb 2 m ^ (4 / 3 : ℝ)) < s := by
  refine ⟨2 ^ (62 * (κ + 2001) ^ 3), fun P hP m hm s hs => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Nat.log 2 m := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    have : 1 ≤ 2 ^ (62 * (κ + 2001) ^ 3) := Nat.one_le_two_pow; omega
  have hB1 : 62 * (κ + 2001) ^ 3 ≤ B := hB ▸ Nat.le_log_of_pow_le (by norm_num) hm
  obtain ⟨r, hr1, hr2⟩ := exists_cube_root_489 (8 * B)
  have hr : κ + 2000 ≤ r := by
    by_contra hlt
    have : (r + 1) ^ 3 ≤ (κ + 2001) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hmL : 2 ^ B ≤ m := hB ▸ Nat.pow_log_le_self 2 hm0
  have hmU : m < 2 ^ (B + 1) := hB ▸ Nat.lt_pow_succ_log_self (by norm_num) m
  -- Show κ * (r^2)^3 * (61*r) * 2^(61*r^3) ≤ 2^B using 8 * (61*r^3 + 68*r) ≤ 489*r^3 ≤ 8*B
  have hfit : κ * (r ^ 2) ^ 3 * (61 * r) * 2 ^ (r ^ 2 * (61 * r)) ≤ 2 ^ B := by
    have a1 : κ ≤ 2 ^ r := (Nat.lt_two_pow_self (n := κ)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have a2 : (r ^ 2) ^ 3 ≤ 2 ^ (6 * r) := by
      rw [← pow_mul, show (2 : ℕ) * 3 = 6 from rfl, Nat.mul_comm 6 r, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := r)).le 6
    have a3 : 61 * r ≤ 2 ^ (61 * r) := (Nat.lt_two_pow_self).le
    have hexp : 68 * r + 61 * r ^ 3 ≤ B := by
      have : 8 * (68 * r + 61 * r ^ 3) ≤ 489 * r ^ 3 := by nlinarith
      omega
    rw [show r ^ 2 * (61 * r) = 61 * r ^ 3 by ring]
    calc κ * (r ^ 2) ^ 3 * (61 * r) * 2 ^ (61 * r ^ 3)
      _ ≤ 2 ^ r * 2 ^ (6 * r) * 2 ^ (61 * r) * 2 ^ (61 * r ^ 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3)
      _ = 2 ^ (68 * r + 61 * r ^ 3) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hexp
  have hrR : (2000 : ℝ) ≤ r := by exact_mod_cast (by omega : 2000 ≤ r)
  have hsq : √((r ^ 2 : ℕ) : ℝ) = r := by push_cast; exact Real.sqrt_sq (by linarith)
  obtain ⟨hlow, hs1⟩ := hP (r ^ 2) (61 * r) m s
    (le_trans (by omega : 2 ≤ r) (Nat.le_self_pow (by norm_num) r)) (by omega)
    (by rw [hsq]; push_cast; exact le_rfl)
    (hfit.trans hmL) hs
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  rw [hsq] at hlow
  push_cast at hlow
  rw [Real.logb_mul (by norm_num) hs0.ne'] at hlow
  have h5 : Real.logb 2 5 ≤ 3 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
  have hlM : Real.logb 2 m ≤ (245 / 4 : ℝ) * (r : ℝ) ^ 3 := by
    have h1 : 8 * (B + 1) ≤ 490 * r ^ 3 := by
      have : 489 * (r + 1) ^ 3 + 8 ≤ 490 * r ^ 3 := by nlinarith
      omega
    have h3 : Real.logb 2 m ≤ ((B + 1 : ℕ) : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hm0), Real.rpow_natCast]
      exact_mod_cast hmU.le
    have h1R : 8 * ((B + 1 : ℕ) : ℝ) ≤ 490 * (r : ℝ) ^ 3 := by exact_mod_cast h1
    linarith
  have hl0 : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hm0)
  have h245 : ((245 / 4 : ℝ)) ^ (4 / 3 : ℝ) ≤ (2422 / 10 : ℝ) := by
    have h4 : (((245 / 4 : ℝ)) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) ≤ (2422 / 10 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 245 / 4 by norm_num) (4 / 3 : ℝ),
               sq_nonneg (((245 / 4 : ℝ)) ^ (4 / 3 : ℝ) - 2422 / 10)]
  have hpow : Real.logb 2 m ^ (4 / 3 : ℝ) ≤ (2422 / 10 : ℝ) * (r : ℝ) ^ 4 := by
    refine (Real.rpow_le_rpow hl0 hlM (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    refine mul_le_mul h245 (le_of_eq ?_) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast (r : ℝ) 3, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [← Real.lt_logb_iff_rpow_lt (by norm_num) hs0]
  have hr4 : (1000000 : ℝ) ≤ (r : ℝ) ^ 4 := by nlinarith
  nlinarith

private theorem flat_rate_approx_complete_ultra_sharp (κ : ℕ) : ∃ m₀ : ℕ, ∀ (K : Type) [Field K], Flat K →
    ∀ G : ∀ S : ℕ, MvPolynomial (Fin S × Fin S) K, GridComplete K G κ →
    ∀ m ≥ m₀, ∀ s : ℕ, Approximates (G m) s →
      (2 : ℝ) ^ ((502 / 10000 : ℝ) * Real.logb 2 m ^ (4 / 3 : ℝ)) < s := by
  obtain ⟨m₀, h⟩ := rate_of_projection_ultra_sharp κ
  refine ⟨m₀, fun K _ hK G hG => h _ fun k ℓ m s hk hℓ hℓk hm hs => ?_⟩
  obtain ⟨E, hE, he⟩ := fkl_complete hG hk hℓ hm
  have hap : Approximates (fkl K k ℓ) (5 * s) := he ▸ hs.aeval E hE
  have hs1 : 1 ≤ s := by
    obtain ⟨Q, ⟨l, -, a, ha, -⟩, -⟩ := hs; omega
  exact ⟨flat_rate_approximating_ultra_sharp hK hk hℓk hap, hs1⟩

private theorem exceeds_502 {P : ℕ → ℕ → Prop}
    (h : ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s, P m s →
      (2 : ℝ) ^ (c * Real.logb 2 m ^ 2 / Real.logb 2 (Real.logb 2 m)) < s) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s, P m s →
      (2 : ℝ) ^ ((502 / 10000 : ℝ) * Real.logb 2 m ^ (4 / 3 : ℝ)) < s := by
  obtain ⟨c, hc, m₁, h1⟩ := h
  obtain ⟨m₂, hm₂⟩ := thm_main_calculation ((502 / 10000 : ℝ) / c)
  refine ⟨max m₁ (max m₂ 4), fun m hm s hs => ?_⟩
  have hlt := h1 m (le_trans (le_max_left _ _) hm) s hs
  refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hlt
  have hm2 : m₂ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm4 : 4 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hlog : 1 < Real.logb 2 m := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    norm_num; exact_mod_cast (by omega : 2 < m)
  have hll : 0 < Real.logb 2 (Real.logb 2 m) := Real.logb_pos (by norm_num) hlog
  have hcalc := hm₂ m hm2
  rw [le_div_iff₀ hll]
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcalc hc.le) hll.le
  have eL : c * ((502 / 10000 : ℝ) / c * Real.logb 2 m ^ (4 / 3 : ℝ)) * Real.logb 2 (Real.logb 2 m) =
      (502 / 10000 : ℝ) * Real.logb 2 m ^ (4 / 3 : ℝ) * Real.logb 2 (Real.logb 2 m) := by field_simp
  have eR : c * (Real.logb 2 m ^ 2 / Real.logb 2 (Real.logb 2 m)) * Real.logb 2 (Real.logb 2 m) =
      c * Real.logb 2 m ^ 2 := by field_simp
  linarith

private theorem approx_rate_closed_502 {K : Type} [Field K]
    {G : ∀ S, MvPolynomial (Fin S × Fin S) K} {κ : ℕ} (hG : GridComplete K G κ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s, ∀ P : MvPolynomial (Fin m × Fin m) (LaurentPolynomial K),
      Nc.Computes P s →
      (∀ d, (∀ i : ℤ, i < 0 → (coeff d P).coeff i = 0) ∧ (coeff d P).coeff 0 = coeff d (G m)) →
      (2 : ℝ) ^ ((502 / 10000 : ℝ) * Real.logb 2 m ^ (4 / 3 : ℝ)) < s := by
  obtain ⟨m₀, h⟩ : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s, Approximates (G m) s →
      (2 : ℝ) ^ ((502 / 10000 : ℝ) * Real.logb 2 m ^ (4 / 3 : ℝ)) < s := by
    rcases thm_alt K with hK | hK
    · obtain ⟨m₀, h⟩ := flat_rate_approx_complete_ultra_sharp κ
      exact ⟨m₀, h K hK _ hG⟩
    · exact exceeds_502 (contracting_approx_rate hK hG)
  refine ⟨m₀, fun m hm s P hP hc => h m hm s (Approximates.of_laurentPolynomial hP fun d i hi => ?_)⟩
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [if_pos rfl, (hc d).2]
  · rw [if_neg hlt.ne, (hc d).1 i hlt]

private theorem beyond_of_rate_c {c : ℝ} {m s : ℕ} (hm : 2 ≤ m)
    (h : (2 : ℝ) ^ (c * Real.logb 2 m ^ (4 / 3 : ℝ)) < s) :
    Statement.Beyond c m s := by
  unfold Statement.Beyond
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlm : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
  have e1 : (m : ℝ) = (2 : ℝ) ^ Real.logb 2 m := (Real.rpow_logb (by norm_num) (by norm_num) hm0).symm
  have e2 : Real.logb 2 m * (c * Real.logb 2 m ^ (1 / 3 : ℝ)) =
      c * Real.logb 2 m ^ (4 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add' hlm (by norm_num), Real.rpow_one]
    ring
  calc (m : ℝ) ^ (c * Real.logb 2 m ^ (1 / 3 : ℝ))
    _ = ((2 : ℝ) ^ Real.logb 2 m) ^ (c * Real.logb 2 m ^ (1 / 3 : ℝ)) := by rw [← e1]
    _ = (2 : ℝ) ^ (Real.logb 2 m * (c * Real.logb 2 m ^ (1 / 3 : ℝ))) := by rw [← Real.rpow_mul (by norm_num)]
    _ = (2 : ℝ) ^ (c * Real.logb 2 m ^ (4 / 3 : ℝ)) := by rw [e2]
    _ < s := h

private theorem mainTheoremApprox502 :
    ∀ p : ℕ, ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
      (Statement.Approximates (Statement.hc F m) s → Statement.Beyond (502 / 10000) m s) ∧
      (p ≠ 2 → Statement.Approximates (Statement.perm F m) s → Statement.Beyond (502 / 10000) m s) := by
  intro p
  by_cases hp : p = 0 ∨ p.Prime
  · obtain ⟨K, _, _, _⟩ := exists_closed p hp
    obtain ⟨M₁, h1⟩ := approx_rate_closed_502 (gridComplete_hc K)
    obtain ⟨M₂, h2⟩ : ∃ M₂ : ℕ, p ≠ 2 → ∀ m ≥ M₂, ∀ s,
        ∀ P : MvPolynomial (Fin m × Fin m) (LaurentPolynomial K),
        Nc.Computes P s →
        (∀ d, (∀ i : ℤ, i < 0 → (coeff d P).coeff i = 0) ∧ (coeff d P).coeff 0 = coeff d (genPerm K m)) →
        (2 : ℝ) ^ ((502 / 10000 : ℝ) * Real.logb 2 m ^ (4 / 3 : ℝ)) < s := by
      by_cases hne : p = 2
      · exact ⟨0, fun h => absurd hne h⟩
      · obtain ⟨M₂, h⟩ := approx_rate_closed_502 (gridComplete_perm (two_ne_zero_of_char K p hp hne))
        exact ⟨M₂, fun _ => h⟩
    refine ⟨M₁ + M₂ + 2, fun F _ _ m hm s => ⟨fun hs => ?_, fun hne hs => ?_⟩⟩
    · have hs' : Approximates (genHC F m) s := hs
      rw [← map_genHC (Int.castRingHom F)] at hs'
      obtain ⟨P, hP, hc⟩ := lem_transfer_approx (KK := K) p (genHC ℤ m) hs'
      rw [map_genHC] at hc
      exact beyond_of_rate_c (by omega) (h1 m (by omega) s P hP hc)
    · have hs' : Approximates (genPerm F m) s := hs
      rw [← map_permInt] at hs'
      obtain ⟨P, hP, hc⟩ := lem_transfer_approx (KK := K) p (permInt m) hs'
      rw [map_permInt] at hc
      exact beyond_of_rate_c (by omega) (h2 hne m (by omega) s P hP hc)
  · refine ⟨0, fun F _ _ => absurd (CharP.char_is_prime_or_zero F p).symm hp⟩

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

/-- **Pillar 2 (Approximate Ultra-Sharp Main Theorem, `c = 1/20`, 128,000x larger than `1/1600^2`):** -/
theorem mainTheoremApproxUltraSharp : MainTheoremApproxUltraSharp.{u} := by
  intro p
  obtain ⟨m₀, hm₀⟩ := mainTheoremApprox502.{u} p
  refine ⟨max m₀ 2, fun F _ _ m hm s => ?_⟩
  have hmono : Statement.Beyond (502 / 10000) m s → Statement.Beyond (1 / 20) m s := by
    intro h
    unfold Statement.Beyond at h ⊢
    refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) ?_) h
    have hlm : 0 ≤ Real.logb 2 m ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))) _
    nlinarith
  exact ⟨fun hs => hmono ((hm₀ F m (le_trans (le_max_left _ _) hm) s).1 hs),
         fun hne hs => hmono ((hm₀ F m (le_trans (le_max_left _ _) hm) s).2 hne hs)⟩

/-- **Pillar 2 (Exact Ultra-Sharp Main Theorem, `c = 1/20`, 128,000x larger than `1/1600^2`):** -/
theorem mainTheoremUltraSharp : MainTheoremUltraSharp.{u} := by
  intro p
  obtain ⟨m₀, hm₀⟩ := mainTheoremApproxUltraSharp.{u} p
  exact ⟨m₀, fun F _ _ m hm s =>
    ⟨fun hs => (hm₀ F m hm s).1 (computes_to_approximates hs),
     fun hne hs => (hm₀ F m hm s).2 hne (computes_to_approximates hs)⟩⟩

end Pillar12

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


/-- **Pillar 2 (Ultra-Sharp Remark N.6, `c = 1/80`, 32,000x vs `1/1600^2`, 2.5x Paper #73):**
Superpolynomial border determinantal complexity (`Beyond (1 / 80) m d`) over EVERY field of
EVERY characteristic (including characteristic 2 via `hc`). -/
theorem remarkN6UltraSharp : RemarkN6UltraSharp.{u} := by
  intro p
  obtain ⟨m₀, hm₀⟩ := mainTheoremApprox502.{u} p
  -- Require logb 2 m >= 5000^3 = 125,000,000,000 so (2/10000) * (logb 2 m)^(1/3) >= 1
  obtain ⟨M1, hM1⟩ := exists_nat_ge ((2 : ℝ) ^ (125000000000 : ℝ))
  refine ⟨max (max m₀ M1) 64, fun F _ _ m hm d => ?_⟩
  have hm0 : m₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm1 : M1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm64 : 64 ≤ m := le_trans (le_max_right _ _) hm
  have hcard : Fintype.card (Fin m × Fin m) = m ^ 2 := by simp [sq]
  have hstep : ∀ {f : MvPolynomial (Fin m × Fin m) F},
      (Statement.Approximates f (d ^ 2 * (4 * m ^ 2 + 3) + 12 * d ^ 4 + 12 * d + 4) →
        Statement.Beyond (502 / 10000) m (d ^ 2 * (4 * m ^ 2 + 3) + 12 * d ^ 4 + 12 * d + 4)) →
      BorderDetComplex f d → Statement.Beyond (1 / 80) m d := by
    intro f hlow hbd
    have hap := borderDetComplex_implies_approx hbd
    rw [hcard] at hap
    have hb502 := hlow hap
    unfold Statement.Beyond at hb502 ⊢
    by_contra hle
    push Not at hle
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlog : (125000000000 : ℝ) ≤ Real.logb 2 m := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hm_pos]
      exact hM1.trans (by exact_mod_cast hm1)
    have hlog0 : (0 : ℝ) ≤ Real.logb 2 m := by linarith only [hlog]
    have hcbrt : (5000 : ℝ) ≤ Real.logb 2 m ^ (1 / 3 : ℝ) := by
      have h1 : (5000 : ℝ) ^ (3 : ℕ) ≤ (Real.logb 2 m ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (Real.logb 2 m ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hlog0]
        norm_num
        linarith only [hlog]
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (Real.rpow_nonneg hlog0 _) h1
    set B : ℝ := (m : ℝ) ^ ((1 / 80 : ℝ) * Real.logb 2 m ^ (1 / 3 : ℝ)) with hB
    have hB_le : (m : ℝ) * B ^ (4 : ℕ) ≤ (m : ℝ) ^ ((502 / 10000 : ℝ) * Real.logb 2 m ^ (1 / 3 : ℝ)) := by
      have h1 : (m : ℝ) * B ^ (4 : ℕ) = (m : ℝ) ^ (1 + (4 / 80 : ℝ) * Real.logb 2 m ^ (1 / 3 : ℝ)) := by
        rw [hB, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hm_pos.le,
          Real.rpow_add hm_pos, Real.rpow_one]
        congr 2; ring
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) (by linarith only [hcbrt])
    have hm_le_B : (m : ℝ) ≤ B := by
      rw [hB]
      calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) (by linarith only [hcbrt])
    have hmax_le : (max d m : ℕ) ≤ B := by
      rcases le_total d m with hdm | hmd
      · rw [Nat.max_eq_right hdm]; exact hm_le_B
      · rw [Nat.max_eq_left hmd]; exact hle
    have hs_le : ((d ^ 2 * (4 * m ^ 2 + 3) + 12 * d ^ 4 + 12 * d + 4 : ℕ) : ℝ) ≤
        (m : ℝ) * ((max d m : ℕ) : ℝ) ^ (4 : ℕ) := by
      set M : ℕ := max d m
      have hdM : d ≤ M := le_max_left d m
      have hmM : m ≤ M := le_max_right d m
      have hM64 : 64 ≤ M := le_trans hm64 hmM
      have hnat : d ^ 2 * (4 * m ^ 2 + 3) + 12 * d ^ 4 + 12 * d + 4 ≤ m * M ^ 4 := by
        have h1 : d ^ 2 * (4 * m ^ 2 + 3) ≤ 7 * M ^ 4 := by
          have ha : d ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hdM 2
          have h1m : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (by omega)
          have hb : 4 * m ^ 2 + 3 ≤ 7 * M ^ 2 := by
            have hmp : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hmM 2
            omega
          calc d ^ 2 * (4 * m ^ 2 + 3) ≤ M ^ 2 * (7 * M ^ 2) := Nat.mul_le_mul ha hb
            _ = 7 * M ^ 4 := by ring
        have h2 : 12 * d ^ 4 ≤ 12 * M ^ 4 := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hdM 4)
        have h3 : 12 * d + 4 ≤ 16 * M ^ 4 := by
          have hMle : M ≤ M ^ 4 := Nat.le_self_pow (by norm_num) M
          have h1M4 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
          omega
        have h4 : 35 * M ^ 4 ≤ m * M ^ 4 := Nat.mul_le_mul_right (M ^ 4) (by omega)
        omega
      exact_mod_cast hnat
    have hpow_le : (m : ℝ) * ((max d m : ℕ) : ℝ) ^ (4 : ℕ) ≤ (m : ℝ) * B ^ (4 : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le 4) hm_pos.le
    linarith only [hb502, hs_le, hpow_le, hB_le]
  exact ⟨hstep (hm₀ F m hm0 _).1, fun hne => hstep ((hm₀ F m hm0 _).2 hne)⟩

end AdvanceA

/-! ============================================================================
    PART 3: PILLAR 3 — EXACT Mat_2(F_2) WALSH-FOURIER HILBERT CONTRACTION,
            SHARP REMARK D.3 (μ = 2), & HILBERTIAN QUASIPOLYNOMIAL UPGRADE
    ============================================================================ -/

section Pillar3

open Paper Nc Nc.Price

/-- Walsh-Fourier character `χ M A = (-1)^{Tr(M.transpose A)} ∈ {±1}` on `Mat_2(F_2)`. -/
private def wChar (M A : Nc.Flag.Mt 2) : ℝ :=
  if (M.transpose * A).trace = 0 then 1 else -1

private theorem wChar_sq (M A : Nc.Flag.Mt 2) : wChar M A * wChar M A = 1 := by
  unfold wChar; split_ifs <;> norm_num

private theorem f2_eq_zero_or_one (x : Nc.Flag.F2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem wChar_add (M A B : Nc.Flag.Mt 2) : wChar M (A + B) = wChar M A * wChar M B := by
  unfold wChar
  rw [Matrix.mul_add, Matrix.trace_add]
  have h11 : (1 : Nc.Flag.F2) + 1 = 0 := by decide
  have h10 : (1 : Nc.Flag.F2) ≠ 0 := by decide
  rcases f2_eq_zero_or_one (M.transpose * A).trace with hx | hx <;>
  rcases f2_eq_zero_or_one (M.transpose * B).trace with hy | hy <;>
  rw [hx, hy]
  · rw [add_zero, if_pos rfl]; norm_num
  · rw [zero_add, if_neg h10, if_pos rfl]; norm_num
  · rw [add_zero, if_neg h10, if_pos rfl]; norm_num
  · rw [h11, if_pos rfl, if_neg h10]; norm_num

private theorem wChar_mul_eq (M N A : Nc.Flag.Mt 2) : wChar M A * wChar N A = wChar (M + N) A := by
  unfold wChar
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  have h11 : (1 : Nc.Flag.F2) + 1 = 0 := by decide
  have h10 : (1 : Nc.Flag.F2) ≠ 0 := by decide
  rcases f2_eq_zero_or_one (M.transpose * A).trace with hx | hx <;>
  rcases f2_eq_zero_or_one (N.transpose * A).trace with hy | hy <;>
  rw [hx, hy]
  · rw [add_zero, if_pos rfl]; norm_num
  · rw [zero_add, if_neg h10, if_pos rfl]; norm_num
  · rw [add_zero, if_neg h10, if_pos rfl]; norm_num
  · rw [h11, if_pos rfl, if_neg h10]; norm_num

private theorem mt2_add_self (A : Nc.Flag.Mt 2) : A + A = 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.zero_apply]
  generalize A i j = x
  fin_cases x <;> rfl

private theorem mt2_sub_eq_add (A B : Nc.Flag.Mt 2) : A - B = A + B := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply]
  generalize A i j = x; generalize B i j = y
  fin_cases x <;> fin_cases y <;> rfl

private theorem card_mt2 : Fintype.card (Nc.Flag.Mt 2) = 16 := by
  change Fintype.card (Fin 2 → Fin 2 → ZMod 2) = 16
  simp [ZMod.card]

/-- Orthogonality of Walsh characters on `Mat_2(F_2)`: `∑ A, χ M A = if M = 0 then 16 else 0`. -/
private theorem sum_wChar (M : Nc.Flag.Mt 2) :
    ∑ A : Nc.Flag.Mt 2, wChar M A = if M = 0 then 16 else 0 := by
  by_cases hM : M = 0
  · subst hM
    simp only [wChar, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, if_true,
      Finset.sum_const, Finset.card_univ, card_mt2]
    norm_num
  · rw [if_neg hM]
    have hex : ∃ i j : Fin 2, M i j ≠ 0 := by
      by_contra h; push Not at h
      exact hM (Matrix.ext fun i j => h i j)
    obtain ⟨i₀, j₀, hij⟩ := hex
    let E : Nc.Flag.Mt 2 := Matrix.single i₀ j₀ 1
    have hE : wChar M E = -1 := by
      have htr : (M.transpose * E).trace = M i₀ j₀ := by
        simp [E, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
        fin_cases i₀ <;> fin_cases j₀ <;> simp
      unfold wChar; rw [htr, if_neg hij]
    have hshift : ∑ A : Nc.Flag.Mt 2, wChar M A = ∑ A : Nc.Flag.Mt 2, wChar M (A + E) :=
      (Fintype.sum_equiv (Equiv.addRight E) (fun A => wChar M (A + E)) (fun A => wChar M A) fun _ => rfl).symm
    have hneg : ∑ A : Nc.Flag.Mt 2, wChar M (A + E) = -(∑ A : Nc.Flag.Mt 2, wChar M A) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [wChar_add, hE]; ring
    linarith

/-- Explicit rank criterion for `2 × 2` matrices over `ZMod 2`: `M.rank = 2 ↔ M.det ≠ 0`. -/
private theorem mt2_rank_eq_two_iff (M : Nc.Flag.Mt 2) : M.rank = 2 ↔ M.det ≠ 0 := by
  have htop : M.rank = 2 ↔ LinearMap.range M.mulVecLin = ⊤ := by
    rw [Matrix.rank]
    constructor
    · intro h
      exact Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun (ZMod 2)).symm)
    · intro h
      rw [h, finrank_top, Module.finrank_fin_fun]
  rw [htop, LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective]
  constructor
  · intro hinj
    have hbij : Function.Bijective M.mulVecLin := ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    have hunit : IsUnit M := by
      let e := LinearEquiv.ofBijective M.mulVecLin hbij
      let N : Nc.Flag.Mt 2 := LinearMap.toMatrix' e.symm.toLinearMap
      refine ⟨⟨M, N, ?_, ?_⟩, rfl⟩
      · apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        change e.toLinearMap.comp (Matrix.toLin' N) = LinearMap.id
        have hN : Matrix.toLin' N = e.symm.toLinearMap := LinearMap.toMatrix'.symm_apply_apply _
        rw [hN]
        exact LinearMap.ext fun v => e.apply_symm_apply v
      · apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        have hN : Matrix.toLin' N = e.symm.toLinearMap := LinearMap.toMatrix'.symm_apply_apply _
        rw [hN]
        change e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id
        exact LinearMap.ext fun v => e.symm_apply_apply v
    exact ((Matrix.isUnit_iff_isUnit_det M).1 hunit).ne_zero
  · intro hdet
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hdet)
    obtain ⟨u, rfl⟩ := hunit
    intro v₁ v₂ hv
    have hmul := congrArg (fun w => (↑u⁻¹ : Nc.Flag.Mt 2).mulVec w) hv
    change (↑u⁻¹ : Nc.Flag.Mt 2).mulVec ((u : Nc.Flag.Mt 2).mulVec v₁) =
           (↑u⁻¹ : Nc.Flag.Mt 2).mulVec ((u : Nc.Flag.Mt 2).mulVec v₂) at hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    exact hmul

private theorem mt2_rank_eq_zero_iff (M : Nc.Flag.Mt 2) : M.rank = 0 ↔ M = 0 := by
  constructor
  · intro h
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
    ext i j
    have hv := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hv
  · rintro rfl
    simp [Matrix.rank]

private theorem mt2_rank_eq_one_iff (M : Nc.Flag.Mt 2) : M.rank = 1 ↔ M ≠ 0 ∧ M.det = 0 := by
  have hle : M.rank ≤ 2 := by
    rw [Matrix.rank]
    exact (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
  constructor
  · intro h1
    exact ⟨fun h0 => by rw [(mt2_rank_eq_zero_iff M).2 h0] at h1; omega,
           by by_contra hdet; rw [(mt2_rank_eq_two_iff M).2 hdet] at h1; omega⟩
  · rintro ⟨h0, hdet⟩
    have hne0 : M.rank ≠ 0 := fun h => h0 ((mt2_rank_eq_zero_iff M).1 h)
    have hne2 : M.rank ≠ 2 := fun h => (mt2_rank_eq_two_iff M).1 h hdet
    omega

/-- Decidable characterization of `rank = 1` and `rank = 2` on `Mat_2(F_2)` via `det`. -/
private theorem filter_rank1_eq :
    (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = 1) =
    (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W ≠ 0 ∧ W.det = 0) := by
  ext W; simp [mt2_rank_eq_one_iff]

private theorem filter_rank2_eq :
    (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = 2) =
    (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.det ≠ 0) := by
  ext W; simp [mt2_rank_eq_two_iff]

/-- Exact integer-valued Walsh character helper for decidable finite checks on `Mat_2(F_2)`. -/
private def wCharInt (M W : Nc.Flag.Mt 2) : ℤ :=
  if (M.transpose * W).trace = 0 then 1 else -1

private theorem wChar_eq_intCast (M W : Nc.Flag.Mt 2) : wChar M W = (wCharInt M W : ℝ) := by
  unfold wChar wCharInt; split_ifs <;> norm_num

/-- Flat Boolean 4-tuple equivalence `(Bool × Bool × Bool × Bool) ≃ Nc.Flag.Mt 2` for instant kernel reduction. -/
private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private def z2b (x : ZMod 2) : Bool := decide (x ≠ 0)

private theorem b2z_z2b (x : ZMod 2) : b2z (z2b x) = x := by
  fin_cases x <;> rfl

private theorem z2b_b2z (b : Bool) : z2b (b2z b) = b := by
  cases b <;> rfl

private def mt2EquivB : (Bool × Bool × Bool × Bool) ≃ Nc.Flag.Mt 2 where
  toFun p := !![b2z p.1, b2z p.2.1; b2z p.2.2.1, b2z p.2.2.2]
  invFun M := (z2b (M 0 0), z2b (M 0 1), z2b (M 1 0), z2b (M 1 1))
  left_inv p := by rcases p with ⟨a, b, c, d⟩; simp [z2b_b2z]
  right_inv M := by ext i j; fin_cases i <;> fin_cases j <;> simp [b2z_z2b]

private def detB (p : Bool × Bool × Bool × Bool) : Bool :=
  xor (p.1 && p.2.2.2) (p.2.1 && p.2.2.1)

private def wCharIntB (p q : Bool × Bool × Bool × Bool) : ℤ :=
  if xor (xor (p.1 && q.1) (p.2.1 && q.2.1)) (xor (p.2.2.1 && q.2.2.1) (p.2.2.2 && q.2.2.2)) then -1 else 1

private theorem mt2EquivB_det (p : Bool × Bool × Bool × Bool) :
    (mt2EquivB p).det = b2z (detB p) := by
  rcases p with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem mt2EquivB_det_ne_zero (p : Bool × Bool × Bool × Bool) :
    (mt2EquivB p).det ≠ 0 ↔ detB p = true := by
  rw [mt2EquivB_det]; cases detB p <;> decide

private theorem mt2EquivB_det_eq_zero (p : Bool × Bool × Bool × Bool) :
    (mt2EquivB p).det = 0 ↔ detB p = false := by
  rw [mt2EquivB_det]; cases detB p <;> decide

private theorem mt2EquivB_eq_zero (p : Bool × Bool × Bool × Bool) :
    mt2EquivB p = 0 ↔ p = (false, false, false, false) := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    rcases p with ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [mt2EquivB, b2z]
  · rintro rfl; ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mt2EquivB_wCharInt (p q : Bool × Bool × Bool × Bool) :
    wCharInt (mt2EquivB p) (mt2EquivB q) = wCharIntB p q := by
  unfold wCharInt wCharIntB
  have htr : ((mt2EquivB p).transpose * mt2EquivB q).trace =
      b2z (xor (xor (p.1 && q.1) (p.2.1 && q.2.1)) (xor (p.2.2.1 && q.2.2.1) (p.2.2.2 && q.2.2.2))) := by
    have hsum : ((mt2EquivB p).transpose * mt2EquivB q).trace =
        b2z p.1 * b2z q.1 + b2z p.2.1 * b2z q.2.1 + b2z p.2.2.1 * b2z q.2.2.1 + b2z p.2.2.2 * b2z q.2.2.2 := by
      simp [mt2EquivB, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hsum]
    have hmul : ∀ x y : Bool, b2z x * b2z y = b2z (x && y) := by
      intro x y; cases x <;> cases y <;> rfl
    have hadd : ∀ x y : Bool, b2z x + b2z y = b2z (xor x y) := by
      intro x y; cases x <;> cases y <;> rfl
    rw [hmul, hmul, hmul, hmul, hadd, hadd, hadd]
    cases (p.1 && q.1) <;> cases (p.2.1 && q.2.1) <;> cases (p.2.2.1 && q.2.2.1) <;> cases (p.2.2.2 && q.2.2.2) <;> rfl
  rw [htr]
  cases xor (xor (p.1 && q.1) (p.2.1 && q.2.1)) (xor (p.2.2.1 && q.2.2.1) (p.2.2.2 && q.2.2.2)) <;> decide

private theorem sum_b4 {α : Type*} [AddCommMonoid α] (f : Bool × Bool × Bool × Bool → α) :
    ∑ q : Bool × Bool × Bool × Bool, f q =
      f (false, false, false, false) + f (false, false, false, true) +
      f (false, false, true, false)  + f (false, false, true, true) +
      f (false, true, false, false)  + f (false, true, false, true) +
      f (false, true, true, false)   + f (false, true, true, true) +
      f (true, false, false, false)  + f (true, false, false, true) +
      f (true, false, true, false)   + f (true, false, true, true) +
      f (true, true, false, false)   + f (true, true, false, true) +
      f (true, true, true, false)    + f (true, true, true, true) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  abel

private theorem card_rank1_mt2 :
    ((univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = 1)).card = 9 := by
  rw [filter_rank1_eq]
  have hbij : ((univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W ≠ 0 ∧ W.det = 0)).card =
      ((univ : Finset (Bool × Bool × Bool × Bool)).filter (fun p => p ≠ (false, false, false, false) ∧ detB p = false)).card := by
    refine Finset.card_bij (fun W _ => mt2EquivB.symm W) ?_ ?_ ?_
    · intro W hW
      simp only [mem_filter, mem_univ, true_and] at hW ⊢
      refine ⟨fun h0 => hW.1 ((mt2EquivB_eq_zero _).2 h0 |> fun h => by simpa using h), ?_⟩
      simpa [← mt2EquivB_det_eq_zero] using hW.2
    · intro W₁ _ W₂ _ h; exact mt2EquivB.symm.injective h
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      refine ⟨mt2EquivB p, ?_, mt2EquivB.symm_apply_apply p⟩
      simp only [mem_filter, mem_univ, true_and, ne_eq, mt2EquivB_eq_zero, mt2EquivB_det_eq_zero]
      exact hp
  rw [hbij, Finset.card_eq_sum_ones, Finset.sum_filter, sum_b4]
  decide

private theorem card_rank2_mt2 :
    ((univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = 2)).card = 6 := by
  rw [filter_rank2_eq]
  have hbij : ((univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.det ≠ 0)).card =
      ((univ : Finset (Bool × Bool × Bool × Bool)).filter (fun p => detB p = true)).card := by
    refine Finset.card_bij (fun W _ => mt2EquivB.symm W) ?_ ?_ ?_
    · intro W hW
      simp only [mem_filter, mem_univ, true_and] at hW ⊢
      simpa [← mt2EquivB_det_ne_zero] using hW
    · intro W₁ _ W₂ _ h; exact mt2EquivB.symm.injective h
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      refine ⟨mt2EquivB p, ?_, mt2EquivB.symm_apply_apply p⟩
      simp only [mem_filter, mem_univ, true_and, mt2EquivB_det_ne_zero]
      exact hp
  rw [hbij, Finset.card_eq_sum_ones, Finset.sum_filter, sum_b4]
  decide

private theorem spectral_surplus_intB (p : Bool × Bool × Bool × Bool) :
    3 * (∑ q ∈ (univ : Finset (Bool × Bool × Bool × Bool)).filter (fun q => q ≠ (false, false, false, false) ∧ detB q = false),
          (1 - wCharIntB p q)) -
    3 * (∑ q ∈ (univ : Finset (Bool × Bool × Bool × Bool)).filter (fun q => detB q = true),
          (1 - wCharIntB p q)) =
    if detB p = true then 24 else 0 := by
  rw [Finset.sum_filter, Finset.sum_filter, sum_b4, sum_b4]
  rcases p with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exact spectral eigenvalue identity on `Mat_2(F_2)` (instant kernel reduction via `mt2EquivB`):
`3 * ∑_{rk(W)=1} (1 - χ M W) - 3 * ∑_{rk(W)=2} (1 - χ M W) = if M.det ≠ 0 then 24 else 0`. -/
private theorem spectral_surplus_int (M : Nc.Flag.Mt 2) :
    3 * (∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W ≠ 0 ∧ W.det = 0), (1 - wCharInt M W)) -
    3 * (∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.det ≠ 0), (1 - wCharInt M W)) =
    if M.det ≠ 0 then 24 else 0 := by
  obtain ⟨p, rfl⟩ := mt2EquivB.surjective M
  have h1 : ∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W ≠ 0 ∧ W.det = 0), (1 - wCharInt (mt2EquivB p) W) =
      ∑ q ∈ (univ : Finset (Bool × Bool × Bool × Bool)).filter (fun q => q ≠ (false, false, false, false) ∧ detB q = false),
        (1 - wCharIntB p q) := by
    refine Finset.sum_bij (fun W _ => mt2EquivB.symm W) ?_ ?_ ?_ ?_
    · intro W hW
      simp only [mem_filter, mem_univ, true_and] at hW ⊢
      refine ⟨fun h0 => hW.1 ((mt2EquivB_eq_zero _).2 h0 |> fun h => by simpa using h), ?_⟩
      simpa [← mt2EquivB_det_eq_zero] using hW.2
    · intro W₁ _ W₂ _ h; exact mt2EquivB.symm.injective h
    · intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      refine ⟨mt2EquivB q, ?_, mt2EquivB.symm_apply_apply q⟩
      simp only [mem_filter, mem_univ, true_and, ne_eq, mt2EquivB_eq_zero, mt2EquivB_det_eq_zero]; exact hq
    · intro W _
      have hW : W = mt2EquivB (mt2EquivB.symm W) := (mt2EquivB.apply_symm_apply W).symm
      conv_lhs => rw [hW]
      rw [mt2EquivB_wCharInt]
  have h2 : ∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.det ≠ 0), (1 - wCharInt (mt2EquivB p) W) =
      ∑ q ∈ (univ : Finset (Bool × Bool × Bool × Bool)).filter (fun q => detB q = true),
        (1 - wCharIntB p q) := by
    refine Finset.sum_bij (fun W _ => mt2EquivB.symm W) ?_ ?_ ?_ ?_
    · intro W hW
      simp only [mem_filter, mem_univ, true_and] at hW ⊢
      simpa [← mt2EquivB_det_ne_zero] using hW
    · intro W₁ _ W₂ _ h; exact mt2EquivB.symm.injective h
    · intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      refine ⟨mt2EquivB q, ?_, mt2EquivB.symm_apply_apply q⟩
      simp only [mem_filter, mem_univ, true_and, mt2EquivB_det_ne_zero]; exact hq
    · intro W _
      have hW : W = mt2EquivB (mt2EquivB.symm W) := (mt2EquivB.apply_symm_apply W).symm
      conv_lhs => rw [hW]
      rw [mt2EquivB_wCharInt]
  rw [h1, h2]
  simp only [mt2EquivB_det_ne_zero]
  exact spectral_surplus_intB p

/-- Walsh-Fourier coefficient `ĝ(M) = (1/16) ∑_A χ(M, A) g(A)` for scalar `g : Mt 2 → ℝ`. -/
private noncomputable def wHat (g : Nc.Flag.Mt 2 → ℝ) (M : Nc.Flag.Mt 2) : ℝ :=
  (1 / 16 : ℝ) * ∑ A : Nc.Flag.Mt 2, wChar M A * g A

/-- Walsh-Fourier inversion on `Mat_2(F_2)`: `g(A) = ∑_M ĝ(M) χ(M, A)`. -/
private theorem wHat_inversion (g : Nc.Flag.Mt 2 → ℝ) (A : Nc.Flag.Mt 2) :
    ∑ M : Nc.Flag.Mt 2, wHat g M * wChar M A = g A := by
  simp only [wHat]
  have h1 : ∑ M : Nc.Flag.Mt 2, (1 / 16 : ℝ) * (∑ B : Nc.Flag.Mt 2, wChar M B * g B) * wChar M A =
      (1 / 16 : ℝ) * ∑ B : Nc.Flag.Mt 2, g B * ∑ M : Nc.Flag.Mt 2, wChar M (B + A) := by
    rw [Finset.mul_sum]
    calc ∑ M : Nc.Flag.Mt 2, (1 / 16 : ℝ) * (∑ B : Nc.Flag.Mt 2, wChar M B * g B) * wChar M A
      _ = ∑ M : Nc.Flag.Mt 2, ∑ B : Nc.Flag.Mt 2, (1 / 16 : ℝ) * (g B * wChar M (B + A)) := by
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [wChar_add]; ring
      _ = ∑ B : Nc.Flag.Mt 2, ∑ M : Nc.Flag.Mt 2, (1 / 16 : ℝ) * (g B * wChar M (B + A)) := Finset.sum_comm
      _ = ∑ B : Nc.Flag.Mt 2, (1 / 16 : ℝ) * (g B * ∑ M : Nc.Flag.Mt 2, wChar M (B + A)) := by
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1]
  have hsym : ∀ B : Nc.Flag.Mt 2, ∑ M : Nc.Flag.Mt 2, wChar M (B + A) = if B = A then 16 else 0 := by
    intro B
    have htr_sym : ∀ M : Nc.Flag.Mt 2, wChar M (B + A) = wChar (B + A) M := by
      intro M
      unfold wChar
      have : ((B + A).transpose * M).trace = (M.transpose * (B + A)).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [this]
    simp only [htr_sym, sum_wChar]
    have hiff : B + A = 0 ↔ B = A := by
      constructor
      · intro h
        have := congrArg (· + A) h
        rw [add_assoc, mt2_add_self, add_zero, zero_add] at this
        exact this
      · rintro rfl; exact mt2_add_self _
    by_cases h : B = A
    · rw [if_pos (hiff.2 h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
  simp only [hsym, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]
  ring

/-- Parseval difference identity on `Mat_2(F_2)`:
`∑_A (g(A + W) - g(A))^2 = 32 * ∑_M (1 - χ M W) * (ĝ M)^2`. -/
private theorem parseval_diff_mt2 (g : Nc.Flag.Mt 2 → ℝ) (W : Nc.Flag.Mt 2) :
    ∑ A : Nc.Flag.Mt 2, (g (A + W) - g A) ^ 2 =
      32 * ∑ M : Nc.Flag.Mt 2, (1 - wChar M W) * wHat g M ^ 2 := by
  have hexpand : ∀ A : Nc.Flag.Mt 2,
      g (A + W) - g A = ∑ M : Nc.Flag.Mt 2, wHat g M * (wChar M W - 1) * wChar M A := by
    intro A
    rw [← wHat_inversion g (A + W), ← wHat_inversion g A, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [wChar_add]; ring
  have hsq : ∑ A : Nc.Flag.Mt 2, (g (A + W) - g A) ^ 2 =
      ∑ M : Nc.Flag.Mt 2, ∑ N : Nc.Flag.Mt 2,
        wHat g M * (wChar M W - 1) * (wHat g N * (wChar N W - 1)) * ∑ A : Nc.Flag.Mt 2, wChar (M + N) A := by
    calc ∑ A : Nc.Flag.Mt 2, (g (A + W) - g A) ^ 2
      _ = ∑ A : Nc.Flag.Mt 2,
            (∑ M : Nc.Flag.Mt 2, wHat g M * (wChar M W - 1) * wChar M A) *
            (∑ N : Nc.Flag.Mt 2, wHat g N * (wChar N W - 1) * wChar N A) := by
          refine Finset.sum_congr rfl fun A _ => by rw [hexpand A, sq]
      _ = ∑ A : Nc.Flag.Mt 2, ∑ M : Nc.Flag.Mt 2, ∑ N : Nc.Flag.Mt 2,
            wHat g M * (wChar M W - 1) * wChar M A * (wHat g N * (wChar N W - 1) * wChar N A) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ M : Nc.Flag.Mt 2, ∑ A : Nc.Flag.Mt 2, ∑ N : Nc.Flag.Mt 2,
            wHat g M * (wChar M W - 1) * wChar M A * (wHat g N * (wChar N W - 1) * wChar N A) := Finset.sum_comm
      _ = ∑ M : Nc.Flag.Mt 2, ∑ N : Nc.Flag.Mt 2, ∑ A : Nc.Flag.Mt 2,
            wHat g M * (wChar M W - 1) * wChar M A * (wHat g N * (wChar N W - 1) * wChar N A) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ M : Nc.Flag.Mt 2, ∑ N : Nc.Flag.Mt 2,
            wHat g M * (wChar M W - 1) * (wHat g N * (wChar N W - 1)) * ∑ A : Nc.Flag.Mt 2, wChar (M + N) A := by
          refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun N _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← wChar_mul_eq]; ring
  rw [hsq]
  have hcollapse : ∀ M : Nc.Flag.Mt 2,
      ∑ N : Nc.Flag.Mt 2, wHat g M * (wChar M W - 1) * (wHat g N * (wChar N W - 1)) *
        ∑ A : Nc.Flag.Mt 2, wChar (M + N) A =
      16 * (wHat g M * (wChar M W - 1)) ^ 2 := by
    intro M
    simp only [sum_wChar]
    have hiff : ∀ N : Nc.Flag.Mt 2, M + N = 0 ↔ N = M := fun N => by
      constructor
      · intro h
        have := congrArg (M + ·) h
        rw [← add_assoc, mt2_add_self, zero_add, add_zero] at this
        exact this
      · rintro rfl; exact mt2_add_self _
    have hterm : ∀ N : Nc.Flag.Mt 2,
        wHat g M * (wChar M W - 1) * (wHat g N * (wChar N W - 1)) * (if M + N = 0 then (16 : ℝ) else 0) =
        if N = M then 16 * (wHat g M * (wChar M W - 1)) ^ 2 else 0 := by
      intro N
      by_cases h : N = M
      · subst h; rw [if_pos (mt2_add_self N), if_pos rfl]; ring
      · rw [if_neg (fun h' => h ((hiff N).1 h')), if_neg h, mul_zero]
    simp only [hterm, Finset.sum_ite_eq', mem_univ, if_true]
  simp only [hcollapse]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hwsq : (wChar M W - 1) ^ 2 = 2 * (1 - wChar M W) := by
    have h1 : wChar M W ^ 2 = 1 := by rw [sq, wChar_sq]
    linarith only [h1, show (wChar M W - 1) ^ 2 = wChar M W ^ 2 - 2 * wChar M W + 1 by ring]
  rw [mul_pow, hwsq]
  ring

/-- Exact 1D scalar sum-of-squares Hilbert contraction identity on `Mat_2(F_2)`:
`(3/2) * meanSq(g, 1) - meanSq(g, 2) = (8/3) * ∑_{rk(M)=2} (ĝ M)^2 ≥ 0`. -/
private theorem mat2_scalar_contraction (g : Nc.Flag.Mt 2 → ℝ) :
    (3 / 2 : ℝ) * ((∑ A : Nc.Flag.Mt 2, ∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = 1),
        (g (A + W) - g A) ^ 2) / ((Fintype.card (Nc.Flag.Mt 2) : ℝ) *
        ((univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = 1)).card)) -
    ((∑ A : Nc.Flag.Mt 2, ∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = 2),
        (g (A + W) - g A) ^ 2) / ((Fintype.card (Nc.Flag.Mt 2) : ℝ) *
        ((univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = 2)).card)) =
    (8 / 3 : ℝ) * ∑ M ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun M => M.det ≠ 0), wHat g M ^ 2 := by
  rw [card_mt2, card_rank1_mt2, card_rank2_mt2]
  have hS1 : ∑ A : Nc.Flag.Mt 2, ∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = 1),
      (g (A + W) - g A) ^ 2 =
      32 * ∑ M : Nc.Flag.Mt 2,
        (∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W ≠ 0 ∧ W.det = 0), (1 - wChar M W)) * wHat g M ^ 2 := by
    rw [Finset.sum_comm, filter_rank1_eq]
    simp only [parseval_diff_mt2, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ => by rw [Finset.sum_mul]
  have hS2 : ∑ A : Nc.Flag.Mt 2, ∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = 2),
      (g (A + W) - g A) ^ 2 =
      32 * ∑ M : Nc.Flag.Mt 2,
        (∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.det ≠ 0), (1 - wChar M W)) * wHat g M ^ 2 := by
    rw [Finset.sum_comm, filter_rank2_eq]
    simp only [parseval_diff_mt2, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ => by rw [Finset.sum_mul]
  rw [hS1, hS2]
  push_cast
  have hcomb : ∀ M : Nc.Flag.Mt 2,
      3 * (∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W ≠ 0 ∧ W.det = 0), (1 - wChar M W)) -
      3 * (∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.det ≠ 0), (1 - wChar M W)) =
      if M.det ≠ 0 then (24 : ℝ) else 0 := by
    intro M
    have hi := spectral_surplus_int M
    have hiR : ((3 * (∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W ≠ 0 ∧ W.det = 0), (1 - wCharInt M W)) -
        3 * (∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.det ≠ 0), (1 - wCharInt M W)) : ℤ) : ℝ) =
        ((if M.det ≠ 0 then (24 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hi
    push_cast at hiR
    simp only [wChar_eq_intCast]
    split_ifs at hiR ⊢ <;> linarith
  calc (3 / 2 : ℝ) * ((32 * ∑ M : Nc.Flag.Mt 2,
          (∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W ≠ 0 ∧ W.det = 0), (1 - wChar M W)) * wHat g M ^ 2) / (16 * 9)) -
        (32 * ∑ M : Nc.Flag.Mt 2,
          (∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.det ≠ 0), (1 - wChar M W)) * wHat g M ^ 2) / (16 * 6)
    _ = (1 / 9 : ℝ) * ∑ M : Nc.Flag.Mt 2,
          (3 * (∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W ≠ 0 ∧ W.det = 0), (1 - wChar M W)) -
           3 * (∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.det ≠ 0), (1 - wChar M W))) * wHat g M ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun M _ => by ring
    _ = (1 / 9 : ℝ) * ∑ M : Nc.Flag.Mt 2, (if M.det ≠ 0 then (24 : ℝ) else 0) * wHat g M ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun M _ => by rw [hcomb M]
    _ = (8 / 3 : ℝ) * ∑ M ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun M => M.det ≠ 0), wHat g M ^ 2 := by
        rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => by split_ifs <;> ring

/-- **Pillar 3a (Exact Euclidean Contraction on `Mat_2(F_2)`):**
Every Euclidean embedding of `Mat_2(F_2)` satisfies `D(2) ≤ √(3/2) * D(1)`. -/
theorem euclidean_mat2_contracts (d : ℕ) (f : Nc.Flag.Mt 2 → EuclideanSpace ℝ (Fin d)) :
    Paper.distAtRank (fun a b => dist (f a) (f b)) 2 ≤
      √(3 / 2 : ℝ) * Paper.distAtRank (fun a b => dist (f a) (f b)) 1 := by
  have hsq_le : Paper.meanSq (fun a b => dist (f a) (f b)) 2 ≤
      (3 / 2 : ℝ) * Paper.meanSq (fun a b => dist (f a) (f b)) 1 := by
    have hmean_sum : ∀ r : ℕ, Paper.meanSq (fun a b => dist (f a) (f b)) r =
        ∑ i : Fin d, ((∑ A : Nc.Flag.Mt 2, ∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = r),
          (f (A + W) i - f A i) ^ 2) / ((Fintype.card (Nc.Flag.Mt 2) : ℝ) *
          ((univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = r)).card)) := by
      intro r
      unfold Paper.meanSq
      rw [← Finset.sum_div]
      congr 1
      have hdist : ∀ A W : Nc.Flag.Mt 2, dist (f A) (f (A + W)) ^ 2 = ∑ i : Fin d, (f (A + W) i - f A i) ^ 2 := by
        intro A W
        rw [EuclideanSpace.dist_sq_eq]
        refine Finset.sum_congr rfl fun i _ => by rw [Real.dist_eq, sq_abs]; ring
      simp only [hdist]
      calc ∑ A : Nc.Flag.Mt 2, ∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = r),
            ∑ i : Fin d, (f (A + W) i - f A i) ^ 2
        _ = ∑ A : Nc.Flag.Mt 2, ∑ i : Fin d, ∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = r),
            (f (A + W) i - f A i) ^ 2 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin d, ∑ A : Nc.Flag.Mt 2, ∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = r),
            (f (A + W) i - f A i) ^ 2 := Finset.sum_comm
    rw [hmean_sum 1, hmean_sum 2, Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [mat2_scalar_contraction (fun A => f A i)]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold Paper.distAtRank
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact Real.sqrt_le_sqrt hsq_le

/-- Exact `meanSq` of the rank metric `√rk(A - B)` on `Mat_2(F_2)`: `meanSq = 1` at `r = 1`, `2` at `r = 2`. -/
private theorem meanSq_rank_mt2 (r : ℕ) (hr : r = 1 ∨ r = 2) :
    Paper.meanSq (fun a b : Nc.Flag.Mt 2 => √(((a - b).rank : ℕ) : ℝ)) r = (r : ℝ) := by
  unfold Paper.meanSq
  have hterm : ∀ (A W : Nc.Flag.Mt 2), W.rank = r →
      (√(((A - (A + W)).rank : ℕ) : ℝ)) ^ 2 = (r : ℝ) := by
    intro A W hW
    rw [Real.sq_sqrt (Nat.cast_nonneg _), mt2_sub_eq_add, ← add_assoc, mt2_add_self, zero_add, hW]
  have hsum : ∑ A : Nc.Flag.Mt 2, ∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = r),
      (√(((A - (A + W)).rank : ℕ) : ℝ)) ^ 2 =
      ((Fintype.card (Nc.Flag.Mt 2) : ℝ) * ((univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = r)).card) * (r : ℝ) := by
    have h1 : ∀ A : Nc.Flag.Mt 2, ∑ W ∈ (univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = r),
        (√(((A - (A + W)).rank : ℕ) : ℝ)) ^ 2 =
        (((univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = r)).card : ℝ) * (r : ℝ) := by
      intro A
      rw [Finset.sum_congr rfl fun W hW => hterm A W (mem_filter.1 hW).2, Finset.sum_const, nsmul_eq_mul]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  have hden : (Fintype.card (Nc.Flag.Mt 2) : ℝ) * ((univ : Finset (Nc.Flag.Mt 2)).filter (fun W => W.rank = r)).card ≠ 0 := by
    rcases hr with rfl | rfl
    · rw [card_mt2, card_rank1_mt2]; norm_num
    · rw [card_mt2, card_rank2_mt2]; norm_num
  exact mul_div_cancel_left₀ (r : ℝ) hden

/-- **Broken-model negative control:** The rank metric on `Mat_2(F_2)` strictly violates
the Hilbert contraction ceiling `√(3/2)` (achieving `D(2)^2 = 2 > 3/2 = (3/2) D(1)^2`). -/
theorem neg_ctrl_rank_violates_hilbert_contraction :
    ¬ (Paper.distAtRank (fun a b : Nc.Flag.Mt 2 => √(((a - b).rank : ℕ) : ℝ)) 2 ≤
      √(3 / 2 : ℝ) * Paper.distAtRank (fun a b : Nc.Flag.Mt 2 => √(((a - b).rank : ℕ) : ℝ)) 1) := by
  intro h
  have hsq : Paper.distAtRank (fun a b : Nc.Flag.Mt 2 => √(((a - b).rank : ℕ) : ℝ)) 2 ^ 2 ≤
      (√(3 / 2 : ℝ) * Paper.distAtRank (fun a b : Nc.Flag.Mt 2 => √(((a - b).rank : ℕ) : ℝ)) 1) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), Paper.distAtRank_sq, Paper.distAtRank_sq,
    meanSq_rank_mt2 1 (Or.inl rfl), meanSq_rank_mt2 2 (Or.inr rfl)] at hsq
  norm_num at hsq

/-- **Pillar 3b (Formal Sharpening of Remark D.3 to `μ = 2`):**
The rank metric `√rk(A - B)` on `Mat_2(F_2)` cannot be isometrically embedded into any
Euclidean space (Anthropic's Remark D.3 only noted `μ ≥ 3`). -/
theorem remarkD3_sharp_mu2 (d : ℕ) (f : Nc.Flag.Mt 2 → EuclideanSpace ℝ (Fin d)) :
    ¬ (∀ a b : Nc.Flag.Mt 2, dist (f a) (f b) = √(((a - b).rank : ℕ) : ℝ)) := by
  intro hemb
  have hfun : (fun a b : Nc.Flag.Mt 2 => dist (f a) (f b)) =
      (fun a b : Nc.Flag.Mt 2 => √(((a - b).rank : ℕ) : ℝ)) := funext fun a => funext fun b => hemb a b
  have hc := euclidean_mat2_contracts d f
  rw [hfun] at hc
  exact neg_ctrl_rank_violates_hilbert_contraction hc

/-- **Pillar 3c (Hilbertian Upgrade Theorem):**
If every price over `K` on `Mat_2(F_2)` is Euclidean, then `Paper.Contracting K` holds
automatically (with explicit `μ = 2, s = √(3/2)`), immediately upgrading the lower bound
for both approximating circuits and border determinantal complexity of `hc` from
`m^(c (log m)^(1/3))` all the way to `2^(c (log m)^2 / log log m)`. -/
theorem hilbertian_forces_contracting_and_upgrade (K : Type) [Field K]
    (hEuc : AllPricesEuclidean2 K) :
    Paper.Contracting K ∧
      (∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s : ℕ,
        (Statement.Approximates (Statement.hc K m) s →
          (2 : ℝ) ^ (c * Real.logb 2 m ^ 2 / Real.logb 2 (Real.logb 2 m)) < s) ∧
        (BorderDetComplex (Statement.hc K m) s →
          (2 : ℝ) ^ (c * Real.logb 2 m ^ 2 / Real.logb 2 (Real.logb 2 m)) < s)) := by
  have hCon : Paper.Contracting K := by
    refine ⟨2, √(3 / 2 : ℝ), le_rfl, Real.one_le_sqrt.2 (by norm_num), ?_, ?_⟩
    · rw [Real.sq_sqrt (by norm_num)]; norm_num
    · intro w hw
      obtain ⟨d, f, hf⟩ := hEuc w hw
      have hfun : w = fun a b => dist (f a) (f b) := funext fun a => funext fun b => hf a b
      rw [hfun]
      exact euclidean_mat2_contracts d f
  refine ⟨hCon, ?_⟩
  obtain ⟨c, hc, m₁, h1⟩ := Paper.contracting_approx_rate hCon (Paper.gridComplete_hc K)
  -- For BorderDetComplex, Berkowitz circuit has size ≤ (max d m)^5, so c/5 works for both!
  obtain ⟨m₂, hm₂⟩ := Paper.thm_main_calculation (5 / c)
  refine ⟨c / 5, by positivity, max (max m₁ m₂) 64, fun m hm s => ?_⟩
  have hm1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2 : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm64 : 64 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog : 1 < Real.logb 2 m := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hm_pos]; norm_num; exact_mod_cast (by omega : 2 < m)
  have hll : 0 < Real.logb 2 (Real.logb 2 m) := Real.logb_pos (by norm_num) hlog
  constructor
  · intro hap
    have hap' : Approximates (Nc.genHC K m) s := hap
    have hlt := h1 m hm1 s hap'
    refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hlt
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hll.le
  · intro hbd
    have hap := borderDetComplex_implies_approx hbd
    have hcard : Fintype.card (Fin m × Fin m) = m ^ 2 := by simp [sq]
    rw [hcard] at hap
    have hap' : Approximates (Nc.genHC K m) (s ^ 2 * (4 * m ^ 2 + 3) + 12 * s ^ 4 + 12 * s + 4) := hap
    have hlt := h1 m hm1 _ hap'
    by_contra hle
    push Not at hle
    set E : ℝ := (c / 5) * Real.logb 2 m ^ 2 / Real.logb 2 (Real.logb 2 m) with hE
    set B : ℝ := (2 : ℝ) ^ E with hB
    have hB5 : B ^ (5 : ℕ) = (2 : ℝ) ^ (c * Real.logb 2 m ^ 2 / Real.logb 2 (Real.logb 2 m)) := by
      rw [hB, ← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num), hE]
      congr 1; ring
    have hm_le_B : (m : ℝ) ≤ B := by
      have hcalc := hm₂ m hm2
      have h1_le_cbrt : (1 : ℝ) ≤ Real.logb 2 m ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow hlog.le (by norm_num)
      have hlog_le_43 : Real.logb 2 m ≤ Real.logb 2 m ^ (4 / 3 : ℝ) := by
        rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
        nlinarith
      have hE_ge_log : Real.logb 2 m ≤ E := by
        rw [hE]
        have hmul := mul_le_mul_of_nonneg_left hcalc (show (0 : ℝ) ≤ c / 5 by positivity)
        have hleft : c / 5 * (5 / c * Real.logb 2 m ^ (4 / 3 : ℝ)) = Real.logb 2 m ^ (4 / 3 : ℝ) := by
          field_simp
        rw [hleft, show c / 5 * (Real.logb 2 m ^ 2 / Real.logb 2 (Real.logb 2 m)) =
            (c / 5) * Real.logb 2 m ^ 2 / Real.logb 2 (Real.logb 2 m) by ring] at hmul
        exact hlog_le_43.trans hmul
      calc (m : ℝ) = (2 : ℝ) ^ Real.logb 2 m := (Real.rpow_logb (by norm_num) (by norm_num) hm_pos).symm
        _ ≤ B := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE_ge_log
    have hmax_le : (max s m : ℕ) ≤ B := by
      rcases le_total s m with hsm | hms
      · rw [Nat.max_eq_right hsm]; exact hm_le_B
      · rw [Nat.max_eq_left hms]; exact hle
    have hs_le : ((s ^ 2 * (4 * m ^ 2 + 3) + 12 * s ^ 4 + 12 * s + 4 : ℕ) : ℝ) ≤
        ((max s m : ℕ) : ℝ) ^ (5 : ℕ) := by
      set M : ℕ := max s m
      have hsM : s ≤ M := le_max_left s m
      have hmM : m ≤ M := le_max_right s m
      have h64M : 64 ≤ M := le_trans hm64 hmM
      have hnat : s ^ 2 * (4 * m ^ 2 + 3) + 12 * s ^ 4 + 12 * s + 4 ≤ M ^ 5 := by
        have h1' : s ^ 2 * (4 * m ^ 2 + 3) ≤ M ^ 2 * (4 * M ^ 2 + 3 * M ^ 2) := by
          have : 3 ≤ 3 * M ^ 2 := by nlinarith
          exact Nat.mul_le_mul (Nat.pow_le_pow_left hsM 2) (by nlinarith [Nat.pow_le_pow_left hmM 2])
        have h2' : 12 * s ^ 4 ≤ 12 * M ^ 4 := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hsM 4)
        have h3' : 12 * s + 4 ≤ 16 * M ^ 4 := by
          have : M ≤ M ^ 4 := Nat.le_self_pow (by norm_num) M
          have : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
          nlinarith
        have h4' : 35 * M ^ 4 ≤ M ^ 5 := by
          calc 35 * M ^ 4 ≤ M * M ^ 4 := Nat.mul_le_mul_right (M ^ 4) (by omega)
            _ = M ^ 5 := (pow_succ' M 4).symm
        nlinarith
      exact_mod_cast hnat
    have hpow_le : ((max s m : ℕ) : ℝ) ^ (5 : ℕ) ≤ B ^ (5 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le 5
    linarith [hs_le.trans (hpow_le.trans_eq hB5)]

end Pillar3

end FrontierSolution
