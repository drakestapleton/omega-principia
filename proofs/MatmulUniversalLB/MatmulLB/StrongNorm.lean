import MatmulLB.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis

/-! # MatmulLB.StrongNorm: Strong Basis Normalization (Lemma 6), Corollary 7, and Lemma 8

Proves that over any infinite field `L`, any bilinear algorithm for `⟨n, l, m⟩` with `n ≥ 1`,
`l ≥ 1`, and nonzero first factors `α t ≠ 0` can be basis-normalized by `(S, T) ∈ GL_n(L) × GL_l(L)`
such that:
1. `∀ t, α' t (single 0 0 1) ≠ 0` (so `D'(e_{0,0})` is invertible), and
2. `∀ v : Matrix (Fin l) (Fin m) L, v ≠ 0 → LinearIndependent L (fun i : Fin n => f_i v)`
   where `f_i v t = α' t (single i 0 1) * β' t v`.

From Strong Normalization we immediately derive:
- **Corollary 7**: every nonzero linear combination `∑ i, γ i • f_i` is injective.
- **Lemma 8**: for every nonzero subspace `S ≤ Matrix (Fin l) (Fin m) L`,
  `finrank L S + (n - 1) ≤ finrank L (⨆ i : Fin n, Submodule.map (f_i) S)`.
-/

namespace MatmulLB

open Matrix Finset Module

/-- Any nonzero vector `u : Fin n → L` over a field can be extended to an invertible matrix
`S : GL (Fin n) L` whose 0-th column equals `u`. -/
lemma exists_gl_col0 {L : Type*} [Field L] {n : ℕ} [NeZero n]
    (u : Fin n → L) (hu : u ≠ 0) :
    ∃ S : Matrix.GeneralLinearGroup (Fin n) L, ∀ i : Fin n, S.1 i 0 = u i := by
  classical
  -- Extend `{u}` to a basis of `Fin n → L`
  have hfin : Module.finrank L (Fin n → L) = n := Module.finrank_fin_fun L
  have hli : LinearIndepOn L id ({u} : Set (Fin n → L)) := by
    rw [LinearIndepOn, Fintype.linearIndependent_iff]
    intro g hg ⟨x, hx⟩
    have hxu : x = u := Set.mem_singleton_iff.mp hx
    have hsum : (∑ i : ({u} : Set (Fin n → L)), g i • id (i : Fin n → L)) = g ⟨x, hx⟩ • u := by
      rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp [hxu]
      · intro y _ hy
        exact absurd (Subtype.ext ((Set.mem_singleton_iff.mp y.2).trans hxu.symm)) hy
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hg
    exact (smul_eq_zero.mp hg).resolve_right hu
  let s : Set (Fin n → L) := hli.extend (Set.subset_univ _)
  let b_s : Basis s L (Fin n → L) := Basis.extend hli
  have : Finite s := Module.Finite.finite_basis b_s
  let : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = n := by
    have h1 := Module.finrank_eq_card_basis b_s
    rw [hfin] at h1
    exact h1.symm
  let u_mem : u ∈ s := hli.subset_extend (Set.subset_univ _) (Set.mem_singleton u)
  -- Reindex `s` by `Fin n` sending `0` to `⟨u, u_mem⟩`
  let e0 : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let idx0 : Fin n := e0.symm ⟨u, u_mem⟩
  let e : Fin n ≃ s := (Equiv.swap (0 : Fin n) idx0).trans e0
  have he0 : (e 0 : Fin n → L) = u := by
    simp [e, idx0]
  let b : Basis (Fin n) L (Fin n → L) := b_s.reindex e.symm
  have hb0 : b 0 = u := by
    simp [b, b_s, Basis.extend, he0]
  -- Matrix whose j-th column is `b j`
  let M : Matrix (Fin n) (Fin n) L := Matrix.of fun i j => b j i
  have hdet : IsUnit M.det := by
    have heq : M = (Pi.basisFun L (Fin n)).toMatrix b := by
      ext i j
      simp [M, Basis.toMatrix_apply, Pi.basisFun_repr]
    rw [heq]
    have hmul : (Pi.basisFun L (Fin n)).toMatrix b * b.toMatrix (Pi.basisFun L (Fin n)) = 1 :=
      Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun L (Fin n)) b
    have hdet1 : ((Pi.basisFun L (Fin n)).toMatrix b).det *
        (b.toMatrix (Pi.basisFun L (Fin n))).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet1)
  refine ⟨Matrix.nonsingInvUnit M hdet, fun i => ?_⟩
  simp [Matrix.nonsingInvUnit, M, hb0]

/-- Any nonzero vector `p : Fin l → L` over a field can be placed as the 0-th row of `T⁻¹`
for some `T : GL (Fin l) L`. -/
lemma exists_gl_inv_row0 {L : Type*} [Field L] {l : ℕ} [NeZero l]
    (p : Fin l → L) (hp : p ≠ 0) :
    ∃ T : Matrix.GeneralLinearGroup (Fin l) L,
      ∀ j : Fin l, (↑T⁻¹ : Matrix (Fin l) (Fin l) L) 0 j = p j := by
  obtain ⟨S, hS⟩ := exists_gl_col0 p hp
  -- Take `T = (S⁻¹)ᵀ`, so `T⁻¹ = Sᵀ` has row 0 equal to col 0 of `S`, which is `p`!
  let T : Matrix.GeneralLinearGroup (Fin l) L :=
    { val := (↑S⁻¹ : Matrix (Fin l) (Fin l) L)ᵀ
      inv := S.1ᵀ
      val_inv := by rw [← Matrix.transpose_mul]; simp
      inv_val := by rw [← Matrix.transpose_mul]; simp }
  refine ⟨T, fun j => ?_⟩
  change S.1ᵀ 0 j = p j
  simp [hS]

/-- Over a field, if a linear map `φ : (Fin n → L) →ₗ[L] (I → L)` is injective,
then there exists an embedding `idx : Fin n → I` such that the `n × n` matrix
`(k, i) ↦ φ (Pi.single i 1) (idx k)` has nonzero determinant. -/
lemma exists_nonzero_minor_of_injective {L : Type*} [Field L] {n : ℕ} {I : Type*} [Fintype I]
    [DecidableEq I] (φ : (Fin n → L) →ₗ[L] (I → L)) (hinj : Function.Injective φ) :
    ∃ idx : Fin n → I, (Matrix.of fun k i : Fin n => φ (Pi.single i 1) (idx k)).det ≠ 0 := by
  classical
  -- The `I`-indexed rows `row t := fun i => φ (Pi.single i 1) t` span `(Fin n → L)` because
  -- their orthogonal complement is `ker φ = ⊥`!
  let rows : I → (Fin n → L) := fun t i => φ (Pi.single i 1) t
  have hspan : Submodule.span L (Set.range rows) = ⊤ := by
    -- Equivalently, `dual` map `ψ : (Fin n → L) →ₗ[L] (I → L)` is injective, so transpose is surjective.
    -- Prove by finrank: `finrank (span (range rows)) = n` via `LinearMap.range` of `rows^T`!
    let M : Matrix I (Fin n) L := Matrix.of rows
    have hker : LinearMap.ker (Matrix.mulVecLin M) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro a ha
      apply hinj
      ext t
      have ha' := congr_fun ha t
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, rows,
        Matrix.of_apply, Pi.zero_apply] at ha'
      have hdecomp : a = ∑ i : Fin n, a i • Pi.single i (1 : L) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
        Pi.zero_apply]
      convert ha' using 1
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    -- `finrank (range (mulVecLin Mᵀ)) = finrank (range (mulVecLin M)) = n`
    have hrank_M : Module.finrank L (LinearMap.range (Matrix.mulVecLin M)) = n := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
      rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
      exact hrn
    have hrank_Mt : Module.finrank L (LinearMap.range (Matrix.mulVecLin Mᵀ)) = n := by
      have h1 : Matrix.rank Mᵀ = Matrix.rank M := Matrix.rank_transpose M
      simpa [Matrix.rank] using h1.trans hrank_M
    have hrange_eq : LinearMap.range (Matrix.mulVecLin Mᵀ) = Submodule.span L (Set.range rows) := by
      apply le_antisymm
      · rintro v ⟨w, rfl⟩
        have hv : Mᵀ *ᵥ w = ∑ t : I, w t • rows t := by
          ext i
          simp [Matrix.mulVec, dotProduct, M, rows, Finset.sum_apply, mul_comm]
        rw [Matrix.mulVecLin_apply, hv]
        exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      · rw [Submodule.span_le]
        rintro v ⟨t, rfl⟩
        exact ⟨Pi.single t 1, by
          ext i
          simp [Matrix.mulVec, dotProduct, M, rows, Pi.single_apply]⟩
    rw [← hrange_eq]
    apply Submodule.eq_top_of_finrank_eq
    rw [hrank_Mt, Module.finrank_fin_fun]
  -- Extract a basis of `Fin n → L` from `Set.range rows`!
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent L (Set.range rows)
  have hs_span_top : Submodule.span L s = ⊤ := hs_span.trans hspan
  let bs : Basis s L (Fin n → L) := Basis.mk hs_li (by rw [Subtype.range_coe, hs_span_top])
  have : Finite s := Module.Finite.finite_basis bs
  let : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = n := by
    have h1 := Module.finrank_eq_card_basis bs
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let b : Basis (Fin n) L (Fin n → L) := bs.reindex e.symm
  -- For each `k : Fin n`, `b k ∈ s ⊆ Set.range rows`, so pick `idx k : I` with `rows (idx k) = b k`!
  choose idx hidx using fun k : Fin n => hs_sub (e k).property
  refine ⟨idx, ?_⟩
  have hmat : (Matrix.of fun k i : Fin n => φ (Pi.single i 1) (idx k)) =
      ((Pi.basisFun L (Fin n)).toMatrix b)ᵀ := by
    ext k i
    have hk : rows (idx k) = b k := by
      simpa [b, bs, e] using hidx k
    rw [Matrix.of_apply, Matrix.transpose_apply, Basis.toMatrix_apply, Pi.basisFun_repr, ← hk]
  rw [hmat, Matrix.det_transpose]
  have hmul : (Pi.basisFun L (Fin n)).toMatrix b * b.toMatrix (Pi.basisFun L (Fin n)) = 1 :=
    Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun L (Fin n)) b
  have hdet1 : ((Pi.basisFun L (Fin n)).toMatrix b).det *
      (b.toMatrix (Pi.basisFun L (Fin n))).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet1

/-- Over an infinite field, a finite family of nonzero multivariable polynomials has a common
non-root. -/
lemma exists_common_nonroot {L : Type*} [Field L] [Infinite L] {N : ℕ} {ι : Type*}
    (s : Finset ι) (P : ι → MvPolynomial (Fin N) L) (hP : ∀ i ∈ s, P i ≠ 0) :
    ∃ x : Fin N → L, ∀ i ∈ s, MvPolynomial.eval x (P i) ≠ 0 := by
  have hprod_ne : (∏ i ∈ s, P i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP
  have hne : ¬ (∀ x : Fin N → L, MvPolynomial.eval x (∏ i ∈ s, P i) = 0) := by
    intro hall
    apply hprod_ne
    rw [MvPolynomial.funext_iff]
    intro x
    simpa using hall x
  push Not at hne
  rcases hne with ⟨x, hx⟩
  refine ⟨x, fun i hi hzi => hx ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero hi hzi

/-- **Lemma 6 (Strong Normalization)** for general `⟨n, l, m⟩` over any infinite field `L`.
Given `algo : BilinearAlgo L n l m r` with `n ≥ 1`, `l ≥ 1` and `∀ t, algo.α t ≠ 0`,
there exist `S ∈ GL_n(L), T ∈ GL_l(L)` such that the transformed algorithm `algo' = algo.changeBasis S T`
satisfies:
1. `∀ t : Fin r, algo'.α t (Matrix.single 0 0 1) ≠ 0`, and
2. `∀ v : Matrix (Fin l) (Fin m) L, v ≠ 0 →
      LinearIndependent L (fun i : Fin n => fun t : Fin r => algo'.α t (Matrix.single i 0 1) * algo'.β t v)`. -/
theorem strong_normalization {L : Type*} [Field L] [Infinite L] {n l m r : ℕ}
    [NeZero n] [NeZero l] (algo : BilinearAlgo L n l m r)
    (hα : ∀ t : Fin r, algo.α t ≠ 0) :
    ∃ (S : Matrix.GeneralLinearGroup (Fin n) L) (T : Matrix.GeneralLinearGroup (Fin l) L),
      let algo' := algo.changeBasis S T
      (∀ t : Fin r, algo'.α t (Matrix.single 0 0 1) ≠ 0) ∧
      (∀ v : Matrix (Fin l) (Fin m) L, v ≠ 0 →
        LinearIndependent L (fun i : Fin n => fun t : Fin r =>
          algo'.α t (Matrix.single i 0 1) * algo'.β t v)) := by
  classical
  -- Variables `Fin (n + l)`: first `n` are `u : Fin n → L`, last `l` are `p : Fin l → L`.
  let varU (i : Fin n) : MvPolynomial (Fin (n + l)) L :=
    MvPolynomial.X (Fin.castAdd l i)
  let varP (j : Fin l) : MvPolynomial (Fin (n + l)) L :=
    MvPolynomial.X (Fin.natAdd n j)
  let aCoeff (t : Fin r) (i : Fin n) (j : Fin l) : L :=
    algo.α t (Matrix.single i j 1)
  -- Helper: evaluate `algo.α t` on outer product `u * pᵀ`
  have hα_outer : ∀ (t : Fin r) (u : Fin n → L) (p : Fin l → L),
      algo.α t (Matrix.of fun i j => u i * p j) =
        ∑ i : Fin n, ∑ j : Fin l, aCoeff t i j * (u i * p j) := by
    intro t u p
    have hmat : Matrix.of (fun i j => u i * p j) =
        ∑ i : Fin n, ∑ j : Fin l, (u i * p j) • Matrix.single i j (1 : L) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'
        apply Finset.sum_eq_zero; intro j' _; simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hmat]
    simp only [map_sum, map_smul, smul_eq_mul, aCoeff]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- Family 1: `P_t(u, p) = ∑ i j, aCoeff t i j * u_i * p_j` for each `t : Fin r`
  let P_alpha (t : Fin r) : MvPolynomial (Fin (n + l)) L :=
    ∑ i : Fin n, ∑ j : Fin l, MvPolynomial.C (aCoeff t i j) * (varU i * varP j)
  have hP_alpha_ne : ∀ t : Fin r, P_alpha t ≠ 0 := by
    intro t hzero
    apply hα t
    ext A
    -- Show every `aCoeff t i j = 0`, hence `algo.α t A = 0`
    have ha0 : ∀ i j, aCoeff t i j = 0 := by
      intro i j
      let x : Fin (n + l) → L := Fin.addCases (Pi.single i (1 : L)) (Pi.single j (1 : L))
      have hev := congr_arg (MvPolynomial.eval x) hzero
      simp only [P_alpha, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, varU, varP,
        map_zero, x, Fin.addCases_left, Fin.addCases_right] at hev
      rw [Finset.sum_eq_single i] at hev
      · rw [Finset.sum_eq_single j] at hev
        · simpa [Pi.single_eq_same] using hev
        · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'
        apply Finset.sum_eq_zero; intro j' _
        simp [Pi.single_eq_of_ne hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    have hA : A = ∑ i : Fin n, ∑ j : Fin l, A i j • Matrix.single i j (1 : L) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'
        apply Finset.sum_eq_zero; intro j' _; simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hA, LinearMap.zero_apply]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    change A i j * aCoeff t i j = 0
    rw [ha0 i j, mul_zero]
  -- Family 2: for each realized support `I : Finset (Fin r)`, pick an `n × n` minor polynomial `Q_I(p)`
  let IsRealized (I : Finset (Fin r)) : Prop :=
    ∃ v : Matrix (Fin l) (Fin m) L, v ≠ 0 ∧ ∀ t : Fin r, t ∈ I ↔ algo.β t v ≠ 0
  have hQ_exists : ∀ I : Finset (Fin r), IsRealized I →
      ∃ idx : Fin n → I,
        (Matrix.of fun k i : Fin n =>
          ∑ j : Fin l, MvPolynomial.C (aCoeff (idx k).1 i j) * varP j).det ≠ 0 := by
    intro I ⟨v, hv_ne, hv_supp⟩
    -- Pick `(j₀, k₀)` with `v j₀ k₀ ≠ 0`, and set `p₀ = Pi.single j₀ 1`
    have hex : ∃ j₀ k₀, v j₀ k₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (by ext j k; exact h j k)
    rcases hex with ⟨j₀, k₀, hvjk⟩
    let p₀ : Fin l → L := Pi.single j₀ 1
    -- Define linear map `φ : (Fin n → L) →ₗ[L] (I → L)` sending `a` to `t ↦ algo.α t (a * p₀ᵀ)`
    let φ : (Fin n → L) →ₗ[L] (I → L) :=
      { toFun := fun a t => algo.α t.1 (Matrix.of fun i j => a i * p₀ j)
        map_add' := fun a₁ a₂ => by
          ext t
          have h1 : Matrix.of (fun i j => (a₁ + a₂) i * p₀ j) =
              Matrix.of (fun i j => a₁ i * p₀ j) + Matrix.of (fun i j => a₂ i * p₀ j) := by
            ext i j; simp [add_mul]
          rw [h1, map_add]; rfl
        map_smul' := fun c a => by
          ext t
          have h1 : Matrix.of (fun i j => (c • a) i * p₀ j) =
              c • Matrix.of (fun i j => a i * p₀ j) := by
            ext i j; simp [mul_assoc]
          rw [h1, map_smul]; rfl }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have hprod0 : (Matrix.of fun i j => a i * p₀ j) * v = 0 := by
        rw [algo.valid]
        apply Finset.sum_eq_zero
        intro t _
        by_cases ht : t ∈ I
        · have hat := congr_fun ha ⟨t, ht⟩
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hat
          rw [hat, zero_mul, zero_smul]
        · have hbt : algo.β t v = 0 := by
            by_contra hne
            exact ht ((hv_supp t).mpr hne)
          rw [hbt, mul_zero, zero_smul]
      ext i
      have hent := congr_fun (congr_fun hprod0 i) k₀
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, p₀] at hent
      rw [Finset.sum_eq_single j₀] at hent
      · simp only [Pi.single_eq_same, mul_one] at hent
        exact (mul_eq_zero.mp hent).resolve_right hvjk
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    obtain ⟨idx, hdet⟩ := exists_nonzero_minor_of_injective φ hφ_inj
    refine ⟨idx, ?_⟩
    intro hpoly0
    apply hdet
    let x₀ : Fin (n + l) → L := Fin.addCases 0 p₀
    have hev := congr_arg (MvPolynomial.eval x₀) hpoly0
    rw [map_zero, RingHom.map_det] at hev
    convert hev using 1
    congr 1
    ext k i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, varP, x₀, Fin.addCases_right, φ, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [hα_outer]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ => by simp [Pi.single_eq_same]
    · intro i' _ hi'
      apply Finset.sum_eq_zero; intro j _
      simp [Pi.single_eq_of_ne hi']
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Package all finitely many nonzero polynomials into one finite index set!
  let realS : Finset (Finset (Fin r)) := Finset.univ.filter (fun I => IsRealized I)
  choose idxOf hQne using fun (I : Finset (Fin r)) (h : IsRealized I) => hQ_exists I h
  let Q_poly (I : Finset (Fin r)) : MvPolynomial (Fin (n + l)) L :=
    if h : IsRealized I then
      (Matrix.of fun k i : Fin n =>
        ∑ j : Fin l, MvPolynomial.C (aCoeff (idxOf I h k).1 i j) * varP j).det
    else 1
  -- Total index type: `Unit ⊕ Unit ⊕ Fin r ⊕ Finset (Fin r)` (for `u_0 ≠ 0`, `p_0 ≠ 0`, `P_alpha`, `Q_poly`)
  let ι := (Unit ⊕ Unit) ⊕ (Fin r ⊕ Finset (Fin r))
  let allP : ι → MvPolynomial (Fin (n + l)) L
    | Sum.inl (Sum.inl ()) => varU 0
    | Sum.inl (Sum.inr ()) => varP 0
    | Sum.inr (Sum.inl t) => P_alpha t
    | Sum.inr (Sum.inr I) => Q_poly I
  have hallP_ne : ∀ z ∈ (Finset.univ : Finset ι), allP z ≠ 0 := by
    intro z _
    rcases z with (⟨⟩ | ⟨⟩) | (t | I)
    · exact MvPolynomial.X_ne_zero _
    · exact MvPolynomial.X_ne_zero _
    · exact hP_alpha_ne t
    · simp only [allP, Q_poly]
      split_ifs with h
      · exact hQne I h
      · exact one_ne_zero
  obtain ⟨x, hx⟩ := exists_common_nonroot Finset.univ allP hallP_ne
  let u : Fin n → L := fun i => x (Fin.castAdd l i)
  let p : Fin l → L := fun j => x (Fin.natAdd n j)
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := hx (Sum.inl (Sum.inl ())) (Finset.mem_univ _)
    simp only [allP, varU, MvPolynomial.eval_X] at h1
    exact h1 (congr_fun h0 0)
  have hp_ne : p ≠ 0 := by
    intro h0
    have h1 := hx (Sum.inl (Sum.inr ())) (Finset.mem_univ _)
    simp only [allP, varP, MvPolynomial.eval_X] at h1
    exact h1 (congr_fun h0 0)
  obtain ⟨S, hS⟩ := exists_gl_col0 u hu_ne
  obtain ⟨T, hT⟩ := exists_gl_inv_row0 p hp_ne
  refine ⟨S, T, ?_, ?_⟩
  · -- Condition 1: `∀ t, algo'.α t (single 0 0 1) ≠ 0`
    intro t
    have hmat : S.1 * Matrix.single (0 : Fin n) (0 : Fin l) (1 : L) *
        (↑T⁻¹ : Matrix (Fin l) (Fin l) L) = Matrix.of fun i j => u i * p j := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (0 : Fin l)]
      · rw [Finset.sum_eq_single (0 : Fin n)]
        · simp [hS, hT]
        · intro i' _ hi'; simp [Ne.symm hi']
        · intro h; exact absurd (Finset.mem_univ 0) h
      · intro j' _ hj'
        have hz : (∑ x : Fin n, S.1 i x * if 0 = x ∧ 0 = j' then (1 : L) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i' _; simp [Ne.symm hj']
        rw [hz, zero_mul]
      · intro h; exact absurd (Finset.mem_univ 0) h
    change algo.α t (S.1 * Matrix.single 0 0 1 * (↑T⁻¹ : Matrix (Fin l) (Fin l) L)) ≠ 0
    rw [hmat, hα_outer]
    have h1 := hx (Sum.inr (Sum.inl t)) (Finset.mem_univ _)
    simpa [allP, P_alpha, varU, varP, u, p] using h1
  · -- Condition 2: `∀ v ≠ 0, LinearIndependent L (fun i t => algo'.α t (single i 0 1) * algo'.β t v)`
    intro v hv
    let w : Matrix (Fin l) (Fin m) L := T.1 * v
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv
      calc v = (1 : Matrix (Fin l) (Fin l) L) * v := by simp
        _ = ((↑T⁻¹ : Matrix (Fin l) (Fin l) L) * T.1) * v := by simp
        _ = (↑T⁻¹ : Matrix (Fin l) (Fin l) L) * w := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hw0, Matrix.mul_zero]
    let I : Finset (Fin r) := Finset.univ.filter (fun t => algo.β t w ≠ 0)
    have hI : IsRealized I := ⟨w, hw_ne, fun t => by simp [I]⟩
    -- The `n × n` minor matrix `M_I` at `p` has nonzero determinant!
    let M_I : Matrix (Fin n) (Fin n) L :=
      Matrix.of fun k i => ∑ j : Fin l, aCoeff (idxOf I hI k).1 i j * p j
    have hM_det : M_I.det ≠ 0 := by
      have h1 := hx (Sum.inr (Sum.inr I)) (Finset.mem_univ _)
      simp only [allP, Q_poly, hI, ↓reduceDIte] at h1
      rw [RingHom.map_det] at h1
      convert h1 using 1
      congr 1; ext k i
      simp [M_I, varP, p]
    -- Show linear independence via `Fintype.linearIndependent_iff`
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- For every `k : Fin n`, evaluate `hc` at `t = (idxOf I hI k).1 ∈ I`
    have hSc_zero : S.1 *ᵥ c = 0 := by
      have hMmul : M_I *ᵥ (S.1 *ᵥ c) = 0 := by
        ext k
        let t := (idxOf I hI k).1
        have htI : t ∈ I := (idxOf I hI k).2
        have hbt : algo.β t w ≠ 0 := by simpa [I] using htI
        have hct := congr_fun hc t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hct
        have hsum_alpha : (∑ i : Fin n, c i *
            algo.α t (S.1 * Matrix.single i (0 : Fin l) (1 : L) *
              (↑T⁻¹ : Matrix (Fin l) (Fin l) L))) = 0 := by
          have hfact : (∑ i : Fin n, c i *
              (algo.α t (S.1 * Matrix.single i (0 : Fin l) (1 : L) *
                (↑T⁻¹ : Matrix (Fin l) (Fin l) L)) * algo.β t w)) =
              (∑ i : Fin n, c i *
                algo.α t (S.1 * Matrix.single i (0 : Fin l) (1 : L) *
                  (↑T⁻¹ : Matrix (Fin l) (Fin l) L))) * algo.β t w := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
          have hct' : (∑ i : Fin n, c i *
              (algo.α t (S.1 * Matrix.single i (0 : Fin l) (1 : L) *
                (↑T⁻¹ : Matrix (Fin l) (Fin l) L)) * algo.β t w)) = 0 := hct
          rw [hfact] at hct'
          exact (mul_eq_zero.mp hct').resolve_right hbt
        -- Compute `S.1 * single i 0 1 * T⁻¹` = outer product `(col_i S) * pᵀ`
        have hmat_i : ∀ i : Fin n,
            S.1 * Matrix.single i (0 : Fin l) (1 : L) * (↑T⁻¹ : Matrix (Fin l) (Fin l) L) =
              Matrix.of fun a b => S.1 a i * p b := by
          intro i; ext a b
          simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.of_apply]
          rw [Finset.sum_eq_single (0 : Fin l)]
          · rw [Finset.sum_eq_single i]
            · simp [hT]
            · intro i' _ hi'; simp [Ne.symm hi']
            · intro h; exact absurd (Finset.mem_univ i) h
          · intro j' _ hj'
            have hz : (∑ x : Fin n, S.1 a x * if i = x ∧ 0 = j' then (1 : L) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro i' _; simp [Ne.symm hj']
            rw [hz, zero_mul]
          · intro h; exact absurd (Finset.mem_univ 0) h
        simp only [Matrix.mulVec, dotProduct, M_I, Matrix.of_apply]
        calc ∑ a : Fin n, (∑ j : Fin l, aCoeff t a j * p j) * (∑ i : Fin n, S.1 a i * c i)
            = ∑ i : Fin n, c i * ∑ a : Fin n, ∑ j : Fin l, aCoeff t a j * (S.1 a i * p j) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun a _ =>
                  Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ i : Fin n, c i * algo.α t (S.1 * Matrix.single i (0 : Fin l) (1 : L) *
                (↑T⁻¹ : Matrix (Fin l) (Fin l) L)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hmat_i i, hα_outer]
          _ = 0 := hsum_alpha
      -- Invert `M_I` via `Matrix.mulVec_injective_of_isUnit`
      have hMinj : Function.Injective M_I.mulVec :=
        Matrix.mulVec_injective_of_isUnit
          ((Matrix.isUnit_iff_isUnit_det M_I).mpr (isUnit_iff_ne_zero.mpr hM_det))
      exact hMinj (by simpa using hMmul)
    have hSinj : Function.Injective S.1.mulVec := Matrix.mulVec_injective_of_isUnit S.isUnit
    have hc0 : c = 0 := hSinj (by simpa using hSc_zero)
    intro i
    exact congr_fun hc0 i

/-- **Corollary 7**: Under strong normalization, for any nonzero `γ : Fin n → L`, the linear map
`v ↦ (t ↦ (∑ i, γ i * α t (single i 0 1)) * β t v)` is injective. -/
theorem strongNorm_comb_injective {L : Type*} [Field L] {n l m r : ℕ} [NeZero l]
    (algo : BilinearAlgo L n l m r)
    (hstrong : ∀ v : Matrix (Fin l) (Fin m) L, v ≠ 0 →
      LinearIndependent L (fun i : Fin n => fun t : Fin r =>
        algo.α t (Matrix.single i (0 : Fin l) 1) * algo.β t v))
    (γ : Fin n → L) (hγ : γ ≠ 0) :
    Function.Injective (fun v : Matrix (Fin l) (Fin m) L => fun t : Fin r =>
      (∑ i : Fin n, γ i * algo.α t (Matrix.single i (0 : Fin l) 1)) * algo.β t v) := by
  intro v₁ v₂ hEq
  by_contra hne
  have hdiff : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
  have hli := hstrong (v₁ - v₂) hdiff
  rw [Fintype.linearIndependent_iff] at hli
  have hcomb : ∑ i : Fin n, γ i • (fun t : Fin r =>
      algo.α t (Matrix.single i (0 : Fin l) 1) * algo.β t (v₁ - v₂)) = 0 := by
    ext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_sub]
    have ht := congr_fun hEq t
    calc ∑ i : Fin n, γ i * (algo.α t (Matrix.single i (0 : Fin l) 1) * (algo.β t v₁ - algo.β t v₂))
        = (∑ i : Fin n, γ i * algo.α t (Matrix.single i (0 : Fin l) 1)) * algo.β t v₁ -
          (∑ i : Fin n, γ i * algo.α t (Matrix.single i (0 : Fin l) 1)) * algo.β t v₂ := by
          rw [← mul_sub, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := sub_eq_zero.mpr ht
  exact hγ (funext (hli γ hcomb))

/-- **Lemma 8**: Under strong normalization (`n ≥ 1`, `∀ t, d₀ t ≠ 0`), for every nonzero subspace
`S ≤ Matrix (Fin l) (Fin m) L`, the sum of images `⨆ i : Fin n, S.map (f i)` has dimension at least
`finrank L S + (n - 1)`. -/
theorem strongNorm_sum_finrank {L : Type*} [Field L] {n l m r : ℕ} [NeZero n] [NeZero l]
    (algo : BilinearAlgo L n l m r)
    (hd0 : ∀ t : Fin r, algo.α t (Matrix.single (0 : Fin n) (0 : Fin l) 1) ≠ 0)
    (hstrong : ∀ v : Matrix (Fin l) (Fin m) L, v ≠ 0 →
      LinearIndependent L (fun i : Fin n => fun t : Fin r =>
        algo.α t (Matrix.single i (0 : Fin l) 1) * algo.β t v))
    (f : Fin n → (Matrix (Fin l) (Fin m) L →ₗ[L] (Fin r → L)))
    (hf : ∀ i v t, f i v t = algo.α t (Matrix.single i (0 : Fin l) 1) * algo.β t v)
    (S : Submodule L (Matrix (Fin l) (Fin m) L)) (hS : S ≠ ⊥) :
    Module.finrank L S + (n - 1) ≤
      Module.finrank L ↥(⨆ i : Fin n, Submodule.map (f i) S) := by
  classical
  -- `f 0` is injective (Corollary 7 with `γ = Pi.single 0 1`)
  have hf0_inj : Function.Injective (f 0) := by
    have h := strongNorm_comb_injective algo hstrong (Pi.single 0 1) (by
      intro h0
      have h00 := congr_fun h0 (0 : Fin n)
      simp at h00)
    convert h using 1
    ext v t
    rw [hf 0 v t]
    rw [Finset.sum_eq_single (0 : Fin n)]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  -- Filtration `E k = {w : Fin r → L | ∀ t : Fin r, k ≤ t.val → w t = 0}`
  let E (k : ℕ) : Submodule L (Fin r → L) :=
    { carrier := {w | ∀ t : Fin r, k ≤ t.val → w t = 0}
      add_mem' := fun ha hb t ht => by simp [ha t ht, hb t ht]
      zero_mem' := fun t _ => rfl
      smul_mem' := fun c _ ha t ht => by simp [ha t ht] }
  have hE0 : E 0 = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw; ext t; exact hw t (Nat.zero_le _)
  have hEr : E r = ⊤ := by
    rw [Submodule.eq_top_iff']; intro w t ht; exact absurd t.isLt (Nat.not_lt.mpr ht)
  let f0S : Submodule L (Fin r → L) := Submodule.map (f 0) S
  have hf0S_ne : f0S ≠ ⊥ := by
    intro hb
    apply hS
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply hf0_inj
    rw [map_zero]
    have hm : f 0 v ∈ f0S := ⟨v, hv, rfl⟩
    rw [hb, Submodule.mem_bot] at hm
    exact hm
  have hex_k : ∃ k : ℕ, f0S ⊓ E k ≠ ⊥ := ⟨r, by rw [hEr, inf_top_eq]; exact hf0S_ne⟩
  let j : ℕ := Nat.find hex_k
  have hj_ne : f0S ⊓ E j ≠ ⊥ := Nat.find_spec hex_k
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, hE0, inf_bot_eq] at hj_ne
    exact hj_ne rfl
  have hj_prev : f0S ⊓ E (j - 1) = ⊥ := by
    by_contra hne
    exact Nat.find_min hex_k (by omega : j - 1 < j) hne
  have hj_le_r : j ≤ r := Nat.find_min' hex_k (by rw [hEr, inf_top_eq]; exact hf0S_ne)
  -- Pick nonzero `w₀ = f 0 v₀ ∈ f0S ⊓ E j` with `v₀ ∈ S`
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj_ne
  rcases hw₀_mem.1 with ⟨v₀, hv₀S, hv₀_eq⟩
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; apply hw₀_ne; rw [← hv₀_eq, h0, map_zero]
  -- `f0S ⊓ E j` has finrank 1 (since `coord (j - 1)` is injective on it!)
  let idx_j : Fin r := ⟨j - 1, by omega⟩
  have hcoord_inj : Function.Injective (fun z : ↥(f0S ⊓ E j) => z.1 idx_j) := by
    intro z₁ z₂ hEq
    ext1
    have hdiff_in : z₁.1 - z₂.1 ∈ f0S ⊓ E (j - 1) := by
      refine ⟨Submodule.sub_mem _ z₁.2.1 z₂.2.1, fun t ht => ?_⟩
      by_cases hlt : t.val = j - 1
      · have ht_eq : t = idx_j := Fin.ext hlt
        rw [ht_eq]
        exact sub_eq_zero.mpr hEq
      · have hjle : j ≤ t.val := by omega
        simp [z₁.2.2 t hjle, z₂.2.2 t hjle]
    rw [hj_prev, Submodule.mem_bot] at hdiff_in
    exact sub_eq_zero.mp hdiff_in
  have hX_le1 : Module.finrank L ↥(f0S ⊓ E j) ≤ 1 := by
    let φc : ↥(f0S ⊓ E j) →ₗ[L] L :=
      { toFun := fun z => z.1 idx_j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := φc) hcoord_inj
    simpa [Module.finrank_self] using h1
  -- Define `T = span {f i v₀ : i ∈ Fin n}`
  let T : Submodule L (Fin r → L) := Submodule.span L (Set.range fun i : Fin n => f i v₀)
  have hT_li : LinearIndependent L (fun i : Fin n => f i v₀) := by
    have h := hstrong v₀ hv₀_ne
    convert h using 1
    ext i t; exact hf i v₀ t
  have hT_dim : Module.finrank L T = n := by
    rw [finrank_span_eq_card hT_li, Fintype.card_fin]
  -- Every `f i v₀` lies in `E j` (since `f 0 v₀ = w₀ ∈ E j` and `d₀ t ≠ 0` implies `β t v₀ = 0` for `t ≥ j`)
  have hT_le_Ej : T ≤ E j := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩ t ht
    have hw0t : f 0 v₀ t = 0 := by rw [hv₀_eq]; exact hw₀_mem.2 t ht
    rw [hf 0 v₀ t] at hw0t
    have hbt0 : algo.β t v₀ = 0 := (mul_eq_zero.mp hw0t).resolve_left (hd0 t)
    show f i v₀ t = 0
    rw [hf i v₀ t, hbt0, mul_zero]
  -- Hence `f0S ⊓ T ≤ f0S ⊓ E j`, so `finrank (f0S ⊓ T) ≤ 1`!
  have hinf_le1 : Module.finrank L ↥(f0S ⊓ T) ≤ 1 := by
    have hle : f0S ⊓ T ≤ f0S ⊓ E j := inf_le_inf_left f0S hT_le_Ej
    exact le_trans (Submodule.finrank_mono hle) hX_le1
  -- `f0S ⊔ T ≤ ⨆ i, Submodule.map (f i) S`
  have hsup_le : f0S ⊔ T ≤ ⨆ i : Fin n, Submodule.map (f i) S := by
    refine sup_le (le_iSup (fun i => Submodule.map (f i) S) 0) ?_
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem i ⟨v₀, hv₀S, rfl⟩
  -- Compare finranks using `Submodule.finrank_sup_add_finrank_inf_eq`!
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq f0S T
  have hf0S_dim : Module.finrank L f0S = Module.finrank L S :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (f 0) hf0_inj S).symm
  have hmono : Module.finrank L ↥(f0S ⊔ T) ≤
      Module.finrank L ↥(⨆ i : Fin n, Submodule.map (f i) S) :=
    Submodule.finrank_mono hsup_le
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [hf0S_dim, hT_dim] at hadd
  omega

end MatmulLB
