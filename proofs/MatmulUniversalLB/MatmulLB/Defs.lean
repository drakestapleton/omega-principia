import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # MatmulLB.Defs: Bilinear Algorithms, Tensor Rank, Base Change, and Symmetries

Defines `BilinearAlgo K n l m r`, `RankLE K n l m r`, equivalence with standard 3-tensor Brent
equations `IsBrentDecomp`, scalar extension to `AlgebraicClosure K`, pruning of zero first factors,
and `GL_n × GL_l` change-of-basis invariance plus cyclic/transpose symmetries.
-/

namespace MatmulLB

open Matrix Finset

/-- A bilinear algorithm of rank `r` for `⟨n, l, m⟩` matrix multiplication over a field `K`:
`A * B = ∑ t : Fin r, (α t A * β t B) • C t` for all `A : Matrix (Fin n) (Fin l) K`
and `B : Matrix (Fin l) (Fin m) K`. -/
structure BilinearAlgo (K : Type*) [Field K] (n l m r : ℕ) where
  α : Fin r → (Matrix (Fin n) (Fin l) K →ₗ[K] K)
  β : Fin r → (Matrix (Fin l) (Fin m) K →ₗ[K] K)
  C : Fin r → Matrix (Fin n) (Fin m) K
  valid : ∀ (A : Matrix (Fin n) (Fin l) K) (B : Matrix (Fin l) (Fin m) K),
    A * B = ∑ t : Fin r, (α t A * β t B) • C t

/-- `RankLE K n l m r` holds iff `⟨n, l, m⟩` admits a bilinear algorithm of length `r` over `K`. -/
def RankLE (K : Type*) [Field K] (n l m r : ℕ) : Prop :=
  Nonempty (BilinearAlgo K n l m r)

/-- Standard 3-tensor Brent-equation formulation of a rank-`r` decomposition of `⟨n, l, m⟩`. -/
def IsBrentDecomp (K : Type*) [Field K] (n l m r : ℕ)
    (a : Fin r → Matrix (Fin n) (Fin l) K)
    (b : Fin r → Matrix (Fin l) (Fin m) K)
    (c : Fin r → Matrix (Fin n) (Fin m) K) : Prop :=
  ∀ (i : Fin n) (j j' : Fin l) (k : Fin m) (i' : Fin n) (k' : Fin m),
    ∑ t : Fin r, a t i j * b t j' k * c t i' k' =
      if j = j' ∧ i = i' ∧ k = k' then 1 else 0

/-- Equivalence between `BilinearAlgo` and Brent tensor decompositions `IsBrentDecomp`. -/
theorem rankLE_iff_brent (K : Type*) [Field K] (n l m r : ℕ) :
    RankLE K n l m r ↔ ∃ a b c, IsBrentDecomp K n l m r a b c := by
  constructor
  · rintro ⟨algo⟩
    refine ⟨fun t i j => algo.α t (Matrix.single i j 1),
            fun t j k => algo.β t (Matrix.single j k 1),
            algo.C, ?_⟩
    intro i j j' k i' k'
    have hv := congr_fun (congr_fun (algo.valid (Matrix.single i j 1) (Matrix.single j' k 1)) i') k'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.single_apply] at hv
    have hlhs : (∑ x : Fin l,
        (if i = i' ∧ j = x then (1 : K) else 0) * (if j' = x ∧ k = k' then 1 else 0)) =
        if j = j' ∧ i = i' ∧ k = k' then 1 else 0 := by
      by_cases hjj : j = j'
      · subst hjj
        rw [Finset.sum_eq_single j]
        · by_cases hi : i = i' <;> by_cases hk : k = k' <;> simp [hi, hk]
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ j) h
      · simp only [hjj, false_and, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro x _
        by_cases hxj : j = x
        · subst hxj; simp [Ne.symm hjj]
        · simp [hxj]
    rw [← hlhs]
    exact hv.symm
  · rintro ⟨a, b, c, hbrent⟩
    refine ⟨{
      α := fun t =>
        { toFun := fun A => ∑ i : Fin n, ∑ j : Fin l, a t i j * A i j
          map_add' := fun A₁ A₂ => by
            simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun s A => by
            simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring }
      β := fun t =>
        { toFun := fun B => ∑ j : Fin l, ∑ k : Fin m, b t j k * B j k
          map_add' := fun B₁ B₂ => by
            simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun s B => by
            simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            ring }
      C := c
      valid := fun A B => by
        ext i' k'
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, LinearMap.coe_mk,
          AddHom.coe_mk, Matrix.mul_apply]
        have hexp :
            (∑ t : Fin r, (∑ i, ∑ j, a t i j * A i j) * (∑ j', ∑ k, b t j' k * B j' k) * c t i' k') =
            ∑ i : Fin n, ∑ j : Fin l, ∑ j' : Fin l, ∑ k : Fin m,
              A i j * B j' k * (∑ t : Fin r, a t i j * b t j' k * c t i' k') := by
          trans (∑ t : Fin r, ∑ i : Fin n, ∑ j : Fin l, ∑ j' : Fin l, ∑ k : Fin m,
            A i j * B j' k * (a t i j * b t j' k * c t i' k'))
          · refine Finset.sum_congr rfl fun t _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun k _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
        rw [hexp]
        symm
        have hstep :
            (∑ i : Fin n, ∑ j : Fin l, ∑ j' : Fin l, ∑ k : Fin m,
              A i j * B j' k * (∑ t : Fin r, a t i j * b t j' k * c t i' k')) =
            ∑ i : Fin n, ∑ j : Fin l, ∑ j' : Fin l, ∑ k : Fin m,
              A i j * B j' k * (if j = j' ∧ i = i' ∧ k = k' then (1 : K) else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun k _ => by rw [hbrent]
        rw [hstep]
        rw [Finset.sum_eq_single i']
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single k']
            · simp only [and_self, ↓reduceIte, mul_one]
            · intro k _ hk; simp only [hk, and_false, ↓reduceIte, mul_zero]
            · intro h; exact absurd (Finset.mem_univ k') h
          · intro j' _ hj'
            apply Finset.sum_eq_zero; intro k _
            simp only [Ne.symm hj', false_and, ↓reduceIte, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro i _ hi
          apply Finset.sum_eq_zero; intro j _
          apply Finset.sum_eq_zero; intro j' _
          apply Finset.sum_eq_zero; intro k _
          simp only [hi, false_and, and_false, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i') h
    }⟩

/-- Base change of a bilinear algorithm along any ring homomorphism `f : K →+* L`. -/
theorem rankLE_map {K L : Type*} [Field K] [Field L] (f : K →+* L) {n l m r : ℕ}
    (h : RankLE K n l m r) : RankLE L n l m r := by
  rw [rankLE_iff_brent] at h ⊢
  rcases h with ⟨a, b, c, hb⟩
  refine ⟨fun t i j => f (a t i j), fun t j k => f (b t j k), fun t i k => f (c t i k), ?_⟩
  intro i j j' k i' k'
  have h0 := congr_arg f (hb i j j' k i' k')
  simp only [map_sum, map_mul] at h0
  rw [h0]
  split_ifs <;> simp

/-- Base change to the algebraic closure `AlgebraicClosure K` (which is always infinite). -/
theorem rankLE_algClosure {K : Type*} [Field K] {n l m r : ℕ}
    (h : RankLE K n l m r) : RankLE (AlgebraicClosure K) n l m r :=
  rankLE_map (algebraMap K (AlgebraicClosure K)) h

/-- Cyclic symmetry of matrix multiplication rank: `⟨n, l, m⟩ → ⟨l, m, n⟩`. -/
theorem rankLE_cyclic {K : Type*} [Field K] {n l m r : ℕ}
    (h : RankLE K n l m r) : RankLE K l m n r := by
  rw [rankLE_iff_brent] at h ⊢
  rcases h with ⟨a, b, c, hb⟩
  refine ⟨b, fun t k i => c t i k, fun t j i => a t i j, ?_⟩
  intro j k k' i j' i'
  have h0 := hb i' j' j k i k'
  have hsum : (∑ t : Fin r, b t j k * c t i k' * a t i' j') =
      ∑ t : Fin r, a t i' j' * b t j k * c t i k' :=
    Finset.sum_congr rfl fun t _ => by ring
  rw [hsum, h0]
  by_cases h1 : k = k' <;> by_cases h2 : j = j' <;> by_cases h3 : i = i' <;>
    simp [h1, h2, h3, eq_comm]

/-- Transpose symmetry of matrix multiplication rank: `⟨n, l, m⟩ → ⟨m, l, n⟩`. -/
theorem rankLE_transpose {K : Type*} [Field K] {n l m r : ℕ}
    (h : RankLE K n l m r) : RankLE K m l n r := by
  rw [rankLE_iff_brent] at h ⊢
  rcases h with ⟨a, b, c, hb⟩
  refine ⟨fun t k j => b t j k, fun t j i => a t i j, fun t k i => c t i k, ?_⟩
  intro k j j' i k' i'
  have h0 := hb i j' j k i' k'
  have hsum : (∑ t : Fin r, b t j k * a t i j' * c t i' k') =
      ∑ t : Fin r, a t i j' * b t j k * c t i' k' :=
    Finset.sum_congr rfl fun t _ => by ring
  rw [hsum, h0]
  by_cases h1 : j = j' <;> by_cases h2 : k = k' <;> by_cases h3 : i = i' <;>
    simp [h1, h2, h3, eq_comm]

/-- Pruning zero first-factor linear forms produces an algorithm of rank `r' ≤ r`
with every `α' t ≠ 0`. -/
theorem BilinearAlgo.exists_nonzero_alpha {K : Type*} [Field K] {n l m r : ℕ}
    (algo : BilinearAlgo K n l m r) :
    ∃ r' ≤ r, ∃ algo' : BilinearAlgo K n l m r', ∀ t : Fin r', algo'.α t ≠ 0 := by
  classical
  let s : Finset (Fin r) := Finset.univ.filter (fun t => algo.α t ≠ 0)
  let e : Fin s.card ≃ {t : Fin r // t ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨s.card, ?_, {
    α := fun t => algo.α (e t).val
    β := fun t => algo.β (e t).val
    C := fun t => algo.C (e t).val
    valid := fun A B => by
      rw [algo.valid A B]
      have h1 : (∑ t : Fin r, (algo.α t A * algo.β t B) • algo.C t) =
          ∑ t ∈ s, (algo.α t A * algo.β t B) • algo.C t := by
        symm
        apply Finset.sum_subset (Finset.subset_univ s)
        intro t _ ht
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ht
        simp [ht]
      rw [h1, ← Finset.sum_coe_sort s]
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  }, fun t => ?_⟩
  · exact le_trans (Finset.card_le_univ s) (by simp)
  · have hm := (e t).property
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm

/-- Change of basis by invertible matrices `S : GL (Fin n) K`, `T : GL (Fin l) K`:
`α'(A) = α(S * A * T⁻¹)`, `β'(B) = β(T * B)`, `C' = S⁻¹ * C`. -/
def BilinearAlgo.changeBasis {K : Type*} [Field K] {n l m r : ℕ}
    (algo : BilinearAlgo K n l m r)
    (S : Matrix.GeneralLinearGroup (Fin n) K)
    (T : Matrix.GeneralLinearGroup (Fin l) K) : BilinearAlgo K n l m r where
  α := fun t =>
    { toFun := fun A => algo.α t (S.1 * A * (↑T⁻¹ : Matrix (Fin l) (Fin l) K))
      map_add' := fun A₁ A₂ => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by simp [Matrix.mul_smul, Matrix.smul_mul] }
  β := fun t =>
    { toFun := fun B => algo.β t (T.1 * B)
      map_add' := fun B₁ B₂ => by simp [Matrix.mul_add]
      map_smul' := fun c B => by simp [Matrix.mul_smul] }
  C := fun t => (↑S⁻¹ : Matrix (Fin n) (Fin n) K) * algo.C t
  valid := fun A B => by
    have hmul : (S.1 * A * (↑T⁻¹ : Matrix (Fin l) (Fin l) K)) * (T.1 * B) = S.1 * (A * B) := by
      calc (S.1 * A * (↑T⁻¹ : Matrix (Fin l) (Fin l) K)) * (T.1 * B)
          = S.1 * A * ((↑T⁻¹ : Matrix (Fin l) (Fin l) K) * T.1) * B := by simp [Matrix.mul_assoc]
        _ = S.1 * A * (1 : Matrix (Fin l) (Fin l) K) * B := by simp
        _ = S.1 * (A * B) := by simp [Matrix.mul_assoc]
    have hv := algo.valid (S.1 * A * (↑T⁻¹ : Matrix (Fin l) (Fin l) K)) (T.1 * B)
    rw [hmul] at hv
    have hleft := congr_arg ((↑S⁻¹ : Matrix (Fin n) (Fin n) K) * ·) hv
    calc A * B = (1 : Matrix (Fin n) (Fin n) K) * (A * B) := by simp
      _ = ((↑S⁻¹ : Matrix (Fin n) (Fin n) K) * S.1) * (A * B) := by simp
      _ = (↑S⁻¹ : Matrix (Fin n) (Fin n) K) * (S.1 * (A * B)) := by rw [Matrix.mul_assoc]
      _ = (↑S⁻¹ : Matrix (Fin n) (Fin n) K) * ∑ t : Fin r,
            (algo.α t (S.1 * A * (↑T⁻¹ : Matrix (Fin l) (Fin l) K)) * algo.β t (T.1 * B)) •
              algo.C t := hleft
      _ = ∑ t : Fin r,
            (algo.α t (S.1 * A * (↑T⁻¹ : Matrix (Fin l) (Fin l) K)) * algo.β t (T.1 * B)) •
              ((↑S⁻¹ : Matrix (Fin n) (Fin n) K) * algo.C t) := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by rw [Matrix.mul_smul]

end MatmulLB
