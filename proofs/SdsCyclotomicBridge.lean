/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  SdsCyclotomicBridge.lean
-/

import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
  # SdsCyclotomicBridge

  Lean 4 + Mathlib v4.35.0 formalization of the exact algebraic-number-theoretic
  cyclotomic bridge underlying Turyn self-conjugacy and Signed Difference Set (SDS)
  nonexistence (zero `sorry`, zero `native_decide`, standard core axioms only):

    1. Canonical cyclotomic complex conjugation `cycloConj` on `𝓞 K` for any
       `[IsCyclotomicExtension {w} ℚ K]`, matching `starRingEnd ℂ` under every
       complex embedding `φ : K →+* ℂ` and `CMField.complexConj` for `2 < w`.
    2. Self-Conjugate Cyclotomic Divisibility Lemma:
       - General Dedekind-domain lemma `dedekind_dvd_of_dvd_mul_aut` /
         `dedekind_pow_dvd_of_dvd_mul_aut`.
       - Unified Frobenius proof `cycloConj_fixes_prime_of_dvd_pow_add_one` covering both
         totally ramified prime powers (`w = p^e`, `u = 1, j = 0`) and general self-conjugate
         primes (`w = p^a * u`, `(p : ZMod u)^j = -1`).
       - Prime-power (`p^{2r} ∣ α * conj α → p^r ∣ α`) and composite
         (`M^2 ∣ α * conj α → M ∣ α`) divisibility theorems in `𝓞 (CyclotomicField w ℚ)`.
    3. Kronecker Root-of-Unity Lemma (`kronecker_div_is_root_of_unity`,
       `kronecker_cyclotomic_eq_pm_zeta_pow`, `kronecker_primePow_eq_pm_zeta_pow`) via
       `NumberField.Embeddings.pow_eq_one_of_norm_eq_one` and
       `IsCyclotomicExtension.Rat.torsionOrder_eq`.
    4. Prime-Power Cyclotomic `ℤ`-Basis Divisibility Lemma (`cyclotomic_primePow_zbasis_dvd`)
       and end-to-end combined bridge (`sds_cyclotomic_primePow_bridge`).
    5. Four broken-model negative controls (`neg_ctrl_*`) establishing non-vacuity.
-/

open NumberField IsCyclotomicExtension Polynomial
open scoped Cyclotomic ComplexConjugate

namespace SdsCyclotomicBridge

set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Canonical Cyclotomic Complex Conjugation -/

section CycloConj

variable (w : ℕ) [NeZero w] (K : Type*) [Field K] [NumberField K]
  [hK : IsCyclotomicExtension {w} ℚ K]

/-- Complex conjugation on a cyclotomic field `K = ℚ(ζ_w)`, defined uniformly for all `w ≥ 1`
as the Galois automorphism corresponding to `-1 ∈ (ZMod w)ˣ`. -/
noncomputable def cycloConjField : Gal(K/ℚ) :=
  (IsCyclotomicExtension.Rat.galEquivZMod w K).symm (-1)

/-- Complex conjugation restricted to the ring of integers `𝓞 K`. -/
noncomputable def cycloConj : 𝓞 K ≃+* 𝓞 K :=
  RingOfIntegers.mapRingEquiv (cycloConjField w K).toRingEquiv

@[simp]
theorem coe_cycloConj (x : 𝓞 K) :
    ((cycloConj w K x : 𝓞 K) : K) = cycloConjField w K (x : K) :=
  rfl

theorem cycloConjField_involutive (x : K) :
    cycloConjField w K (cycloConjField w K x) = x := by
  have hmul : cycloConjField w K * cycloConjField w K = 1 := by
    rw [cycloConjField, ← map_mul]
    simp only [neg_mul_neg, one_mul, map_one]
  have h := congrArg (fun f : Gal(K/ℚ) => f x) hmul
  simpa [AlgEquiv.mul_apply] using h

theorem cycloConj_involutive (x : 𝓞 K) :
    cycloConj w K (cycloConj w K x) = x := by
  apply RingOfIntegers.ext
  rw [coe_cycloConj, coe_cycloConj]
  exact cycloConjField_involutive w K (x : K)

theorem cycloConjField_zeta_mul {ζ : K} (hζ : IsPrimitiveRoot ζ w) :
    cycloConjField w K ζ * ζ = 1 := by
  have hpow : cycloConjField w K ζ = ζ ^ ((-1 : (ZMod w)ˣ).val.val) := by
    have h1 := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq w K
      (cycloConjField w K) hζ.pow_eq_one
    rw [cycloConjField, MulEquiv.apply_symm_apply] at h1
    exact h1
  rw [hpow, ← pow_succ]
  have hdvd : w ∣ ((-1 : (ZMod w)ˣ).val.val + 1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp
  exact (hζ.pow_eq_one_iff_dvd _).2 hdvd

theorem cycloConjField_zeta {ζ : K} (hζ : IsPrimitiveRoot ζ w) :
    cycloConjField w K ζ = ζ⁻¹ := by
  have hne : ζ ≠ 0 := hζ.ne_zero (NeZero.ne w)
  apply mul_right_cancel₀ hne
  rw [cycloConjField_zeta_mul w K hζ, inv_mul_cancel₀ hne]

theorem cycloConj_zeta_mul {ζ : K} (hζ : IsPrimitiveRoot ζ w) :
    cycloConj w K hζ.toInteger * hζ.toInteger = 1 := by
  apply RingOfIntegers.ext
  exact cycloConjField_zeta_mul w K hζ

/-- Under every complex embedding `φ : K →+* ℂ`, `cycloConjField w K` acts as complex
conjugation `starRingEnd ℂ`. -/
theorem complexEmbedding_cycloConjField (φ : K →+* ℂ) (x : K) :
    φ (cycloConjField w K x) = conj (φ x) := by
  let hζ := IsCyclotomicExtension.zeta_spec w ℚ K
  let ζ := IsCyclotomicExtension.zeta w ℚ K
  have hζ_norm : ‖φ ζ‖ = 1 := by
    have hpow : ‖φ ζ‖ ^ w = 1 := by
      rw [← norm_pow, ← map_pow, hζ.pow_eq_one, map_one, norm_one]
    have hpos : 0 < w := NeZero.pos w
    have hnn : 0 ≤ ‖φ ζ‖ := norm_nonneg _
    exact (pow_eq_one_iff_of_nonneg hnn (Nat.ne_of_gt hpos)).mp hpow
  have hζ_conj : conj (φ ζ) = (φ ζ)⁻¹ := by
    have hsq : Complex.normSq (φ ζ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hζ_norm, one_pow]
    have hmul : φ ζ * conj (φ ζ) = 1 := by
      rw [Complex.mul_conj, hsq, Complex.ofReal_one]
    have hne : φ ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hζ_norm
      norm_num at hζ_norm
    apply mul_left_cancel₀ hne
    rw [hmul, mul_inv_cancel₀ hne]
  let f₁ : K →ₐ[ℚ] ℂ := RingHom.toRatAlgHom (φ.comp (cycloConjField w K).toRingHom)
  let f₂ : K →ₐ[ℚ] ℂ := RingHom.toRatAlgHom ((starRingEnd ℂ).comp φ)
  have heq : f₁ = f₂ := by
    apply AlgHom.ext_of_adjoin_eq_top (s := {ζ})
    · exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      change φ (cycloConjField w K ζ) = conj (φ ζ)
      rw [cycloConjField_zeta w K hζ, map_inv₀, hζ_conj]
  exact congrArg (fun g : K →ₐ[ℚ] ℂ => g x) heq

theorem complexEmbedding_cycloConj (φ : K →+* ℂ) (α : 𝓞 K) :
    φ ((cycloConj w K α : 𝓞 K) : K) = conj (φ (α : K)) :=
  complexEmbedding_cycloConjField w K φ (α : K)

/-- For `2 < w`, `cycloConjField w K` agrees with Mathlib's `IsCMField.complexConj K`. -/
theorem cycloConjField_eq_cmField_complexConj (hw : 2 < w) (x : K) :
    have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {w}) ⟨w, by simp, hw⟩
    cycloConjField w K x = IsCMField.complexConj K x := by
  have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {w}) ⟨w, by simp, hw⟩
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  apply φ.injective
  rw [complexEmbedding_cycloConjField w K φ x, IsCMField.complexEmbedding_complexConj K φ x]

/-- If every complex embedding of `α : 𝓞 K` has modulus `M`, then `α * conj(α) = M^2` in `𝓞 K`. -/
theorem mul_cycloConj_eq_nat_sq_of_norm_eq (α : 𝓞 K) (M : ℕ)
    (hnorm : ∀ φ : K →+* ℂ, ‖φ (α : K)‖ = (M : ℝ)) :
    α * cycloConj w K α = (M : 𝓞 K) ^ 2 := by
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  apply RingOfIntegers.ext
  apply φ.injective
  have h1 : φ ((α * cycloConj w K α : 𝓞 K) : K) = φ (α : K) * conj (φ (α : K)) := by
    change φ ((α : K) * ((cycloConj w K α : 𝓞 K) : K)) = _
    rw [map_mul, coe_cycloConj, complexEmbedding_cycloConjField w K φ (α : K)]
  rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm φ]
  simp [sq]

end CycloConj

/-! ## Section 2: Self-Conjugate Cyclotomic Divisibility Lemma -/

section SelfConjugateDivisibility

private theorem ideal_isPrime_exists_mem_of_list_prod_mem {R : Type*} [CommSemiring R]
    {P : Ideal R} (hP : P.IsPrime) : ∀ {l : List R}, l.prod ∈ P → ∃ x ∈ l, x ∈ P
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd ((Ideal.eq_top_iff_one P).mpr h) hP.ne_top
  | a :: l, h => by
    simp only [List.prod_cons] at h
    rcases hP.mem_or_mem h with ha | hl
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨x, hx, hxP⟩ := ideal_isPrime_exists_mem_of_list_prod_mem hP hl
      exact ⟨x, List.mem_cons_of_mem a hx, hxP⟩

/-- Helper: in a Dedekind domain, a ring automorphism fixing a nonzero prime ideal `P` preserves
the `P`-adic valuation (`normalizedFactors` multiplicity) of every nonzero ideal `I`. -/
theorem count_normalizedFactors_map_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    (σ : R ≃+* R) {I P : Ideal R} (hI : I ≠ ⊥) (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hfix : P.map σ.toRingHom = P) :
    (UniqueFactorizationMonoid.normalizedFactors (I.map σ.toRingHom)).count P =
      (UniqueFactorizationMonoid.normalizedFactors I).count P := by
  set n := (UniqueFactorizationMonoid.normalizedFactors I).count P
  have hP_prime : Prime P := Ideal.prime_of_isPrime hP0 hP
  have hP_irr : Irreducible P := hP_prime.irreducible
  have hle_iff : ∀ k : ℕ, I ≤ P ^ k ↔ I.map σ.toRingHom ≤ P ^ k := by
    intro k
    constructor
    · intro h
      have h1 : I.map σ.toRingHom ≤ (P ^ k).map σ.toRingHom := Ideal.map_mono h
      rwa [Ideal.map_pow, hfix] at h1
    · intro h
      have h1 : (I.map σ.toRingHom).map σ.symm.toRingHom ≤ (P ^ k).map σ.symm.toRingHom :=
        Ideal.map_mono h
      have hIback : (I.map σ.toRingHom).map σ.symm.toRingHom = I := by
        rw [Ideal.map_map]
        convert Ideal.map_id I
        ext x
        simp
      have hPback : P.map σ.symm.toRingHom = P := by
        conv_lhs => rw [← hfix]
        rw [Ideal.map_map]
        convert Ideal.map_id P
        ext x
        simp
      rw [hIback, Ideal.map_pow, hPback] at h1
      exact h1
  have hcount_le : ∀ (J : Ideal R), J ≠ ⊥ → ∀ k : ℕ,
      J ≤ P ^ k ↔ k ≤ (UniqueFactorizationMonoid.normalizedFactors J).count P := by
    intro J hJ k
    rw [← Ideal.dvd_iff_le,
      UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k hP0) hJ,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hP_irr,
      normalize_eq P, Multiset.nsmul_singleton, Multiset.le_iff_count]
    constructor
    · intro h
      simpa using h P
    · intro hk Q
      by_cases hQP : Q = P
      · subst hQP; simpa using hk
      · simp [Multiset.count_replicate, Ne.symm hQP]
  have hle : I.map σ.toRingHom ≤ P ^ n := (hle_iff n).mp ((hcount_le I hI n).mpr le_rfl)
  have hnotle : ¬ I.map σ.toRingHom ≤ P ^ (n + 1) := by
    intro h
    have h1 := (hcount_le I hI (n + 1)).mp ((hle_iff (n + 1)).mpr h)
    omega
  exact Ideal.count_normalizedFactors_eq hle hnotle

/-- General Dedekind-domain self-conjugacy divisibility lemma:
if `m ≠ 0`, `σ : R ≃+* R` fixes every nonzero prime ideal `P` containing `m`, and
`m ^ 2 ∣ α * σ α`, then `m ∣ α`. -/
theorem dedekind_dvd_of_dvd_mul_aut {R : Type*} [CommRing R] [IsDedekindDomain R]
    (σ : R ≃+* R) {m α : R} (hm : m ≠ 0)
    (hfix : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → m ∈ P → P.map σ.toRingHom = P)
    (hdvd : m ^ 2 ∣ α * σ α) :
    m ∣ α := by
  by_cases hα : α = 0
  · subst hα; exact dvd_zero m
  have hσα : σ α ≠ 0 := fun h => hα (σ.map_eq_zero_iff.mp h)
  have hIm : Ideal.span {m} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hm
  have hIα : Ideal.span {α} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hα
  have hIσα : Ideal.span {σ α} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hσα
  have hmap_span : (Ideal.span {α}).map σ.toRingHom = Ideal.span {σ α} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd] at hdvd ⊢
  rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_mul_span_singleton] at hdvd
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    (pow_ne_zero 2 hIm) (mul_ne_zero hIα hIσα),
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_mul hIα hIσα,
    Multiset.le_iff_count] at hdvd
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hIm hIα,
    Multiset.le_iff_count]
  intro P
  by_cases hmem : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {m})
  · have hP_irr : Irreducible P :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor P hmem
    have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr
    have hP_isPrime : P.IsPrime := Ideal.isPrime_of_prime hP_prime
    have hP0 : P ≠ ⊥ := hP_prime.ne_zero
    have hm_in_P : m ∈ P := by
      have hPdvd : P ∣ Ideal.span {m} := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
      exact (Ideal.dvd_iff_le.mp hPdvd) (Ideal.subset_span (Set.mem_singleton m))
    have hPfix : P.map σ.toRingHom = P := hfix P hP_isPrime hP0 hm_in_P
    have hcount_eq :
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {σ α})).count P =
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count P := by
      rw [← hmap_span]
      exact count_normalizedFactors_map_eq σ hIα hP_isPrime hP0 hPfix
    have h2 := hdvd P
    simp only [Multiset.count_nsmul, Multiset.count_add, hcount_eq] at h2
    omega
  · rw [Multiset.count_eq_zero.mpr hmem]
    exact Nat.zero_le _

/-- Prime-power specialization of `dedekind_dvd_of_dvd_mul_aut`:
if `p ≠ 0`, `σ` fixes every nonzero prime ideal containing `p`, and `p ^ (2 * r) ∣ α * σ α`,
then `p ^ r ∣ α`. -/
theorem dedekind_pow_dvd_of_dvd_mul_aut {R : Type*} [CommRing R] [IsDedekindDomain R]
    (σ : R ≃+* R) {p α : R} (hp : p ≠ 0) (r : ℕ)
    (hfix : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → p ∈ P → P.map σ.toRingHom = P)
    (hdvd : p ^ (2 * r) ∣ α * σ α) :
    p ^ r ∣ α := by
  apply dedekind_dvd_of_dvd_mul_aut σ (pow_ne_zero r hp)
  · intro P hP hP0 hpr
    exact hfix P hP hP0 (hP.mem_of_pow_mem r hpr)
  · rwa [← pow_mul, mul_comm r 2]

/-- Unified Frobenius theorem: in `𝓞 K` for any `w`-th cyclotomic extension `K / ℚ`,
if `p` is prime, `w = p ^ a * u`, and `u ∣ p ^ j + 1`, then complex conjugation `cycloConj w K`
fixes EVERY prime ideal `P` of `𝓞 K` containing `(p : 𝓞 K)`.
This simultaneously covers:
- totally ramified prime powers `w = p ^ e` (take `u = 1, j = 0`), and
- general self-conjugate primes `w = p ^ a * u` with `p ^ j ≡ -1 (mod u)`. -/
theorem cycloConj_fixes_prime_of_dvd_pow_add_one
    {w p a u j : ℕ} [NeZero w] (hp : Nat.Prime p) (hw : w = p ^ a * u) (hself : u ∣ p ^ j + 1)
    (K : Type*) [Field K] [NumberField K] [hK : IsCyclotomicExtension {w} ℚ K]
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hpP : (p : 𝓞 K) ∈ P) :
    P.map (cycloConj w K).toRingHom = P := by
  have : P.IsPrime := hP
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let π : 𝓞 K →+* 𝓞 K ⧸ P := Ideal.Quotient.mk P
  have hp_zero : (p : 𝓞 K ⧸ P) = 0 := by
    have : π (p : 𝓞 K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpP
    simpa [π] using this
  have : CharP (𝓞 K ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr hp_zero
  let hζ := IsCyclotomicExtension.zeta_spec w ℚ K
  let ζ₀ : 𝓞 K := hζ.toInteger
  let f₁ : 𝓞 K →+* 𝓞 K ⧸ P := π.comp (cycloConj w K).toRingHom
  let f₂ : 𝓞 K →+* 𝓞 K ⧸ P := (iterateFrobenius (𝓞 K ⧸ P) p j).comp π
  have hζ_pow_one : ζ₀ ^ w = 1 := by
    apply Subtype.ext
    rw [Subalgebra.coe_pow, Subalgebra.coe_one, IsPrimitiveRoot.coe_toInteger]
    exact hζ.pow_eq_one
  have hf_zeta : f₁ ζ₀ = f₂ ζ₀ := by
    change π (cycloConj w K ζ₀) = (π ζ₀) ^ (p ^ j)
    have hπζ_ne : π ζ₀ ≠ 0 := by
      intro h0
      have h1 : (π ζ₀) ^ w = 1 := by rw [← map_pow, hζ_pow_one, map_one]
      rw [h0, zero_pow (NeZero.ne w)] at h1
      exact zero_ne_one h1
    apply mul_right_cancel₀ hπζ_ne
    have hLHS : π (cycloConj w K ζ₀) * π ζ₀ = 1 := by
      rw [← map_mul, cycloConj_zeta_mul w K hζ, map_one]
    have hRHS : (π ζ₀) ^ (p ^ j) * π ζ₀ = π (ζ₀ ^ (p ^ j + 1)) := by
      rw [← pow_succ, map_pow]
    rw [hLHS, hRHS]
    obtain ⟨m, hm⟩ := hself
    set z : 𝓞 K ⧸ P := π (ζ₀ ^ (p ^ j + 1))
    have hz_pow : z ^ (p ^ a) = 1 := by
      dsimp [z]
      rw [← map_pow, ← pow_mul, hm, mul_assoc, mul_comm m (p ^ a), ← mul_assoc,
        mul_comm u (p ^ a), ← hw, pow_mul, hζ_pow_one, one_pow, map_one]
    have hsub_pow : (z - 1) ^ (p ^ a) = 0 := by
      rw [sub_pow_char_pow, hz_pow, one_pow, sub_self]
    have hz1 : z - 1 = 0 := eq_zero_of_pow_eq_zero hsub_pow
    exact (sub_eq_zero.mp hz1).symm
  have hf_eq : f₁ = f₂ := by
    let g₁ : 𝓞 K →ₐ[ℤ] 𝓞 K ⧸ P := RingHom.toIntAlgHom f₁
    let g₂ : 𝓞 K →ₐ[ℤ] 𝓞 K ⧸ P := RingHom.toIntAlgHom f₂
    have hg : g₁ = g₂ := by
      apply AlgHom.ext_of_adjoin_eq_top (s := {ζ₀})
      · exact IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ
      · intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact hf_zeta
    ext x
    exact congrArg (fun g : 𝓞 K →ₐ[ℤ] 𝓞 K ⧸ P => g x) hg
  have hle : P.map (cycloConj w K).toRingHom ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change cycloConj w K x ∈ P
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hx0 : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hfx : f₁ x = f₂ x := congrArg (fun g : 𝓞 K →+* 𝓞 K ⧸ P => g x) hf_eq
    change π (cycloConj w K x) = (π x) ^ (p ^ j) at hfx
    rw [hfx, hx0, zero_pow (pow_ne_zero j hp.ne_zero)]
  apply le_antisymm hle
  intro y hy
  have hmem : cycloConj w K y ∈ P := hle (Ideal.mem_map_of_mem (cycloConj w K).toRingHom hy)
  have hback : cycloConj w K (cycloConj w K y) = y := cycloConj_involutive w K y
  rw [← hback]
  exact Ideal.mem_map_of_mem (cycloConj w K).toRingHom hmem

/-- Arithmetic self-conjugacy predicate: `p` is self-conjugate modulo `w` if writing
`w = p ^ a * u`, there exists `j : ℕ` with `(p : ZMod u) ^ j = -1`. -/
def IsSelfConjugateMod (p w : ℕ) : Prop :=
  ∃ a u j : ℕ, w = p ^ a * u ∧ (p : ZMod u) ^ j = -1

theorem dvd_pow_add_one_of_zmod_pow_eq_neg_one {p u j : ℕ} (h : (p : ZMod u) ^ j = -1) :
    u ∣ p ^ j + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h, neg_add_cancel]

/-- Every prime `p` is self-conjugate modulo any prime power `p ^ e` (take `a = e, u = 1, j = 0`). -/
theorem isSelfConjugateMod_primePow (p e : ℕ) : IsSelfConjugateMod p (p ^ e) := by
  refine ⟨e, 1, 0, by simp, ?_⟩
  exact Subsingleton.elim _ _

/-- Complex conjugation fixes every prime ideal above `p` whenever `p` is self-conjugate mod `w`. -/
theorem cycloConj_fixes_prime_of_selfConjugate
    {w p : ℕ} [NeZero w] (hp : Nat.Prime p) (hself : IsSelfConjugateMod p w)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {w} ℚ K]
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hpP : (p : 𝓞 K) ∈ P) :
    P.map (cycloConj w K).toRingHom = P := by
  obtain ⟨a, u, j, hw, hzmod⟩ := hself
  exact cycloConj_fixes_prime_of_dvd_pow_add_one hp hw
    (dvd_pow_add_one_of_zmod_pow_eq_neg_one hzmod) K P hP hpP

/-- **Theorem 1A (Self-Conjugate Cyclotomic Divisibility Lemma — Prime-Power Form):**
In `𝓞 K` for any `w`-th cyclotomic extension `K / ℚ`, if a rational prime `p` is
self-conjugate mod `w` (`w = p ^ a * u`, `(p : ZMod u) ^ j = -1`) and
`(p : 𝓞 K) ^ (2 * r) ∣ α * cycloConj w K α`, then `(p : 𝓞 K) ^ r ∣ α`. -/
theorem selfConjugate_primePow_dvd_of_dvd_mul_conj
    {w p : ℕ} [NeZero w] (hp : Nat.Prime p) (hself : IsSelfConjugateMod p w)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {w} ℚ K]
    {r : ℕ} {α : 𝓞 K}
    (hdvd : (p : 𝓞 K) ^ (2 * r) ∣ α * cycloConj w K α) :
    (p : 𝓞 K) ^ r ∣ α := by
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact dedekind_pow_dvd_of_dvd_mul_aut (cycloConj w K) hp0 r
    (fun P hP _ hpP => cycloConj_fixes_prime_of_selfConjugate hp hself K P hP hpP) hdvd

/-- **Theorem 1B (Totally Ramified Prime-Power Specialization):**
In `𝓞 K` for any `p ^ e`-th cyclotomic extension `K / ℚ` (`p` prime, `e ≥ 1`), `p` is totally
ramified and self-conjugate, so `(p : 𝓞 K) ^ (2 * r) ∣ α * cycloConj (p ^ e) K α → (p : 𝓞 K) ^ r ∣ α`. -/
theorem totallyRamified_primePow_dvd_of_dvd_mul_conj
    {p e : ℕ} (hp : Nat.Prime p)
    (K : Type*) [Field K] [NumberField K]
    [NeZero (p ^ e)] [IsCyclotomicExtension {p ^ e} ℚ K]
    {r : ℕ} {α : 𝓞 K}
    (hdvd : (p : 𝓞 K) ^ (2 * r) ∣ α * cycloConj (p ^ e) K α) :
    (p : 𝓞 K) ^ r ∣ α :=
  selfConjugate_primePow_dvd_of_dvd_mul_conj hp (isSelfConjugateMod_primePow p e) K hdvd

/-- **Theorem 1C (General Composite Self-Conjugate Modulus `M`):**
If `M > 0`, every rational prime divisor `p ∣ M` is self-conjugate mod `w`, and
`(M : 𝓞 K) ^ 2 ∣ α * cycloConj w K α`, then `(M : 𝓞 K) ∣ α`. -/
theorem selfConjugate_nat_dvd_of_dvd_mul_conj
    {w M : ℕ} [NeZero w] (hM : 0 < M)
    (hself : ∀ p : ℕ, Nat.Prime p → p ∣ M → IsSelfConjugateMod p w)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {w} ℚ K]
    {α : 𝓞 K} (hdvd : (M : 𝓞 K) ^ 2 ∣ α * cycloConj w K α) :
    (M : 𝓞 K) ∣ α := by
  have hM0 : (M : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  apply dedekind_dvd_of_dvd_mul_aut (cycloConj w K) hM0 _ hdvd
  intro P hP _ hMP
  have hex : ∃ p : ℕ, Nat.Prime p ∧ p ∣ M ∧ (p : 𝓞 K) ∈ P := by
    have hM_ne : M ≠ 0 := Nat.ne_of_gt hM
    have hprod : (M.primeFactorsList.map (fun q : ℕ => (q : 𝓞 K))).prod ∈ P := by
      have hcast : (M.primeFactorsList.map (fun q : ℕ => (q : 𝓞 K))).prod = (M : 𝓞 K) := by
        rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hM_ne]
      rwa [hcast]
    obtain ⟨x, hxmem, hxP⟩ := ideal_isPrime_exists_mem_of_list_prod_mem hP hprod
    rw [List.mem_map] at hxmem
    obtain ⟨p, hp_mem, rfl⟩ := hxmem
    exact ⟨p, Nat.prime_of_mem_primeFactorsList hp_mem,
      Nat.dvd_of_mem_primeFactorsList hp_mem, hxP⟩
  obtain ⟨p, hp, hpM, hpP⟩ := hex
  exact cycloConj_fixes_prime_of_selfConjugate hp (hself p hp hpM) K P hP hpP

/-- Concrete `CyclotomicField w ℚ` specialization of Theorem 1A. -/
theorem cyclotomicField_selfConjugate_primePow_dvd
    {w p : ℕ} [NeZero w] (hp : Nat.Prime p) (hself : IsSelfConjugateMod p w)
    {r : ℕ} {α : 𝓞 (CyclotomicField w ℚ)}
    (hdvd : (p : 𝓞 (CyclotomicField w ℚ)) ^ (2 * r) ∣
      α * cycloConj w (CyclotomicField w ℚ) α) :
    (p : 𝓞 (CyclotomicField w ℚ)) ^ r ∣ α :=
  selfConjugate_primePow_dvd_of_dvd_mul_conj hp hself (CyclotomicField w ℚ) hdvd

end SelfConjugateDivisibility

/-! ## Section 3: Kronecker Root-of-Unity Lemma & Exact Cyclotomic Torsion Structure -/

section Kronecker

/-- **Theorem 2A (Kronecker Root-of-Unity Lemma):**
If `α ∈ 𝓞 K` satisfies `(M : 𝓞 K) ∣ α` (`M > 0`) and `∀ φ : K →+* ℂ, ‖φ α‖ = M`,
then `(α : K) / (M : K)` is a root of unity: `∃ n > 0, ((α : K) / (M : K)) ^ n = 1`. -/
theorem kronecker_div_is_root_of_unity
    (K : Type*) [Field K] [NumberField K]
    {α : 𝓞 K} {M : ℕ} (hM : 0 < M)
    (hdvd : (M : 𝓞 K) ∣ α)
    (hnorm : ∀ φ : K →+* ℂ, ‖φ (α : K)‖ = (M : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ ((α : K) / (M : K)) ^ n = 1 := by
  obtain ⟨β, hβ⟩ := hdvd
  have hM_ne_K : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hdiv_eq : (α : K) / (M : K) = (β : K) := by
    have hcoe : (α : K) = (M : K) * (β : K) := by
      have := congrArg (fun x : 𝓞 K => (x : K)) hβ
      simpa [Subalgebra.coe_mul] using this
    rw [hcoe, mul_div_cancel_left₀ _ hM_ne_K]
  have hint : IsIntegral ℤ ((α : K) / (M : K)) := by
    rw [hdiv_eq]
    exact β.isIntegral_coe
  have hnorm1 : ∀ φ : K →+* ℂ, ‖φ ((α : K) / (M : K))‖ = 1 := by
    intro φ
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [map_div₀, map_natCast, norm_div, hnorm φ, Complex.norm_natCast, div_self hM_pos.ne']
  obtain ⟨n, hn, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ hint hnorm1
  exact ⟨n, hn, hpow⟩

/-- Exact root-of-unity classification in `𝓞 K` for any `w`-th cyclotomic extension `K / ℚ`:
every root of unity `β : 𝓞 K` has the form `± ζ_w ^ a` with `a < w`
(and `+ ζ_w ^ a` when `w` is even). -/
theorem cyclotomic_rootOfUnity_eq_pm_zeta_pow
    (w : ℕ) [NeZero w] (K : Type*) [Field K] [NumberField K]
    [hK : IsCyclotomicExtension {w} ℚ K]
    {β : 𝓞 K} (hroot : ∃ n : ℕ, 0 < n ∧ β ^ n = 1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ a : ℕ, a < w ∧
      β = (s : 𝓞 K) * (IsCyclotomicExtension.zeta_spec w ℚ K).toInteger ^ a := by
  obtain ⟨n, hn_pos, hβn⟩ := hroot
  let u : (𝓞 K)ˣ :=
    { val := β
      inv := β ^ (n - 1)
      val_inv := by rw [← pow_succ', Nat.sub_add_cancel hn_pos, hβn]
      inv_val := by rw [← pow_succ, Nat.sub_add_cancel hn_pos, hβn] }
  have hu_tors : u ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    refine ⟨n, hn_pos, ?_⟩
    apply Units.ext
    simpa [u] using hβn
  have hpow_tors : β ^ NumberField.Units.torsionOrder K = 1 := by
    have h := NumberField.Units.pow_torsionOrder_eq_one K hu_tors
    exact congrArg Units.val h
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := w) (K := K)] at hpow_tors
  let hζ := IsCyclotomicExtension.zeta_spec w ℚ K
  by_cases heven : Even w
  · rw [ite_eq_left heven] at hpow_tors
    have hpowK : (β : K) ^ w = 1 := by
      have := congrArg (fun x : 𝓞 K => (x : K)) hpow_tors
      simpa [Subalgebra.coe_pow, Subalgebra.coe_one] using this
    obtain ⟨a, ha_lt, ha_eq⟩ := hζ.eq_pow_of_pow_eq_one hpowK
    refine ⟨1, Or.inl rfl, a, ha_lt, ?_⟩
    apply RingOfIntegers.ext
    rw [Int.cast_one, one_mul]
    exact ha_eq.symm
  · rw [ite_eq_right heven] at hpow_tors
    have hsq : (β ^ w) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm w 2]
      exact hpow_tors
    have hcases : β ^ w = 1 ∨ β ^ w = -1 := sq_eq_one_iff.mp hsq
    rcases hcases with h1 | hm1
    · have hpowK : (β : K) ^ w = 1 := by
        have := congrArg (fun x : 𝓞 K => (x : K)) h1
        simpa [Subalgebra.coe_pow, Subalgebra.coe_one] using this
      obtain ⟨a, ha_lt, ha_eq⟩ := hζ.eq_pow_of_pow_eq_one hpowK
      refine ⟨1, Or.inl rfl, a, ha_lt, ?_⟩
      apply RingOfIntegers.ext
      rw [Int.cast_one, one_mul]
      exact ha_eq.symm
    · have hodd : Odd w := Nat.not_even_iff_odd.mp heven
      have hneg_pow : (-β) ^ w = 1 := by
        rw [neg_pow, hodd.neg_one_pow, hm1]
        ring
      have hpowK : ((-β : 𝓞 K) : K) ^ w = 1 := by
        have := congrArg (fun x : 𝓞 K => (x : K)) hneg_pow
        simpa [Subalgebra.coe_pow, Subalgebra.coe_one] using this
      obtain ⟨a, ha_lt, ha_eq⟩ := hζ.eq_pow_of_pow_eq_one hpowK
      refine ⟨-1, Or.inr rfl, a, ha_lt, ?_⟩
      apply RingOfIntegers.ext
      rw [Int.cast_neg, Int.cast_one, neg_one_mul]
      have h1 : -(β : K) = IsCyclotomicExtension.zeta w ℚ K ^ a := by
        change ((-β : 𝓞 K) : K) = _
        exact ha_eq.symm
      exact neg_eq_iff_eq_neg.mp h1

/-- **Theorem 2B (Kronecker + Exact Cyclotomic Torsion Structure for General `w`):**
If `α ∈ 𝓞 K` satisfies `(M : 𝓞 K) ∣ α` (`M > 0`) and `∀ φ : K →+* ℂ, ‖φ α‖ = M`,
then `α = ± M * ζ_w ^ a` for some `a < w` (and `(α : K) / (M : K) = ± ζ_w ^ a`). -/
theorem kronecker_cyclotomic_eq_pm_zeta_pow
    (w : ℕ) [NeZero w] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {w} ℚ K]
    {α : 𝓞 K} {M : ℕ} (hM : 0 < M)
    (hdvd : (M : 𝓞 K) ∣ α)
    (hnorm : ∀ φ : K →+* ℂ, ‖φ (α : K)‖ = (M : ℝ)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ a : ℕ, a < w ∧
      α = (s : 𝓞 K) * (M : 𝓞 K) * (IsCyclotomicExtension.zeta_spec w ℚ K).toInteger ^ a ∧
      (α : K) / (M : K) = (s : K) * ((IsCyclotomicExtension.zeta_spec w ℚ K).toInteger : K) ^ a := by
  obtain ⟨β, hβ⟩ := hdvd
  obtain ⟨n, hn_pos, hrootK⟩ := kronecker_div_is_root_of_unity K hM ⟨β, hβ⟩ hnorm
  have hM_ne_K : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hdiv_eq : (α : K) / (M : K) = (β : K) := by
    have hcoe : (α : K) = (M : K) * (β : K) := by
      have := congrArg (fun x : 𝓞 K => (x : K)) hβ
      simpa [Subalgebra.coe_mul] using this
    rw [hcoe, mul_div_cancel_left₀ _ hM_ne_K]
  have hrootO : ∃ n : ℕ, 0 < n ∧ β ^ n = 1 := by
    refine ⟨n, hn_pos, ?_⟩
    apply RingOfIntegers.ext
    rw [hdiv_eq] at hrootK
    change (β : K) ^ n = 1
    exact hrootK
  obtain ⟨s, hs, a, ha_lt, hβ_eq⟩ := cyclotomic_rootOfUnity_eq_pm_zeta_pow w K hrootO
  refine ⟨s, hs, a, ha_lt, ?_, ?_⟩
  · rw [hβ, hβ_eq]
    ring
  · rw [hdiv_eq, hβ_eq]
    simp

/-- **Theorem 2C (Prime-Power Specialization `w = q ^ e` in `CyclotomicField (q ^ e) ℚ`):** -/
theorem kronecker_primePow_eq_pm_zeta_pow
    {q e : ℕ} (hq : Nat.Prime q) [NeZero (q ^ e)]
    {α : 𝓞 (CyclotomicField (q ^ e) ℚ)} {M : ℕ} (hM : 0 < M)
    (hdvd : (M : 𝓞 (CyclotomicField (q ^ e) ℚ)) ∣ α)
    (hnorm : ∀ φ : CyclotomicField (q ^ e) ℚ →+* ℂ,
      ‖φ (α : CyclotomicField (q ^ e) ℚ)‖ = (M : ℝ)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ a : ℕ, a < q ^ e ∧
      α = (s : 𝓞 (CyclotomicField (q ^ e) ℚ)) * (M : 𝓞 (CyclotomicField (q ^ e) ℚ)) *
        (IsCyclotomicExtension.zeta_spec (q ^ e) ℚ (CyclotomicField (q ^ e) ℚ)).toInteger ^ a ∧
      (α : CyclotomicField (q ^ e) ℚ) / (M : CyclotomicField (q ^ e) ℚ) =
        (s : CyclotomicField (q ^ e) ℚ) *
          ((IsCyclotomicExtension.zeta_spec (q ^ e) ℚ (CyclotomicField (q ^ e) ℚ)).toInteger :
            CyclotomicField (q ^ e) ℚ) ^ a := by
  have _ := hq
  exact kronecker_cyclotomic_eq_pm_zeta_pow (q ^ e) (CyclotomicField (q ^ e) ℚ) hM hdvd hnorm

/-- For `w = 2 ^ e` (`e ≥ 1`), `2 ^ e` is even, so every root of unity is strictly `+ ζ_{2^e}^a`. -/
theorem kronecker_twoPow_eq_zeta_pow
    {e : ℕ} (he : 1 ≤ e)
    {α : 𝓞 (CyclotomicField (2 ^ e) ℚ)} {M : ℕ} (hM : 0 < M)
    (hdvd : (M : 𝓞 (CyclotomicField (2 ^ e) ℚ)) ∣ α)
    (hnorm : ∀ φ : CyclotomicField (2 ^ e) ℚ →+* ℂ,
      ‖φ (α : CyclotomicField (2 ^ e) ℚ)‖ = (M : ℝ)) :
    ∃ a : ℕ, a < 2 ^ e ∧
      α = (M : 𝓞 (CyclotomicField (2 ^ e) ℚ)) *
        (IsCyclotomicExtension.zeta_spec (2 ^ e) ℚ (CyclotomicField (2 ^ e) ℚ)).toInteger ^ a := by
  obtain ⟨s, hs, a, ha_lt, hα, _⟩ :=
    kronecker_cyclotomic_eq_pm_zeta_pow (2 ^ e) (CyclotomicField (2 ^ e) ℚ) hM hdvd hnorm
  rcases hs with rfl | rfl
  · exact ⟨a, ha_lt, by simpa using hα⟩
  · let hζ := IsCyclotomicExtension.zeta_spec (2 ^ e) ℚ (CyclotomicField (2 ^ e) ℚ)
    let ζ₀ := hζ.toInteger
    have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
    have hhalf_sq : (ζ₀ ^ 2 ^ (e - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm _ 2, ← h2e]
      apply Subtype.ext
      rw [Subalgebra.coe_pow, Subalgebra.coe_one, IsPrimitiveRoot.coe_toInteger]
      exact hζ.pow_eq_one
    have hhalf_ne_one : ζ₀ ^ 2 ^ (e - 1) ≠ 1 := by
      intro h1
      have h1K : IsCyclotomicExtension.zeta (2 ^ e) ℚ (CyclotomicField (2 ^ e) ℚ) ^ 2 ^ (e - 1) = 1 := by
        have := congrArg (fun x : 𝓞 (CyclotomicField (2 ^ e) ℚ) => (x : CyclotomicField (2 ^ e) ℚ)) h1
        simpa [ζ₀, Subalgebra.coe_pow, Subalgebra.coe_one, IsPrimitiveRoot.coe_toInteger] using this
      have hdvd2 := (hζ.pow_eq_one_iff_dvd _).mp h1K
      have hpos : 0 < 2 ^ (e - 1) := pow_pos (by decide) _
      have hlt : 2 ^ (e - 1) < 2 ^ e := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd2) (not_le_of_gt hlt)
    have hneg1 : (-1 : 𝓞 (CyclotomicField (2 ^ e) ℚ)) = ζ₀ ^ 2 ^ (e - 1) :=
      ((sq_eq_one_iff.mp hhalf_sq).resolve_left hhalf_ne_one).symm
    refine ⟨(a + 2 ^ (e - 1)) % 2 ^ e, Nat.mod_lt _ (pow_pos (by decide) e), ?_⟩
    have hpow_mod : ζ₀ ^ ((a + 2 ^ (e - 1)) % 2 ^ e) = ζ₀ ^ (a + 2 ^ (e - 1)) := by
      have hmod := Nat.div_add_mod (a + 2 ^ (e - 1)) (2 ^ e)
      conv_rhs => rw [← hmod, pow_add, pow_mul]
      have hζw : ζ₀ ^ (2 ^ e) = 1 := by
        apply Subtype.ext
        rw [Subalgebra.coe_pow, Subalgebra.coe_one, IsPrimitiveRoot.coe_toInteger]
        exact hζ.pow_eq_one
      rw [hζw, one_pow, one_mul]
    rw [hpow_mod, pow_add, ← hneg1, hα]
    simp only [Int.cast_neg, Int.cast_one]
    ring

end Kronecker

/-! ## Section 4: Prime-Power Cyclotomic `ℤ`-Basis Divisibility Lemma & Combined Bridge -/

section PrimePowerZBasis

/-- For a prime power `q ^ e` (`q` prime, `e ≥ 1`), the `q`-th cyclotomic relation holds:
`∑_{j=0}^{q-1} ζ_{q^e}^{j * q^{e-1}} = 0` in `𝓞 K`. -/
theorem primePow_cyclotomic_sum_eq_zero
    {q e : ℕ} (hq : Nat.Prime q) (he : 1 ≤ e) [NeZero (q ^ e)]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {q ^ e} ℚ K] :
    ∑ j ∈ Finset.range q,
      (IsCyclotomicExtension.zeta_spec (q ^ e) ℚ K).toInteger ^ (j * q ^ (e - 1)) = 0 := by
  let hζ := IsCyclotomicExtension.zeta_spec (q ^ e) ℚ K
  let ζ₀ : 𝓞 K := hζ.toInteger
  let ξ : 𝓞 K := ζ₀ ^ (q ^ (e - 1))
  have hmul : q ^ (e - 1) * q = q ^ e := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  have hξ_pow : ξ ^ q = 1 := by
    dsimp [ξ]
    rw [← pow_mul, hmul]
    apply Subtype.ext
    rw [Subalgebra.coe_pow, Subalgebra.coe_one, IsPrimitiveRoot.coe_toInteger]
    exact hζ.pow_eq_one
  have hξ_ne_one : ξ ≠ 1 := by
    intro h1
    have h1K : IsCyclotomicExtension.zeta (q ^ e) ℚ K ^ (q ^ (e - 1)) = 1 := by
      have := congrArg (fun x : 𝓞 K => (x : K)) h1
      simpa [ξ, ζ₀, Subalgebra.coe_pow, Subalgebra.coe_one, IsPrimitiveRoot.coe_toInteger] using this
    have hdvd : q ^ e ∣ q ^ (e - 1) := (hζ.pow_eq_one_iff_dvd _).mp h1K
    have hpos : 0 < q ^ (e - 1) := pow_pos hq.pos _
    have hlt : q ^ (e - 1) < q ^ e := Nat.pow_lt_pow_right hq.one_lt (by omega)
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hlt)
  have hgeom : (∑ j ∈ Finset.range q, ξ ^ j) * (ξ - 1) = 0 := by
    rw [geom_sum_mul, hξ_pow, sub_self]
  have hsum : ∑ j ∈ Finset.range q, ξ ^ j = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hξ_ne_one)
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro j _
  dsimp [ξ]
  rw [← pow_mul, mul_comm]

/-- Exact reduction of any `ℤ`-linear combination `∑_{t=0}^{q^e - 1} c_t ζ_{q^e}^t` to the
integral power basis `{1, ζ, ..., ζ^{φ(q^e) - 1}}` (where `φ(q^e) = (q - 1) * q^{e-1}`). -/
theorem primePow_cyclotomic_reduce_sum
    {q e : ℕ} (hq : Nat.Prime q) (he : 1 ≤ e) [NeZero (q ^ e)]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {q ^ e} ℚ K]
    (c : ℕ → ℤ) :
    let ζ₀ := (IsCyclotomicExtension.zeta_spec (q ^ e) ℚ K).toInteger
    let m := q ^ (e - 1)
    ∑ t ∈ Finset.range (q ^ e), (c t : 𝓞 K) * ζ₀ ^ t =
      ∑ t ∈ Finset.range ((q - 1) * m),
        ((c t - c (t % m + (q - 1) * m) : ℤ) : 𝓞 K) * ζ₀ ^ t := by
  intro ζ₀ m
  have hq1 : 1 ≤ q := hq.one_le
  have hm_pos : 0 < m := pow_pos hq.pos _
  have hqe : q ^ e = (q - 1) * m + m := by
    have h1 : (q - 1) * m + m = q * m := by
      calc (q - 1) * m + m = (q - 1) * m + 1 * m := by rw [one_mul]
        _ = (q - 1 + 1) * m := by rw [← add_mul]
        _ = q * m := by rw [Nat.sub_add_cancel hq1]
    rw [h1, mul_comm, ← pow_succ, Nat.sub_add_cancel he]
  have hζ_top : ζ₀ ^ ((q - 1) * m) = - ∑ j ∈ Finset.range (q - 1), ζ₀ ^ (j * m) := by
    have hsum0 := primePow_cyclotomic_sum_eq_zero hq he K
    have hsplit : ∑ j ∈ Finset.range q, ζ₀ ^ (j * m) =
        (∑ j ∈ Finset.range (q - 1), ζ₀ ^ (j * m)) + ζ₀ ^ ((q - 1) * m) := by
      conv_lhs => rw [← Nat.sub_add_cancel hq1, Finset.sum_range_succ]
    rw [hsplit] at hsum0
    exact eq_neg_of_add_eq_zero_right hsum0
  rw [hqe, Finset.sum_range_add]
  have htail :
      ∑ u ∈ Finset.range m, (c ((q - 1) * m + u) : 𝓞 K) * ζ₀ ^ ((q - 1) * m + u) =
        - ∑ t ∈ Finset.range ((q - 1) * m), (c (t % m + (q - 1) * m) : 𝓞 K) * ζ₀ ^ t := by
    have h1 :
        ∑ u ∈ Finset.range m, (c ((q - 1) * m + u) : 𝓞 K) * ζ₀ ^ ((q - 1) * m + u) =
          - ∑ u ∈ Finset.range m, ∑ j ∈ Finset.range (q - 1),
              (c (u + (q - 1) * m) : 𝓞 K) * ζ₀ ^ (u + j * m) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [pow_add, hζ_top, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum,
        add_comm ((q - 1) * m) u]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    rw [h1]
    congr 1
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => p.1 + p.2 * m) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      have hle : p.2 + 1 ≤ q - 1 := hp.2
      calc p.1 + p.2 * m < m + p.2 * m := Nat.add_lt_add_right hp.1 _
        _ = (p.2 + 1) * m := by ring
        _ ≤ (q - 1) * m := Nat.mul_le_mul_right m hle
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      have hmod1 : (p₁.1 + p₁.2 * m) % m = p₁.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1]
      have hmod2 : (p₂.1 + p₂.2 * m) % m = p₂.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.1]
      have hdiv1 : (p₁.1 + p₁.2 * m) / m = p₁.2 := by
        rw [Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hp₁.1, zero_add]
      have hdiv2 : (p₂.1 + p₂.2 * m) / m = p₂.2 := by
        rw [Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hp₂.1, zero_add]
      ext
      · rw [← hmod1, heq, hmod2]
      · rw [← hdiv1, heq, hdiv2]
    · intro t ht
      rw [Finset.mem_range] at ht
      refine ⟨(t % m, t / m), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.mod_lt t hm_pos, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      · rw [mul_comm, Nat.mod_add_div]
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      have hmod : (p.1 + p.2 * m) % m = p.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.1]
      rw [hmod]
  rw [htail, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  push_cast
  ring

/-- **Theorem 3 (Cyclotomic `ℤ`-Basis Divisibility Lemma for Prime Powers `w = q ^ e`):**
If `∑_{t=0}^{q^e - 1} c_t ζ_{q^e}^t ∈ M • ℤ[ζ_{q^e}]` (i.e. `(M : 𝓞 K) ∣ ∑ c_t ζ_{q^e}^t`)
with `c : ℕ → ℤ`, then for every residue `u < q ^ (e - 1)` and `a, b < q`,
`(M : ℤ) ∣ (c (u + a * q ^ (e - 1)) - c (u + b * q ^ (e - 1)))`. -/
theorem cyclotomic_primePow_zbasis_dvd
    {q e : ℕ} (hq : Nat.Prime q) (he : 1 ≤ e) [NeZero (q ^ e)]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {q ^ e} ℚ K]
    (c : ℕ → ℤ) (M : ℤ)
    (hdvd : (M : 𝓞 K) ∣
      ∑ t ∈ Finset.range (q ^ e),
        (c t : 𝓞 K) * (IsCyclotomicExtension.zeta_spec (q ^ e) ℚ K).toInteger ^ t) :
    ∀ u : ℕ, u < q ^ (e - 1) → ∀ a b : ℕ, a < q → b < q →
      M ∣ (c (u + a * q ^ (e - 1)) - c (u + b * q ^ (e - 1))) := by
  let hζ := IsCyclotomicExtension.zeta_spec (q ^ e) ℚ K
  let ζ₀ : 𝓞 K := hζ.toInteger
  let m : ℕ := q ^ (e - 1)
  let pb : PowerBasis ℤ (𝓞 K) := hζ.integralPowerBasis
  have hdim : pb.dim = (q - 1) * m := by
    rw [IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime_pow hq (by omega : 0 < e)]
    dsimp [m]
    ring
  obtain ⟨β, hβ⟩ := hdvd
  rw [primePow_cyclotomic_reduce_sum hq he K c] at hβ
  have hrepr_step : ∀ i : Fin pb.dim,
      c i.val - c (i.val % m + (q - 1) * m) = M * pb.basis.repr β i := by
    intro i
    have hLHS :
        pb.basis.repr
          (∑ t ∈ Finset.range ((q - 1) * m),
            ((c t - c (t % m + (q - 1) * m) : ℤ) : 𝓞 K) * ζ₀ ^ t) i =
          c i.val - c (i.val % m + (q - 1) * m) := by
      have hsum_fin :
          ∑ t ∈ Finset.range ((q - 1) * m),
            ((c t - c (t % m + (q - 1) * m) : ℤ) : 𝓞 K) * ζ₀ ^ t =
            ∑ j : Fin pb.dim,
              (c j.val - c (j.val % m + (q - 1) * m)) • pb.basis j := by
        rw [← hdim, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j _
        rw [zsmul_eq_mul, pb.basis_eq_pow, IsPrimitiveRoot.integralPowerBasis_gen]
      rw [hsum_fin, map_sum, Finsupp.finsetSum_apply]
      simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hRHS : pb.basis.repr ((M : 𝓞 K) * β) i = M * pb.basis.repr β i := by
      rw [← zsmul_eq_mul, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← hLHS, hβ, hRHS]
  have hdvd_top : ∀ u : ℕ, u < m → ∀ j : ℕ, j < q →
      M ∣ (c (u + j * m) - c (u + (q - 1) * m)) := by
    intro u hu j hj
    by_cases hjtop : j = q - 1
    · subst hjtop; simp
    · have hjlt : j < q - 1 := by omega
      have hidx_lt : u + j * m < pb.dim := by
        rw [hdim]
        have hle : j + 1 ≤ q - 1 := hjlt
        calc u + j * m < m + j * m := Nat.add_lt_add_right hu _
          _ = (j + 1) * m := by ring
          _ ≤ (q - 1) * m := Nat.mul_le_mul_right m hle
      have hmod : (u + j * m) % m = u := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
      have hcoord := hrepr_step ⟨u + j * m, hidx_lt⟩
      simp only [hmod] at hcoord
      exact ⟨pb.basis.repr β ⟨u + j * m, hidx_lt⟩, hcoord⟩
  intro u hu a b ha hb
  have ha' := hdvd_top u hu a ha
  have hb' := hdvd_top u hu b hb
  have hdiff :
      c (u + a * m) - c (u + b * m) =
        (c (u + a * m) - c (u + (q - 1) * m)) - (c (u + b * m) - c (u + (q - 1) * m)) := by
    ring
  rw [hdiff]
  exact dvd_sub ha' hb'

/-- Equivalent `Ideal.span` / `M • ℤ[ζ_{q^e}]` phrasing of Theorem 3 in `CyclotomicField (q ^ e) ℚ`. -/
theorem cyclotomicField_primePow_zbasis_dvd_of_mem_span
    {q e : ℕ} (hq : Nat.Prime q) (he : 1 ≤ e) [NeZero (q ^ e)]
    (c : ℕ → ℤ) (M : ℤ)
    (hmem :
      (∑ t ∈ Finset.range (q ^ e),
        (c t : 𝓞 (CyclotomicField (q ^ e) ℚ)) *
          (IsCyclotomicExtension.zeta_spec (q ^ e) ℚ (CyclotomicField (q ^ e) ℚ)).toInteger ^ t) ∈
        Ideal.span {(M : 𝓞 (CyclotomicField (q ^ e) ℚ))}) :
    ∀ u : ℕ, u < q ^ (e - 1) → ∀ a b : ℕ, a < q → b < q →
      M ∣ (c (u + a * q ^ (e - 1)) - c (u + b * q ^ (e - 1))) := by
  rw [Ideal.mem_span_singleton] at hmem
  exact cyclotomic_primePow_zbasis_dvd hq he (CyclotomicField (q ^ e) ℚ) c M hmem

/-- **Combined End-to-End Cyclotomic Bridge (Theorems 1 + 2 + 3):**
In `K = CyclotomicField (q ^ e) ℚ` (`q` prime, `e ≥ 1`), if an algebraic integer
`α = ∑_{t=0}^{q^e - 1} c_t ζ_{q^e}^t` has constant complex modulus `M > 0` across all
embeddings `φ : K →+* ℂ`, and every prime factor `p ∣ M` is self-conjugate mod `q ^ e`, then:
  (1) `(M : 𝓞 K) ∣ α`,
  (2) `α = ± M * ζ_{q^e}^a` for some `a < q ^ e`, and
  (3) `∀ u < q^{e-1}, ∀ a b < q, (M : ℤ) ∣ (c (u + a * q^{e-1}) - c (u + b * q^{e-1}))`. -/
theorem sds_cyclotomic_primePow_bridge
    {q e M : ℕ} (hq : Nat.Prime q) (he : 1 ≤ e) [NeZero (q ^ e)] (hM : 0 < M)
    (hself : ∀ p : ℕ, Nat.Prime p → p ∣ M → IsSelfConjugateMod p (q ^ e))
    (c : ℕ → ℤ)
    (hnorm :
      let K := CyclotomicField (q ^ e) ℚ
      let α : 𝓞 K := ∑ t ∈ Finset.range (q ^ e),
        (c t : 𝓞 K) * (IsCyclotomicExtension.zeta_spec (q ^ e) ℚ K).toInteger ^ t
      ∀ φ : K →+* ℂ, ‖φ (α : K)‖ = (M : ℝ)) :
    let K := CyclotomicField (q ^ e) ℚ
    let ζ₀ := (IsCyclotomicExtension.zeta_spec (q ^ e) ℚ K).toInteger
    let α : 𝓞 K := ∑ t ∈ Finset.range (q ^ e), (c t : 𝓞 K) * ζ₀ ^ t
    (M : 𝓞 K) ∣ α ∧
    (∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ a : ℕ, a < q ^ e ∧ α = (s : 𝓞 K) * (M : 𝓞 K) * ζ₀ ^ a) ∧
    (∀ u : ℕ, u < q ^ (e - 1) → ∀ a b : ℕ, a < q → b < q →
      (M : ℤ) ∣ (c (u + a * q ^ (e - 1)) - c (u + b * q ^ (e - 1)))) := by
  intro K ζ₀ α
  have hmul : α * cycloConj (q ^ e) K α = (M : 𝓞 K) ^ 2 :=
    mul_cycloConj_eq_nat_sq_of_norm_eq (q ^ e) K α M hnorm
  have hdvd : (M : 𝓞 K) ∣ α :=
    selfConjugate_nat_dvd_of_dvd_mul_conj hM hself K (by rw [hmul])
  obtain ⟨s, hs, a, ha_lt, hα_eq, _⟩ :=
    kronecker_cyclotomic_eq_pm_zeta_pow (q ^ e) K hM hdvd hnorm
  have hdvd_int : ((M : ℤ) : 𝓞 K) ∣ α := by simpa using hdvd
  have hbasis := cyclotomic_primePow_zbasis_dvd hq he K c (M : ℤ) hdvd_int
  exact ⟨hdvd, ⟨s, hs, a, ha_lt, hα_eq⟩, hbasis⟩

end PrimePowerZBasis

/-! ## Section 5: Broken-Model Negative Controls (`neg_ctrl_*`) -/

section NegativeControls

/-- **Negative Control 1:** Non-self-conjugate prime `p = 5` in `𝓞 (CyclotomicField 4 ℚ) ≅ ℤ[i]`.
Because `5 ≡ 1 (mod 4)`, `5` is NOT self-conjugate mod `4`. Taking `α = (2 + i)^2 = 3 + 4i`,
we have `α * conj(α) = 25 = 5^2`, so `5^2 ∣ α * conj(α)`, YET `¬ (5 ∣ α)` in `𝓞 (CyclotomicField 4 ℚ)`. -/
theorem neg_ctrl_non_selfConjugate_prime_5_in_Z_i :
    let i : 𝓞 (CyclotomicField 4 ℚ) :=
      (IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)).toInteger
    let α : 𝓞 (CyclotomicField 4 ℚ) := 3 + 4 * i
    (¬ IsSelfConjugateMod 5 4) ∧
    ((5 : 𝓞 (CyclotomicField 4 ℚ)) ^ (2 * 1) ∣ α * cycloConj 4 (CyclotomicField 4 ℚ) α) ∧
    ¬ ((5 : 𝓞 (CyclotomicField 4 ℚ)) ∣ α) := by
  intro i α
  let hζ := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hi4 : i ^ 4 = 1 := by
    apply Subtype.ext
    rw [Subalgebra.coe_pow, Subalgebra.coe_one, IsPrimitiveRoot.coe_toInteger]
    exact hζ.pow_eq_one
  have hi2_ne : i ^ 2 ≠ 1 := by
    intro h1
    have h1K : IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ) ^ 2 = 1 := by
      have := congrArg (fun x : 𝓞 (CyclotomicField 4 ℚ) => (x : CyclotomicField 4 ℚ)) h1
      simpa [i, Subalgebra.coe_pow, Subalgebra.coe_one, IsPrimitiveRoot.coe_toInteger] using this
    have hdvd := (hζ.pow_eq_one_iff_dvd 2).mp h1K
    omega
  have hi2 : i ^ 2 = -1 := by
    have hsq : (i ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hi4
    exact (sq_eq_one_iff.mp hsq).resolve_left hi2_ne
  have hconj_i : cycloConj 4 (CyclotomicField 4 ℚ) i = -i := by
    have hmul : cycloConj 4 (CyclotomicField 4 ℚ) i * i = 1 :=
      cycloConj_zeta_mul 4 (CyclotomicField 4 ℚ) hζ
    have hne : i ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide)] at hi4; exact zero_ne_one hi4
    apply mul_right_cancel₀ hne
    rw [hmul, neg_mul, ← sq, hi2, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · -- `5` is NOT self-conjugate mod `4`.
    rintro ⟨a, u, j, hw, hzmod⟩
    have ha0 : a = 0 := by
      by_contra ha
      have h5 : 5 ∣ 4 := by
        rw [hw]
        exact dvd_mul_of_dvd_left (dvd_pow_self 5 ha) u
      omega
    subst ha0
    simp only [pow_zero, one_mul] at hw
    subst hw
    have h5mod : ((5 : ℕ) : ZMod 4) = 1 := by decide
    rw [h5mod, one_pow] at hzmod
    exact absurd hzmod (by decide)
  · -- `α * conj(α) = (3 + 4i)(3 - 4i) = 9 - 16 i^2 = 25 = 5^2`.
    have hconj_α : cycloConj 4 (CyclotomicField 4 ℚ) α = 3 - 4 * i := by
      dsimp [α]
      rw [map_add, map_mul, map_ofNat, map_ofNat, hconj_i]
      ring
    have hprod : α * cycloConj 4 (CyclotomicField 4 ℚ) α =
        (5 : 𝓞 (CyclotomicField 4 ℚ)) ^ (2 * 1) := by
      rw [hconj_α]
      dsimp [α]
      calc (3 + 4 * i) * (3 - 4 * i) = 9 - 16 * i ^ 2 := by ring
        _ = 9 - 16 * (-1) := by rw [hi2]
        _ = (5 : 𝓞 (CyclotomicField 4 ℚ)) ^ (2 * 1) := by norm_num
    rw [hprod]
  · -- `¬ (5 ∣ 3 + 4i)` in `𝓞 (CyclotomicField 4 ℚ)` via the `ℤ`-basis `{1, i}`.
    rintro ⟨β, hβ⟩
    let pb : PowerBasis ℤ (𝓞 (CyclotomicField 4 ℚ)) := hζ.integralPowerBasis
    have hdim : pb.dim = 2 := by
      rw [IsPrimitiveRoot.integralPowerBasis_dim]
      decide
    let idx0 : Fin pb.dim := ⟨0, by omega⟩
    let idx1 : Fin pb.dim := ⟨1, by omega⟩
    have hne01 : idx0 ≠ idx1 := by
      intro h
      have := congrArg Fin.val h
      norm_num [idx0, idx1] at this
    have hα_basis : α = (3 : ℤ) • pb.basis idx0 + (4 : ℤ) • pb.basis idx1 := by
      dsimp [α, idx0, idx1]
      rw [pb.basis_eq_pow, pb.basis_eq_pow, IsPrimitiveRoot.integralPowerBasis_gen]
      simp [i]
    have hcoord0 : pb.basis.repr α idx0 = 3 := by
      rw [hα_basis, map_add, map_zsmul, map_zsmul, Finsupp.add_apply,
        Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, Module.Basis.repr_self, Module.Basis.repr_self,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne01]
      ring
    have hRHS : pb.basis.repr ((5 : 𝓞 (CyclotomicField 4 ℚ)) * β) idx0 =
        5 * pb.basis.repr β idx0 := by
      have h5 : (5 : 𝓞 (CyclotomicField 4 ℚ)) * β = (5 : ℤ) • β := by simp
      rw [h5, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hβ, hRHS] at hcoord0
    omega

/-- **Negative Control 2:** Non-unit norm fails Kronecker (`‖2‖ = 2 ≠ 1` and `∀ n > 0, 2^n ≠ 1`). -/
theorem neg_ctrl_non_unit_norm_fails_kronecker :
    ‖(2 : ℂ)‖ ≠ 1 ∧ ∀ n : ℕ, 0 < n → (2 : ℂ) ^ n ≠ 1 := by
  refine ⟨by norm_num, fun n hn h => ?_⟩
  have hnorm : (2 : ℝ) ^ n = 1 := by
    have := congrArg norm h
    simpa [norm_pow] using this
  have hgt : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.ne_of_gt hn)
  linarith

/-- **Negative Control 3:** Dropping integrality (`M ∣ α`) breaks Kronecker even when EVERY
complex embedding has modulus `1`: `x = (3 + 4i) / 5 ∈ CyclotomicField 4 ℚ` has `‖φ x‖ = 1`
for all `φ : K →+* ℂ`, yet is NOT a root of unity! -/
theorem neg_ctrl_non_integral_norm_one_fails_kronecker :
    let i : 𝓞 (CyclotomicField 4 ℚ) :=
      (IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)).toInteger
    let x : CyclotomicField 4 ℚ := ((3 + 4 * i : 𝓞 (CyclotomicField 4 ℚ)) : CyclotomicField 4 ℚ) / (5 : CyclotomicField 4 ℚ)
    (∀ φ : CyclotomicField 4 ℚ →+* ℂ, ‖φ x‖ = 1) ∧ ¬ ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  intro i x
  let hζ := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hctrl1 := neg_ctrl_non_selfConjugate_prime_5_in_Z_i
  have hi4 : i ^ 4 = 1 := by
    apply Subtype.ext
    rw [Subalgebra.coe_pow, Subalgebra.coe_one, IsPrimitiveRoot.coe_toInteger]
    exact hζ.pow_eq_one
  have hi2_ne : i ^ 2 ≠ 1 := by
    intro h1
    have h1K : IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ) ^ 2 = 1 := by
      have := congrArg (fun z : 𝓞 (CyclotomicField 4 ℚ) => (z : CyclotomicField 4 ℚ)) h1
      simpa [i, Subalgebra.coe_pow, Subalgebra.coe_one, IsPrimitiveRoot.coe_toInteger] using this
    have hdvd := (hζ.pow_eq_one_iff_dvd 2).mp h1K
    omega
  have hi2 : i ^ 2 = -1 := by
    have hsq : (i ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hi4
    exact (sq_eq_one_iff.mp hsq).resolve_left hi2_ne
  have hconj_i : cycloConj 4 (CyclotomicField 4 ℚ) i = -i := by
    have hmul : cycloConj 4 (CyclotomicField 4 ℚ) i * i = 1 :=
      cycloConj_zeta_mul 4 (CyclotomicField 4 ℚ) hζ
    have hne : i ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide)] at hi4; exact zero_ne_one hi4
    apply mul_right_cancel₀ hne
    rw [hmul, neg_mul, ← sq, hi2, neg_neg]
  have hα_prod : (3 + 4 * i : 𝓞 (CyclotomicField 4 ℚ)) *
      cycloConj 4 (CyclotomicField 4 ℚ) (3 + 4 * i) = 25 := by
    have hconj_α : cycloConj 4 (CyclotomicField 4 ℚ) (3 + 4 * i) = 3 - 4 * i := by
      rw [map_add, map_mul, map_ofNat, map_ofNat, hconj_i]; ring
    rw [hconj_α]
    calc (3 + 4 * i) * (3 - 4 * i) = 9 - 16 * i ^ 2 := by ring
      _ = 9 - 16 * (-1) := by rw [hi2]
      _ = 25 := by norm_num
  refine ⟨?_, ?_⟩
  · intro φ
    have hsq : ‖φ ((3 + 4 * i : 𝓞 (CyclotomicField 4 ℚ)) : CyclotomicField 4 ℚ)‖ ^ 2 = 25 := by
      have h1 := congrArg (fun z : 𝓞 (CyclotomicField 4 ℚ) => φ (z : CyclotomicField 4 ℚ)) hα_prod
      simp only [map_mul, coe_cycloConj,
        complexEmbedding_cycloConjField 4 (CyclotomicField 4 ℚ) φ, map_ofNat] at h1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
      exact_mod_cast h1
    have hnorm5 : ‖φ ((3 + 4 * i : 𝓞 (CyclotomicField 4 ℚ)) : CyclotomicField 4 ℚ)‖ = 5 := by
      have hnn : 0 ≤ ‖φ ((3 + 4 * i : 𝓞 (CyclotomicField 4 ℚ)) : CyclotomicField 4 ℚ)‖ := norm_nonneg _
      nlinarith
    dsimp [x]
    rw [map_div₀, map_ofNat, norm_div, hnorm5]
    norm_num
  · rintro ⟨n, hn_pos, hxn⟩
    have hint : IsIntegral ℤ x := by
      refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hn_pos), ?_⟩
      simp [hxn]
    let β : 𝓞 (CyclotomicField 4 ℚ) := ⟨x, hint⟩
    have hdvd5 : (5 : 𝓞 (CyclotomicField 4 ℚ)) ∣ (3 + 4 * i) := by
      refine ⟨β, ?_⟩
      apply Subtype.ext
      change ((3 + 4 * i : 𝓞 (CyclotomicField 4 ℚ)) : CyclotomicField 4 ℚ) =
        (5 : CyclotomicField 4 ℚ) * x
      dsimp [x]
      have h5 : (5 : CyclotomicField 4 ℚ) ≠ 0 := by norm_num
      exact (mul_div_cancel₀ _ h5).symm
    exact hctrl1.2.2 hdvd5

/-- **Negative Control 4:** Composite conductor `w = 6 = 2 * 3` breaks the prime-power
`ℤ`-basis congruence: `1 - ζ_6 + ζ_6^2 = 0 ∈ (5 : 𝓞 (CyclotomicField 6 ℚ)) • ⊤`, yet
`5 ∤ (c 0 - c 3)` and `5 ∤ (c 0 - c 4)`. -/
theorem neg_ctrl_composite_w6_fails_primePow_congruence :
    let ζ₆ : 𝓞 (CyclotomicField 6 ℚ) :=
      (IsCyclotomicExtension.zeta_spec 6 ℚ (CyclotomicField 6 ℚ)).toInteger
    let c : ℕ → ℤ := fun t => if t = 0 then 1 else if t = 1 then -1 else if t = 2 then 1 else 0
    ((5 : 𝓞 (CyclotomicField 6 ℚ)) ∣ ∑ t ∈ Finset.range 6, (c t : 𝓞 (CyclotomicField 6 ℚ)) * ζ₆ ^ t) ∧
    ¬ ((5 : ℤ) ∣ (c 0 - c 3)) ∧
    ¬ ((5 : ℤ) ∣ (c 0 - c 4)) := by
  intro ζ₆ c
  let hζ := IsCyclotomicExtension.zeta_spec 6 ℚ (CyclotomicField 6 ℚ)
  have hζ6 : ζ₆ ^ 6 = 1 := by
    apply Subtype.ext
    rw [Subalgebra.coe_pow, Subalgebra.coe_one, IsPrimitiveRoot.coe_toInteger]
    exact hζ.pow_eq_one
  have hζ3_ne : ζ₆ ^ 3 ≠ 1 := by
    intro h1
    have h1K : IsCyclotomicExtension.zeta 6 ℚ (CyclotomicField 6 ℚ) ^ 3 = 1 := by
      have := congrArg (fun z : 𝓞 (CyclotomicField 6 ℚ) => (z : CyclotomicField 6 ℚ)) h1
      simpa [ζ₆, Subalgebra.coe_pow, Subalgebra.coe_one, IsPrimitiveRoot.coe_toInteger] using this
    have hdvd := (hζ.pow_eq_one_iff_dvd 3).mp h1K
    omega
  have hζ3 : ζ₆ ^ 3 = -1 := by
    have hsq : (ζ₆ ^ 3) ^ 2 = 1 := by rw [← pow_mul]; exact hζ6
    exact (sq_eq_one_iff.mp hsq).resolve_left hζ3_ne
  have hζ1_ne : ζ₆ + 1 ≠ 0 := by
    intro h0
    have hneg : ζ₆ = -1 := eq_neg_of_add_eq_zero_left h0
    have h2 : ζ₆ ^ 2 = 1 := by rw [hneg]; ring
    have h2K : IsCyclotomicExtension.zeta 6 ℚ (CyclotomicField 6 ℚ) ^ 2 = 1 := by
      have := congrArg (fun z : 𝓞 (CyclotomicField 6 ℚ) => (z : CyclotomicField 6 ℚ)) h2
      simpa [ζ₆, Subalgebra.coe_pow, Subalgebra.coe_one, IsPrimitiveRoot.coe_toInteger] using this
    have hdvd := (hζ.pow_eq_one_iff_dvd 2).mp h2K
    omega
  have hcyclo6 : 1 - ζ₆ + ζ₆ ^ 2 = 0 := by
    have hfac : (ζ₆ + 1) * (1 - ζ₆ + ζ₆ ^ 2) = 0 := by
      calc (ζ₆ + 1) * (1 - ζ₆ + ζ₆ ^ 2) = ζ₆ ^ 3 + 1 := by ring
        _ = -1 + 1 := by rw [hζ3]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hfac).resolve_left hζ1_ne
  have hsum : ∑ t ∈ Finset.range 6, (c t : 𝓞 (CyclotomicField 6 ℚ)) * ζ₆ ^ t = 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]
    norm_num
    linear_combination hcyclo6
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum]; exact dvd_zero _
  · dsimp [c]; decide
  · dsimp [c]; decide

end NegativeControls

end SdsCyclotomicBridge

/-! ## Section 6: Axiom Audit (must be strictly within `[propext, Classical.choice, Quot.sound]`) -/

#print axioms SdsCyclotomicBridge.complexEmbedding_cycloConjField
#print axioms SdsCyclotomicBridge.cycloConjField_eq_cmField_complexConj
#print axioms SdsCyclotomicBridge.mul_cycloConj_eq_nat_sq_of_norm_eq
#print axioms SdsCyclotomicBridge.dedekind_dvd_of_dvd_mul_aut
#print axioms SdsCyclotomicBridge.dedekind_pow_dvd_of_dvd_mul_aut
#print axioms SdsCyclotomicBridge.cycloConj_fixes_prime_of_dvd_pow_add_one
#print axioms SdsCyclotomicBridge.selfConjugate_primePow_dvd_of_dvd_mul_conj
#print axioms SdsCyclotomicBridge.totallyRamified_primePow_dvd_of_dvd_mul_conj
#print axioms SdsCyclotomicBridge.selfConjugate_nat_dvd_of_dvd_mul_conj
#print axioms SdsCyclotomicBridge.cyclotomicField_selfConjugate_primePow_dvd
#print axioms SdsCyclotomicBridge.kronecker_div_is_root_of_unity
#print axioms SdsCyclotomicBridge.cyclotomic_rootOfUnity_eq_pm_zeta_pow
#print axioms SdsCyclotomicBridge.kronecker_cyclotomic_eq_pm_zeta_pow
#print axioms SdsCyclotomicBridge.kronecker_primePow_eq_pm_zeta_pow
#print axioms SdsCyclotomicBridge.kronecker_twoPow_eq_zeta_pow
#print axioms SdsCyclotomicBridge.primePow_cyclotomic_sum_eq_zero
#print axioms SdsCyclotomicBridge.cyclotomic_primePow_zbasis_dvd
#print axioms SdsCyclotomicBridge.cyclotomicField_primePow_zbasis_dvd_of_mem_span
#print axioms SdsCyclotomicBridge.sds_cyclotomic_primePow_bridge
#print axioms SdsCyclotomicBridge.neg_ctrl_non_selfConjugate_prime_5_in_Z_i
#print axioms SdsCyclotomicBridge.neg_ctrl_non_unit_norm_fails_kronecker
#print axioms SdsCyclotomicBridge.neg_ctrl_non_integral_norm_one_fails_kronecker
#print axioms SdsCyclotomicBridge.neg_ctrl_composite_w6_fails_primePow_congruence
