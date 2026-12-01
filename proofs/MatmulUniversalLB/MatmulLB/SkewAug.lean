import MatmulLB.StrongNorm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Basic

/-! # MatmulLB.SkewAug: Alternating Skew-Augmentation Lemmas (Lemmas 11 & 13)

Characteristic-free linear algebra for the skew augmentation `h` of a multilinear sum map
`ℓ(u_1, ..., u_d) = ∑ i, F_i(u_i)`:
- `AltMat K d V`: alternating `d × d` matrices over `V` (`c i i = 0`, `c j i = -c i j`), valid in
  every characteristic including characteristic 2.
- `skewAug F : AltMat K d V →ₗ[K] (Fin d → W)` defined by `(skewAug F c) i = ∑ j, F j (c i j)`.
- **Lemma 11 (`two_mul_finrank_skewAug_ge`)**:
  `2 * finrank K (range (skewAug F)) ≥ (d - 1) * finrank K (range (sumMap F))`.
- **Lemma 13 (`two_mul_finrank_skewAug_ge_max`)**:
  For `d ≥ 2` and any nonzero `γ : Fin d → K`, setting `Fγ = ∑ j, γ j • F j`,
  `2 * finrank K (range (skewAug F)) ≥ d * finrank K (range Fγ) + (d - 2) * finrank K (range (sumMap F))`.
-/

namespace MatmulLB

open Finset Module Matrix

/-- The submodule of alternating `d × d` matrices with entries in `V`:
`c i i = 0` and `c j i = -c i j` for all `i, j : Fin d`. -/
def AltMat (K : Type*) [Field K] (d : ℕ) (V : Type*) [AddCommGroup V] [Module K V] :
    Submodule K (Fin d → Fin d → V) where
  carrier := {c | (∀ i : Fin d, c i i = 0) ∧ (∀ i j : Fin d, c j i = -c i j)}
  add_mem' := fun {a b} ha hb => ⟨fun i => by simp [ha.1 i, hb.1 i],
    fun i j => by simp [ha.2 i j, hb.2 i j, add_comm]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ _ => by simp⟩
  smul_mem' := fun s {a} ha => ⟨fun i => by simp [ha.1 i],
    fun i j => by simp [ha.2 i j]⟩

/-- The sum map `ℓ : (Fin d → V) →ₗ[K] W` associated to `F : Fin d → (V →ₗ[K] W)`:
`sumMap F u = ∑ j : Fin d, F j (u j)`. -/
def sumMap {K : Type*} [Field K] {d : ℕ} {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (F : Fin d → (V →ₗ[K] W)) : (Fin d → V) →ₗ[K] W where
  toFun u := ∑ j : Fin d, F j (u j)
  map_add' u v := by simp [Finset.sum_add_distrib]
  map_smul' s u := by simp [Finset.smul_sum]

/-- The skew augmentation `h : AltMat K d V →ₗ[K] (Fin d → W)` of `sumMap F`:
`(skewAug F c) i = sumMap F (c.1 i) = ∑ j : Fin d, F j (c.1 i j)`. -/
def skewAug {K : Type*} [Field K] {d : ℕ} {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (F : Fin d → (V →ₗ[K] W)) : AltMat K d V →ₗ[K] (Fin d → W) where
  toFun c i := sumMap F (c.1 i)
  map_add' c₁ c₂ := by ext i; simp [sumMap, Finset.sum_add_distrib]
  map_smul' s c := by ext i; simp [sumMap, Finset.smul_sum]

/-- Dimension of `AltMat K d V`: `2 * finrank (AltMat K d V) = d * (d - 1) * finrank V`
(actually `AltMat K d V ≃ₗ[K] ({p : Fin d × Fin d // p.1 < p.2} → V)`!). -/
def altMatEquivUpper (K : Type*) [Field K] (d : ℕ) (V : Type*) [AddCommGroup V] [Module K V] :
    AltMat K d V ≃ₗ[K] ({p : Fin d × Fin d // p.1 < p.2} → V) where
  toFun c p := c.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨fun i j =>
      if h1 : i < j then f ⟨(i, j), h1⟩
      else if h2 : j < i then -f ⟨(j, i), h2⟩
      else 0,
    ⟨fun i => by simp, fun i j => by
      by_cases h1 : i < j
      · have h2 : ¬ j < i := not_lt.mpr (le_of_lt h1)
        simp [h1, h2]
      · by_cases h2 : j < i
        · simp [h1, h2]
        · have heq : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          subst heq; simp⟩⟩
  left_inv c := by
    ext i j
    by_cases h1 : i < j
    · simp [h1]
    · by_cases h2 : j < i
      · simp [h1, h2, c.2.2 j i]
      · have heq : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst heq; simp [c.2.1 i]
  right_inv f := by
    ext p
    simp [p.2]

lemma two_mul_card_upper (d : ℕ) :
    2 * Fintype.card {p : Fin d × Fin d // p.1 < p.2} = d * (d - 1) := by
  have hdisj :
      Fintype.card {p : Fin d × Fin d // p.1 < p.2} +
      Fintype.card {p : Fin d × Fin d // p.2 < p.1} +
      Fintype.card {p : Fin d × Fin d // p.1 = p.2} = d * d := by
    have hsum : Fintype.card (Fin d × Fin d) = d * d := by simp
    rw [← hsum]
    -- Partition `Fin d × Fin d` into `<`, `>`, `=`
    have h1 : Fintype.card {p : Fin d × Fin d // p.1 < p.2} =
        (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2).card := Fintype.card_subtype _
    have h2 : Fintype.card {p : Fin d × Fin d // p.2 < p.1} =
        (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1).card := Fintype.card_subtype _
    have h3 : Fintype.card {p : Fin d × Fin d // p.1 = p.2} =
        (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2).card := Fintype.card_subtype _
    rw [h1, h2, h3]
    have hd12 : Disjoint
        (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2)
        (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1) := by
      rw [Finset.disjoint_filter]; intro p _ hp1 hp2; exact absurd hp2 (not_lt.mpr (le_of_lt hp1))
    have hd123 : Disjoint
        ((Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2) ∪
         (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1))
        (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) := by
      rw [Finset.disjoint_left]
      intro p hp12 hp3
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp12 hp3
      rcases hp12 with h | h <;> rw [hp3] at h <;> exact lt_irrefl _ h
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123]
    congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hsym : Fintype.card {p : Fin d × Fin d // p.2 < p.1} =
      Fintype.card {p : Fin d × Fin d // p.1 < p.2} := by
    exact Fintype.card_congr
      { toFun := fun ⟨(a, b), h⟩ => ⟨(b, a), h⟩
        invFun := fun ⟨(a, b), h⟩ => ⟨(b, a), h⟩
        left_inv := fun ⟨(a, b), _⟩ => rfl
        right_inv := fun ⟨(a, b), _⟩ => rfl }
  have hdiag : Fintype.card {p : Fin d × Fin d // p.1 = p.2} = d := by
    calc Fintype.card {p : Fin d × Fin d // p.1 = p.2}
        = Fintype.card (Fin d) := Fintype.card_congr
          { toFun := fun ⟨(a, _), _⟩ => a
            invFun := fun a => ⟨(a, a), rfl⟩
            left_inv := fun ⟨(a, b), h⟩ => Subtype.ext (Prod.ext rfl h)
            right_inv := fun _ => rfl }
      _ = d := Fintype.card_fin d
  rw [hsym, hdiag] at hdisj
  cases d with
  | zero => simp at hdisj ⊢
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    omega

lemma two_mul_finrank_altMat (K : Type*) [Field K] (d : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    2 * Module.finrank K (AltMat K d V) = d * (d - 1) * Module.finrank K V := by
  have heq := LinearEquiv.finrank_eq (altMatEquivUpper K d V)
  rw [heq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← mul_assoc, two_mul_card_upper]

/-- **Lemma 11 (Skew Augmentation Rank Bound)**:
For any finite-dimensional `V`, `W` over any field `K` (including char 2), any `d ≥ 1`, and any
`F : Fin d → (V →ₗ[K] W)`:
`2 * finrank K (LinearMap.range (skewAug F)) ≥ (d - 1) * finrank K (LinearMap.range (sumMap F))`. -/
theorem two_mul_finrank_skewAug_ge {K : Type*} [Field K] {d : ℕ} {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (F : Fin d → (V →ₗ[K] W)) :
    (d - 1) * Module.finrank K (LinearMap.range (sumMap F)) ≤
      2 * Module.finrank K (LinearMap.range (skewAug F)) := by
  cases d with
  | zero => simp
  | succ k =>
    -- Here `d = k + 1`, `d - 1 = k`.
    -- Define `μ : AltMat K (k+1) V × AltMat K (k+1) V →ₗ[K] (Fin k → Fin (k+1) → V)`
    -- by `μ (c, c') i j = c.1 (Fin.castSucc i) j + c'.1 (Fin.succ i) j`.
    let μ : (AltMat K (k + 1) V × AltMat K (k + 1) V) →ₗ[K] (Fin k → Fin (k + 1) → V) :=
      { toFun := fun p i j => p.1.1 i.castSucc j + p.2.1 i.succ j
        map_add' := fun p₁ p₂ => by
          ext i j; simp [add_assoc, add_left_comm]
        map_smul' := fun s p => by
          ext i j; simp [smul_add] }
    -- Prove `μ` is injective by strong induction on `|j - i|`!
    have hμ_inj : Function.Injective μ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨c, c'⟩ h0
      have hrel : ∀ (i : Fin k) (j : Fin (k + 1)),
          c.1 i.castSucc j + c'.1 i.succ j = 0 := fun i j =>
        congr_fun (congr_fun h0 i) j
      -- By induction on `dist : ℕ`, for all `a b : Fin (k+1)` with `a.val - b.val ≤ dist` and
      -- `b.val - a.val ≤ dist`, `c.1 a b = 0 ∧ c'.1 a b = 0`!
      have hind : ∀ dist : ℕ, ∀ (a b : Fin (k + 1)),
          (a.val ≤ b.val + dist ∧ b.val ≤ a.val + dist) → c.1 a b = 0 ∧ c'.1 a b = 0 := by
        intro dist
        induction dist with
        | zero =>
          intro a b ⟨h1, h2⟩
          have hab : a = b := Fin.ext (by omega)
          subst hab
          exact ⟨c.2.1 a, c'.2.1 a⟩
        | succ m ih =>
          intro a b ⟨h1, h2⟩
          by_cases hlt : a.val < b.val
          · -- `a.val < b.val`, so `a` is `castSucc a'` and `b` is `succ b'`!
            have ha_lt : a.val < k := by omega
            let a' : Fin k := ⟨a.val, ha_lt⟩
            have ha_eq : a'.castSucc = a := Fin.ext rfl
            -- From `hrel a' b`: `c.1 a b + c'.1 a'.succ b = 0`
            -- Distance between `a'.succ` (`a.val + 1`) and `b` is `≤ m`!
            have hc'_ab : c'.1 a'.succ b = 0 := (ih a'.succ b (by
              simp only [Fin.val_succ, a']; omega)).2
            have hc_ab : c.1 a b = 0 := by
              have hr := hrel a' b
              rw [ha_eq, hc'_ab, add_zero] at hr
              exact hr
            -- For `c'.1 a b`: since `a.val < b.val`, `b.val ≥ 1`, let `b' : Fin k := ⟨b.val - 1, _⟩`
            -- so `b'.succ = b` and `b'.castSucc` has val `b.val - 1` (dist to `a` is `≤ m`!)
            -- Use `hrel b' a`: `c.1 b'.castSucc a + c'.1 b a = 0` -> `c'.1 b a = 0` -> `c'.1 a b = 0`!
            let b' : Fin k := ⟨b.val - 1, by omega⟩
            have hb_eq : b'.succ = b := Fin.ext (by simp [b']; omega)
            have hc_ba : c.1 b'.castSucc a = 0 := (ih b'.castSucc a (by
              simp only [Fin.val_castSucc, b']; omega)).1
            have hc'_ba : c'.1 b a = 0 := by
              have hr := hrel b' a
              rw [hb_eq, hc_ba, zero_add] at hr
              exact hr
            have hc'_ab' : c'.1 a b = 0 := by
              rw [c'.2.2 b a, hc'_ba, neg_zero]
            exact ⟨hc_ab, hc'_ab'⟩
          · by_cases hgt : b.val < a.val
            · -- Symmetric: prove for `(b, a)` by same argument, then negate!
              have hb_lt : b.val < k := by omega
              let b' : Fin k := ⟨b.val, hb_lt⟩
              have hb_eq : b'.castSucc = b := Fin.ext rfl
              have hc'_ba : c'.1 b'.succ a = 0 := (ih b'.succ a (by
                simp only [Fin.val_succ, b']; omega)).2
              have hc_ba : c.1 b a = 0 := by
                have hr := hrel b' a
                rw [hb_eq, hc'_ba, add_zero] at hr
                exact hr
              have hc_ab : c.1 a b = 0 := by rw [c.2.2 b a, hc_ba, neg_zero]
              let a' : Fin k := ⟨a.val - 1, by omega⟩
              have ha_eq : a'.succ = a := Fin.ext (by simp [a']; omega)
              have hc_ab2 : c.1 a'.castSucc b = 0 := (ih a'.castSucc b (by
                simp only [Fin.val_castSucc, a']; omega)).1
              have hc'_ab : c'.1 a b = 0 := by
                have hr := hrel a' b
                rw [ha_eq, hc_ab2, zero_add] at hr
                exact hr
              exact ⟨hc_ab, hc'_ab⟩
            · have hab : a = b := Fin.ext (by omega)
              subst hab
              exact ⟨c.2.1 a, c'.2.1 a⟩
      have hc0 : c = 0 := by
        ext a b; exact (hind (k + 1) a b (by omega)).1
      have hc'0 : c' = 0 := by
        ext a b; exact (hind (k + 1) a b (by omega)).2
      exact Prod.ext hc0 hc'0
    -- Equal finite dimensions => `μ` is surjective!
    have hdim_eq : Module.finrank K (AltMat K (k + 1) V × AltMat K (k + 1) V) =
        Module.finrank K (Fin k → Fin (k + 1) → V) := by
      rw [Module.finrank_prod, ← two_mul, two_mul_finrank_altMat]
      simp only [Nat.add_sub_cancel, Module.finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hμ_surj : Function.Surjective μ := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      have hrn := LinearMap.finrank_range_add_finrank_ker μ
      rw [LinearMap.ker_eq_bot.mpr hμ_inj, finrank_bot, add_zero, hdim_eq] at hrn
      exact hrn
    -- Define `ψ : (Fin (k+1) → W) × (Fin (k+1) → W) →ₗ[K] (Fin k → W)` by
    -- `ψ (w, w') i = w i.castSucc + w' i.succ`.
    let ψ : ((Fin (k + 1) → W) × (Fin (k + 1) → W)) →ₗ[K] (Fin k → W) :=
      { toFun := fun p i => p.1 i.castSucc + p.2 i.succ
        map_add' := fun p₁ p₂ => by ext i; simp [add_assoc, add_left_comm]
        map_smul' := fun s p => by ext i; simp [smul_add] }
    -- Notice: `ψ (skewAug F c, skewAug F c') = fun i => sumMap F (μ (c, c') i)`!
    -- Therefore `ψ` maps `range (skewAug F) × range (skewAug F)` SURJECTIVELY onto `Fin k → range (sumMap F)`!
    let H2 := LinearMap.prodMap (skewAug F) (skewAug F)
    have hcomp_range : LinearMap.range (ψ.comp H2) =
        Submodule.pi Set.univ (fun _ : Fin k => LinearMap.range (sumMap F)) := by
      apply le_antisymm
      · rintro y ⟨⟨c, c'⟩, rfl⟩
        intro i _
        refine ⟨μ (c, c') i, ?_⟩
        simp only [LinearMap.comp_apply, H2, LinearMap.prodMap_apply, ψ, LinearMap.coe_mk,
          AddHom.coe_mk, skewAug, sumMap, μ]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => map_add (F j) _ _
      · intro y hy
        choose u hu using fun i : Fin k => hy i (Set.mem_univ i)
        obtain ⟨⟨c, c'⟩, hcc'⟩ := hμ_surj u
        refine ⟨(c, c'), ?_⟩
        ext i
        have hi := congr_fun hcc' i
        simp only [LinearMap.comp_apply, H2, LinearMap.prodMap_apply, ψ, LinearMap.coe_mk,
          AddHom.coe_mk, skewAug, sumMap]
        rw [← Finset.sum_add_distrib]
        have hsum : (∑ j : Fin (k + 1), (F j (c.1 i.castSucc j) + F j (c'.1 i.succ j))) =
            ∑ j : Fin (k + 1), F j (u i j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← map_add]
          exact congr_arg (F j) (congr_fun hi j)
        rw [hsum]
        exact hu i
    have hle : Module.finrank K (LinearMap.range (ψ.comp H2)) ≤
        Module.finrank K (LinearMap.range H2) := by
      rw [LinearMap.range_comp]
      exact Submodule.finrank_map_le ψ (LinearMap.range H2)
    rw [hcomp_range] at hle
    -- Compute finrank of `Submodule.pi Set.univ (fun _ : Fin k => range (sumMap F))` and `range H2`
    have hpi_dim : Module.finrank K (Submodule.pi Set.univ fun _ : Fin k => LinearMap.range (sumMap F)) =
        k * Module.finrank K (LinearMap.range (sumMap F)) := by
      have heq : (Submodule.pi Set.univ fun _ : Fin k => LinearMap.range (sumMap F)) ≃ₗ[K]
          (Fin k → LinearMap.range (sumMap F)) :=
        { toFun := fun x i => ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun f => ⟨fun i => (f i).1, fun i _ => (f i).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [LinearEquiv.finrank_eq heq, Module.finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hH2_dim : Module.finrank K (LinearMap.range H2) =
        2 * Module.finrank K (LinearMap.range (skewAug F)) := by
      have hrange : LinearMap.range H2 =
          (LinearMap.range (skewAug F)).prod (LinearMap.range (skewAug F)) := by
        ext ⟨w₁, w₂⟩
        simp [H2, LinearMap.mem_range, Submodule.mem_prod]
      have heq : ↥((LinearMap.range (skewAug F)).prod (LinearMap.range (skewAug F))) ≃ₗ[K]
          (↥(LinearMap.range (skewAug F)) × ↥(LinearMap.range (skewAug F))) :=
        { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [hrange, LinearEquiv.finrank_eq heq, Module.finrank_prod, two_mul]
    rw [hpi_dim, hH2_dim] at hle
    simpa only [Nat.add_sub_cancel] using hle

/-- **Lemma 13 (Max-Rank Skew Augmentation Bound)**:
For any finite-dimensional `V, W` over any field `K`, any `d ≥ 2`, any `F : Fin d → (V →ₗ[K] W)`,
and any nonzero `γ : Fin d → K`, setting `Fγ := ∑ j : Fin d, γ j • F j`:
`d * finrank K (range Fγ) + (d - 2) * finrank K (range (sumMap F)) ≤ 2 * finrank K (range (skewAug F))`. -/
theorem two_mul_finrank_skewAug_ge_comb {K : Type*} [Field K] {d : ℕ} {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hd : 2 ≤ d) (F : Fin d → (V →ₗ[K] W)) (γ : Fin d → K) (hγ : γ ≠ 0) :
    d * Module.finrank K (LinearMap.range (∑ j : Fin d, γ j • F j)) +
      (d - 2) * Module.finrank K (LinearMap.range (sumMap F)) ≤
      2 * Module.finrank K (LinearMap.range (skewAug F)) := by
  classical
  have : NeZero d := ⟨by omega⟩
  -- Step 1: Extend `γ` to an invertible matrix `ξ : GL (Fin d) K` with row 0 equal to `γ`!
  -- Wait: use `exists_gl_col0` on `γ` to get `S : GL (Fin d) K` with col 0 = `γ`, then take `ξ := Sᵀ`
  -- so `ξ 0 j = γ j`!
  -- Actually let's define `ξ` directly: `F' i := ∑ j, ξ i j • F j`, so `F' 0 = ∑ j, γ j • F j`!
  -- Since `ξ` is invertible, `sumMap F'` has the same range as `sumMap F`, and `skewAug F'` has
  -- the same finrank as `skewAug F` (via `c ↦ ξᵀ c ξ`!).
  -- First prove the special case `γ = Pi.single 0 1` (i.e. `F' 0`), then reduce general `γ` to it!
  suffices hbase : ∀ (G : Fin d → (V →ₗ[K] W)),
      d * Module.finrank K (LinearMap.range (G 0)) +
        (d - 2) * Module.finrank K (LinearMap.range (sumMap G)) ≤
        2 * Module.finrank K (LinearMap.range (skewAug G)) by
    -- Construct invertible `ξ : GL (Fin d) K` with `ξ.1 0 j = γ j`
    obtain ⟨S, hS⟩ := exists_gl_col0 γ hγ
    let ξ : Matrix (Fin d) (Fin d) K := S.1ᵀ
    let ξinv : Matrix (Fin d) (Fin d) K := (↑S⁻¹ : Matrix (Fin d) (Fin d) K)ᵀ
    have hξ_mul : ξ * ξinv = 1 := by
      simp [ξ, ξinv, ← Matrix.transpose_mul]
    have hξ_mul' : ξinv * ξ = 1 := by
      simp [ξ, ξinv, ← Matrix.transpose_mul]
    let G : Fin d → (V →ₗ[K] W) := fun i => ∑ j : Fin d, ξ i j • F j
    have hG0 : G 0 = ∑ j : Fin d, γ j • F j := by
      simp [G, ξ, hS]
    -- `range (sumMap G) = range (sumMap F)`
    have hrangeL : LinearMap.range (sumMap G) = LinearMap.range (sumMap F) := by
      apply le_antisymm
      · rintro w ⟨u, rfl⟩
        refine ⟨fun j => ∑ i : Fin d, ξ i j • u i, ?_⟩
        simp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk, G, LinearMap.sum_apply,
          LinearMap.smul_apply, map_sum, map_smul]
        rw [Finset.sum_comm]
      · rintro w ⟨u, rfl⟩
        refine ⟨fun i => ∑ j : Fin d, ξinv j i • u j, ?_⟩
        simp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk, G, LinearMap.sum_apply,
          LinearMap.smul_apply]
        -- `∑ i, ∑ j, ξ i j • F j (∑ k, ξinv k i • u k) = ∑ j, F j (u j)`
        have hre : (∑ i : Fin d, ∑ j : Fin d, ξ i j • F j (∑ k : Fin d, ξinv k i • u k)) =
            ∑ j : Fin d, ∑ k : Fin d, (∑ i : Fin d, ξinv k i * ξ i j) • F j (u k) := by
          simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
        rw [hre]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · have h1 : (∑ i : Fin d, ξinv j i * ξ i j) = (ξinv * ξ) j j := rfl
          rw [h1, hξ_mul', Matrix.one_apply_eq, one_smul]
        · intro k _ hk
          have h0 : (∑ i : Fin d, ξinv k i * ξ i j) = (ξinv * ξ) k j := rfl
          rw [h0, hξ_mul', Matrix.one_apply_ne hk, zero_smul]
        · intro h; exact absurd (Finset.mem_univ j) h
    -- `finrank (range (skewAug G)) = finrank (range (skewAug F))`
    -- via congruence `cong : AltMat K d V →ₗ[K] AltMat K d V`, `(cong c) i j = ∑ a b, ξ a i • ξ b j • c a b`
    -- and left-action `Lξ : (Fin d → W) →ₗ[K] (Fin d → W)`, `(Lξ w) i = ∑ a, ξ a i • w a` (bijective!).
    let cong (M : Matrix (Fin d) (Fin d) K) : AltMat K d V →ₗ[K] AltMat K d V :=
      { toFun := fun c =>
          ⟨fun i j => ∑ a : Fin d, ∑ b : Fin d, (M a i * M b j) • c.1 a b,
           ⟨fun i => by
             -- Alternating sum `∑ a b, (M a i * M b i) • c a b = 0` in EVERY characteristic!
             -- Split into `a = b` (`c a a = 0`), `a < b`, and `b < a` (pair `(a, b)` with `(b, a)`!)
             have hpair : ∀ a b : Fin d,
                 (M a i * M b i) • c.1 a b + (M b i * M a i) • c.1 b a = 0 := by
               intro a b
               rw [c.2.2 a b, smul_neg, mul_comm (M b i) (M a i), add_neg_cancel]
             -- Group by pairs via `Finset.sum_product'` and partitioning `Fin d × Fin d`
             have hprod : (∑ a : Fin d, ∑ b : Fin d, (M a i * M b i) • c.1 a b) =
                 ∑ p : Fin d × Fin d, (M p.1 i * M p.2 i) • c.1 p.1 p.2 :=
               (Fintype.sum_prod_type (fun p : Fin d × Fin d => (M p.1 i * M p.2 i) • c.1 p.1 p.2)).symm
             dsimp only
             rw [hprod]
             let sLT := Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2
             let sGT := Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1
             let sEQ := Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2
             have hunion : (Finset.univ : Finset (Fin d × Fin d)) = (sLT ∪ sGT) ∪ sEQ := by
               ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
                 sLT, sGT, sEQ, true_iff]
               rcases lt_trichotomy p.1 p.2 with h | h | h
               · exact Or.inl (Or.inl h)
               · exact Or.inr h
               · exact Or.inl (Or.inr h)
             have hd1 : Disjoint sLT sGT := by
               rw [Finset.disjoint_filter]; intro p _ h1 h2; exact absurd h2 (not_lt.mpr (le_of_lt h1))
             have hd2 : Disjoint (sLT ∪ sGT) sEQ := by
               rw [Finset.disjoint_left]; intro p hp1 hp2
               simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                 sLT, sGT, sEQ] at hp1 hp2
               rcases hp1 with h | h <;> rw [hp2] at h <;> exact lt_irrefl _ h
             rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
             have hEQ0 : (∑ p ∈ sEQ, (M p.1 i * M p.2 i) • c.1 p.1 p.2) = 0 := by
               apply Finset.sum_eq_zero; intro p hp
               simp only [sEQ, Finset.mem_filter, Finset.mem_univ, true_and] at hp
               rw [hp, c.2.1, smul_zero]
             have hGT_eq : (∑ p ∈ sGT, (M p.1 i * M p.2 i) • c.1 p.1 p.2) =
                 ∑ p ∈ sLT, (M p.2 i * M p.1 i) • c.1 p.2 p.1 := by
               refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
               · intro p hp; simp only [sGT, sLT, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
               · intro p₁ _ p₂ _ h; exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
               · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
                 simp only [sGT, sLT, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
               · intro _ _; rfl
             rw [hEQ0, add_zero, hGT_eq, ← Finset.sum_add_distrib]
             apply Finset.sum_eq_zero; intro p _; exact hpair p.1 p.2,
            fun i j => by
             dsimp only
             rw [← Finset.sum_neg_distrib]
             rw [Finset.sum_comm]
             refine Finset.sum_congr rfl fun a _ => ?_
             rw [← Finset.sum_neg_distrib]
             refine Finset.sum_congr rfl fun b _ => ?_
             rw [c.2.2 a b, smul_neg, mul_comm (M b j) (M a i)]⟩⟩
        map_add' := fun c₁ c₂ => by
          ext i j; simp [smul_add, Finset.sum_add_distrib]
        map_smul' := fun s c => by
          ext i j; simp [Finset.smul_sum, smul_comm s] }
    let Lξ (M : Matrix (Fin d) (Fin d) K) : (Fin d → W) →ₗ[K] (Fin d → W) :=
      { toFun := fun w i => ∑ a : Fin d, M a i • w a
        map_add' := fun w₁ w₂ => by ext i; simp [smul_add, Finset.sum_add_distrib]
        map_smul' := fun s w => by ext i; simp [Finset.smul_sum, smul_comm s] }
    have hLξ_inv : ∀ w, Lξ ξinv (Lξ ξ w) = w := by
      intro w; ext i
      simp only [Lξ, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · rw [← Finset.sum_smul]
        have h1 : (∑ a : Fin d, ξinv a i * ξ i a) = (ξ * ξinv) i i := by
          simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [h1, hξ_mul, Matrix.one_apply_eq, one_smul]
      · intro b _ hb
        rw [← Finset.sum_smul]
        have h0 : (∑ a : Fin d, ξinv a i * ξ b a) = (ξ * ξinv) b i := by
          simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [h0, hξ_mul, Matrix.one_apply_ne hb, zero_smul]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hLξ_inj : Function.Injective (Lξ ξ) := Function.LeftInverse.injective hLξ_inv
    -- Key identity: `skewAug F (cong ξ c) = Lξ ξ (skewAug G c)`!
    have hcomm : ∀ c : AltMat K d V, skewAug F (cong ξ c) = Lξ ξ (skewAug G c) := by
      intro c; ext i
      simp only [skewAug, sumMap, cong, Lξ, G, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
      -- LHS: `∑ j, ∑ a, ∑ b, (ξ a i * ξ b j) • F j (c a b)`
      -- RHS: `∑ a, ∑ b, ∑ j, (ξ a i * ξ b j) • F j (c a b)`
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    -- Also `cong ξ (cong ξinv c) = c`, so `cong ξ` is surjective!
    have hcong_surj : Function.Surjective (cong ξ) := by
      intro c
      refine ⟨cong ξinv c, ?_⟩
      ext i j
      simp only [cong, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, smul_smul]
      have hre : (∑ a : Fin d, ∑ b : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          (ξ a i * ξ b j * (ξinv p a * ξinv q b)) • c.1 p q) =
          ∑ p : Fin d, ∑ q : Fin d,
            ((∑ a : Fin d, ξinv p a * ξ a i) * (∑ b : Fin d, ξinv q b * ξ b j)) • c.1 p q := by
        have h1 : ∀ a : Fin d,
            (∑ b : Fin d, ∑ p : Fin d, ∑ q : Fin d,
              (ξ a i * ξ b j * (ξinv p a * ξinv q b)) • c.1 p q) =
            ∑ p : Fin d, ∑ q : Fin d, ∑ b : Fin d,
              (ξ a i * ξ b j * (ξinv p a * ξinv q b)) • c.1 p q := by
          intro a
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul, Finset.sum_smul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1; ring
      rw [hre]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · have hi1 : (∑ a : Fin d, ξinv i a * ξ a i) = (ξinv * ξ) i i := rfl
          have hj1 : (∑ b : Fin d, ξinv j b * ξ b j) = (ξinv * ξ) j j := rfl
          rw [hi1, hj1, hξ_mul', Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, one_smul]
        · intro q _ hq
          have hq0 : (∑ b : Fin d, ξinv q b * ξ b j) = (ξinv * ξ) q j := rfl
          rw [hq0, hξ_mul', Matrix.one_apply_ne hq, mul_zero, zero_smul]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro p _ hp
        apply Finset.sum_eq_zero; intro q _
        have hp0 : (∑ a : Fin d, ξinv p a * ξ a i) = (ξinv * ξ) p i := rfl
        rw [hp0, hξ_mul', Matrix.one_apply_ne hp, zero_mul, zero_smul]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hrangeH : Module.finrank K (LinearMap.range (skewAug G)) =
        Module.finrank K (LinearMap.range (skewAug F)) := by
      have h1 : LinearMap.range (skewAug F) =
          Submodule.map (Lξ ξ) (LinearMap.range (skewAug G)) := by
        ext w; simp only [LinearMap.mem_range, Submodule.mem_map]
        constructor
        · rintro ⟨c, rfl⟩
          obtain ⟨c', rfl⟩ := hcong_surj c
          exact ⟨skewAug G c', ⟨c', rfl⟩, (hcomm c').symm⟩
        · rintro ⟨_, ⟨c', rfl⟩, rfl⟩
          exact ⟨cong ξ c', hcomm c'⟩
      rw [h1]
      exact LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective (Lξ ξ) hLξ_inj (LinearMap.range (skewAug G)))
    have hb := hbase G
    rw [hG0, hrangeL, hrangeH] at hb
    exact hb
  -- Now prove the base case `G 0` (no basis change needed)!
  intro G
  -- Write `d = (k + 1)` with `k = d - 1 ≥ 1`
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  -- Let `W₁ := range (G 0) ≤ W`
  let W₁ : Submodule K W := LinearMap.range (G 0)
  -- Projection `π : (Fin (k+1) → W) →ₗ[K] (Fin k → W)` dropping coordinate 0 (`i ↦ w i.succ`)
  let π : (Fin (k + 1) → W) →ₗ[K] (Fin k → W) :=
    { toFun := fun w i => w i.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Quotient map `q₁ : (Fin k → W) →ₗ[K] (Fin k → W ⧸ W₁)`
  let q₁ : (Fin k → W) →ₗ[K] (Fin k → W ⧸ W₁) :=
    { toFun := fun w i => Submodule.Quotient.mk (w i)
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }
  -- Reduced family `Gbar : Fin k → (V →ₗ[K] W ⧸ W₁)` given by `i ↦ W₁.mkQ.comp (G i.succ)`
  let Gbar : Fin k → (V →ₗ[K] W ⧸ W₁) := fun i => W₁.mkQ.comp (G i.succ)
  -- Step A: `ker q₁ ≤ range (π.comp (skewAug G))`!
  -- Because for any `w ∈ ker q₁`, each `w i ∈ W₁ = range (G 0)`, so `w i = G 0 (v i)`.
  -- Construct `c ∈ AltMat K (k+1) V` with `c 0 (i.succ) = -v i`, `c (i.succ) 0 = v i`, and `0` elsewhere:
  -- then `(π (skewAug G c)) i = G 0 (v i) = w i`!
  have hker_le : LinearMap.ker q₁ ≤ LinearMap.range (π.comp (skewAug G)) := by
    intro w hw
    have hmem : ∀ i : Fin k, w i ∈ W₁ := by
      intro i
      have hi := congr_fun (LinearMap.mem_ker.mp hw) i
      exact (Submodule.Quotient.mk_eq_zero W₁).mp hi
    choose v hv using hmem
    let c : AltMat K (k + 1) V :=
      ⟨fun a b =>
        if ha : a = 0 then
          if hb : b = 0 then 0 else -v (b.pred hb)
        else
          if hb : b = 0 then v (a.pred ha) else 0,
       ⟨fun a => by by_cases ha : a = 0 <;> simp [ha],
        fun a b => by
          by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]⟩⟩
    refine ⟨c, ?_⟩
    ext i
    simp only [LinearMap.comp_apply, π, skewAug, sumMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp [c, hv i]
    · intro j _ hj; simp [c, hj]
    · intro h; exact absurd (Finset.mem_univ 0) h
  -- Step B: `range (q₁.comp (π.comp (skewAug G))) = range (skewAug Gbar)`!
  have hq_range : LinearMap.range (q₁.comp (π.comp (skewAug G))) =
      LinearMap.range (skewAug Gbar) := by
    apply le_antisymm
    · rintro y ⟨c, rfl⟩
      let cbar : AltMat K k V :=
        ⟨fun i j => c.1 i.succ j.succ,
         ⟨fun i => c.2.1 i.succ, fun i j => c.2.2 i.succ j.succ⟩⟩
      refine ⟨cbar, ?_⟩
      ext i
      simp only [LinearMap.comp_apply, q₁, π, skewAug, sumMap, Gbar, LinearMap.coe_mk,
        AddHom.coe_mk, cbar]
      symm
      change W₁.mkQ (∑ j : Fin (k + 1), G j (c.1 i.succ j)) =
        ∑ j : Fin k, W₁.mkQ (G j.succ (c.1 i.succ j.succ))
      rw [Fin.sum_univ_succ, map_add]
      have h0 : W₁.mkQ (G 0 (c.1 i.succ 0)) = 0 :=
        (Submodule.Quotient.mk_eq_zero W₁).mpr ⟨c.1 i.succ 0, rfl⟩
      rw [h0, zero_add, map_sum]
    · rintro y ⟨cbar, rfl⟩
      let c : AltMat K (k + 1) V :=
        ⟨fun a b =>
          if ha : a = 0 then 0
          else if hb : b = 0 then 0
          else cbar.1 (a.pred ha) (b.pred hb),
         ⟨fun a => by by_cases ha : a = 0 <;> simp [ha, cbar.2.1],
          fun a b => by
            by_cases ha : a = 0 <;> by_cases hb : b = 0
            · simp [ha, hb]
            · simp [ha, hb]
            · simp [ha, hb]
            · simp only [ha, hb, ↓reduceDIte]
              exact cbar.2.2 (a.pred ha) (b.pred hb)⟩⟩
      refine ⟨c, ?_⟩
      ext i
      simp only [LinearMap.comp_apply, q₁, π, skewAug, sumMap, Gbar, LinearMap.coe_mk,
        AddHom.coe_mk]
      change W₁.mkQ (∑ j : Fin (k + 1), G j (c.1 i.succ j)) =
        ∑ j : Fin k, W₁.mkQ (G j.succ (cbar.1 i j))
      rw [Fin.sum_univ_succ, map_add, map_sum]
      simp [c]
  -- Step C: `finrank (ker q₁) = k * finrank W₁`
  have hker_dim : Module.finrank K (LinearMap.ker q₁) = k * Module.finrank K W₁ := by
    have heq : LinearMap.ker q₁ ≃ₗ[K] (Fin k → W₁) :=
      { toFun := fun w i => ⟨w.1 i, (Submodule.Quotient.mk_eq_zero W₁).mp (congr_fun w.2 i)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun i => (f i).1, by
          ext i; exact (Submodule.Quotient.mk_eq_zero W₁).mpr (f i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq heq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Step D: `finrank (range (sumMap Gbar)) + finrank W₁ = finrank (range (sumMap G))`!
  have hLbar_dim : Module.finrank K (LinearMap.range (sumMap Gbar)) + Module.finrank K W₁ =
      Module.finrank K (LinearMap.range (sumMap G)) := by
    -- Apply rank-nullity to `W₁.mkQ` restricted to `range (sumMap G)`!
    let R := LinearMap.range (sumMap G)
    let res : R →ₗ[K] (W ⧸ W₁) := W₁.mkQ.comp R.subtype
    have hW1_le_R : W₁ ≤ R := by
      rintro w ⟨v, rfl⟩
      refine ⟨Pi.single 0 v, ?_⟩
      simp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hker_res : Module.finrank K (LinearMap.ker res) = Module.finrank K W₁ := by
      have heq : LinearMap.ker res ≃ₗ[K] W₁ :=
        { toFun := fun x => ⟨x.1.1, (Submodule.Quotient.mk_eq_zero W₁).mp x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, hW1_le_R y.2⟩, (Submodule.Quotient.mk_eq_zero W₁).mpr y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq heq
    have hrange_res : LinearMap.range res = LinearMap.range (sumMap Gbar) := by
      apply le_antisymm
      · rintro _ ⟨⟨_, ⟨u, rfl⟩⟩, rfl⟩
        refine ⟨fun i => u i.succ, ?_⟩
        simp only [res, LinearMap.comp_apply, Submodule.coe_subtype,
          sumMap, Gbar, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Fin.sum_univ_succ, map_add]
        have h0 : W₁.mkQ (G 0 (u 0)) = 0 :=
          (Submodule.Quotient.mk_eq_zero W₁).mpr ⟨u 0, rfl⟩
        rw [h0, zero_add, map_sum]
      · rintro _ ⟨u, rfl⟩
        let u' : Fin (k + 1) → V := Fin.cons 0 u
        refine ⟨⟨sumMap G u', ⟨u', rfl⟩⟩, ?_⟩
        simp only [res, LinearMap.comp_apply, Submodule.coe_subtype,
          sumMap, Gbar, LinearMap.coe_mk, AddHom.coe_mk, u']
        rw [Fin.sum_univ_succ, Fin.cons_zero, map_zero, zero_add, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [hrange_res, hker_res] at hrn
    exact hrn
  -- Step E: Combine rank-nullity on `q₁` restricted to `range (π.comp (skewAug G))` + Lemma 11 on `Gbar`!
  let Rπ := LinearMap.range (π.comp (skewAug G))
  let resπ : Rπ →ₗ[K] (Fin k → W ⧸ W₁) := q₁.comp Rπ.subtype
  have hker_resπ : Module.finrank K (LinearMap.ker resπ) = Module.finrank K (LinearMap.ker q₁) := by
    have heq : LinearMap.ker resπ ≃ₗ[K] LinearMap.ker q₁ :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, hker_le y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact LinearEquiv.finrank_eq heq
  have hrange_resπ : LinearMap.range resπ = LinearMap.range (skewAug Gbar) := by
    rw [← hq_range]
    ext y; simp [resπ, Rπ]
  have hrnπ := LinearMap.finrank_range_add_finrank_ker resπ
  rw [hrange_resπ, hker_resπ, hker_dim] at hrnπ
  have hπ_le : Module.finrank K Rπ ≤ Module.finrank K (LinearMap.range (skewAug G)) := by
    show Module.finrank K (LinearMap.range (π.comp (skewAug G))) ≤ _
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le π (LinearMap.range (skewAug G))
  have hlem11 := two_mul_finrank_skewAug_ge Gbar
  have hW1_le_L : Module.finrank K W₁ ≤ Module.finrank K (LinearMap.range (sumMap G)) := by omega
  -- Pure Nat arithmetic:
  -- `hrnπ`: `rk(Hbar) + k * ρ = finrank Rπ ≤ rk(H)`
  -- `hlem11`: `(k - 1) * rk(Lbar) ≤ 2 * rk(Hbar)`
  -- `hLbar_dim`: `rk(Lbar) + ρ = rk(L)`
  -- Goal: `(k + 1) * ρ + (k - 1) * rk(L) ≤ 2 * rk(H)`
  -- Proof: `2 * rk(H) ≥ 2 * rk(Hbar) + 2 * k * ρ ≥ (k - 1) * (rk(L) - ρ) + 2 * k * ρ = (k + 1) * ρ + (k - 1) * rk(L)`!
  have h_arith : (k + 1) * Module.finrank K W₁ +
      (k - 1) * Module.finrank K (LinearMap.range (sumMap G)) =
      2 * k * Module.finrank K W₁ + (k - 1) * Module.finrank K (LinearMap.range (sumMap Gbar)) := by
    rw [← hLbar_dim]
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      ring
  have hgoal_k : (k + 1) - 2 = k - 1 := by omega
  rw [hgoal_k]
  nlinarith

end MatmulLB
