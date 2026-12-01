import MatmulLB.Defs
import MatmulLB.StrongNorm
import MatmulLB.SkewAug

/-! # MatmulLB.MasterBound: Multi-Row Commuting-Diagonal Master Inequality & Universal Theorems A and B

Generalizes the commuting-diagonal skew-augmentation method from `⟨n, 2, m⟩` to general `⟨n, l, m⟩`
(`l ≥ 3`) over **every field `K`** (finite or infinite, arbitrary characteristic including char 2).

Uses flat depth-1 spaces (`Matrix (Fin dl) (Fin m) L` embedded via `padRow0`, and
`QFull algo = (Fin r → L) ⧸ JFull algo`) so Lean's typeclass resolution has zero nested-submodule
diamonds and kernel-checks in seconds.

Main results kernel-proved in Lean 4.36.0 using standard core axioms only:
1. **`master_inequality`**: For any strongly normalized `⟨dn+1, dl+1, m⟩` algorithm of rank `r`
   over a field `L`,
   `dl * dn * ((dn + dl + 2) * m) + dl * rkH ≤ dl * dn * r + rkL`.
2. **`rank_3_3_m_ge` (Theorem A)**: For EVERY field `K` and EVERY `m ≥ 1`,
   `RankLE K 3 3 m r → 6 * m + 1 ≤ r`.
   Strictly beats all prior universal bounds (Bläser 2003 `5m + 4`, `PALOMAR-2026-10-13-000009`
   `mmrank21` + substitution `5m + 6`, Yang Oct 2026 + ChainStep, and `PALOMAR-2026-11-30-000043`)
   for **every `m ≥ 6`** (`⟨3,3,6⟩ ≥ 37`, `⟨3,3,7⟩ ≥ 43`, `⟨3,3,8⟩ ≥ 49`, ...).
3. **`rank_n_l_m_ge` (Theorem B)**: For EVERY field `K`, EVERY `n ≥ 4`, `l ≥ 3`, and `m` with
   `n - 1 ≤ (l - 1) * m`,
   `RankLE K n l m r → (n + l) * m + n - 2 ≤ r`.
   Strictly beats Bläser (1999/2003) and Yang (Oct 2026) + ChainStep across an entire 3-parameter
   infinite family (`⟨3,4,5⟩ ≥ 37`, `⟨4,4,5⟩ ≥ 42`, `⟨4,5,5⟩ ≥ 48`, `⟨5,5,6⟩ ≥ 63`, ...).
-/

namespace MatmulLB

open Matrix Finset Module

section NormalizedSetup

variable {L : Type*} [Field L] {dn dl m r : ℕ}

/-- Output combination map `W : (Fin r → L) →ₗ[L] Matrix (Fin (dn + 1)) (Fin m) L`,
`W v = ∑ t, v t • algo.C t`. -/
def outMap (algo : BilinearAlgo L (dn + 1) (dl + 1) m r) :
    (Fin r → L) →ₗ[L] Matrix (Fin (dn + 1)) (Fin m) L where
  toFun v := ∑ t : Fin r, v t • algo.C t
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' s v := by simp [Finset.smul_sum, smul_smul]

/-- Left-factor diagonal action `D A v t = algo.α t A * v t`. -/
def diagA (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (A : Matrix (Fin (dn + 1)) (Fin (dl + 1)) L) : (Fin r → L) →ₗ[L] (Fin r → L) where
  toFun v t := algo.α t A * v t
  map_add' u v := by ext t; simp [mul_add]
  map_smul' s v := by ext t; simp [mul_left_comm]

/-- Right-factor evaluation map `B_lin B t = algo.β t B`. -/
def betaVec (algo : BilinearAlgo L (dn + 1) (dl + 1) m r) :
    Matrix (Fin (dl + 1)) (Fin m) L →ₗ[L] (Fin r → L) where
  toFun B t := algo.β t B
  map_add' B₁ B₂ := by ext t; simp
  map_smul' s B := by ext t; simp

lemma outMap_diagA_betaVec (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (A : Matrix (Fin (dn + 1)) (Fin (dl + 1)) L) (B : Matrix (Fin (dl + 1)) (Fin m) L) :
    outMap algo (diagA algo A (betaVec algo B)) = A * B :=
  (algo.valid A B).symm

lemma diagA_comm (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (A₁ A₂ : Matrix (Fin (dn + 1)) (Fin (dl + 1)) L) (v : Fin r → L) :
    diagA algo A₁ (diagA algo A₂ v) = diagA algo A₂ (diagA algo A₁ v) := by
  ext t; simp only [diagA, LinearMap.coe_mk, AddHom.coe_mk]; ring

lemma outMap_surjective (algo : BilinearAlgo L (dn + 1) (dl + 1) m r) :
    Function.Surjective (outMap algo) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro X _
  have hX : X = ∑ i : Fin (dn + 1), ∑ k : Fin m, X i k • Matrix.single i k (1 : L) := by
    ext i k
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [hk']
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro i' _ hi'; apply Finset.sum_eq_zero; intro k' _; simp [hi']
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hX]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  refine ⟨diagA algo (Matrix.single i (0 : Fin (dl + 1)) 1)
      (betaVec algo (Matrix.single (0 : Fin (dl + 1)) k 1)), ?_⟩
  rw [outMap_diagA_betaVec]
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single (0 : Fin (dl + 1))]
  · by_cases hi : i = a <;> by_cases hk : k = b <;> simp [hi, hk]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ 0) h

lemma finrank_ker_outMap (algo : BilinearAlgo L (dn + 1) (dl + 1) m r) :
    Module.finrank L (LinearMap.ker (outMap algo)) + (dn + 1) * m = r := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (outMap algo)
  rw [LinearMap.range_eq_top.mpr (outMap_surjective algo), finrank_top,
    Module.finrank_fin_fun] at hrn
  have hmat : Module.finrank L (Matrix (Fin (dn + 1)) (Fin m) L) = (dn + 1) * m := by
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  rw [hmat] at hrn
  omega

/-- Embed `M : Matrix (Fin dl) (Fin m) L` into `Matrix (Fin (dl + 1)) (Fin m) L` by prepending a
zero 0-th row. -/
def padRow0 (L : Type*) [Field L] (dl m : ℕ) :
    Matrix (Fin dl) (Fin m) L →ₗ[L] Matrix (Fin (dl + 1)) (Fin m) L where
  toFun M := Matrix.of fun j k => if h : j = 0 then 0 else M (j.pred h) k
  map_add' M₁ M₂ := by
    ext j k; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' s M := by
    ext j k; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

lemma padRow0_injective (L : Type*) [Field L] (dl m : ℕ) :
    Function.Injective (padRow0 L dl m) := by
  intro M₁ M₂ hEq
  ext j k
  have h := congr_fun (congr_fun hEq j.succ) k
  simpa [padRow0] using h

/-- Place row `j` of `M : Matrix (Fin dl) (Fin m) L` into row `0` of a `(dl + 1) × m` matrix. -/
def rowToRow0 (L : Type*) [Field L] {dl m : ℕ} (j : Fin dl) :
    Matrix (Fin dl) (Fin m) L →ₗ[L] Matrix (Fin (dl + 1)) (Fin m) L where
  toFun M := Matrix.of fun a k => if a = 0 then M j k else 0
  map_add' M₁ M₂ := by
    ext a k; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' s M := by
    ext a k; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

lemma single_mul_padRow0 (i : Fin (dn + 1)) (M : Matrix (Fin dl) (Fin m) L) :
    Matrix.single i (0 : Fin (dl + 1)) (1 : L) * padRow0 L dl m M = 0 := by
  ext a k
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero; intro j _
  by_cases hj : (0 : Fin (dl + 1)) = j
  · subst hj; simp [padRow0]
  · simp [hj]

lemma single_mul_rowToRow0 (i : Fin (dn + 1)) (j : Fin dl) (M : Matrix (Fin dl) (Fin m) L) :
    Matrix.single i (0 : Fin (dl + 1)) (1 : L) * rowToRow0 L j M =
      Matrix.of fun a k => if a = i then M j k else 0 := by
  ext a k
  simp only [Matrix.mul_apply, Matrix.single_apply, rowToRow0, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply]
  rw [Finset.sum_eq_single (0 : Fin (dl + 1))]
  · by_cases ha : a = i
    · subst ha; simp
    · simp [ha, Ne.symm ha]
  · intro p _ hp; simp [Ne.symm hp]
  · intro h; exact absurd (Finset.mem_univ 0) h

lemma single0j_mul_padRow0 (j : Fin dl) (M : Matrix (Fin dl) (Fin m) L) :
    Matrix.single (0 : Fin (dn + 1)) j.succ (1 : L) * padRow0 L dl m M =
      Matrix.of fun a k => if a = 0 then M j k else 0 := by
  ext a k
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single j.succ]
  · by_cases ha : a = 0
    · subst ha; simp [padRow0]
    · simp [ha, Ne.symm ha]
  · intro p _ hp; simp [Ne.symm hp]
  · intro h; exact absurd (Finset.mem_univ j.succ) h

/-- Full map `fFull i : Matrix (Fin (dl + 1)) (Fin m) L →ₗ[L] (Fin r → L)`. -/
def fFull (algo : BilinearAlgo L (dn + 1) (dl + 1) m r) (i : Fin (dn + 1)) :
    Matrix (Fin (dl + 1)) (Fin m) L →ₗ[L] (Fin r → L) :=
  (diagA algo (Matrix.single i (0 : Fin (dl + 1)) 1)).comp (betaVec algo)

/-- Flat map `fPad i : Matrix (Fin dl) (Fin m) L →ₗ[L] (Fin r → L)`. -/
def fPad (algo : BilinearAlgo L (dn + 1) (dl + 1) m r) (i : Fin (dn + 1)) :
    Matrix (Fin dl) (Fin m) L →ₗ[L] (Fin r → L) :=
  (fFull algo i).comp (padRow0 L dl m)

lemma fPad_mem_ker_outMap (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (i : Fin (dn + 1)) (M : Matrix (Fin dl) (Fin m) L) :
    fPad algo i M ∈ LinearMap.ker (outMap algo) := by
  rw [LinearMap.mem_ker, fPad, fFull, LinearMap.comp_apply, LinearMap.comp_apply,
    outMap_diagA_betaVec]
  exact single_mul_padRow0 i M

/-- Coupling map `gPad j : Matrix (Fin dl) (Fin m) L →ₗ[L] (Fin r → L)`. -/
def gPad (algo : BilinearAlgo L (dn + 1) (dl + 1) m r) (j : Fin dl) :
    Matrix (Fin dl) (Fin m) L →ₗ[L] (Fin r → L) :=
  ((diagA algo (Matrix.single (0 : Fin (dn + 1)) j.succ 1)).comp
      ((betaVec algo).comp (padRow0 L dl m))) -
  ((diagA algo (Matrix.single (0 : Fin (dn + 1)) (0 : Fin (dl + 1)) 1)).comp
      ((betaVec algo).comp (rowToRow0 L j)))

lemma gPad_mem_ker_outMap (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (j : Fin dl) (M : Matrix (Fin dl) (Fin m) L) :
    gPad algo j M ∈ LinearMap.ker (outMap algo) := by
  rw [LinearMap.mem_ker, gPad, LinearMap.sub_apply, map_sub]
  simp only [LinearMap.comp_apply, outMap_diagA_betaVec, single0j_mul_padRow0, single_mul_rowToRow0,
    sub_self]

/-- Depth-1 submodule `JFull algo = range (fPad algo 0) ≤ (Fin r → L)`. -/
abbrev JFull (algo : BilinearAlgo L (dn + 1) (dl + 1) m r) : Submodule L (Fin r → L) :=
  LinearMap.range (fPad algo 0)

/-- Depth-1 quotient `QFull algo = (Fin r → L) ⧸ JFull algo`. -/
abbrev QFull (algo : BilinearAlgo L (dn + 1) (dl + 1) m r) :=
  (Fin r → L) ⧸ JFull algo

/-- Subspace `KModJ algo = map (JFull algo).mkQ (ker (outMap algo)) ≤ QFull algo`,
which has finrank `r - (dn + dl + 1) * m`. -/
abbrev KModJ (algo : BilinearAlgo L (dn + 1) (dl + 1) m r) : Submodule L (QFull algo) :=
  Submodule.map (JFull algo).mkQ (LinearMap.ker (outMap algo))

/-- Flat quotient maps `FMap algo i : Matrix (Fin dl) (Fin m) L →ₗ[L] QFull algo`. -/
def FMap (algo : BilinearAlgo L (dn + 1) (dl + 1) m r) (i : Fin dn) :
    Matrix (Fin dl) (Fin m) L →ₗ[L] QFull algo :=
  (JFull algo).mkQ.comp (fPad algo i.succ)

/-- Flat coupling maps `GMap algo j : Matrix (Fin dl) (Fin m) L →ₗ[L] QFull algo`. -/
def GMap (algo : BilinearAlgo L (dn + 1) (dl + 1) m r) (j : Fin dl) :
    Matrix (Fin dl) (Fin m) L →ₗ[L] QFull algo :=
  (JFull algo).mkQ.comp (gPad algo j)

lemma fFull_zero_injective (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (hstrong : ∀ v : Matrix (Fin (dl + 1)) (Fin m) L, v ≠ 0 →
      LinearIndependent L (fun i : Fin (dn + 1) => fun t : Fin r =>
        algo.α t (Matrix.single i (0 : Fin (dl + 1)) 1) * algo.β t v)) :
    Function.Injective (fFull algo 0) := by
  have h := strongNorm_comb_injective algo hstrong (Pi.single 0 1) (by
    intro h0; have := congr_fun h0 (0 : Fin (dn + 1)); simp at this)
  intro B₁ B₂ hEq
  apply h
  ext t
  dsimp only
  have ht := congr_fun hEq t
  simp only [fFull, diagA, betaVec, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk] at ht
  rw [Finset.sum_eq_single (0 : Fin (dn + 1))]
  · simpa using ht
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

lemma fPad_zero_injective (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (hstrong : ∀ v : Matrix (Fin (dl + 1)) (Fin m) L, v ≠ 0 →
      LinearIndependent L (fun i : Fin (dn + 1) => fun t : Fin r =>
        algo.α t (Matrix.single i (0 : Fin (dl + 1)) 1) * algo.β t v)) :
    Function.Injective (fPad algo 0) :=
  (fFull_zero_injective algo hstrong).comp (padRow0_injective L dl m)

lemma finrank_JFull (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (hstrong : ∀ v : Matrix (Fin (dl + 1)) (Fin m) L, v ≠ 0 →
      LinearIndependent L (fun i : Fin (dn + 1) => fun t : Fin r =>
        algo.α t (Matrix.single i (0 : Fin (dl + 1)) 1) * algo.β t v)) :
    Module.finrank L (JFull algo) = dl * m := by
  rw [LinearMap.finrank_range_of_inj (fPad_zero_injective algo hstrong),
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]

lemma finrank_KModJ (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (hstrong : ∀ v : Matrix (Fin (dl + 1)) (Fin m) L, v ≠ 0 →
      LinearIndependent L (fun i : Fin (dn + 1) => fun t : Fin r =>
        algo.α t (Matrix.single i (0 : Fin (dl + 1)) 1) * algo.β t v)) :
    Module.finrank L (KModJ algo) + (dn + dl + 1) * m = r := by
  let qK : LinearMap.ker (outMap algo) →ₗ[L] QFull algo :=
    (JFull algo).mkQ.comp (LinearMap.ker (outMap algo)).subtype
  have hJ_le_K : JFull algo ≤ LinearMap.ker (outMap algo) := by
    rintro _ ⟨M, rfl⟩; exact fPad_mem_ker_outMap algo 0 M
  have hrange : LinearMap.range qK = KModJ algo := by
    ext y; simp [qK, KModJ]
  have hker : Module.finrank L (LinearMap.ker qK) = dl * m := by
    have heq : LinearMap.ker qK ≃ₗ[L] JFull algo :=
      { toFun := fun x => ⟨x.1.1, (Submodule.Quotient.mk_eq_zero (JFull algo)).mp x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, hJ_le_K y.2⟩, (Submodule.Quotient.mk_eq_zero (JFull algo)).mpr y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq heq, finrank_JFull algo hstrong]
  have hrn := LinearMap.finrank_range_add_finrank_ker qK
  rw [hrange, hker] at hrn
  have hkerW := finrank_ker_outMap algo
  have hmul : (dn + 1) * m + dl * m = (dn + dl + 1) * m := by ring
  omega

/-- Every `FMap algo i M` lies in `KModJ algo`. -/
lemma FMap_mem_KModJ (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (i : Fin dn) (M : Matrix (Fin dl) (Fin m) L) :
    FMap algo i M ∈ KModJ algo :=
  ⟨fPad algo i.succ M, fPad_mem_ker_outMap algo i.succ M, rfl⟩

/-- Every `GMap algo j M` lies in `KModJ algo`. -/
lemma GMap_mem_KModJ (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (j : Fin dl) (M : Matrix (Fin dl) (Fin m) L) :
    GMap algo j M ∈ KModJ algo :=
  ⟨gPad algo j M, gPad_mem_ker_outMap algo j M, rfl⟩

private lemma finrank_fin_pi {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (d : ℕ) :
    Module.finrank K (Fin d → V) = d * Module.finrank K V := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `range (sumMap (FMap algo)) ≤ KModJ algo`. -/
lemma range_sumMap_le_KModJ (algo : BilinearAlgo L (dn + 1) (dl + 1) m r) :
    LinearMap.range (sumMap (FMap algo)) ≤ KModJ algo := by
  rintro _ ⟨u, rfl⟩
  change (∑ i : Fin dn, FMap algo i (u i)) ∈ KModJ algo
  exact Submodule.sum_mem _ fun i _ => FMap_mem_KModJ algo i (u i)

/-- The alternating double sum `∑ a b, D(A a) (D(A b) (B (padRow0 (c a b)))) = 0` in EVERY char! -/
lemma alt_double_diagA_zero (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (A : Fin dn → Matrix (Fin (dn + 1)) (Fin (dl + 1)) L)
    (c : AltMat L dn (Matrix (Fin dl) (Fin m) L)) :
    (∑ a : Fin dn, ∑ b : Fin dn,
      diagA algo (A a) (diagA algo (A b) (betaVec algo (padRow0 L dl m (c.1 a b))))) = 0 := by
  have hpair : ∀ a b : Fin dn,
      diagA algo (A a) (diagA algo (A b) (betaVec algo (padRow0 L dl m (c.1 a b)))) +
      diagA algo (A b) (diagA algo (A a) (betaVec algo (padRow0 L dl m (c.1 b a)))) = 0 := by
    intro a b
    rw [c.2.2 a b, map_neg, map_neg, map_neg, map_neg, diagA_comm algo (A b) (A a), add_neg_cancel]
  have hprod : (∑ a : Fin dn, ∑ b : Fin dn,
      diagA algo (A a) (diagA algo (A b) (betaVec algo (padRow0 L dl m (c.1 a b))))) =
      ∑ p : Fin dn × Fin dn,
        diagA algo (A p.1) (diagA algo (A p.2) (betaVec algo (padRow0 L dl m (c.1 p.1 p.2)))) :=
    (Fintype.sum_prod_type (fun p : Fin dn × Fin dn =>
      diagA algo (A p.1) (diagA algo (A p.2) (betaVec algo (padRow0 L dl m (c.1 p.1 p.2)))))).symm
  rw [hprod]
  let sLT := Finset.univ.filter fun p : Fin dn × Fin dn => p.1 < p.2
  let sGT := Finset.univ.filter fun p : Fin dn × Fin dn => p.2 < p.1
  let sEQ := Finset.univ.filter fun p : Fin dn × Fin dn => p.1 = p.2
  have hunion : (Finset.univ : Finset (Fin dn × Fin dn)) = (sLT ∪ sGT) ∪ sEQ := by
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
  have hEQ0 : (∑ p ∈ sEQ,
      diagA algo (A p.1) (diagA algo (A p.2) (betaVec algo (padRow0 L dl m (c.1 p.1 p.2))))) = 0 := by
    apply Finset.sum_eq_zero; intro p hp
    simp only [sEQ, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp, c.2.1, map_zero, map_zero, map_zero, map_zero]
  have hGT_eq : (∑ p ∈ sGT,
      diagA algo (A p.1) (diagA algo (A p.2) (betaVec algo (padRow0 L dl m (c.1 p.1 p.2))))) =
      ∑ p ∈ sLT,
        diagA algo (A p.2) (diagA algo (A p.1) (betaVec algo (padRow0 L dl m (c.1 p.2 p.1)))) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [sGT, sLT, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
    · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [sGT, sLT, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro _ _; rfl
  rw [hEQ0, add_zero, hGT_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro p _; exact hpair p.1 p.2

/-- **Master Inequality (Multi-Row Commuting-Diagonal Skew-Augmentation Bound)**:
For any strongly normalized `⟨dn+1, dl+1, m⟩` bilinear algorithm of rank `r` over a field `L`:
`dl * dn * ((dn + dl + 2) * m) + dl * finrank L (range (skewAug (FMap algo))) ≤
  dl * dn * r + finrank L (range (sumMap (FMap algo)))`. -/
theorem master_inequality (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (hd0 : ∀ t : Fin r, algo.α t (Matrix.single (0 : Fin (dn + 1)) (0 : Fin (dl + 1)) 1) ≠ 0)
    (hstrong : ∀ v : Matrix (Fin (dl + 1)) (Fin m) L, v ≠ 0 →
      LinearIndependent L (fun i : Fin (dn + 1) => fun t : Fin r =>
        algo.α t (Matrix.single i (0 : Fin (dl + 1)) 1) * algo.β t v)) :
    dl * dn * ((dn + dl + 2) * m) + dl * Module.finrank L (LinearMap.range (skewAug (FMap algo))) ≤
      dl * dn * r + Module.finrank L (LinearMap.range (sumMap (FMap algo))) := by
  classical
  have hQ_dim : Module.finrank L (KModJ algo) + (dn + dl + 1) * m = r := finrank_KModJ algo hstrong
  let MatU := Matrix (Fin dl) (Fin m) L
  let Φ : ((Fin dn → MatU) × (Fin dl → AltMat L dn MatU)) →ₗ[L]
      (LinearMap.range (sumMap (FMap algo)) × (Fin dl → Fin dn → QFull algo)) :=
    { toFun := fun p =>
        (⟨sumMap (FMap algo) p.1, ⟨p.1, rfl⟩⟩,
         fun j i => -GMap algo j (p.1 i) + skewAug (FMap algo) (p.2 j) i)
      map_add' := fun p₁ p₂ => by
        refine Prod.ext (Subtype.ext (by simp)) (funext fun j => funext fun i => ?_)
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, neg_add]
        abel
      map_smul' := fun s p => by
        refine Prod.ext (Subtype.ext (by simp)) (funext fun j => funext fun i => ?_)
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_add, smul_neg,
          RingHom.id_apply] }
  -- **Lemma 10**: `ker Φ = {0} × (Fin dl → ker (skewAug (FMap algo)))`!
  have hD0_inj : Function.Injective (diagA algo (Matrix.single (0 : Fin (dn + 1)) (0 : Fin (dl + 1)) 1)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv; ext t
    have ht := congr_fun hv t
    simp only [diagA, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at ht
    exact (mul_eq_zero.mp ht).resolve_left (hd0 t)
  have hkerΦ_iff : ∀ (u : Fin dn → MatU) (c : Fin dl → AltMat L dn MatU),
      (u, c) ∈ LinearMap.ker Φ ↔ u = 0 ∧ ∀ j : Fin dl, c j ∈ LinearMap.ker (skewAug (FMap algo)) := by
    intro u c
    constructor
    · intro hmem
      have h1 : sumMap (FMap algo) u = 0 := congr_arg (fun z => z.1.1) (LinearMap.mem_ker.mp hmem)
      have h2 : ∀ j i, -GMap algo j (u i) + skewAug (FMap algo) (c j) i = 0 := fun j i =>
        congr_fun (congr_fun (congr_arg Prod.snd (LinearMap.mem_ker.mp hmem)) j) i
      have h1_mem : (∑ i : Fin dn, fPad algo i.succ (u i)) ∈ JFull algo := by
        rw [← Submodule.Quotient.mk_eq_zero (JFull algo)]
        have heq : (JFull algo).mkQ (∑ i : Fin dn, fPad algo i.succ (u i)) = sumMap (FMap algo) u := by
          simp only [map_sum, sumMap, FMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
        exact heq.trans h1
      rcases h1_mem with ⟨u₀, hu₀⟩
      have hu₀_val : (∑ i : Fin dn, fPad algo i.succ (u i)) = fPad algo 0 u₀ := hu₀.symm
      have hu0 : u = 0 := by
        have hrows : ∀ (j : Fin dl) (i : Fin dn) (k : Fin m), u i j k = 0 := by
          intro j
          have h2_mem : ∀ i : Fin dn,
              ∃ w : MatU,
                gPad algo j (u i) =
                (∑ p : Fin dn, fPad algo p.succ ((c j).1 i p)) + fPad algo 0 w := by
            intro i
            have hqi : (JFull algo).mkQ
                (gPad algo j (u i) - ∑ p : Fin dn, fPad algo p.succ ((c j).1 i p)) = 0 := by
              rw [map_sub, map_sum]
              have hi := h2 j i
              simp only [GMap, skewAug, sumMap, FMap, LinearMap.coe_mk, AddHom.coe_mk,
                LinearMap.comp_apply] at hi
              exact sub_eq_zero.mpr (neg_add_eq_zero.mp hi)
            rcases (Submodule.Quotient.mk_eq_zero (JFull algo)).mp hqi with ⟨w, hw⟩
            exact ⟨w, eq_add_of_sub_eq' hw.symm⟩
          choose w hw using h2_mem
          let D0 := diagA algo (Matrix.single (0 : Fin (dn + 1)) (0 : Fin (dl + 1)) 1)
          have hsum_eq :
              (∑ i : Fin dn, diagA algo (Matrix.single i.succ (0 : Fin (dl + 1)) 1) (gPad algo j (u i))) =
              (∑ i : Fin dn, diagA algo (Matrix.single i.succ (0 : Fin (dl + 1)) 1)
                ((∑ p : Fin dn, fPad algo p.succ ((c j).1 i p)) + fPad algo 0 (w i))) :=
            Finset.sum_congr rfl fun i _ => congr_arg _ (hw i)
          have hLHS :
              (∑ i : Fin dn, diagA algo (Matrix.single i.succ (0 : Fin (dl + 1)) 1) (gPad algo j (u i))) =
              D0 (diagA algo (Matrix.single (0 : Fin (dn + 1)) j.succ 1) (betaVec algo (padRow0 L dl m u₀)) -
                  ∑ i : Fin dn,
                    diagA algo (Matrix.single i.succ (0 : Fin (dl + 1)) 1)
                      (betaVec algo (rowToRow0 L j (u i)))) := by
            simp_rw [gPad, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, Finset.sum_sub_distrib]
            have ht1 : (∑ i : Fin dn,
                diagA algo (Matrix.single i.succ (0 : Fin (dl + 1)) 1)
                  (diagA algo (Matrix.single (0 : Fin (dn + 1)) j.succ 1)
                    (betaVec algo (padRow0 L dl m (u i))))) =
                D0 (diagA algo (Matrix.single (0 : Fin (dn + 1)) j.succ 1)
                  (betaVec algo (padRow0 L dl m u₀))) := by
              calc (∑ i : Fin dn,
                    diagA algo (Matrix.single i.succ (0 : Fin (dl + 1)) 1)
                      (diagA algo (Matrix.single (0 : Fin (dn + 1)) j.succ 1)
                        (betaVec algo (padRow0 L dl m (u i)))))
                  = ∑ i : Fin dn,
                      diagA algo (Matrix.single (0 : Fin (dn + 1)) j.succ 1)
                        (fPad algo i.succ (u i)) := by
                      refine Finset.sum_congr rfl fun i _ => diagA_comm algo _ _ _
                _ = diagA algo (Matrix.single (0 : Fin (dn + 1)) j.succ 1)
                      (∑ i : Fin dn, fPad algo i.succ (u i)) := (map_sum _ _ _).symm
                _ = diagA algo (Matrix.single (0 : Fin (dn + 1)) j.succ 1)
                      (D0 (betaVec algo (padRow0 L dl m u₀))) := by
                      rw [hu₀_val]; rfl
                _ = D0 (diagA algo (Matrix.single (0 : Fin (dn + 1)) j.succ 1)
                      (betaVec algo (padRow0 L dl m u₀))) := diagA_comm algo _ _ _
            have ht2 : (∑ i : Fin dn,
                diagA algo (Matrix.single i.succ (0 : Fin (dl + 1)) 1)
                  (D0 (betaVec algo (rowToRow0 L j (u i))))) =
                D0 (∑ i : Fin dn,
                  diagA algo (Matrix.single i.succ (0 : Fin (dl + 1)) 1)
                    (betaVec algo (rowToRow0 L j (u i)))) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => diagA_comm algo _ _ _
            rw [ht1, ht2]
          have hRHS :
              (∑ i : Fin dn, diagA algo (Matrix.single i.succ (0 : Fin (dl + 1)) 1)
                ((∑ p : Fin dn, fPad algo p.succ ((c j).1 i p)) + fPad algo 0 (w i))) =
              D0 (∑ i : Fin dn, fPad algo i.succ (w i)) := by
            simp_rw [map_add, map_sum, Finset.sum_add_distrib]
            have halt : (∑ i : Fin dn, ∑ p : Fin dn,
                diagA algo (Matrix.single i.succ (0 : Fin (dl + 1)) 1)
                  (fPad algo p.succ ((c j).1 i p))) = 0 :=
              alt_double_diagA_zero algo (fun i => Matrix.single i.succ (0 : Fin (dl + 1)) 1) (c j)
            rw [halt, zero_add]
            refine Finset.sum_congr rfl fun i _ => diagA_comm algo _ _ _
          have hcancel :
              diagA algo (Matrix.single (0 : Fin (dn + 1)) j.succ 1) (betaVec algo (padRow0 L dl m u₀)) -
              (∑ i : Fin dn,
                diagA algo (Matrix.single i.succ (0 : Fin (dl + 1)) 1)
                  (betaVec algo (rowToRow0 L j (u i)))) =
              ∑ i : Fin dn, fPad algo i.succ (w i) :=
            hD0_inj (hLHS.symm.trans (hsum_eq.trans hRHS))
          have hW := congr_arg (outMap algo) hcancel
          rw [map_sub, map_sum, map_sum, outMap_diagA_betaVec, single0j_mul_padRow0] at hW
          have hWR : (∑ i : Fin dn, outMap algo (fPad algo i.succ (w i))) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            exact LinearMap.mem_ker.mp (fPad_mem_ker_outMap algo i.succ (w i))
          rw [hWR] at hW
          intro i k
          have hik := congr_fun (congr_fun hW i.succ) k
          simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.zero_apply,
            Fin.succ_ne_zero, ↓reduceIte, zero_sub, neg_eq_zero] at hik
          rw [Finset.sum_eq_single i] at hik
          · rw [outMap_diagA_betaVec, single_mul_rowToRow0] at hik
            simpa using hik
          · intro p _ hp
            rw [outMap_diagA_betaVec, single_mul_rowToRow0]
            simp [(Fin.succ_injective _).ne hp.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        ext i j k; exact hrows j i k
      refine ⟨hu0, fun j => ?_⟩
      rw [LinearMap.mem_ker]
      ext i
      have hi := h2 j i
      rw [hu0, Pi.zero_apply, map_zero, neg_zero, zero_add] at hi
      exact hi
    · rintro ⟨rfl, hc⟩
      rw [LinearMap.mem_ker]
      refine Prod.ext (Subtype.ext (by simp [Φ])) (funext fun j => funext fun i => ?_)
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, map_zero, neg_zero, zero_add]
      exact congr_fun (LinearMap.mem_ker.mp (hc j)) i
  -- `range Φ` lies inside `⊤ × (Fin dl → Fin dn → KModJ algo)`!
  let codSub : Submodule L (LinearMap.range (sumMap (FMap algo)) × (Fin dl → Fin dn → QFull algo)) :=
    (⊤ : Submodule L (LinearMap.range (sumMap (FMap algo)))).prod
      (Submodule.pi Set.univ fun _ : Fin dl => Submodule.pi Set.univ fun _ : Fin dn => KModJ algo)
  have hrange_le_cod : LinearMap.range Φ ≤ codSub := by
    rintro _ ⟨⟨u, c⟩, rfl⟩
    refine ⟨trivial, fun j _ i _ => ?_⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    refine Submodule.add_mem _ (Submodule.neg_mem _ (GMap_mem_KModJ algo j (u i))) ?_
    change (∑ p : Fin dn, FMap algo p ((c j).1 i p)) ∈ KModJ algo
    exact Submodule.sum_mem _ fun p _ => FMap_mem_KModJ algo p ((c j).1 i p)
  have hcod_dim : Module.finrank L codSub =
      Module.finrank L (LinearMap.range (sumMap (FMap algo))) + dl * dn * Module.finrank L (KModJ algo) := by
    have heq : codSub ≃ₗ[L] (LinearMap.range (sumMap (FMap algo)) × (Fin dl → Fin dn → KModJ algo)) :=
      { toFun := fun x => (x.1.1, fun j i => ⟨x.1.2 j i, x.2.2 j (Set.mem_univ j) i (Set.mem_univ i)⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨(y.1, fun j i => (y.2 j i).1), ⟨trivial, fun j _ i _ => (y.2 j i).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq heq, Module.finrank_prod, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hcodΦ : Module.finrank L (LinearMap.range Φ) ≤
      Module.finrank L (LinearMap.range (sumMap (FMap algo))) + dl * dn * Module.finrank L (KModJ algo) := by
    rw [← hcod_dim]; exact Submodule.finrank_mono hrange_le_cod
  have hkerΦ_dim : Module.finrank L (LinearMap.ker Φ) =
      dl * Module.finrank L (LinearMap.ker (skewAug (FMap algo))) := by
    have heq : LinearMap.ker Φ ≃ₗ[L] (Fin dl → LinearMap.ker (skewAug (FMap algo))) :=
      { toFun := fun x j => ⟨x.1.2 j, ((hkerΦ_iff x.1.1 x.1.2).mp x.2).2 j⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨(0, fun j => (f j).1), (hkerΦ_iff 0 _).mpr ⟨rfl, fun j => (f j).2⟩⟩
        left_inv := fun x => by
          apply Subtype.ext
          exact Prod.ext (((hkerΦ_iff x.1.1 x.1.2).mp x.2).1).symm rfl
        right_inv := fun _ => rfl }
    have : Module.Free L ↥(LinearMap.ker (skewAug (FMap algo))) :=
      Module.Free.of_divisionRing L ↥(LinearMap.ker (skewAug (FMap algo)))
    let eK : ↥(LinearMap.ker (skewAug (FMap algo))) ≃ₗ[L]
        (Fin (Module.finrank L (LinearMap.ker (skewAug (FMap algo)))) → L) :=
      (Module.finBasis L _).equivFun
    let heq2 : (Fin dl → ↥(LinearMap.ker (skewAug (FMap algo)))) ≃ₗ[L]
        (Fin dl → Fin (Module.finrank L (LinearMap.ker (skewAug (FMap algo)))) → L) :=
      { toFun := fun f j => eK (f j)
        map_add' := fun _ _ => by ext j k; simp
        map_smul' := fun _ _ => by ext j k; simp
        invFun := fun g j => eK.symm (g j)
        left_inv := fun f => by ext j; simp
        right_inv := fun g => by ext j k; simp }
    rw [LinearEquiv.finrank_eq (heq.trans heq2), Module.finrank_pi_fintype]
    simp
  have hrnΦ := LinearMap.finrank_range_add_finrank_ker Φ
  have hrnH := LinearMap.finrank_range_add_finrank_ker (skewAug (FMap algo))
  have hMatU : Module.finrank L MatU = dl * m := by
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  have hdomΦ : Module.finrank L ((Fin dn → MatU) × (Fin dl → AltMat L dn MatU)) =
      dn * (dl * m) + dl * Module.finrank L (AltMat L dn MatU) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul, hMatU]
  rw [hkerΦ_dim, hdomΦ] at hrnΦ
  have hmul_H : dl * Module.finrank L (LinearMap.range (skewAug (FMap algo))) +
      dl * Module.finrank L (LinearMap.ker (skewAug (FMap algo))) =
      dl * Module.finrank L (AltMat L dn MatU) := by
    rw [← mul_add, hrnH]
  have hrkΦ_eq : Module.finrank L (LinearMap.range Φ) =
      dn * (dl * m) + dl * Module.finrank L (LinearMap.range (skewAug (FMap algo))) := by omega
  have hmain : dn * (dl * m) + dl * Module.finrank L (LinearMap.range (skewAug (FMap algo))) ≤
      Module.finrank L (LinearMap.range (sumMap (FMap algo))) + dl * dn * Module.finrank L (KModJ algo) := by
    omega
  have hQmul : dl * dn * Module.finrank L (KModJ algo) + dl * dn * ((dn + dl + 1) * m) = dl * dn * r := by
    rw [← mul_add, hQ_dim]
  have hring : dl * dn * ((dn + dl + 2) * m) = dn * (dl * m) + dl * dn * ((dn + dl + 1) * m) := by
    ring
  omega

/-- Helper: under strong normalization, `dn ≤ finrank L (range (sumMap (FMap algo)))` whenever `1 ≤ dl * m`. -/
lemma finrank_sumMap_ge_dn (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (hd0 : ∀ t : Fin r, algo.α t (Matrix.single (0 : Fin (dn + 1)) (0 : Fin (dl + 1)) 1) ≠ 0)
    (hstrong : ∀ v : Matrix (Fin (dl + 1)) (Fin m) L, v ≠ 0 →
      LinearIndependent L (fun i : Fin (dn + 1) => fun t : Fin r =>
        algo.α t (Matrix.single i (0 : Fin (dl + 1)) 1) * algo.β t v))
    (hUpos : 1 ≤ dl * m) :
    dn ≤ Module.finrank L (LinearMap.range (sumMap (FMap algo))) := by
  classical
  let U : Submodule L (Matrix (Fin (dl + 1)) (Fin m) L) := LinearMap.range (padRow0 L dl m)
  have hUdim : Module.finrank L U = dl * m := by
    rw [LinearMap.finrank_range_of_inj (padRow0_injective L dl m),
      Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  have hUne : U ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hUdim; omega
  have hlem8 := strongNorm_sum_finrank algo hd0 hstrong (fFull algo) (fun _ _ _ => rfl) U hUne
  simp only [Nat.add_sub_cancel] at hlem8
  rw [hUdim] at hlem8
  let S_full : Submodule L (Fin r → L) := ⨆ i : Fin (dn + 1), LinearMap.range (fPad algo i)
  have hS_eq : S_full = ⨆ i : Fin (dn + 1), Submodule.map (fFull algo i) U := by
    refine iSup_congr fun i => ?_
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_map, U, fPad, LinearMap.comp_apply]
    constructor
    · rintro ⟨M, rfl⟩; exact ⟨padRow0 L dl m M, ⟨M, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨M, rfl⟩, rfl⟩; exact ⟨M, rfl⟩
  have hJ_le_S : JFull algo ≤ S_full :=
    le_iSup (fun i : Fin (dn + 1) => LinearMap.range (fPad algo i)) 0
  let res : S_full →ₗ[L] QFull algo := (JFull algo).mkQ.comp S_full.subtype
  have hker_res : Module.finrank L (LinearMap.ker res) = Module.finrank L (JFull algo) := by
    have heq : LinearMap.ker res ≃ₗ[L] JFull algo :=
      { toFun := fun x => ⟨x.1.1, (Submodule.Quotient.mk_eq_zero (JFull algo)).mp x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, hJ_le_S y.2⟩, (Submodule.Quotient.mk_eq_zero (JFull algo)).mpr y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact LinearEquiv.finrank_eq heq
  have hrange_res : LinearMap.range res = LinearMap.range (sumMap (FMap algo)) := by
    apply le_antisymm
    · rintro y ⟨⟨z, hz⟩, rfl⟩
      refine Submodule.iSup_induction (p := fun i => LinearMap.range (fPad algo i))
        (motive := fun z => (JFull algo).mkQ z ∈ LinearMap.range (sumMap (FMap algo))) hz ?_ ?_ ?_
      · rintro i _ ⟨M, rfl⟩
        cases i using Fin.cases with
        | zero =>
          refine ⟨0, ?_⟩
          simp only [map_zero]
          exact ((Submodule.Quotient.mk_eq_zero (JFull algo)).mpr ⟨M, rfl⟩).symm
        | succ i' =>
          refine ⟨Pi.single i' M, ?_⟩
          simp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single i']
          · simp [FMap]
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro h; exact absurd (Finset.mem_univ i') h
      · exact ⟨0, by simp⟩
      · intro x₁ x₂ h₁ h₂
        rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    · rintro y ⟨u, rfl⟩
      have hmem : (∑ i : Fin dn, fPad algo i.succ (u i)) ∈ S_full :=
        Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i.succ ⟨u i, rfl⟩
      refine ⟨⟨∑ i : Fin dn, fPad algo i.succ (u i), hmem⟩, ?_⟩
      change (JFull algo).mkQ (∑ i : Fin dn, fPad algo i.succ (u i)) =
        ∑ i : Fin dn, (JFull algo).mkQ (fPad algo i.succ (u i))
      exact map_sum _ _ _
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  rw [hrange_res, hker_res, finrank_JFull algo hstrong, hS_eq] at hrn
  omega

/-- Polymorphic equivalence `V ≃ₗ[L] AltMat L 2 V` sending `v` to `[[0, v], [-v, 0]]`. -/
def altMat2Equiv (L : Type*) [Field L] (V : Type*) [AddCommGroup V] [Module L V] :
    V ≃ₗ[L] AltMat L 2 V where
  toFun u :=
    ⟨fun a b =>
      if a = 0 ∧ b = 1 then u
      else if a = 1 ∧ b = 0 then -u
      else 0,
     ⟨fun a => by fin_cases a <;> simp,
      fun a b => by fin_cases a <;> fin_cases b <;> simp⟩⟩
  map_add' u v := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
    abel
  map_smul' s u := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [smul_neg]
  invFun c := c.1 0 1
  left_inv u := by simp
  right_inv c := by
    ext a b
    fin_cases a <;> fin_cases b
    · simp [c.2.1 0]
    · simp
    · simp [c.2.2 0 1]
    · simp [c.2.1 1]

/-- **Lemma 12 (`n = 3`, i.e., `dn = 2`, arbitrary `dl ≥ 1`)**:
If `2 * rkH ≤ rkL + 1`, then `dl * m ≤ rkH + 1`. -/
lemma n3_nullity_le_one (algo : BilinearAlgo L 3 (dl + 1) m r)
    (hd0 : ∀ t : Fin r, algo.α t (Matrix.single (0 : Fin 3) (0 : Fin (dl + 1)) 1) ≠ 0)
    (hstrong : ∀ v : Matrix (Fin (dl + 1)) (Fin m) L, v ≠ 0 →
      LinearIndependent L (fun i : Fin 3 => fun t : Fin r =>
        algo.α t (Matrix.single i (0 : Fin (dl + 1)) 1) * algo.β t v))
    (hDelta : 2 * Module.finrank L (LinearMap.range (skewAug (FMap algo))) ≤
        Module.finrank L (LinearMap.range (sumMap (FMap algo))) + 1) :
    dl * m ≤ Module.finrank L (LinearMap.range (skewAug (FMap algo))) + 1 := by
  classical
  let MatU := Matrix (Fin dl) (Fin m) L
  have hMatU : Module.finrank L MatU = dl * m := by
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  let eJ : MatU ≃ₗ[L] JFull algo :=
    LinearEquiv.ofInjective (fPad algo 0) (fPad_zero_injective algo hstrong)
  let eAlt : MatU ≃ₗ[L] AltMat L 2 MatU := altMat2Equiv L MatU
  let ψ : MatU →ₗ[L] (Fin 2 → QFull algo) := (skewAug (FMap algo)).comp eAlt.toLinearMap
  have hψ_range : LinearMap.range ψ = LinearMap.range (skewAug (FMap algo)) := by
    ext y; simp only [ψ, LinearMap.mem_range, LinearMap.comp_apply]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨eAlt u, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨eAlt.symm c, by simp⟩
  have hψ_apply : ∀ u : MatU, ψ u 0 = FMap algo 1 u ∧ ψ u 1 = -FMap algo 0 u := by
    intro u
    constructor
    · simp only [ψ, skewAug, sumMap, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        eAlt, altMat2Equiv, Fin.sum_univ_two]
      simp
    · simp only [ψ, skewAug, sumMap, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        eAlt, altMat2Equiv, Fin.sum_univ_two]
      simp
  let N : Submodule L MatU := LinearMap.ker ψ
  have hN_dim : Module.finrank L N + Module.finrank L (LinearMap.range (skewAug (FMap algo))) = dl * m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hψ_range, hMatU] at hrn
    change Module.finrank L (LinearMap.range (skewAug (FMap algo))) + Module.finrank L N = dl * m at hrn
    omega
  have hN_mem : ∀ u : MatU, u ∈ N ↔ FMap algo 0 u = 0 ∧ FMap algo 1 u = 0 := by
    intro u
    rw [LinearMap.mem_ker]
    constructor
    · intro h0
      have h00 := (hψ_apply u).1.symm.trans (congr_fun h0 0)
      have h01 := neg_eq_zero.mp ((hψ_apply u).2.symm.trans (congr_fun h0 1))
      exact ⟨h01, h00⟩
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · exact (hψ_apply u).1.trans h1
      · change ψ u 1 = 0; rw [(hψ_apply u).2, h0, neg_zero]
  have hD0_inj : Function.Injective (diagA algo (Matrix.single (0 : Fin 3) (0 : Fin (dl + 1)) 1)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv; ext t
    have ht := congr_fun hv t
    simp only [diagA, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at ht
    exact (mul_eq_zero.mp ht).resolve_left (hd0 t)
  let σ1 : N →ₗ[L] MatU :=
    { toFun := fun x => eJ.symm ⟨-fPad algo 2 x.1,
        Submodule.neg_mem (JFull algo)
          ((Submodule.Quotient.mk_eq_zero (JFull algo)).mp ((hN_mem x.1).mp x.2).2)⟩
      map_add' := fun x y => by
        rw [← map_add]; congr 1; apply Subtype.ext
        simp only [Submodule.coe_add, map_add, neg_add]
      map_smul' := fun s x => by
        rw [← map_smul]; congr 1; apply Subtype.ext
        simp only [SetLike.val_smul, map_smul, smul_neg, RingHom.id_apply] }
  let σ2 : N →ₗ[L] MatU :=
    { toFun := fun x => eJ.symm ⟨fPad algo 1 x.1,
        (Submodule.Quotient.mk_eq_zero (JFull algo)).mp ((hN_mem x.1).mp x.2).1⟩
      map_add' := fun x y => by
        rw [← map_add]; congr 1; apply Subtype.ext; simp
      map_smul' := fun s x => by
        rw [← map_smul]; congr 1; apply Subtype.ext; simp }
  have hσ1_eq : ∀ x : N, fPad algo 0 (σ1 x) = -fPad algo 2 x.1 := fun x =>
    congr_arg Subtype.val (eJ.apply_symm_apply _)
  have hσ2_eq : ∀ x : N, fPad algo 0 (σ2 x) = fPad algo 1 x.1 := fun x =>
    congr_arg Subtype.val (eJ.apply_symm_apply _)
  have hσ_ker : ∀ x : N,
      (fun i : Fin 2 => if i = 0 then σ1 x else σ2 x) ∈ LinearMap.ker (sumMap (FMap algo)) := by
    intro x
    rw [LinearMap.mem_ker]
    have hcomm : diagA algo (Matrix.single (0 : Fin 3) (0 : Fin (dl + 1)) 1)
        (fPad algo 1 (σ1 x) + fPad algo 2 (σ2 x)) = 0 := by
      rw [map_add, fPad, fPad, fFull, fFull]
      simp only [LinearMap.comp_apply]
      rw [diagA_comm algo (Matrix.single 0 0 1) (Matrix.single 1 0 1),
        diagA_comm algo (Matrix.single 0 0 1) (Matrix.single 2 0 1)]
      have h1 : diagA algo (Matrix.single 0 0 1) (betaVec algo (padRow0 L dl m (σ1 x))) =
          -fPad algo 2 x.1 := hσ1_eq x
      have h2 : diagA algo (Matrix.single 0 0 1) (betaVec algo (padRow0 L dl m (σ2 x))) =
          fPad algo 1 x.1 := hσ2_eq x
      rw [h1, h2, map_neg]
      simp only [fPad, fFull, LinearMap.comp_apply]
      rw [diagA_comm algo (Matrix.single 2 0 1) (Matrix.single 1 0 1), neg_add_cancel]
    have hsum0 : fPad algo 1 (σ1 x) + fPad algo 2 (σ2 x) = 0 :=
      hD0_inj (by simpa using hcomm)
    simp only [sumMap, FMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
      LinearMap.comp_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    rw [← map_add]
    change (JFull algo).mkQ (fPad algo 1 (σ1 x) + fPad algo 2 (σ2 x)) = 0
    rw [hsum0, map_zero]
  -- Depth-1 subspace `N2_full ≤ (Fin 2 → MatU)` = `Fin 2 → N` inside `ker (sumMap (FMap algo))`!
  let N2_full : Submodule L (Fin 2 → MatU) := Submodule.pi Set.univ fun _ : Fin 2 => N
  have hN2_le : N2_full ≤ LinearMap.ker (sumMap (FMap algo)) := by
    intro p hp
    rw [LinearMap.mem_ker]
    simp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
      ((hN_mem (p 0)).mp (hp 0 (Set.mem_univ 0))).1,
      ((hN_mem (p 1)).mp (hp 1 (Set.mem_univ 1))).2, add_zero]
  have hN2_dim : Module.finrank L N2_full = 2 * Module.finrank L N := by
    have heq : N2_full ≃ₗ[L] (Fin 2 → N) :=
      { toFun := fun p i => ⟨p.1 i, p.2 i (Set.mem_univ i)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun i => (f i).1, fun i _ => (f i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq heq, finrank_fin_pi 2]
  -- Quotient of `ker (sumMap F)` by `N2` using depth-1 quotient `(Fin 2 → MatU) ⧸ N2_full`!
  let τ : N →ₗ[L] ((Fin 2 → MatU) ⧸ N2_full) :=
    { toFun := fun x => N2_full.mkQ (fun i : Fin 2 => if i = 0 then σ1 x else σ2 x)
      map_add' := fun x y => by
        rw [← map_add]; congr 1; ext i; fin_cases i <;> simp
      map_smul' := fun s x => by
        rw [← map_smul]; congr 1; ext i; fin_cases i <;> simp }
  let KmodN2 : Submodule L ((Fin 2 → MatU) ⧸ N2_full) :=
    Submodule.map N2_full.mkQ (LinearMap.ker (sumMap (FMap algo)))
  have hτ_le : LinearMap.range τ ≤ KmodN2 := by
    rintro _ ⟨x, rfl⟩; exact ⟨_, hσ_ker x, rfl⟩
  have hKmodN2_dim : Module.finrank L KmodN2 + Module.finrank L (LinearMap.range (sumMap (FMap algo))) =
      2 * Module.finrank L (LinearMap.range (skewAug (FMap algo))) := by
    let qL : LinearMap.ker (sumMap (FMap algo)) →ₗ[L] ((Fin 2 → MatU) ⧸ N2_full) :=
      N2_full.mkQ.comp (LinearMap.ker (sumMap (FMap algo))).subtype
    have hker_qL : Module.finrank L (LinearMap.ker qL) = 2 * Module.finrank L N := by
      have heq : LinearMap.ker qL ≃ₗ[L] N2_full :=
        { toFun := fun x => ⟨x.1.1, (Submodule.Quotient.mk_eq_zero N2_full).mp x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, hN2_le y.2⟩, (Submodule.Quotient.mk_eq_zero N2_full).mpr y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [LinearEquiv.finrank_eq heq, hN2_dim]
    have hrange_qL : LinearMap.range qL = KmodN2 := by
      simp only [qL, KmodN2, LinearMap.range_comp, Submodule.range_subtype]
    have hrn_qL := LinearMap.finrank_range_add_finrank_ker qL
    rw [hrange_qL, hker_qL] at hrn_qL
    have hrnL := LinearMap.finrank_range_add_finrank_ker (sumMap (FMap algo))
    have hdomL : Module.finrank L (Fin 2 → MatU) = 2 * (dl * m) := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, hMatU]
    rw [hdomL] at hrnL
    omega
  have hS_dim_ge : Module.finrank L N ≤ Module.finrank L (LinearMap.ker τ) + Module.finrank L KmodN2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker τ
    have hle := Submodule.finrank_mono hτ_le
    omega
  -- Map `ker τ` into `Matrix (Fin (dl + 1)) (Fin m) L` via `padRow0` and apply Lemma 8!
  let embN : N →ₗ[L] Matrix (Fin (dl + 1)) (Fin m) L := (padRow0 L dl m).comp N.subtype
  have hembN_inj : Function.Injective embN :=
    (padRow0_injective L dl m).comp Subtype.val_injective
  let S_mat : Submodule L (Matrix (Fin (dl + 1)) (Fin m) L) := Submodule.map embN (LinearMap.ker τ)
  let N_mat : Submodule L (Matrix (Fin (dl + 1)) (Fin m) L) := Submodule.map (padRow0 L dl m) N
  by_cases hS0 : S_mat = ⊥
  · have hSdim0 : Module.finrank L (LinearMap.ker τ) = 0 := by
      have heq : Module.finrank L (LinearMap.ker τ) = Module.finrank L S_mat :=
        LinearEquiv.finrank_eq (Submodule.equivMapOfInjective embN hembN_inj (LinearMap.ker τ))
      rw [hS0, finrank_bot] at heq
      exact heq
    omega
  · have hlem8 := strongNorm_sum_finrank algo hd0 hstrong (fFull algo) (fun _ _ _ => rfl) S_mat hS0
    have hsup_le : (⨆ i : Fin 3, Submodule.map (fFull algo i) S_mat) ≤
        Submodule.map (fFull algo 0) N_mat := by
      refine iSup_le fun i => ?_
      rintro _ ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
      have hxN2 : ∀ a : Fin 2, (if a = 0 then σ1 x else σ2 x) ∈ N := fun a =>
        (Submodule.Quotient.mk_eq_zero N2_full).mp (LinearMap.mem_ker.mp hxS) a (Set.mem_univ a)
      fin_cases i
      · exact ⟨padRow0 L dl m x.1, ⟨x.1, x.2, rfl⟩, rfl⟩
      · refine ⟨padRow0 L dl m (σ2 x), ⟨σ2 x, by simpa using hxN2 1, rfl⟩, ?_⟩
        exact hσ2_eq x
      · refine ⟨-(padRow0 L dl m (σ1 x)),
          ⟨-σ1 x, Submodule.neg_mem N (by simpa using hxN2 0), by simp⟩, ?_⟩
        rw [map_neg]
        change -(fPad algo 0 (σ1 x)) = fPad algo 2 x.1
        rw [hσ1_eq x, neg_neg]
    have hNmat_dim : Module.finrank L (Submodule.map (fFull algo 0) N_mat) ≤ Module.finrank L N := by
      have h1 := Submodule.finrank_map_le (fFull algo 0) N_mat
      have h2 : Module.finrank L N = Module.finrank L N_mat :=
        LinearEquiv.finrank_eq
          (Submodule.equivMapOfInjective (padRow0 L dl m) (padRow0_injective L dl m) N)
      omega
    have hSmat_dim : Module.finrank L S_mat = Module.finrank L (LinearMap.ker τ) :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective embN hembN_inj (LinearMap.ker τ))).symm
    have hmono := Submodule.finrank_mono hsup_le
    omega

/-- **Lemma 14 (High-Rank Linear Combination)**:
Under strong normalization, if `1 ≤ dn` and `dn ≤ dl * m`, then there exists a nonzero
`γ : Fin dn → L` such that `dn ≤ finrank L (range (∑ i : Fin dn, γ i • FMap algo i))`. -/
lemma exists_comb_finrank_ge_dn (algo : BilinearAlgo L (dn + 1) (dl + 1) m r)
    (hd0 : ∀ t : Fin r, algo.α t (Matrix.single (0 : Fin (dn + 1)) (0 : Fin (dl + 1)) 1) ≠ 0)
    (hstrong : ∀ v : Matrix (Fin (dl + 1)) (Fin m) L, v ≠ 0 →
      LinearIndependent L (fun i : Fin (dn + 1) => fun t : Fin r =>
        algo.α t (Matrix.single i (0 : Fin (dl + 1)) 1) * algo.β t v))
    (hdn_pos : 1 ≤ dn) (hdim : dn ≤ dl * m) :
    ∃ γ : Fin dn → L, γ ≠ 0 ∧
      dn ≤ Module.finrank L (LinearMap.range (∑ i : Fin dn, γ i • FMap algo i)) := by
  classical
  let MatU := Matrix (Fin dl) (Fin m) L
  have hMatU : Module.finrank L MatU = dl * m := by
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  have hJfull_dim : Module.finrank L (JFull algo) = dl * m := finrank_JFull algo hstrong
  let bJ : Basis (Fin (dl * m)) L (JFull algo) :=
    (Module.finBasis L (JFull algo)).reindex (finCongr hJfull_dim)
  let ψJ : (Fin dn → L) →ₗ[L] (Fin r → L) :=
    { toFun := fun a => ∑ k : Fin dn, a k • (bJ (Fin.castLE hdim k)).1
      map_add' := fun a₁ a₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s a => by simp [Finset.smul_sum, smul_smul] }
  have hψJ_inj : Function.Injective ψJ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hli : LinearIndependent L (fun k : Fin dn => (bJ (Fin.castLE hdim k)).1) := by
      have h1 : LinearIndependent L (fun k : Fin dn => bJ (Fin.castLE hdim k)) :=
        bJ.linearIndependent.comp (Fin.castLE hdim) (Fin.castLE_injective hdim)
      exact h1.map' (JFull algo).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    rw [Fintype.linearIndependent_iff] at hli
    exact funext (hli a ha)
  obtain ⟨idx, hdet⟩ := exists_nonzero_minor_of_injective ψJ hψJ_inj
  let projI : (Fin r → L) →ₗ[L] (Fin dn → L) :=
    { toFun := fun v k => v (idx k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hproj_surj : Function.Surjective (projI.comp (JFull algo).subtype) := by
    let M : Matrix (Fin dn) (Fin dn) L := Matrix.of fun k j => ψJ (Pi.single j 1) (idx k)
    intro y
    let a : Fin dn → L := M⁻¹ *ᵥ y
    have hmem : ψJ a ∈ JFull algo := by
      change (∑ k : Fin dn, a k • (bJ (Fin.castLE hdim k)).1) ∈ JFull algo
      exact Submodule.sum_mem (JFull algo) fun k _ =>
        Submodule.smul_mem (JFull algo) (a k) (bJ (Fin.castLE hdim k)).2
    refine ⟨⟨ψJ a, hmem⟩, ?_⟩
    have hMa : M *ᵥ a = y := by
      simp only [a, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    ext k
    have hk := congr_fun hMa k
    rw [← hk]
    simp only [projI, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    have ha_eq : a = ∑ j : Fin dn, a j • Pi.single j (1 : L) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [ha_eq, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hker_projJ : Module.finrank L (LinearMap.ker (projI.comp (JFull algo).subtype)) + dn = dl * m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (projI.comp (JFull algo).subtype)
    rw [LinearMap.range_eq_top.mpr hproj_surj, finrank_top, Module.finrank_fin_fun, hJfull_dim] at hrn
    omega
  let evalD : (Fin (dn + 1) → L) →ₗ[L] (Fin dn → L) :=
    { toFun := fun c k => ∑ i : Fin (dn + 1), c i * algo.α (idx k) (Matrix.single i (0 : Fin (dl + 1)) 1)
      map_add' := fun c₁ c₂ => by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s c => by ext k; simp [Finset.mul_sum, mul_assoc] }
  have hkerD_ne : LinearMap.ker evalD ≠ ⊥ := by
    intro hb
    have hrn := LinearMap.finrank_range_add_finrank_ker evalD
    have hle := Submodule.finrank_le (LinearMap.range evalD)
    rw [hb, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
    rw [Module.finrank_fin_fun] at hle
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerD_ne
  let γ : Fin dn → L := fun i => c i.succ
  have hγ_ne : γ ≠ 0 := by
    intro hγ0
    have hc0_ne : c 0 ≠ 0 := by
      intro hc0
      apply hc_ne
      ext i
      cases i using Fin.cases with
      | zero => exact hc0
      | succ i' => exact congr_fun hγ0 i'
    let k0 : Fin dn := ⟨0, hdn_pos⟩
    have hk0 := congr_fun (LinearMap.mem_ker.mp hc_ker) k0
    simp only [evalD, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Fin.sum_univ_succ] at hk0
    have htail : (∑ i : Fin dn, c i.succ * algo.α (idx k0) (Matrix.single i.succ (0 : Fin (dl + 1)) 1)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have hi : c i.succ = 0 := congr_fun hγ0 i
      rw [hi, zero_mul]
    rw [htail, add_zero] at hk0
    exact (mul_eq_zero.mp hk0).elim hc0_ne (hd0 (idx k0))
  let fC : MatU →ₗ[L] (Fin r → L) :=
    { toFun := fun u => ∑ i : Fin (dn + 1), c i • fPad algo i u
      map_add' := fun u v => by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun s u => by simp [Finset.smul_sum, smul_comm s] }
  have hfC_inj : Function.Injective fC := by
    have h := (strongNorm_comb_injective algo hstrong c hc_ne).comp (padRow0_injective L dl m)
    intro u₁ u₂ hEq
    apply h; ext t
    have ht := congr_fun hEq t
    simp only [fC, fPad, fFull, diagA, betaVec, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ht
    have hfact : ∀ B : Matrix (Fin (dl + 1)) (Fin m) L,
        (∑ i : Fin (dn + 1), c i * (algo.α t (Matrix.single i (0 : Fin (dl + 1)) 1) * algo.β t B)) =
        (∑ i : Fin (dn + 1), c i * algo.α t (Matrix.single i (0 : Fin (dl + 1)) 1)) * algo.β t B := by
      intro B; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfact (padRow0 L dl m u₁), hfact (padRow0 L dl m u₂)] at ht
    exact ht
  have hfC_proj : ∀ u : MatU, projI (fC u) = 0 := by
    intro u; ext k
    simp only [projI, fC, fPad, fFull, diagA, betaVec, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hfact : (∑ i : Fin (dn + 1), c i *
        (algo.α (idx k) (Matrix.single i (0 : Fin (dl + 1)) 1) * algo.β (idx k) (padRow0 L dl m u))) =
        (∑ i : Fin (dn + 1), c i *
          algo.α (idx k) (Matrix.single i (0 : Fin (dl + 1)) 1)) * algo.β (idx k) (padRow0 L dl m u) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfact]
    have hk := congr_fun (LinearMap.mem_ker.mp hc_ker) k
    simp only [evalD, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hk
    rw [hk, zero_mul]
  let Fγ : MatU →ₗ[L] QFull algo := ∑ i : Fin dn, γ i • FMap algo i
  have hkerFγ_in_J : ∀ u ∈ LinearMap.ker Fγ, fC u ∈ JFull algo := by
    intro u hu
    have hq0 : (JFull algo).mkQ (∑ i : Fin dn, c i.succ • fPad algo i.succ u) = 0 := by
      rw [map_sum]
      simpa only [Fγ, FMap, γ, LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, map_smul] using hu
    rcases (Submodule.Quotient.mk_eq_zero (JFull algo)).mp hq0 with ⟨w, hw⟩
    refine ⟨w + c 0 • u, ?_⟩
    rw [map_add, map_smul, hw]
    simp only [fC, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_succ]
    rw [add_comm]
  let embK : LinearMap.ker Fγ →ₗ[L] LinearMap.ker (projI.comp (JFull algo).subtype) :=
    { toFun := fun u => ⟨⟨fC u.1, hkerFγ_in_J u.1 u.2⟩, hfC_proj u.1⟩
      map_add' := fun u v => by apply Subtype.ext; apply Subtype.ext; simp
      map_smul' := fun s u => by apply Subtype.ext; apply Subtype.ext; simp }
  have hembK_inj : Function.Injective embK := by
    intro u₁ u₂ hEq
    apply Subtype.ext
    exact hfC_inj (congr_arg (fun z => z.1.1) hEq)
  have hkerFγ_le : Module.finrank L (LinearMap.ker Fγ) ≤
      Module.finrank L (LinearMap.ker (projI.comp (JFull algo).subtype)) :=
    LinearMap.finrank_le_finrank_of_injective hembK_inj
  have hrnFγ := LinearMap.finrank_range_add_finrank_ker Fγ
  rw [hMatU] at hrnFγ
  refine ⟨γ, hγ_ne, ?_⟩
  change dn ≤ Module.finrank L (LinearMap.range Fγ)
  omega

end NormalizedSetup

/-! ## Pure `ℕ` Arithmetic Closing Lemma for Theorem B -/

private lemma theoremB_nat_arith (k j m r' rkL rkH ρ : ℕ)
    (hmaster : (j + 2) * (k + 3) * ((k + 3 + (j + 2) + 2) * m) + (j + 2) * rkH ≤
      (j + 2) * (k + 3) * r' + rkL)
    (hlem13 : (k + 3) * ρ + (k + 1) * rkL ≤ 2 * rkH)
    (hρ : k + 3 ≤ ρ)
    (hrkL : k + 3 ≤ rkL) :
    (k + j + 7) * m + (k + 2) ≤ r' := by
  have h2master : 2 * (j + 2) * (k + 3) * ((k + j + 7) * m) + (j + 2) * (2 * rkH) ≤
      2 * (j + 2) * (k + 3) * r' + 2 * rkL := by
    have hring : k + 3 + (j + 2) + 2 = k + j + 7 := by omega
    rw [hring] at hmaster
    nlinarith
  have hmul1 : (j + 2) * ((k + 3) * (k + 3) + (k + 1) * rkL) ≤ (j + 2) * (2 * rkH) := by
    have : (k + 3) * (k + 3) ≤ (k + 3) * ρ := Nat.mul_le_mul_left (k + 3) hρ
    nlinarith
  have hge2 : 2 ≤ (j + 2) * (k + 1) := by nlinarith
  have hmul2 : ((j + 2) * (k + 1) - 2) * (k + 3) ≤ ((j + 2) * (k + 1) - 2) * rkL :=
    Nat.mul_le_mul_left _ hrkL
  have hsplit : (j + 2) * (k + 1) * rkL = 2 * rkL + ((j + 2) * (k + 1) - 2) * rkL := by
    have : (j + 2) * (k + 1) = 2 + ((j + 2) * (k + 1) - 2) := by omega
    conv_lhs => rw [this]
    ring
  have hsplit2 : ((j + 2) * (k + 1) - 2) * (k + 3) + 2 * (k + 3) =
      (j + 2) * (k + 1) * (k + 3) := by
    have : (j + 2) * (k + 1) - 2 + 2 = (j + 2) * (k + 1) := by omega
    calc ((j + 2) * (k + 1) - 2) * (k + 3) + 2 * (k + 3)
        = ((j + 2) * (k + 1) - 2 + 2) * (k + 3) := by ring
      _ = (j + 2) * (k + 1) * (k + 3) := by rw [this]
  have hkey : 2 * (k + 3) * ((j + 2) * ((k + j + 7) * m + (k + 2))) ≤
      2 * (k + 3) * ((j + 2) * r' + 1) := by
    nlinarith
  have hcancel : (j + 2) * ((k + j + 7) * m + (k + 2)) ≤ (j + 2) * r' + 1 := by
    nlinarith
  by_contra hlt
  have hle_step : r' + 1 ≤ (k + j + 7) * m + (k + 2) := by omega
  have hmul_step : (j + 2) * (r' + 1) ≤ (j + 2) * ((k + j + 7) * m + (k + 2)) :=
    Nat.mul_le_mul_left (j + 2) hle_step
  nlinarith

/-! ## Universal Arbitrary-Field Lower Bound Theorems (Theorems A & B) -/

/-- **Theorem A (Universal `⟨3, 3, m⟩` Lower Bound over Every Field `K`)**:
For EVERY field `K` (finite or infinite, arbitrary characteristic including char 2) and EVERY `m ≥ 1`,
any bilinear algorithm for `⟨3, 3, m⟩` matrix multiplication has rank at least `6 * m + 1`. -/
theorem rank_3_3_m_ge (K : Type*) [Field K] (m r : ℕ) (hm : 1 ≤ m)
    (h : RankLE K 3 3 m r) : 6 * m + 1 ≤ r := by
  have hL : RankLE (AlgebraicClosure K) 3 3 m r := rankLE_algClosure h
  rcases hL with ⟨algo0⟩
  obtain ⟨r', hr'le, algo1, hα1⟩ := algo0.exists_nonzero_alpha
  obtain ⟨S, T, hd0, hstrong⟩ := strong_normalization algo1 hα1
  let algo := algo1.changeBasis S T
  have hQ_dim := finrank_KModJ (dn := 2) (dl := 2) algo hstrong
  have hmaster := master_inequality (dn := 2) (dl := 2) algo hd0 hstrong
  set rkL := Module.finrank (AlgebraicClosure K) (LinearMap.range (sumMap (FMap algo)))
  set rkH := Module.finrank (AlgebraicClosure K) (LinearMap.range (skewAug (FMap algo)))
  by_cases hDelta : rkL + 2 ≤ 2 * rkH
  · omega
  · have hlem12 := n3_nullity_le_one (dl := 2) algo hd0 hstrong (by omega)
    have hrkL_le : rkL ≤ Module.finrank (AlgebraicClosure K) (KModJ algo) :=
      Submodule.finrank_mono (range_sumMap_le_KModJ algo)
    omega

/-- **Theorem B (Universal 3-Parameter `⟨n, l, m⟩` Lower Bound over Every Field `K`)**:
For EVERY field `K` (finite or infinite, arbitrary characteristic including char 2), EVERY `n ≥ 4`,
EVERY `l ≥ 3`, and EVERY `m` with `n - 1 ≤ (l - 1) * m`,
any bilinear algorithm for `⟨n, l, m⟩` matrix multiplication has rank at least `(n + l) * m + n - 2`. -/
theorem rank_n_l_m_ge (K : Type*) [Field K] (n l m r : ℕ)
    (hn : 4 ≤ n) (hl : 3 ≤ l) (hdim : n - 1 ≤ (l - 1) * m)
    (h : RankLE K n l m r) : (n + l) * m + n - 2 ≤ r := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 3 := ⟨l - 3, by omega⟩
  have hdim' : k + 3 ≤ (j + 2) * m := by
    have h1 : k + 4 - 1 = k + 3 := by omega
    have h2 : j + 3 - 1 = j + 2 := by omega
    rwa [h1, h2] at hdim
  have hL : RankLE (AlgebraicClosure K) ((k + 3) + 1) ((j + 2) + 1) m r := rankLE_algClosure h
  rcases hL with ⟨algo0⟩
  obtain ⟨r', hr'le, algo1, hα1⟩ := algo0.exists_nonzero_alpha
  obtain ⟨S, T, hd0, hstrong⟩ := strong_normalization algo1 hα1
  let algo := algo1.changeBasis S T
  have hmaster := master_inequality (dn := k + 3) (dl := j + 2) algo hd0 hstrong
  have hrkL_ge := finrank_sumMap_ge_dn (dn := k + 3) (dl := j + 2) algo hd0 hstrong (by omega)
  obtain ⟨γ, hγ_ne, hρ_ge⟩ :=
    exists_comb_finrank_ge_dn (dn := k + 3) (dl := j + 2) algo hd0 hstrong (by omega) hdim'
  have hlem13 := two_mul_finrank_skewAug_ge_comb (by omega : 2 ≤ k + 3) (FMap algo) γ hγ_ne
  have hksub : (k + 3) - 2 = k + 1 := by omega
  rw [hksub] at hlem13
  have hr'ge := theoremB_nat_arith k j m r'
    (Module.finrank (AlgebraicClosure K) (LinearMap.range (sumMap (FMap algo))))
    (Module.finrank (AlgebraicClosure K) (LinearMap.range (skewAug (FMap algo))))
    (Module.finrank (AlgebraicClosure K) (LinearMap.range (∑ i : Fin (k + 3), γ i • FMap algo i)))
    hmaster hlem13 hρ_ge hrkL_ge
  have hgoal_eq : (k + 4 + (j + 3)) * m + (k + 4) - 2 = (k + j + 7) * m + (k + 2) := by
    have : k + 4 + (j + 3) = k + j + 7 := by omega
    rw [this]; omega
  rw [hgoal_eq]
  exact le_trans hr'ge hr'le

end MatmulLB
