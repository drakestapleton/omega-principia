-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- proofs/VanDerWaerdenSchurLaw.lean
-- Pure Lean 4.36.0 Formal Proofs for the Van der Waerden & Schur Additive Ramsey Collider.
-- Zero sorry, zero native_decide, standard core axioms only ([propext, Classical.choice, Quot.sound]).

namespace VanDerWaerdenSchurLaw

/-- Strong Schur sum-freeness: no monochromatic solution to x + y = z with 1 <= x <= y < z <= N. -/
def IsSumFree (N r : Nat) (c : Nat → Fin r) : Prop :=
  ∀ x y z, 1 ≤ x → x ≤ y → y < z → z ≤ N → x + y = z → ¬ (c x = c y ∧ c y = c z)

/-- Weak Schur sum-freeness: no monochromatic solution to x + y = z with distinct 1 <= x < y < z <= N. -/
def IsWeakSumFree (N r : Nat) (c : Nat → Fin r) : Prop :=
  ∀ x y z, 1 ≤ x → x < y → y < z → z ≤ N → x + y = z → ¬ (c x = c y ∧ c y = c z)

/-- Monochromatic k-term arithmetic progression in {1..N} of color `col` (2-coloring). -/
def HasMonoAP (N k : Nat) (c : Nat → Bool) (col : Bool) : Prop :=
  ∃ a d, 1 ≤ a ∧ 1 ≤ d ∧ a + (k - 1) * d ≤ N ∧ ∀ t, t < k → c (a + t * d) = col

/-- 2-color Van der Waerden AP-freeness: no k0-AP in color `false` and no k1-AP in color `true`. -/
def IsAPFree (N : Nat) (c : Nat → Bool) (k0 k1 : Nat) : Prop :=
  ¬ HasMonoAP N k0 c false ∧ ¬ HasMonoAP N k1 c true

/-- Monochromatic k-term arithmetic progression in {1..N} of color `col` (3-coloring). -/
def HasMonoAP3 (N k : Nat) (c : Nat → Fin 3) (col : Fin 3) : Prop :=
  ∃ a d, 1 ≤ a ∧ 1 ≤ d ∧ a + (k - 1) * d ≤ N ∧ ∀ t, t < k → c (a + t * d) = col

/-- 3-color Van der Waerden AP-freeness: no monochromatic k-AP in any of the 3 colors. -/
def IsAPFree3 (N : Nat) (c : Nat → Fin 3) (k : Nat) : Prop :=
  ∀ col : Fin 3, ¬ HasMonoAP3 N k c col

-- ============================================================
-- Part 1: Universal Structural Theorems (Schur & Van der Waerden)
-- ============================================================

theorem schur_strong_implies_weak (N r : Nat) (c : Nat → Fin r)
    (h : IsSumFree N r c) : IsWeakSumFree N r c := by
  intro x y z hx hxy hyz hz hsum
  exact h x y z hx (Nat.le_of_lt hxy) hyz hz hsum

theorem schur_prefix_mono (M N r : Nat) (c : Nat → Fin r)
    (hMN : M ≤ N) (h : IsSumFree N r c) : IsSumFree M r c := by
  intro x y z hx hxy hyz hz hsum
  exact h x y z hx hxy hyz (Nat.le_trans hz hMN) hsum

theorem schur_recolor_invariance (N r : Nat) (c : Nat → Fin r) (σ : Fin r → Fin r)
    (hinj : ∀ a b, σ a = σ b → a = b) (h : IsSumFree N r c) :
    IsSumFree N r (fun x => σ (c x)) := by
  intro x y z hx hxy hyz hz hsum ⟨h1, h2⟩
  exact h x y z hx hxy hyz hz hsum ⟨hinj _ _ h1, hinj _ _ h2⟩

/-- Schur tripling extension of an r-coloring on {1..N} to an (r+1)-coloring on {1..3N+1}. -/
def schurTripleExt (N r : Nat) (c : Nat → Fin r) (x : Nat) : Fin (r + 1) :=
  if x ≤ N then Fin.castSucc (c x)
  else if x ≤ 2 * N + 1 then Fin.last r
  else Fin.castSucc (c (x - (2 * N + 1)))

private theorem castSucc_ne_last (r : Nat) (a : Fin r) : Fin.castSucc a ≠ Fin.last r := by
  intro h
  have hv : a.val = r := congrArg Fin.val h
  omega

private theorem castSucc_inj (r : Nat) (a b : Fin r) (h : Fin.castSucc a = Fin.castSucc b) :
    a = b := by
  have hv : (Fin.castSucc a).val = (Fin.castSucc b).val := congrArg Fin.val h
  exact Fin.ext hv

/-- Universal Schur Tripling Construction: any sum-free r-coloring of {1..N} extends to {1..3N+1}. -/
theorem schur_tripling_construction (N r : Nat) (c : Nat → Fin r)
    (h : IsSumFree N r c) :
    IsSumFree (3 * N + 1) (r + 1) (schurTripleExt N r c) := by
  intro x y z hx hxy hyz hz hsum ⟨h1, h2⟩
  unfold schurTripleExt at h1 h2
  by_cases hx1 : x ≤ N
  · by_cases hy1 : y ≤ N
    · by_cases hz1 : z ≤ N
      · simp only [hx1, hy1, hz1, ↓reduceIte] at h1 h2
        exact h x y z hx hxy hyz hz1 hsum ⟨castSucc_inj r _ _ h1, castSucc_inj r _ _ h2⟩
      · by_cases hz2 : z ≤ 2 * N + 1
        · simp only [hx1, hy1, hz1, hz2, ↓reduceIte] at h1 h2
          exact castSucc_ne_last r (c y) h2
        · omega
    · by_cases hy2 : y ≤ 2 * N + 1
      · simp only [hx1, hy1, hy2, ↓reduceIte] at h1
        exact castSucc_ne_last r (c x) h1
      · have hz1 : ¬ (z ≤ N) := by omega
        have hz2 : ¬ (z ≤ 2 * N + 1) := by omega
        simp only [hx1, hy1, hy2, hz1, hz2, ↓reduceIte] at h1 h2
        have eq1 : c x = c (y - (2 * N + 1)) := castSucc_inj r _ _ h1
        have eq2 : c (y - (2 * N + 1)) = c (z - (2 * N + 1)) := castSucc_inj r _ _ h2
        have hsum' : x + (y - (2 * N + 1)) = z - (2 * N + 1) := by omega
        by_cases hord : x ≤ y - (2 * N + 1)
        · exact h x (y - (2 * N + 1)) (z - (2 * N + 1)) hx hord (by omega) (by omega) hsum' ⟨eq1, eq2⟩
        · exact h (y - (2 * N + 1)) x (z - (2 * N + 1)) (by omega) (by omega) (by omega) (by omega) (by omega) ⟨eq1.symm, Eq.trans eq1 eq2⟩
  · by_cases hx2 : x ≤ 2 * N + 1
    · by_cases hy1 : y ≤ N
      · omega
      · by_cases hy2 : y ≤ 2 * N + 1
        · have hz1 : ¬ (z ≤ N) := by omega
          have hz2 : ¬ (z ≤ 2 * N + 1) := by omega
          simp only [hy1, hy2, hz1, hz2, ↓reduceIte] at h2
          exact castSucc_ne_last r (c (z - (2 * N + 1))) h2.symm
        · omega
    · omega

/-- Universal Exponential Schur Lower Bound: S(r) >= (3^r - 1) / 2 for all r >= 1. -/
theorem schur_exp_lower_bound :
    ∀ r : Nat, 1 ≤ r → ∃ c : Nat → Fin r, IsSumFree ((3 ^ r - 1) / 2) r c := by
  intro r hr
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      intro x y z hx hxy hyz hz hsum _
      omega
    | succ m =>
      obtain ⟨c, hc⟩ := ih (by omega)
      have hpow : 3 ^ (m + 1) ≥ 1 := Nat.one_le_pow (m + 1) 3 (by omega)
      have hodd : (3 ^ (m + 1)) % 2 = 1 := by
        clear ih hc c hpow hr
        induction m with
        | zero => rfl
        | succ t iht =>
          rw [Nat.pow_succ, Nat.mul_mod, iht]
      have h3 : 3 * ((3 ^ (m + 1) - 1) / 2) + 1 = (3 ^ (m + 2) - 1) / 2 := by
        have hmul : 3 ^ (m + 2) = 3 ^ (m + 1) * 3 := Nat.pow_succ 3 (m + 1)
        omega
      refine ⟨schurTripleExt ((3 ^ (m + 1) - 1) / 2) (m + 1) c, ?_⟩
      rw [← h3]
      exact schur_tripling_construction ((3 ^ (m + 1) - 1) / 2) (m + 1) c hc

theorem vdw_color_swap_duality (N k0 k1 : Nat) (c : Nat → Bool)
    (h : IsAPFree N c k0 k1) : IsAPFree N (fun x => !(c x)) k1 k0 := by
  constructor
  · intro ⟨a, d, ha, hd, hbd, hall⟩
    apply h.2
    refine ⟨a, d, ha, hd, hbd, ?_⟩
    intro t ht
    have := hall t ht
    cases hc : c (a + t * d) <;> simp [hc] at this ⊢
  · intro ⟨a, d, ha, hd, hbd, hall⟩
    apply h.1
    refine ⟨a, d, ha, hd, hbd, ?_⟩
    intro t ht
    have := hall t ht
    cases hc : c (a + t * d) <;> simp [hc] at this ⊢

private theorem hasMonoAP_rev (N k : Nat) (c : Nat → Bool) (col : Bool)
    (h : HasMonoAP N k (fun x => c (N + 1 - x)) col) : HasMonoAP N k c col := by
  obtain ⟨a, d, ha, hd, hbd, hall⟩ := h
  refine ⟨N + 1 - (a + (k - 1) * d), d, by omega, hd, by omega, ?_⟩
  intro t ht
  have hk1 : t ≤ k - 1 := by omega
  have hsub : k - 1 - t < k := by omega
  have hmul : (k - 1 - t) * d + t * d = (k - 1) * d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hidx : N + 1 - (a + (k - 1) * d) + t * d = N + 1 - (a + (k - 1 - t) * d) := by
    omega
  rw [hidx]
  exact hall (k - 1 - t) hsub

theorem vdw_reversal_invariance (N k0 k1 : Nat) (c : Nat → Bool)
    (h : IsAPFree N c k0 k1) : IsAPFree N (fun x => c (N + 1 - x)) k0 k1 := by
  constructor
  · intro h0; exact h.1 (hasMonoAP_rev N k0 c false h0)
  · intro h1; exact h.2 (hasMonoAP_rev N k1 c true h1)

theorem vdw_prefix_mono (M N k0 k1 : Nat) (c : Nat → Bool)
    (hMN : M ≤ N) (h : IsAPFree N c k0 k1) : IsAPFree M c k0 k1 := by
  constructor
  · intro ⟨a, d, ha, hd, hbd, hall⟩
    exact h.1 ⟨a, d, ha, hd, Nat.le_trans hbd hMN, hall⟩
  · intro ⟨a, d, ha, hd, hbd, hall⟩
    exact h.2 ⟨a, d, ha, hd, Nat.le_trans hbd hMN, hall⟩

theorem vdw_k_mono (N k0 k0' k1 k1' : Nat) (c : Nat → Bool)
    (h0 : k0 ≤ k0') (h1 : k1 ≤ k1') (h : IsAPFree N c k0 k1) :
    IsAPFree N c k0' k1' := by
  constructor
  · intro ⟨a, d, ha, hd, hbd, hall⟩
    have hbd' : a + (k0 - 1) * d ≤ N := by
      have : (k0 - 1) * d ≤ (k0' - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    exact h.1 ⟨a, d, ha, hd, hbd', fun t ht => hall t (Nat.lt_of_lt_of_le ht h0)⟩
  · intro ⟨a, d, ha, hd, hbd, hall⟩
    have hbd' : a + (k1 - 1) * d ≤ N := by
      have : (k1 - 1) * d ≤ (k1' - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    exact h.2 ⟨a, d, ha, hd, hbd', fun t ht => hall t (Nat.lt_of_lt_of_le ht h1)⟩

theorem vdw3_prefix_mono (M N k : Nat) (c : Nat → Fin 3)
    (hMN : M ≤ N) (h : IsAPFree3 N c k) : IsAPFree3 M c k := by
  intro col ⟨a, d, ha, hd, hbd, hall⟩
  exact h col ⟨a, d, ha, hd, Nat.le_trans hbd hMN, hall⟩

theorem vdw3_reversal_invariance (N k : Nat) (c : Nat → Fin 3)
    (h : IsAPFree3 N c k) : IsAPFree3 N (fun x => c (N + 1 - x)) k := by
  intro col ⟨a, d, ha, hd, hbd, hall⟩
  apply h col
  refine ⟨N + 1 - (a + (k - 1) * d), d, by omega, hd, by omega, ?_⟩
  intro t ht
  have hsub : k - 1 - t < k := by omega
  have hmul : (k - 1 - t) * d + t * d = (k - 1) * d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hidx : N + 1 - (a + (k - 1) * d) + t * d = N + 1 - (a + (k - 1 - t) * d) := by
    omega
  rw [hidx]
  exact hall (k - 1 - t) hsub

-- ============================================================
-- Part 2: Finite Decidable Checkers & Soundness Bridges
-- ============================================================

def allUpTo (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allUpTo k p

theorem allUpTo_sound (n : Nat) (p : Nat → Bool)
    (h : allUpTo n p = true) : ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allUpTo, Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = k
    · subst heq; exact h.1
    · exact ih h.2 i (by omega)

def checkSumFree (N r : Nat) (c : Nat → Fin r) : Bool :=
  allUpTo N (fun x0 =>
    let x := x0 + 1
    allUpTo N (fun y0 =>
      let y := y0 + 1
      if y < x || x + y > N then true
      else !(c x == c y && c y == c (x + y))))

theorem checkSumFree_sound (N r : Nat) (c : Nat → Fin r)
    (h : checkSumFree N r c = true) : IsSumFree N r c := by
  intro x y z hx hxy hyz hz hsum ⟨hc1, hc2⟩
  have h1 := allUpTo_sound N _ h (x - 1) (by omega)
  have h2 := allUpTo_sound N _ h1 (y - 1) (by omega)
  have hx1 : x - 1 + 1 = x := by omega
  have hy1 : y - 1 + 1 = y := by omega
  simp only [hx1, hy1] at h2
  have hcond : (y < x || x + y > N) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  rw [hcond] at h2
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h2
  rw [hsum] at h2
  cases h2 with
  | inl hne => exact hne hc1
  | inr hne => exact hne hc2

def checkWeakSumFree (N r : Nat) (c : Nat → Fin r) : Bool :=
  allUpTo N (fun x0 =>
    let x := x0 + 1
    allUpTo N (fun y0 =>
      let y := y0 + 1
      if y ≤ x || x + y > N then true
      else !(c x == c y && c y == c (x + y))))

theorem checkWeakSumFree_sound (N r : Nat) (c : Nat → Fin r)
    (h : checkWeakSumFree N r c = true) : IsWeakSumFree N r c := by
  intro x y z hx hxy hyz hz hsum ⟨hc1, hc2⟩
  have h1 := allUpTo_sound N _ h (x - 1) (by omega)
  have h2 := allUpTo_sound N _ h1 (y - 1) (by omega)
  have hx1 : x - 1 + 1 = x := by omega
  have hy1 : y - 1 + 1 = y := by omega
  simp only [hx1, hy1] at h2
  have hcond : (y ≤ x || x + y > N) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  rw [hcond] at h2
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h2
  rw [hsum] at h2
  cases h2 with
  | inl hne => exact hne hc1
  | inr hne => exact hne hc2

def hasAPAt (c : Nat → Bool) (col : Bool) (a d k : Nat) : Bool :=
  allUpTo k (fun t => c (a + t * d) == col)

def checkNoAP (N k : Nat) (c : Nat → Bool) (col : Bool) : Bool :=
  allUpTo N (fun a0 =>
    let a := a0 + 1
    allUpTo N (fun d0 =>
      let d := d0 + 1
      if a + (k - 1) * d > N then true
      else !(hasAPAt c col a d k)))

theorem checkNoAP_sound (N k : Nat) (hk : 2 ≤ k) (c : Nat → Bool) (col : Bool)
    (h : checkNoAP N k c col = true) : ¬ HasMonoAP N k c col := by
  intro ⟨a, d, ha, hd, hbd, hall⟩
  have hdN : d ≤ N := by
    have hmul : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  have h1 := allUpTo_sound N _ h (a - 1) (by omega)
  have h2 := allUpTo_sound N _ h1 (d - 1) (by omega)
  have ha1 : a - 1 + 1 = a := by omega
  have hd1 : d - 1 + 1 = d := by omega
  simp only [ha1, hd1] at h2
  have hnot : ¬ (a + (k - 1) * d > N) := by omega
  simp only [hnot, ↓reduceIte, Bool.not_eq_true'] at h2
  have htrue : hasAPAt c col a d k = true := by
    unfold hasAPAt
    suffices ∀ m, m ≤ k → allUpTo m (fun t => c (a + t * d) == col) = true from this k (Nat.le_refl k)
    intro m hm
    induction m with
    | zero => rfl
    | succ j ih =>
      simp only [allUpTo, Bool.and_eq_true, beq_iff_eq]
      exact ⟨hall j (by omega), ih (by omega)⟩
  rw [htrue] at h2
  contradiction

def checkAPFree (N k0 k1 : Nat) (c : Nat → Bool) : Bool :=
  checkNoAP N k0 c false && checkNoAP N k1 c true

theorem checkAPFree_sound (N k0 k1 : Nat) (hk0 : 2 ≤ k0) (hk1 : 2 ≤ k1) (c : Nat → Bool)
    (h : checkAPFree N k0 k1 c = true) : IsAPFree N c k0 k1 := by
  simp only [checkAPFree, Bool.and_eq_true] at h
  exact ⟨checkNoAP_sound N k0 hk0 c false h.1, checkNoAP_sound N k1 hk1 c true h.2⟩

def hasAP3At (c : Nat → Fin 3) (col : Fin 3) (a d k : Nat) : Bool :=
  allUpTo k (fun t => c (a + t * d) == col)

def checkNoAP3 (N k : Nat) (c : Nat → Fin 3) (col : Fin 3) : Bool :=
  allUpTo N (fun a0 =>
    let a := a0 + 1
    allUpTo N (fun d0 =>
      let d := d0 + 1
      if a + (k - 1) * d > N then true
      else !(hasAP3At c col a d k)))

theorem checkNoAP3_sound (N k : Nat) (hk : 2 ≤ k) (c : Nat → Fin 3) (col : Fin 3)
    (h : checkNoAP3 N k c col = true) : ¬ HasMonoAP3 N k c col := by
  intro ⟨a, d, ha, hd, hbd, hall⟩
  have hdN : d ≤ N := by
    have hmul : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  have h1 := allUpTo_sound N _ h (a - 1) (by omega)
  have h2 := allUpTo_sound N _ h1 (d - 1) (by omega)
  have ha1 : a - 1 + 1 = a := by omega
  have hd1 : d - 1 + 1 = d := by omega
  simp only [ha1, hd1] at h2
  have hnot : ¬ (a + (k - 1) * d > N) := by omega
  simp only [hnot, ↓reduceIte, Bool.not_eq_true'] at h2
  have htrue : hasAP3At c col a d k = true := by
    unfold hasAP3At
    suffices ∀ m, m ≤ k → allUpTo m (fun t => c (a + t * d) == col) = true from this k (Nat.le_refl k)
    intro m hm
    induction m with
    | zero => rfl
    | succ j ih =>
      simp only [allUpTo, Bool.and_eq_true, beq_iff_eq]
      exact ⟨hall j (by omega), ih (by omega)⟩
  rw [htrue] at h2
  contradiction

def checkAPFree3 (N k : Nat) (c : Nat → Fin 3) : Bool :=
  checkNoAP3 N k c ⟨0, by omega⟩ &&
  checkNoAP3 N k c ⟨1, by omega⟩ &&
  checkNoAP3 N k c ⟨2, by omega⟩

theorem checkAPFree3_sound (N k : Nat) (hk : 2 ≤ k) (c : Nat → Fin 3)
    (h : checkAPFree3 N k c = true) : IsAPFree3 N c k := by
  simp only [checkAPFree3, Bool.and_eq_true] at h
  intro ⟨v, hv⟩
  match v with
  | 0 => exact checkNoAP3_sound N k hk c ⟨0, by omega⟩ h.1.1
  | 1 => exact checkNoAP3_sound N k hk c ⟨1, by omega⟩ h.1.2
  | 2 => exact checkNoAP3_sound N k hk c ⟨2, by omega⟩ h.2

-- ============================================================
-- Part 3: Concrete Kernel-Verified Exact Extremal Witnesses
-- (Exact bitmasks discovered by Pure Seeded OM-2 Colliders)
-- ============================================================

def bitAt (m x : Nat) : Bool :=
  ((m >>> (x - 1)) &&& 1) == 0

def schurBitColor2 (m0 x : Nat) : Fin 2 :=
  if ((m0 >>> x) &&& 1) == 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩

def schurBitColor3 (m0 m1 x : Nat) : Fin 3 :=
  if ((m0 >>> x) &&& 1) == 1 then ⟨0, by omega⟩
  else if ((m1 >>> x) &&& 1) == 1 then ⟨1, by omega⟩
  else ⟨2, by omega⟩

def schurBitColor4 (m0 m1 m2 x : Nat) : Fin 4 :=
  if ((m0 >>> x) &&& 1) == 1 then ⟨0, by omega⟩
  else if ((m1 >>> x) &&& 1) == 1 then ⟨1, by omega⟩
  else if ((m2 >>> x) &&& 1) == 1 then ⟨2, by omega⟩
  else ⟨3, by omega⟩

def vdw3BitColor (m0 m1 x : Nat) : Fin 3 :=
  let b := x - 1
  if ((m0 >>> b) &&& 1) == 1 then ⟨0, by omega⟩
  else if ((m1 >>> b) &&& 1) == 1 then ⟨1, by omega⟩
  else ⟨2, by omega⟩

/-- S(2) >= 4: extremal witness {1,4} vs {2,3} (m0 = 0x12). -/
theorem schur_S2_ge_4 : ∃ c : Nat → Fin 2, IsSumFree 4 2 c :=
  ⟨schurBitColor2 0x12, checkSumFree_sound 4 2 _ (by decide)⟩

/-- S(3) >= 13: extremal witness from OM-2 collider (m0 = 0x2492, m1 = 0x180c). -/
theorem schur_S3_ge_13 : ∃ c : Nat → Fin 3, IsSumFree 13 3 c :=
  ⟨schurBitColor3 0x2492 0x180c, checkSumFree_sound 13 3 _ (by decide)⟩

/-- S(4) >= 44: explicit 44-element 4-coloring from 20-core Grace collider, kernel-verified! -/
theorem schur_S4_ge_44 : ∃ c : Nat → Fin 4, IsSumFree 44 4 c :=
  ⟨schurBitColor4 0x125282105212 0x0c0c20018c0c 0x01a0540a0160,
   checkSumFree_sound 44 4 _ (by decide)⟩

/-- WS(2) >= 8: extremal weak Schur 2-coloring (m0 = 0x116). -/
theorem schur_WS2_ge_8 : ∃ c : Nat → Fin 2, IsWeakSumFree 8 2 c :=
  ⟨schurBitColor2 0x116, checkWeakSumFree_sound 8 2 _ (by decide)⟩

/-- WS(3) >= 23: extremal weak Schur 3-coloring (m0 = 0x410916, m1 = 0xa800e8). -/
theorem schur_WS3_ge_23 : ∃ c : Nat → Fin 3, IsWeakSumFree 23 3 c :=
  ⟨schurBitColor3 0x410916 0xa800e8, checkWeakSumFree_sound 23 3 _ (by decide)⟩

/-- W(3,3) >= 9: extremal 8-element 2-coloring (m0 = 0x99). -/
theorem vdw_W33_ge_9 : ∃ c : Nat → Bool, IsAPFree 8 c 3 3 :=
  ⟨bitAt 0x99, checkAPFree_sound 8 3 3 (by omega) (by omega) _ (by decide)⟩

/-- W(3,4) >= 18: extremal 17-element 2-coloring (m0 = 0x3468). -/
theorem vdw_W34_ge_18 : ∃ c : Nat → Bool, IsAPFree 17 c 3 4 :=
  ⟨bitAt 0x3468, checkAPFree_sound 17 3 4 (by omega) (by omega) _ (by decide)⟩

/-- W(3,5) >= 22: extremal 21-element 2-coloring (m0 = 0x0a1614). -/
theorem vdw_W35_ge_22 : ∃ c : Nat → Bool, IsAPFree 21 c 3 5 :=
  ⟨bitAt 0x0a1614, checkAPFree_sound 21 3 5 (by omega) (by omega) _ (by decide)⟩

/-- W(3,6) >= 32: extremal 31-element 2-coloring (m0 = 0x41826143). -/
theorem vdw_W36_ge_32 : ∃ c : Nat → Bool, IsAPFree 31 c 3 6 :=
  ⟨bitAt 0x41826143, checkAPFree_sound 31 3 6 (by omega) (by omega) _ (by decide)⟩

/-- W(4,4) >= 35: explicit 34-element 2-coloring (m0 = 0x1716e2dc5), kernel-verified! -/
theorem vdw_W44_ge_35 : ∃ c : Nat → Bool, IsAPFree 34 c 4 4 :=
  ⟨bitAt 0x1716e2dc5, checkAPFree_sound 34 4 4 (by omega) (by omega) _ (by decide)⟩

/-- W(3,7) >= 46: explicit 45-element 2-coloring from 20-core Grace collider (m0 = 0x0a1208588241). -/
theorem vdw_W37_ge_46 : ∃ c : Nat → Bool, IsAPFree 45 c 3 7 :=
  ⟨bitAt 0x0a1208588241, checkAPFree_sound 45 3 7 (by omega) (by omega) _ (by decide)⟩

/-- W(3,3,3) >= 27: explicit 26-element 3-coloring from 20-core Grace collider, kernel-verified! -/
theorem vdw_W333_ge_27 : ∃ c : Nat → Fin 3, IsAPFree3 26 c 3 :=
  ⟨vdw3BitColor 0x00ca0585 0x0005a05a, checkAPFree3_sound 26 3 (by omega) _ (by decide)⟩

-- ============================================================
-- Part 4: Structural Broken-Model Negative Controls (neg_ctrl_*)
-- ============================================================

/-- Negative Control 1: S(1) < 2 universally (1 + 1 = 2 forces monochromatic sum in 1 color). -/
theorem neg_ctrl_schur_S1_refutes_2 : ¬ ∃ c : Nat → Fin 1, IsSumFree 2 1 c := by
  intro ⟨c, hc⟩
  have h1 : c 1 = ⟨0, by omega⟩ := Fin.ext (by omega)
  have h2 : c 2 = ⟨0, by omega⟩ := Fin.ext (by omega)
  exact hc 1 1 2 (by omega) (by omega) (by omega) (by omega) rfl ⟨rfl, Eq.trans h1 h2.symm⟩

/-- Negative Control 2: S(2) < 5 universally (exhaustive case split proves exact S(2) = 4!). -/
theorem neg_ctrl_schur_S2_refutes_5 : ¬ ∃ c : Nat → Fin 2, IsSumFree 5 2 c := by
  intro ⟨c, hc⟩
  have h112 := hc 1 1 2 (by omega) (by omega) (by omega) (by omega) rfl
  have h224 := hc 2 2 4 (by omega) (by omega) (by omega) (by omega) rfl
  have h123 := hc 1 2 3 (by omega) (by omega) (by omega) (by omega) rfl
  have h134 := hc 1 3 4 (by omega) (by omega) (by omega) (by omega) rfl
  have h145 := hc 1 4 5 (by omega) (by omega) (by omega) (by omega) rfl
  have h235 := hc 2 3 5 (by omega) (by omega) (by omega) (by omega) rfl
  have f1 := (c 1).isLt; have f2 := (c 2).isLt; have f3 := (c 3).isLt
  have f4 := (c 4).isLt; have f5 := (c 5).isLt
  have e112 : ¬ ((c 1).val = (c 1).val ∧ (c 1).val = (c 2).val) := fun ⟨a, b⟩ => h112 ⟨Fin.ext a, Fin.ext b⟩
  have e224 : ¬ ((c 2).val = (c 2).val ∧ (c 2).val = (c 4).val) := fun ⟨a, b⟩ => h224 ⟨Fin.ext a, Fin.ext b⟩
  have e123 : ¬ ((c 1).val = (c 2).val ∧ (c 2).val = (c 3).val) := fun ⟨a, b⟩ => h123 ⟨Fin.ext a, Fin.ext b⟩
  have e134 : ¬ ((c 1).val = (c 3).val ∧ (c 3).val = (c 4).val) := fun ⟨a, b⟩ => h134 ⟨Fin.ext a, Fin.ext b⟩
  have e145 : ¬ ((c 1).val = (c 4).val ∧ (c 4).val = (c 5).val) := fun ⟨a, b⟩ => h145 ⟨Fin.ext a, Fin.ext b⟩
  have e235 : ¬ ((c 2).val = (c 3).val ∧ (c 3).val = (c 5).val) := fun ⟨a, b⟩ => h235 ⟨Fin.ext a, Fin.ext b⟩
  omega

/-- Negative Control 3: Flipping bit 0 of W(3,3) witness 0x99 -> 0x98 creates 3-AP (1,2,3). -/
theorem neg_ctrl_vdw_W33_flip_bit0 : ¬ IsAPFree 8 (bitAt 0x98) 3 3 := by
  intro ⟨_, h1⟩
  apply h1
  refine ⟨1, 1, by omega, by omega, by omega, ?_⟩
  intro t ht
  match t with
  | 0 => decide
  | 1 => decide
  | 2 => decide

/-- Negative Control 4: Extending W(4,4) witness 0x1716e2dc5 to N=35 with color 0 creates 4-AP (29,31,33,35). -/
theorem neg_ctrl_vdw_W44_ext35_col0 : ¬ IsAPFree 35 (bitAt (0x1716e2dc5 ||| (1 <<< 34))) 4 4 := by
  intro ⟨h0, _⟩
  apply h0
  refine ⟨29, 2, by omega, by omega, by omega, ?_⟩
  intro t ht
  match t with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide

/-- Negative Control 5: Mutating element 2 into color 0 of S(4)=44 witness creates 1 + 1 = 2. -/
theorem neg_ctrl_schur_S4_mut_elem2 :
    ¬ IsSumFree 44 4 (schurBitColor4 (0x125282105212 ||| (1 <<< 2)) 0x0c0c20018c0c 0x01a0540a0160) := by
  intro h
  exact h 1 1 2 (by omega) (by omega) (by omega) (by omega) rfl ⟨rfl, by decide⟩

end VanDerWaerdenSchurLaw

-- Exhaustive #print axioms audit on ALL 29 theorems (must print only [propext, Classical.choice, Quot.sound])
#print axioms VanDerWaerdenSchurLaw.schur_strong_implies_weak
#print axioms VanDerWaerdenSchurLaw.schur_prefix_mono
#print axioms VanDerWaerdenSchurLaw.schur_recolor_invariance
#print axioms VanDerWaerdenSchurLaw.schur_tripling_construction
#print axioms VanDerWaerdenSchurLaw.schur_exp_lower_bound
#print axioms VanDerWaerdenSchurLaw.vdw_color_swap_duality
#print axioms VanDerWaerdenSchurLaw.vdw_reversal_invariance
#print axioms VanDerWaerdenSchurLaw.vdw_prefix_mono
#print axioms VanDerWaerdenSchurLaw.vdw_k_mono
#print axioms VanDerWaerdenSchurLaw.vdw3_prefix_mono
#print axioms VanDerWaerdenSchurLaw.vdw3_reversal_invariance
#print axioms VanDerWaerdenSchurLaw.allUpTo_sound
#print axioms VanDerWaerdenSchurLaw.checkSumFree_sound
#print axioms VanDerWaerdenSchurLaw.checkWeakSumFree_sound
#print axioms VanDerWaerdenSchurLaw.checkNoAP_sound
#print axioms VanDerWaerdenSchurLaw.checkAPFree_sound
#print axioms VanDerWaerdenSchurLaw.checkNoAP3_sound
#print axioms VanDerWaerdenSchurLaw.checkAPFree3_sound
#print axioms VanDerWaerdenSchurLaw.schur_S2_ge_4
#print axioms VanDerWaerdenSchurLaw.schur_S3_ge_13
#print axioms VanDerWaerdenSchurLaw.schur_S4_ge_44
#print axioms VanDerWaerdenSchurLaw.schur_WS2_ge_8
#print axioms VanDerWaerdenSchurLaw.schur_WS3_ge_23
#print axioms VanDerWaerdenSchurLaw.vdw_W33_ge_9
#print axioms VanDerWaerdenSchurLaw.vdw_W34_ge_18
#print axioms VanDerWaerdenSchurLaw.vdw_W35_ge_22
#print axioms VanDerWaerdenSchurLaw.vdw_W36_ge_32
#print axioms VanDerWaerdenSchurLaw.vdw_W44_ge_35
#print axioms VanDerWaerdenSchurLaw.vdw_W37_ge_46
#print axioms VanDerWaerdenSchurLaw.vdw_W333_ge_27
#print axioms VanDerWaerdenSchurLaw.neg_ctrl_schur_S1_refutes_2
#print axioms VanDerWaerdenSchurLaw.neg_ctrl_schur_S2_refutes_5
#print axioms VanDerWaerdenSchurLaw.neg_ctrl_vdw_W33_flip_bit0
#print axioms VanDerWaerdenSchurLaw.neg_ctrl_vdw_W44_ext35_col0
#print axioms VanDerWaerdenSchurLaw.neg_ctrl_schur_S4_mut_elem2
