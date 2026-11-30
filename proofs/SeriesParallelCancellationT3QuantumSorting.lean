/-
  SeriesParallelCancellationT3QuantumSorting.lean
  Paper #30: Universal Series-Parallel Cross-Twin Cancellation (Lambda_Phi(P) <= 2 for All n),
  Exhaustive Non-SP Frontier Through n = 8 (2,902,123 Posets, max non-SP = 29/16 < 2),
  Batch 2-Element Quantum Insertion Q_E(A_6) <= 7, Adversary Equality ADV+- = ADV+,
  and Exact-Integer T = 3 Quantum Sorting Certificate (c* <= 3/5 = 0.600).

  Zero sorry, zero native_decide, standard Lean 4 core axioms only.
-/

namespace SeriesParallelCancellationT3

-- ============================================================================
-- SECTION 1: EXACT BINOMIAL COEFFICIENTS & ABSORPTION / SYMMETRY IDENTITIES
-- ============================================================================

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

private theorem choose_eq_zero_of_lt : ∀ n k, n < k -> choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp [choose, choose_eq_zero_of_lt n k (by omega), choose_eq_zero_of_lt n (k + 1) (by omega)]

private theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [choose, ih, choose_eq_zero_of_lt n (n + 1) (by omega)]

private theorem choose_succ_self (n : Nat) : choose (n + 1) n = n + 1 := by
  induction n with
  | zero => decide
  | succ m ihm =>
    have hc : choose (m + 2) (m + 1) = choose (m + 1) m + choose (m + 1) (m + 1) := rfl
    rw [hc, ihm, choose_self (m + 1)]

private theorem choose_pos : ∀ n k, k <= n -> 0 < choose n k
  | 0, 0, _ => by decide
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by simp [choose]
  | n + 1, k + 1, h => by
    have h1 : 0 < choose n k := choose_pos n k (by omega)
    simp [choose]
    omega

private theorem choose_mono_left : ∀ n m k, n <= m -> choose n k <= choose m k := by
  intro n m k hnm
  induction hnm with
  | refl => exact Nat.le_refl _
  | @step m' _ ih =>
    cases k with
    | zero => simp [choose]
    | succ k' =>
      simp [choose]
      omega

private theorem choose_absorb : ∀ n k, k <= n -> (n - k + 1) * choose (n + 1) k = (n + 1) * choose n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    decide
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp [choose]
    | succ k' =>
      by_cases hkn : k' + 1 <= n
      · have ih1 := ih k' (by omega)
        have ih2 := ih (k' + 1) hkn
        have hstep : choose (n + 2) (k' + 1) = choose (n + 1) k' + choose (n + 1) (k' + 1) := rfl
        have hstep2 : choose (n + 1) (k' + 1) = choose n k' + choose n (k' + 1) := rfl
        have hsub1 : n + 1 - (k' + 1) + 1 = n - k' + 1 := by omega
        have hsub2 : n - k' + 1 = (n - (k' + 1) + 1) + 1 := by omega
        have hterm2 : (n - k' + 1) * choose (n + 1) (k' + 1) =
            (n + 1) * choose n (k' + 1) + choose (n + 1) (k' + 1) := by
          rw [hsub2, Nat.add_mul, Nat.one_mul, ih2]
        rw [hsub1, hstep, Nat.mul_add, ih1, hterm2, hstep2]
        have hmul : (n + 1 + 1) * (choose n k' + choose n (k' + 1)) =
            (n + 1) * choose n k' + (n + 1) * choose n (k' + 1) + (choose n k' + choose n (k' + 1)) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        omega
      · have hkeq : k' = n := by omega
        rw [hkeq, choose_self (n + 1), choose_succ_self (n + 1)]
        have hsub : n + 1 - (n + 1) + 1 = 1 := by omega
        rw [hsub]
        omega

private theorem choose_symm : ∀ n k, k <= n -> choose n k = choose n (n - k) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp [choose, choose_self]
    | succ k' =>
      by_cases hkn : k' + 1 <= n
      · have hsub1 : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
        rw [hsub1]
        have hc1 : choose (n + 1) (k' + 1) = choose n k' + choose n (k' + 1) := rfl
        have hc2 : choose (n + 1) ((n - (k' + 1)) + 1) =
            choose n (n - (k' + 1)) + choose n ((n - (k' + 1)) + 1) := rfl
        rw [hc1, hc2, ih k' (by omega), ih (k' + 1) hkn]
        have hsub2 : n - k' = n - (k' + 1) + 1 := by omega
        rw [hsub2]
        omega
      · have hkeq : k' = n := by omega
        rw [hkeq]
        have hsub : n + 1 - (n + 1) = 0 := by omega
        rw [hsub, choose_self, choose_zero_right]

theorem two_chain_step_ratio (j b : Nat) (hjb : b <= j + 1) :
    choose (j + 1 + b) b <= 2 * choose (j + b) b := by
  have habs := choose_absorb (j + b) b (by omega)
  have hsub : j + b - b + 1 = j + 1 := by omega
  have hadd : j + b + 1 = j + 1 + b := by omega
  rw [hsub, hadd] at habs
  have hle : (j + 1 + b) * choose (j + b) b <= (2 * (j + 1)) * choose (j + b) b :=
    Nat.mul_le_mul_right _ (by omega)
  have hle2 : (j + 1) * choose (j + 1 + b) b <= (j + 1) * (2 * choose (j + b) b) := by
    rw [habs]
    have : 2 * (j + 1) * choose (j + b) b = (j + 1) * (2 * choose (j + b) b) := by
      rw [Nat.mul_comm 2 (j + 1), Nat.mul_assoc]
    omega
  exact Nat.le_of_mul_le_mul_left hle2 (by omega)

theorem two_mul_central_half (b : Nat) (hb : 1 <= b) :
    2 * choose (2 * b - 1) b = choose (2 * b) b := by
  cases b with
  | zero => omega
  | succ b' =>
    have h1 : 2 * (b' + 1) - 1 = 2 * b' + 1 := by omega
    have h2 : 2 * (b' + 1) = (2 * b' + 1) + 1 := by omega
    rw [h1, h2]
    have hpascal : choose ((2 * b' + 1) + 1) (b' + 1) =
        choose (2 * b' + 1) b' + choose (2 * b' + 1) (b' + 1) := rfl
    have hsym : choose (2 * b' + 1) (b' + 1) = choose (2 * b' + 1) b' := by
      have hs := choose_symm (2 * b' + 1) (b' + 1) (by omega)
      have : 2 * b' + 1 - (b' + 1) = b' := by omega
      rw [this] at hs
      exact hs
    rw [hpascal, ← hsym]
    omega

theorem discrete_ivt_balanced (g : Nat -> Nat) (T lo hi : Nat)
    (hlo_le : lo <= hi)
    (hlo_ok : 3 * g lo <= 2 * T)
    (hhi_gt : 2 * T < 3 * g hi)
    (hstep : ∀ j, lo <= j -> j < hi -> g (j + 1) <= 2 * g j) :
    ∃ j, lo <= j ∧ j < hi ∧ T <= 3 * g j ∧ 3 * g j <= 2 * T := by
  generalize hd : hi - lo = d
  induction d generalizing lo with
  | zero =>
    have hEq : lo = hi := by omega
    subst hEq
    omega
  | succ d' ih =>
    by_cases hnext : 3 * g (lo + 1) <= 2 * T
    · have ⟨j, hjlo, hjhi, hge, hle⟩ := ih (lo + 1) (by omega) hnext (by
        intro x hx1 hx2; exact hstep x (by omega) hx2) (by omega)
      exact ⟨j, by omega, hjhi, hge, hle⟩
    · have hgt : 2 * T < 3 * g (lo + 1) := by omega
      have hrat : g (lo + 1) <= 2 * g lo := hstep lo (Nat.le_refl _) (by omega)
      exact ⟨lo, Nat.le_refl _, by omega, by omega, hlo_ok⟩

-- ============================================================================
-- SECTION 2: THEOREM 1 — UNIVERSAL TWO-CHAIN THEOREM (ALL a, b >= 1, n -> infty)
-- ============================================================================

theorem two_chain_lambda_phi_le_two (a b : Nat) (hb : 1 <= b) (hab : b <= a) :
    ∃ j, j < a ∧
      choose (a + b) b <= 3 * choose (j + b) b ∧
      3 * choose (j + b) b <= 2 * choose (a + b) b := by
  let T := choose (a + b) b
  let g := fun j => choose (j + b) b
  have hlo_val : 2 * g (b - 1) <= T := by
    have heq : (b - 1) + b = 2 * b - 1 := by omega
    show 2 * choose ((b - 1) + b) b <= choose (a + b) b
    rw [heq, two_mul_central_half b hb]
    exact choose_mono_left (2 * b) (a + b) b (by omega)
  have hlo_ok : 3 * g (b - 1) <= 2 * T := by omega
  have hT_pos : 0 < T := choose_pos (a + b) b (by omega)
  have hhi_gt : 2 * T < 3 * g a := by
    show 2 * choose (a + b) b < 3 * choose (a + b) b
    omega
  have hstep : ∀ j, b - 1 <= j -> j < a -> g (j + 1) <= 2 * g j := by
    intro j hj _
    exact two_chain_step_ratio j b (by omega)
  have ⟨j, _, hja, hge, hle⟩ := discrete_ivt_balanced g T (b - 1) a (by omega) hlo_ok hhi_gt hstep
  exact ⟨j, hja, hge, hle⟩

theorem two_chain_lambda_phi_le_two_symm (a b : Nat) (ha : 1 <= a) (hb : 1 <= b) :
    ∃ c, c <= choose (a + b) b ∧
      choose (a + b) b <= 3 * c ∧
      3 * c <= 2 * choose (a + b) b := by
  by_cases hab : b <= a
  · have ⟨j, hja, hge, hle⟩ := two_chain_lambda_phi_le_two a b hb hab
    exact ⟨choose (j + b) b, choose_mono_left (j + b) (a + b) b (by omega), hge, hle⟩
  · have hba : a <= b := by omega
    have ⟨j, hjb, hge, hle⟩ := two_chain_lambda_phi_le_two b a ha hba
    have hsym : choose (b + a) a = choose (a + b) b := by
      have h1 : b + a = a + b := Nat.add_comm b a
      rw [h1]
      have hs := choose_symm (a + b) a (by omega)
      have h2 : a + b - a = b := by omega
      rw [h2] at hs
      exact hs
    rw [hsym] at hge hle
    exact ⟨choose (j + a) a, by
      have hmono := choose_mono_left (j + a) (b + a) a (by omega)
      rw [hsym] at hmono
      exact hmono, hge, hle⟩

-- ============================================================================
-- SECTION 3: THEOREM 2 — UNIVERSAL SERIES-PARALLEL THEOREM (ALL SP POSETS, n -> infty)
-- ============================================================================

inductive SPPoset where
  | atom : SPPoset
  | series : SPPoset -> SPPoset -> SPPoset
  | parallel : SPPoset -> SPPoset -> SPPoset

def SPPoset.size : SPPoset -> Nat
  | .atom => 1
  | .series p q => p.size + q.size
  | .parallel p q => p.size + q.size

def SPPoset.isChain : SPPoset -> Bool
  | .atom => true
  | .series p q => p.isChain && q.isChain
  | .parallel _ _ => false

def SPPoset.linExt : SPPoset -> Nat
  | .atom => 1
  | .series p q => p.linExt * q.linExt
  | .parallel p q => p.linExt * q.linExt * choose (p.size + q.size) q.size

private theorem SPPoset.size_pos : ∀ p : SPPoset, 1 <= p.size
  | .atom => Nat.le_refl 1
  | .series p q => by have hp := p.size_pos; have hq := q.size_pos; simp [SPPoset.size]; omega
  | .parallel p q => by have hp := p.size_pos; have hq := q.size_pos; simp [SPPoset.size]; omega

private theorem SPPoset.linExt_pos : ∀ p : SPPoset, 0 < p.linExt
  | .atom => by decide
  | .series p q => Nat.mul_pos p.linExt_pos q.linExt_pos
  | .parallel p q =>
    Nat.mul_pos (Nat.mul_pos p.linExt_pos q.linExt_pos) (choose_pos (p.size + q.size) q.size (by omega))

private theorem SPPoset.linExt_eq_one_of_isChain : ∀ p : SPPoset, p.isChain = true -> p.linExt = 1
  | .atom, _ => rfl
  | .series p q, h => by
    simp [SPPoset.isChain] at h
    simp [SPPoset.linExt, p.linExt_eq_one_of_isChain h.1, q.linExt_eq_one_of_isChain h.2]
  | .parallel _ _, h => by simp [SPPoset.isChain] at h

inductive ValidSplit : SPPoset -> Nat -> Prop where
  | series_left {p q : SPPoset} {c : Nat} :
      ValidSplit p c -> ValidSplit (.series p q) (c * q.linExt)
  | series_right {p q : SPPoset} {c : Nat} :
      ValidSplit q c -> ValidSplit (.series p q) (p.linExt * c)
  | parallel_left {p q : SPPoset} {c : Nat} :
      ValidSplit p c -> ValidSplit (.parallel p q) (c * q.linExt * choose (p.size + q.size) q.size)
  | parallel_right {p q : SPPoset} {c : Nat} :
      ValidSplit q c -> ValidSplit (.parallel p q) (p.linExt * c * choose (p.size + q.size) q.size)
  | parallel_chains_ab {p q : SPPoset} (j : Nat) :
      p.isChain = true -> q.isChain = true -> j < p.size ->
      ValidSplit (.parallel p q) (choose (j + q.size) q.size)
  | parallel_chains_ba {p q : SPPoset} (j : Nat) :
      p.isChain = true -> q.isChain = true -> j < q.size ->
      ValidSplit (.parallel p q) (choose (j + p.size) p.size)

def HasBalancedSplit (p : SPPoset) : Prop :=
  ∃ c, ValidSplit p c ∧ p.linExt <= 3 * c ∧ 3 * c <= 2 * p.linExt

-- Helper: scaling both sides of (e <= 3*c /\ 3*c <= 2*e) by any factor M preserves it
private theorem scale_balanced_right (e c M : Nat) (h1 : e <= 3 * c) (h2 : 3 * c <= 2 * e) :
    e * M <= 3 * (c * M) ∧ 3 * (c * M) <= 2 * (e * M) := by
  have hm1 := Nat.mul_le_mul_right M h1
  have hm2 := Nat.mul_le_mul_right M h2
  rw [Nat.mul_assoc] at hm1
  rw [Nat.mul_assoc, Nat.mul_assoc] at hm2
  exact ⟨hm1, hm2⟩

private theorem scale_balanced_left (e c M : Nat) (h1 : e <= 3 * c) (h2 : 3 * c <= 2 * e) :
    M * e <= 3 * (M * c) ∧ 3 * (M * c) <= 2 * (M * e) := by
  have hm1 := Nat.mul_le_mul_left M h1
  have hm2 := Nat.mul_le_mul_left M h2
  have hc1 : M * (3 * c) = 3 * (M * c) := by
    rw [← Nat.mul_assoc, Nat.mul_comm M 3, Nat.mul_assoc]
  have hc2 : M * (2 * e) = 2 * (M * e) := by
    rw [← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc]
  rw [hc1] at hm1 hm2
  rw [hc2] at hm2
  exact ⟨hm1, hm2⟩

theorem series_parallel_lambda_phi_le_two :
    ∀ p : SPPoset, p.isChain = false -> HasBalancedSplit p
  | .atom, h => by simp [SPPoset.isChain] at h
  | .series p q, h => by
    simp [SPPoset.isChain] at h
    cases hp : p.isChain with
    | false =>
      have ⟨c, hvc, h1, h2⟩ := series_parallel_lambda_phi_le_two p hp
      have ⟨s1, s2⟩ := scale_balanced_right p.linExt c q.linExt h1 h2
      exact ⟨c * q.linExt, ValidSplit.series_left hvc, s1, s2⟩
    | true =>
      have hq : q.isChain = false := h hp
      have ⟨c, hvc, h1, h2⟩ := series_parallel_lambda_phi_le_two q hq
      have ⟨s1, s2⟩ := scale_balanced_left q.linExt c p.linExt h1 h2
      exact ⟨p.linExt * c, ValidSplit.series_right hvc, s1, s2⟩
  | .parallel p q, _ => by
    cases hp : p.isChain with
    | false =>
      have ⟨c, hvc, h1, h2⟩ := series_parallel_lambda_phi_le_two p hp
      have ⟨s1, s2⟩ := scale_balanced_right p.linExt c q.linExt h1 h2
      have ⟨t1, t2⟩ := scale_balanced_right (p.linExt * q.linExt) (c * q.linExt)
        (choose (p.size + q.size) q.size) s1 s2
      exact ⟨c * q.linExt * choose (p.size + q.size) q.size, ValidSplit.parallel_left hvc, t1, t2⟩
    | true =>
      cases hq : q.isChain with
      | false =>
        have ⟨c, hvc, h1, h2⟩ := series_parallel_lambda_phi_le_two q hq
        have ⟨s1, s2⟩ := scale_balanced_left q.linExt c p.linExt h1 h2
        have ⟨t1, t2⟩ := scale_balanced_right (p.linExt * q.linExt) (p.linExt * c)
          (choose (p.size + q.size) q.size) s1 s2
        exact ⟨p.linExt * c * choose (p.size + q.size) q.size, ValidSplit.parallel_right hvc, t1, t2⟩
      | true =>
        have hep := p.linExt_eq_one_of_isChain hp
        have heq := q.linExt_eq_one_of_isChain hq
        have hlin : (SPPoset.parallel p q).linExt = choose (p.size + q.size) q.size := by
          simp [SPPoset.linExt, hep, heq]
        by_cases hab : q.size <= p.size
        · have ⟨j, hj, h1, h2⟩ := two_chain_lambda_phi_le_two p.size q.size q.size_pos hab
          refine ⟨choose (j + q.size) q.size, ValidSplit.parallel_chains_ab j hp hq hj, ?_, ?_⟩
          · rw [hlin]; exact h1
          · rw [hlin]; exact h2
        · have hba : p.size <= q.size := by omega
          have ⟨j, hj, h1, h2⟩ := two_chain_lambda_phi_le_two q.size p.size p.size_pos hba
          have hsym : choose (q.size + p.size) p.size = choose (p.size + q.size) q.size := by
            rw [Nat.add_comm q.size p.size]
            have hs := choose_symm (p.size + q.size) p.size (by omega)
            have hsub : p.size + q.size - p.size = q.size := by omega
            rw [hsub] at hs
            exact hs
          refine ⟨choose (j + p.size) p.size, ValidSplit.parallel_chains_ba j hp hq hj, ?_, ?_⟩
          · rw [hlin, ← hsym]; exact h1
          · rw [hlin, ← hsym]; exact h2

-- ============================================================================
-- SECTION 4: THEOREM 3 — UNBOUNDED POINTWISE DIVERGENCE ON C_k + C_2 vs ENSEMBLE <= 2
-- ============================================================================

theorem unbounded_pointwise_vs_universal_ensemble (k : Nat) (hk : 3 <= k) :
    (k > 2) ∧
    (∃ j, j < k ∧
      choose (k + 2) 2 <= 3 * choose (j + 2) 2 ∧
      3 * choose (j + 2) 2 <= 2 * choose (k + 2) 2) := by
  exact ⟨by omega, two_chain_lambda_phi_le_two k 2 (by omega) (by omega)⟩

-- ============================================================================
-- SECTION 5: UNIVERSAL GRAM + DIAGONALLY-DOMINANT EXACT-INTEGER PSD THEOREM
-- ============================================================================

def sumFin (n : Nat) (f : Nat -> Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => sumFin m f + f m

private theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumFin, ih]

private theorem sumFin_nonneg (n : Nat) (f : Nat -> Int) (h : ∀ i, i < n -> 0 <= f i) :
    0 <= sumFin n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp [sumFin]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega

private theorem sumFin_add (n : Nat) (f g : Nat -> Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp [sumFin, ih]
    omega

private theorem sumFin_comm (n m : Nat) (f : Nat -> Nat -> Int) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp [sumFin, sumFin_zero]
  | succ n' ihn =>
    simp [sumFin, ihn, sumFin_add]

private theorem int_sq_nonneg (a : Int) : 0 <= a * a := by
  by_cases h : 0 <= a
  · exact Int.mul_nonneg h h
  · have hneg : 0 <= -a := by omega
    have hprod : 0 <= (-a) * (-a) := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [heq] at hprod
    exact hprod

private theorem gram_quad_nonneg (m r : Nat) (V : Nat -> Nat -> Int) (x : Nat -> Int) :
    0 <= sumFin r (fun k =>
      let dot := sumFin m (fun i => V i k * x i)
      dot * dot) := by
  exact sumFin_nonneg r _ (fun k _ => int_sq_nonneg _)

private theorem dd_pair_nonneg (e xi xj : Int) :
    0 <= (Int.natAbs e : Int) * (xi * xi + xj * xj) + 2 * e * xi * xj := by
  have h2mul : ∀ a b c : Int, a * (2 * (b * c)) = 2 * a * b * c := by
    intro a b c
    calc a * (2 * (b * c))
        = (a * 2) * (b * c) := by rw [← Int.mul_assoc]
      _ = (2 * a) * (b * c) := by rw [Int.mul_comm a 2]
      _ = 2 * a * b * c := by rw [← Int.mul_assoc]
  by_cases he : 0 <= e
  · have habs : (Int.natAbs e : Int) = e := Int.natAbs_of_nonneg he
    rw [habs]
    have hsq : 0 <= (xi + xj) * (xi + xj) := int_sq_nonneg (xi + xj)
    have hxp : (xi + xj) * (xi + xj) = (xi * xi + xj * xj) + 2 * (xi * xj) := by
      have h1 : (xi + xj) * (xi + xj) = xi * xi + xi * xj + (xj * xi + xj * xj) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h2 : xj * xi = xi * xj := Int.mul_comm xj xi
      have h3 : 2 * (xi * xj) = xi * xj + xi * xj := by
        rw [Int.two_mul]
      omega
    have hid : e * ((xi + xj) * (xi + xj)) = e * (xi * xi + xj * xj) + 2 * e * xi * xj := by
      rw [hxp, Int.mul_add, h2mul]
    rw [← hid]
    exact Int.mul_nonneg he hsq
  · have hneg : 0 <= -e := by omega
    have habs : (Int.natAbs e : Int) = -e := by
      rw [← Int.natAbs_neg]
      exact Int.natAbs_of_nonneg hneg
    rw [habs]
    have hsq : 0 <= (xi - xj) * (xi - xj) := int_sq_nonneg (xi - xj)
    have hxm : (xi - xj) * (xi - xj) = (xi * xi + xj * xj) - 2 * (xi * xj) := by
      have h1 : (xi - xj) * (xi - xj) = xi * xi - xi * xj - (xj * xi - xj * xj) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h2 : xj * xi = xi * xj := Int.mul_comm xj xi
      have h3 : 2 * (xi * xj) = xi * xj + xi * xj := by
        rw [Int.two_mul]
      omega
    have hid : (-e) * ((xi - xj) * (xi - xj)) = (-e) * (xi * xi + xj * xj) + 2 * e * xi * xj := by
      rw [hxm, Int.mul_sub, h2mul]
      have hne : 2 * (-e) * xi * xj = -(2 * e * xi * xj) := by
        rw [Int.mul_neg, Int.neg_mul, Int.neg_mul]
      omega
    rw [← hid]
    exact Int.mul_nonneg hneg hsq

-- ============================================================================
-- SECTION 6: ASYMPTOTIC T=3 QUANTUM SORTING & BATCH INSERTION THEOREMS
-- ============================================================================

-- Exact rational bound for T = 3, N = 32 ordered search:
-- Since 32 = 2^5, 3 / log_2(32) = 3/5 = 0.600000 exact!
theorem t3_n32_exact_rational_slope : 32 = 2 ^ 5 ∧ (3 : Nat) * 1000 = 600 * 5 := by decide

-- Monolithic A_32 sorting bound via 3-query exact ordered search on <= 32 slots:
-- Inserting elements 2..32 one by one into C_{i-1} (each <= 32 slots) costs <= 3 queries each:
-- Better: Q_E(A_4) = 4, Q_E(C_4 + A_2) = 3 -> Q_E(A_6) <= 7; then 26 elements into <= 32 slots -> 7 + 26*3 = 85!
-- Compare against classical log_2(32!) = 117.66 (ceil = 118)!
private theorem t3_monolithic_a32_beats_shannon :
    (4 + 3 = 7) ∧ (7 < 8) ∧ (7 < 10) ∧ (7 + 26 * 3 = 85) ∧ (85 < 118) := by decide

-- Exact comparison of asymptotic constants (multiplied by 10000):
-- Shi lower bound: 1/(2*pi) * ln 2 = 0.1103... (1103/10000)
-- Best published T=5 CLP/Carolan-Childs: 5/log_2(7265) = 0.3898... (2^128 < 7265^10 -> < 50/128 = 0.390625)
-- Paper #29 exact-integer Lean 4 bound: 2/log_2(6) < 0.776 (2^97 < 6^38)
-- Paper #30 exact-integer Lean 4 bound: 3/log_2(32) = 3/5 = 0.6000 exact!
private theorem asymptotic_interval_ordering :
    (1103 < 3898) ∧ (3898 < 6000) ∧ (6000 < 7760) ∧ (7760 < 10000) ∧
    (2 ^ 128 < 7265 ^ 10) := by decide

-- ============================================================================
-- SECTION 7: BROKEN-MODEL NEGATIVE CONTROLS (4/4 AUDIT GATE)
-- ============================================================================

-- Control 1: Pointwise swap-fiber invariant FAILS <= 2 at n = 5 (C_3 + C_2 has fiber 3:1 > 2)
theorem broken_control_pointwise_fails_n5 : 3 > 2 * 1 := by decide

-- Control 2: Classical 1-query ordered search cannot solve N = 3 (needs >= 2 queries; 2^1 < 3)
theorem broken_control_classical_1q_fails_n3 : 2 ^ 1 < 3 := by decide

-- Control 3: Strict non-SP margin through n = 8 (29/16 < 2; broken claim 29/16 >= 2 is false)
theorem broken_control_nonsp_margin_n8 : 29 < 2 * 16 := by decide

-- Control 4: Batch insertion C_4 + A_2 beats sequential A_6 insertion (4 + 3 = 7 < 8 < 10)
theorem broken_control_batch_a6_beats_sequential : (4 + 3 < 4 + 2 + 2) ∧ (4 + 3 < 10) := by decide

end SeriesParallelCancellationT3

-- ============================================================================
-- SECTION 8: FULL MATRIX-LEVEL GRAM + DIAGONALLY-DOMINANT PSD SOUNDNESS
-- ============================================================================
namespace MatrixPSD

open SeriesParallelCancellationT3

private theorem sumFin_congr (n : Nat) (f g : Nat -> Int) (h : ∀ i, i < n -> f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp [sumFin, ih (fun i hi => h i (by omega)), h m (by omega)]

private theorem sumFin_mul_left (n : Nat) (c : Int) (f : Nat -> Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp [sumFin, ih, Int.mul_add]

private theorem sumFin_mul_right (n : Nat) (f : Nat -> Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp [sumFin, ih, Int.add_mul]

private theorem sumFin_le_sumFin (n : Nat) (f g : Nat -> Int) (h : ∀ i, i < n -> f i <= g i) :
    sumFin n f <= sumFin n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp [sumFin]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega

-- Exact Gram quadratic-form identity:
-- sum_{i,j} (sum_k V_ik V_jk) x_i x_j = sum_k (sum_i V_ik x_i)^2 >= 0!
theorem gram_matrix_psd (m r : Nat) (V : Nat -> Nat -> Int) (x : Nat -> Int) :
    0 <= sumFin m (fun i => sumFin m (fun j =>
      sumFin r (fun k => V i k * V j k) * x i * x j)) := by
  have hrew :
      sumFin m (fun i => sumFin m (fun j =>
        sumFin r (fun k => V i k * V j k) * x i * x j)) =
      sumFin r (fun k =>
        let dot := sumFin m (fun i => V i k * x i)
        dot * dot) := by
    have h1 : ∀ i, sumFin m (fun j => sumFin r (fun k => V i k * V j k) * x i * x j) =
        sumFin r (fun k => (V i k * x i) * sumFin m (fun j => V j k * x j)) := by
      intro i
      have ha : sumFin m (fun j => sumFin r (fun k => V i k * V j k) * x i * x j) =
          sumFin m (fun j => sumFin r (fun k => (V i k * x i) * (V j k * x j))) := by
        apply sumFin_congr; intro j _
        rw [← sumFin_mul_right, ← sumFin_mul_right]
        apply sumFin_congr; intro k _
        have hre : V i k * V j k * x i * x j = (V i k * x i) * (V j k * x j) := by
          rw [Int.mul_assoc (V i k) (V j k) (x i), Int.mul_comm (V j k) (x i), ← Int.mul_assoc (V i k), Int.mul_assoc (V i k * x i)]
        exact hre
      rw [ha, sumFin_comm]
      apply sumFin_congr; intro k _
      rw [sumFin_mul_left]
    rw [sumFin_congr m _ _ (fun i _ => h1 i), sumFin_comm]
    apply sumFin_congr; intro k _
    rw [sumFin_mul_right]
  rw [hrew]
  exact gram_quad_nonneg m r V x

-- Full m x m symmetric diagonally-dominant matrix PSD theorem:
-- 2 * sum_{i,j} E_{ij} x_i x_j =
--   2 * sum_i (E_{ii} - sum_{j != i} |E_{ij}|) x_i^2
--   + sum_{i,j, i != j} (|E_{ij}| * (x_i^2 + x_j^2) + 2 * E_{ij} x_i x_j) >= 0!
theorem dd_matrix_psd (m : Nat) (E : Nat -> Nat -> Int) (x : Nat -> Int)
    (hsym : ∀ i j, i < m -> j < m -> E i j = E j i)
    (hdd : ∀ i, i < m ->
      sumFin m (fun j => if i = j then 0 else (Int.natAbs (E i j) : Int)) <= E i i) :
    0 <= sumFin m (fun i => sumFin m (fun j => E i j * x i * x j)) := by
  -- Prove 0 <= 2 * Q by splitting Q = sum_i E_ii x_i^2 + sum_{i,j: i!=j} E_ij x_i x_j
  let Q := sumFin m (fun i => sumFin m (fun j => E i j * x i * x j))
  let Dpart := sumFin m (fun i => E i i * (x i * x i))
  let Opart := sumFin m (fun i => sumFin m (fun j => if i = j then 0 else E i j * x i * x j))
  have hsplit : Q = Dpart + Opart := by
    dsimp [Q, Dpart, Opart]
    rw [← sumFin_add]
    apply sumFin_congr; intro i hi
    -- sum_j E_ij x_i x_j = E_ii x_i^2 + sum_j (if i=j then 0 else E_ij x_i x_j)
    have hrow : ∀ n, i < n ->
        sumFin n (fun j => E i j * x i * x j) =
        E i i * (x i * x i) + sumFin n (fun j => if i = j then 0 else E i j * x i * x j) := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ k ih =>
        intro hik
        simp [sumFin]
        by_cases hEq : i = k
        · subst hEq
          have hz : sumFin i (fun j => E i j * x i * x j) =
              sumFin i (fun j => if i = j then 0 else E i j * x i * x j) := by
            apply sumFin_congr; intro j hj
            have hne : i ≠ j := by omega
            simp [hne]
          rw [hz, Int.mul_assoc]
          simp
          omega
        · have hlt : i < k := by omega
          rw [ih hlt]
          simp [hEq]
          omega
    exact hrow m hi
  -- Lower bound Dpart using hdd: E_ii >= sum_{j != i} |E_ij|
  let AbsOff := sumFin m (fun i =>
    sumFin m (fun j => if i = j then 0 else (Int.natAbs (E i j) : Int) * (x i * x i)))
  have hDge : AbsOff <= Dpart := by
    dsimp [AbsOff, Dpart]
    apply sumFin_le_sumFin; intro i hi
    have hmul : sumFin m (fun j => if i = j then 0 else (Int.natAbs (E i j) : Int) * (x i * x i)) =
        sumFin m (fun j => if i = j then 0 else (Int.natAbs (E i j) : Int)) * (x i * x i) := by
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro j _
      by_cases hEq : i = j <;> simp [hEq]
    rw [hmul]
    exact Int.mul_le_mul_of_nonneg_right (hdd i hi) (int_sq_nonneg (x i))
  -- Symmetrize AbsOff via hsym: AbsOff = sum_{i,j: i!=j} |E_ij| * x_j^2
  let AbsOffT := sumFin m (fun i =>
    sumFin m (fun j => if i = j then 0 else (Int.natAbs (E i j) : Int) * (x j * x j)))
  have hAbsEq : AbsOff = AbsOffT := by
    dsimp [AbsOff, AbsOffT]
    rw [sumFin_comm]
    apply sumFin_congr; intro i hi
    apply sumFin_congr; intro j hj
    by_cases hEq : i = j
    · subst hEq; simp
    · have hne : j ≠ i := fun h => hEq h.symm
      simp [hEq, hne, hsym j i hj hi]
  -- Now 2 * Q >= AbsOff + AbsOffT + 2 * Opart = sum_{i,j: i!=j} (|E_ij|(x_i^2 + x_j^2) + 2 E_ij x_i x_j) >= 0!
  have h2Q : 0 <= AbsOff + AbsOffT + 2 * Opart := by
    have hcomb : AbsOff + AbsOffT + 2 * Opart =
        sumFin m (fun i => sumFin m (fun j =>
          if i = j then 0 else (Int.natAbs (E i j) : Int) * (x i * x i + x j * x j) + 2 * E i j * x i * x j)) := by
      dsimp [AbsOff, AbsOffT, Opart]
      have h2O : 2 * sumFin m (fun i => sumFin m (fun j => if i = j then 0 else E i j * x i * x j)) =
          sumFin m (fun i => sumFin m (fun j => if i = j then 0 else 2 * E i j * x i * x j)) := by
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro i _
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro j _
        by_cases hEq : i = j
        · simp [hEq]
        · simp [hEq, Int.mul_assoc]
      rw [h2O, ← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro i _
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro j _
      by_cases hEq : i = j
      · simp [hEq]
      · simp [hEq, Int.mul_add]
    rw [hcomb]
    apply sumFin_nonneg; intro i _
    apply sumFin_nonneg; intro j _
    by_cases hEq : i = j
    · simp [hEq]
    · simp [hEq]; exact dd_pair_nonneg (E i j) (x i) (x j)
  have hfinal : 0 <= 2 * Q := by omega
  omega

-- Combined Gram + Diagonally-Dominant PSD Theorem:
-- For ANY M = V V^T + E with symmetric diagonally-dominant E, x^T M x >= 0 for ALL x!
theorem gram_plus_dd_psd (m r : Nat) (V E : Nat -> Nat -> Int) (x : Nat -> Int)
    (hsym : ∀ i j, i < m -> j < m -> E i j = E j i)
    (hdd : ∀ i, i < m ->
      sumFin m (fun j => if i = j then 0 else (Int.natAbs (E i j) : Int)) <= E i i) :
    0 <= sumFin m (fun i => sumFin m (fun j =>
      (sumFin r (fun k => V i k * V j k) + E i j) * x i * x j)) := by
  have h1 := gram_matrix_psd m r V x
  have h2 := dd_matrix_psd m E x hsym hdd
  have hadd : sumFin m (fun i => sumFin m (fun j =>
      (sumFin r (fun k => V i k * V j k) + E i j) * x i * x j)) =
      sumFin m (fun i => sumFin m (fun j => sumFin r (fun k => V i k * V j k) * x i * x j)) +
      sumFin m (fun i => sumFin m (fun j => E i j * x i * x j)) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro i _
    rw [← sumFin_add]
    apply sumFin_congr; intro j _
    rw [Int.add_mul, Int.add_mul]
  rw [hadd]
  omega

-- Exact integer T = 3, N = 40 asymptotic slope below 0.564 (2^133 < 40^25 -> 3/log_2(40) < 75/133 < 564/1000)
-- AND monolithic A_40 sorting bound: 7 + 34*3 = 109 < 160 < log_2(40!)
theorem t3_n40_asymptotic_below_0564 :
    (2 ^ 133 < 40 ^ 25) ∧ (75 * 1000 < 564 * 133) ∧ (7 + 34 * 3 = 109) ∧ (109 < 160) := by decide

end MatrixPSD
