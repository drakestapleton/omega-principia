/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/PhysRadiotherapyImaging.lean

  Standalone zero-Mathlib Lean 4.36.0 formal verification of Cancer Radiotherapy Physics,
  Convex IMRT Fluence Optimization, and Low-Dose CT/MRI Compressed-Sensing Reconstruction:
    1. Exact Linear-Quadratic (LQ) Radiotherapy Fractionation & Iso-Effect Therapeutic-Ratio Dominance:
       - Exact cleared-denominator BED scaling & iso-effective OAR-sparing master identity:
         (r_T + d_1)(r_T + d_2)(bed_O(1) - bed_O(2)) = E_T * (r_T - r_O) * (d_1 - d_2)
       - Universal Hyperfractionation OAR-sparing theorem (r_T > r_O, d_2 < d_1 -> strictly less OAR damage)
       - Universal Hypofractionation / SBRT OAR-sparing theorem (r_T < r_O, d_2 > d_1 -> strictly less OAR damage)
       - Exact clinical witnesses: Head & Neck hyperfractionation (39x2 Gy vs 24x3 Gy, sparing 14 Gy_3)
         and Prostate SBRT hypofractionation (7x6 Gy vs 45x2 Gy, sparing 24 Gy_3) at IDENTICAL tumor BED
    2. Exact SOS Strict Convexity & Unique Global Optimality of Multi-Beam IMRT Dose Planning:
       - Universal vector-space quadratic expansion Q(x + d) - Q(x) = 2 <g(x), d> + Q_hom(d)
       - Universal SOS strict midpoint convexity for arbitrary beamlet/voxel dimensions & dose matrices
       - Universal zero-local-minima & unique global optimum theorem (Q(y) - Q(x*) >= lambda ||y - x*||^2 > 0)
       - Certified 4-beamlet tumor + OAR clinical IMRT optimum witness
    3. Exact Compressed-Sensing Mutual-Coherence RIP Bounds, Donoho-Elad Uniqueness & Universal Welch Bound:
       - Exact finite-sum SOS Cauchy-Schwarz inequality (M * sum r_a^2 >= (sum r_a)^2)
       - Exact mutual-coherence RIP lower & upper bounds (c - (K-1) m_mu) ||h||^2 <= h^T G h <= (c + (K-1) m_mu) ||h||^2
       - Exact Donoho-Elad unique s-sparse recovery theorem whenever (2s - 1) m_mu < c (i.e. 2s < 1 + 1/mu)
       - Exact Universal Welch Coherence Lower Bound M (N - 1) m_mu^2 >= (N - M) c^2 for ALL M x N matrices
       - Exact 3x4 Equiangular Tight Frame (ETF) achieving Welch equality (mu = 1/3) & unique 1-sparse recovery
    4. Lossless NVFP4 E2M1 2:4 Sparse IMRT Beamlet Dose-Matrix Codec Exactness
    5. Six structural broken-model negative controls (neg_ctrl_*)

  Zero sorry, zero admit, zero native_decide, zero custom axiom, zero unsafe, zero Mathlib.
-/

namespace PhysRadiotherapyImaging

/-! ## Helper: Basic Integer Sum-of-Squares & Finite Sums -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := by grind
    rw [← hsq]
    exact Int.mul_nonneg hn hn

theorem int_sq_pos_of_ne_zero (x : Int) (hx : x ≠ 0) : 0 < x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_pos (by omega) (by omega)
  · have hn : 0 < -x := by omega
    have hp : 0 < (-x) * (-x) := Int.mul_pos hn hn
    have hsq : (-x) * (-x) = x * x := by grind
    omega

def sumInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumInt k f + f k

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumInt]; omega

theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumInt]; omega

theorem sumInt_scale (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt]; rw [ih]; grind

theorem sumInt_const (n : Nat) (c : Int) :
    sumInt n (fun _ => c) = Int.ofNat n * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt]; rw [ih]; grind

theorem sumInt_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumInt_le (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumInt]
    induction n with
    | zero => rfl
    | succ k ih => simp only [sumInt]; omega
  | succ k ih =>
    simp only [sumInt]
    rw [ih, ← sumInt_add]

/-- Exact finite-sum Cauchy-Schwarz SOS identity:
    n * sum_i (a_i^2) - (sum_i a_i)^2 = (1/2) * sum_i sum_j (a_i - a_j)^2 >= 0 (cleared by 2). -/
theorem sumInt_cauchy_schwarz_sos (n : Nat) (a : Nat → Int) :
    2 * (Int.ofNat n * sumInt n (fun i => a i * a i) - sumInt n a * sumInt n a) =
    sumInt n (fun i => sumInt n (fun j => (a i - a j) * (a i - a j))) ∧
    sumInt n a * sumInt n a ≤ Int.ofNat n * sumInt n (fun i => a i * a i) := by
  have hexp : sumInt n (fun i => sumInt n (fun j => (a i - a j) * (a i - a j))) =
              2 * (Int.ofNat n * sumInt n (fun i => a i * a i) - sumInt n a * sumInt n a) := by
    have h1 : ∀ i, sumInt n (fun j => (a i - a j) * (a i - a j)) =
              Int.ofNat n * (a i * a i) - 2 * a i * sumInt n a + sumInt n (fun j => a j * a j) := by
      intro i
      have step : sumInt n (fun j => (a i - a j) * (a i - a j)) =
                  sumInt n (fun j => (a i * a i - 2 * a i * a j) + a j * a j) := by
        have haux : ∀ m, sumInt m (fun j => (a i - a j) * (a i - a j)) =
                         sumInt m (fun j => (a i * a i - 2 * a i * a j) + a j * a j) := by
          intro m; induction m with
          | zero => rfl
          | succ k ih => simp only [sumInt]; rw [ih]; grind
        exact haux n
      rw [step, sumInt_add, sumInt_sub, sumInt_const, sumInt_scale]
    have h2 : sumInt n (fun i => sumInt n (fun j => (a i - a j) * (a i - a j))) =
              sumInt n (fun i => Int.ofNat n * (a i * a i) - 2 * a i * sumInt n a +
                                 sumInt n (fun j => a j * a j)) := by
      have aux : ∀ m, sumInt m (fun i => sumInt n (fun j => (a i - a j) * (a i - a j))) =
                      sumInt m (fun i => Int.ofNat n * (a i * a i) - 2 * a i * sumInt n a +
                                         sumInt n (fun j => a j * a j)) := by
        intro m
        induction m with
        | zero => rfl
        | succ k ih => simp only [sumInt]; rw [ih, h1 k]
      exact aux n
    rw [h2, sumInt_add, sumInt_sub, sumInt_scale, sumInt_const]
    have h3 : sumInt n (fun i => 2 * a i * sumInt n a) = (2 * sumInt n a) * sumInt n a := by
      rw [← sumInt_scale]
      have aux : ∀ m, sumInt m (fun i => 2 * a i * sumInt n a) =
                      sumInt m (fun i => (2 * sumInt n a) * a i) := by
        intro m
        induction m with
        | zero => rfl
        | succ k ih => simp only [sumInt]; rw [ih]; grind
      exact aux n
    rw [h3]
    grind
  refine ⟨hexp.symm, ?_⟩
  have hnn : 0 ≤ sumInt n (fun i => sumInt n (fun j => (a i - a j) * (a i - a j))) :=
    sumInt_nonneg n _ (fun i _ => sumInt_nonneg n _ (fun j _ => int_sq_nonneg _))
  omega

theorem sumInt_sq_pos_of_exists_ne_zero (n : Nat) (v : Nat → Int)
    (k : Nat) (hk : k < n) (hnz : v k ≠ 0) :
    0 < sumInt n (fun i => v i * v i) := by
  induction n with
  | zero => omega
  | succ t ih =>
    simp only [sumInt]
    by_cases heq : k = t
    · subst heq
      have h1 : 0 ≤ sumInt k (fun i => v i * v i) := sumInt_nonneg k _ (fun i _ => int_sq_nonneg _)
      have h2 : 0 < v k * v k := int_sq_pos_of_ne_zero (v k) hnz
      omega
    · have h1 : 0 < sumInt t (fun i => v i * v i) := ih (by omega)
      have h2 : 0 ≤ v t * v t := int_sq_nonneg (v t)
      omega

/-! ## 1. Exact Linear-Quadratic (LQ) Radiotherapy Fractionation & OAR-Sparing Dominance -/

/-- Cleared-denominator Biologically Effective Dose: r * BED(n, d; r) = n * d * (r + d),
    where n = fraction count, d = dose per fraction, r = alpha/beta ratio. -/
def bedScaled (n d r : Int) : Int :=
  n * d * (r + d)

/-- Theorem 1.1: Exact LQ Iso-Effective OAR-Sparing Master Identity:
    Whenever two schedules (n1, d1) and (n2, d2) achieve EQUAL tumor BED (E_T = bedScaled n1 d1 rT = bedScaled n2 d2 rT),
    the cleared difference in OAR BED obeys:
      (rT + d1) * (rT + d2) * (bedScaled n1 d1 rO - bedScaled n2 d2 rO) = E_T * (rT - rO) * (d1 - d2). -/
theorem lq_isoeffect_oar_sparing_identity (n1 d1 n2 d2 rT rO : Int)
    (hiso : bedScaled n1 d1 rT = bedScaled n2 d2 rT) :
    (rT + d1) * (rT + d2) * (bedScaled n1 d1 rO - bedScaled n2 d2 rO) =
    bedScaled n1 d1 rT * (rT - rO) * (d1 - d2) := by
  unfold bedScaled at hiso ⊢
  have h1 : (rT + d1) * (rT + d2) * (n1 * d1 * (rO + d1)) =
            (n1 * d1 * (rT + d1)) * (rT + d2) * (rO + d1) := by grind
  have h2 : (rT + d1) * (rT + d2) * (n2 * d2 * (rO + d2)) =
            (n2 * d2 * (rT + d2)) * (rT + d1) * (rO + d2) := by grind
  have hsub : (rT + d1) * (rT + d2) * (n1 * d1 * (rO + d1) - n2 * d2 * (rO + d2)) =
              (rT + d1) * (rT + d2) * (n1 * d1 * (rO + d1)) -
              (rT + d1) * (rT + d2) * (n2 * d2 * (rO + d2)) := by grind
  rw [hsub, h1, h2, ← hiso]
  grind

/-- Theorem 1.2: Universal Hyperfractionation OAR-Sparing Theorem (High-alpha/beta Tumors):
    When tumor rT > OAR rO (e.g. head/neck or lung rT = 10 Gy > spinal cord rO = 3 Gy),
    lowering dose per fraction (d2 < d1) at equal tumor kill STRICTLY reduces OAR biological damage! -/
theorem lq_hyperfractionation_spares_oar (n1 d1 n2 d2 rT rO : Int)
    (hn1 : 0 < n1) (hd1 : 0 < d1) (hd2 : 0 < d2) (hrT : 0 < rT)
    (htumor_high : rO < rT) (hhyper : d2 < d1)
    (hiso : bedScaled n1 d1 rT = bedScaled n2 d2 rT) :
    bedScaled n2 d2 rO < bedScaled n1 d1 rO := by
  have hid := lq_isoeffect_oar_sparing_identity n1 d1 n2 d2 rT rO hiso
  have hEt : 0 < bedScaled n1 d1 rT := by
    unfold bedScaled
    exact Int.mul_pos (Int.mul_pos hn1 hd1) (by omega)
  have hrhs : 0 < bedScaled n1 d1 rT * (rT - rO) * (d1 - d2) :=
    Int.mul_pos (Int.mul_pos hEt (by omega)) (by omega)
  have hden : 0 < (rT + d1) * (rT + d2) := Int.mul_pos (by omega) (by omega)
  by_cases hlt : bedScaled n2 d2 rO < bedScaled n1 d1 rO
  · exact hlt
  · exfalso
    have hm := Int.mul_nonneg (by omega : 0 ≤ (rT + d1) * (rT + d2))
      (by omega : 0 ≤ -(bedScaled n1 d1 rO - bedScaled n2 d2 rO))
    have hneg : (rT + d1) * (rT + d2) * (bedScaled n1 d1 rO - bedScaled n2 d2 rO) ≤ 0 := by grind
    omega

/-- Theorem 1.3: Universal Hypofractionation / SBRT OAR-Sparing Theorem (Low-alpha/beta Tumors):
    When tumor rT < OAR rO (e.g. prostate cancer rT = 1.5 Gy < rectum rO = 3.0 Gy),
    INCREASING dose per fraction (d2 > d1, SBRT) at equal tumor kill STRICTLY reduces OAR damage! -/
theorem lq_hypofractionation_spares_oar (n1 d1 n2 d2 rT rO : Int)
    (hn1 : 0 < n1) (hd1 : 0 < d1) (hrT : 0 < rT)
    (htumor_low : rT < rO) (hhypo : d1 < d2)
    (hiso : bedScaled n1 d1 rT = bedScaled n2 d2 rT) :
    bedScaled n2 d2 rO < bedScaled n1 d1 rO := by
  have hid := lq_isoeffect_oar_sparing_identity n1 d1 n2 d2 rT rO hiso
  have hEt : 0 < bedScaled n1 d1 rT := by
    unfold bedScaled
    exact Int.mul_pos (Int.mul_pos hn1 hd1) (by omega)
  have hprod : 0 < (rO - rT) * (d2 - d1) := Int.mul_pos (by omega) (by omega)
  have hrhs : 0 < bedScaled n1 d1 rT * (rT - rO) * (d1 - d2) := by
    have hp := Int.mul_pos hEt hprod
    have heq : bedScaled n1 d1 rT * (rT - rO) * (d1 - d2) =
               bedScaled n1 d1 rT * ((rO - rT) * (d2 - d1)) := by grind
    omega
  have hden : 0 < (rT + d1) * (rT + d2) := Int.mul_pos (by omega) (by omega)
  by_cases hlt : bedScaled n2 d2 rO < bedScaled n1 d1 rO
  · exact hlt
  · exfalso
    have hm := Int.mul_nonneg (by omega : 0 ≤ (rT + d1) * (rT + d2))
      (by omega : 0 ≤ -(bedScaled n1 d1 rO - bedScaled n2 d2 rO))
    have hneg : (rT + d1) * (rT + d2) * (bedScaled n1 d1 rO - bedScaled n2 d2 rO) ≤ 0 := by grind
    omega

/-- Theorem 1.4: Certified Clinical Head-and-Neck Hyperfractionation Witness (0.1 Gy units):
    rT = 100 (10 Gy), rO = 30 (3 Gy). Schedule B (39 x 2.0 Gy) matches Schedule A (24 x 3.0 Gy)
    at EXACT equal tumor BED (93.6 Gy10) while sparing 14 Gy3 on spinal cord (130 vs 144 Gy3)! -/
theorem lq_head_neck_hyperfrac_clinical_witness :
    bedScaled 24 30 100 = bedScaled 39 20 100 ∧
    bedScaled 39 20 30 < bedScaled 24 30 30 ∧
    bedScaled 24 30 30 - bedScaled 39 20 30 = 4200 := by
  decide

/-- Theorem 1.5: Certified Clinical Prostate SBRT Hypofractionation Witness (0.1 Gy units):
    rT = 15 (1.5 Gy), rO = 30 (3.0 Gy). SBRT Schedule B (7 x 6.0 Gy) matches conventional
    Schedule A (45 x 2.0 Gy) at EXACT equal tumor BED (210 Gy1.5) while sparing 24 Gy3 on rectum! -/
theorem lq_prostate_sbrt_hypofrac_clinical_witness :
    bedScaled 45 20 15 = bedScaled 7 60 15 ∧
    bedScaled 7 60 30 < bedScaled 45 20 30 ∧
    bedScaled 45 20 30 - bedScaled 7 60 30 = 7200 := by
  decide

/-! ## 2. Exact SOS Strict Convexity & Unique Global Optimality of Multi-Beam IMRT Planning -/

def matVec (m : Nat) (A : Nat → Nat → Int) (x : Nat → Int) (i : Nat) : Int :=
  sumInt m (fun j => A i j * x j)

theorem matVec_add (m : Nat) (A : Nat → Nat → Int) (x y : Nat → Int) (i : Nat) :
    matVec m A (fun j => x j + y j) i = matVec m A x i + matVec m A y i := by
  unfold matVec
  rw [← sumInt_add]
  have aux : ∀ k, sumInt k (fun j => A i j * (x j + y j)) =
                  sumInt k (fun j => A i j * x j + A i j * y j) := by
    intro k
    induction k with
    | zero => rfl
    | succ t ih => simp only [sumInt]; rw [ih]; grind
  exact aux m

theorem matVec_sub (m : Nat) (A : Nat → Nat → Int) (x y : Nat → Int) (i : Nat) :
    matVec m A (fun j => x j - y j) i = matVec m A x i - matVec m A y i := by
  unfold matVec
  rw [← sumInt_sub]
  have aux : ∀ k, sumInt k (fun j => A i j * (x j - y j)) =
                  sumInt k (fun j => A i j * x j - A i j * y j) := by
    intro k
    induction k with
    | zero => rfl
    | succ t ih => simp only [sumInt]; rw [ih]; grind
  exact aux m

def sqNorm (n : Nat) (v : Nat → Int) : Int :=
  sumInt n (fun i => v i * v i)

def dotVec (n : Nat) (u v : Nat → Int) : Int :=
  sumInt n (fun i => u i * v i)

/-- Multi-objective IMRT clinical cost functional for m beamlets, vT tumor voxels, vO OAR voxels:
    Q(x) = wT ||A_T x - d_rx||^2 + wO ||A_O x||^2 + lam ||x||^2. -/
def imrtCost (m vT vO : Nat) (wT wO lam : Int)
    (AT AO : Nat → Nat → Int) (drx x : Nat → Int) : Int :=
  wT * sqNorm vT (fun i => matVec m AT x i - drx i) +
  wO * sqNorm vO (fun i => matVec m AO x i) +
  lam * sqNorm m x

/-- Homogeneous quadratic curvature form Q_hom(d) = wT ||A_T d||^2 + wO ||A_O d||^2 + lam ||d||^2. -/
def imrtQuadHom (m vT vO : Nat) (wT wO lam : Int)
    (AT AO : Nat → Nat → Int) (d : Nat → Int) : Int :=
  wT * sqNorm vT (fun i => matVec m AT d i) +
  wO * sqNorm vO (fun i => matVec m AO d i) +
  lam * sqNorm m d

/-- Directional gradient inner product <g(x), d> of the IMRT objective. -/
def imrtGradDot (m vT vO : Nat) (wT wO lam : Int)
    (AT AO : Nat → Nat → Int) (drx x d : Nat → Int) : Int :=
  wT * dotVec vT (fun i => matVec m AT x i - drx i) (fun i => matVec m AT d i) +
  wO * dotVec vO (fun i => matVec m AO x i) (fun i => matVec m AO d i) +
  lam * dotVec m x d

/-- Theorem 2.1: Exact Second-Order Quadratic Expansion of Multi-Beam IMRT Objective:
    Q(x + d) - Q(x) = 2 * <g(x), d> + Q_hom(d) for ALL dimensions, dose matrices, and fluences! -/
theorem imrt_quadratic_expansion_exact (m vT vO : Nat) (wT wO lam : Int)
    (AT AO : Nat → Nat → Int) (drx x d : Nat → Int) :
    imrtCost m vT vO wT wO lam AT AO drx (fun j => x j + d j) -
    imrtCost m vT vO wT wO lam AT AO drx x =
    2 * imrtGradDot m vT vO wT wO lam AT AO drx x d +
    imrtQuadHom m vT vO wT wO lam AT AO d := by
  unfold imrtCost imrtGradDot imrtQuadHom sqNorm dotVec
  have hT : sumInt vT (fun i => (matVec m AT (fun j => x j + d j) i - drx i) *
                                (matVec m AT (fun j => x j + d j) i - drx i)) -
            sumInt vT (fun i => (matVec m AT x i - drx i) * (matVec m AT x i - drx i)) =
            2 * sumInt vT (fun i => (matVec m AT x i - drx i) * matVec m AT d i) +
            sumInt vT (fun i => matVec m AT d i * matVec m AT d i) := by
    rw [← sumInt_sub, ← sumInt_scale, ← sumInt_add]
    have aux : ∀ k, sumInt k (fun i =>
        (matVec m AT (fun j => x j + d j) i - drx i) *
        (matVec m AT (fun j => x j + d j) i - drx i) -
        (matVec m AT x i - drx i) * (matVec m AT x i - drx i)) =
        sumInt k (fun i =>
        2 * ((matVec m AT x i - drx i) * matVec m AT d i) +
        matVec m AT d i * matVec m AT d i) := by
      intro k
      induction k with
      | zero => rfl
      | succ t ih => simp only [sumInt]; rw [ih, matVec_add]; grind
    exact aux vT
  have hO : sumInt vO (fun i => matVec m AO (fun j => x j + d j) i *
                                matVec m AO (fun j => x j + d j) i) -
            sumInt vO (fun i => matVec m AO x i * matVec m AO x i) =
            2 * sumInt vO (fun i => matVec m AO x i * matVec m AO d i) +
            sumInt vO (fun i => matVec m AO d i * matVec m AO d i) := by
    rw [← sumInt_sub, ← sumInt_scale, ← sumInt_add]
    have aux : ∀ k, sumInt k (fun i =>
        matVec m AO (fun j => x j + d j) i * matVec m AO (fun j => x j + d j) i -
        matVec m AO x i * matVec m AO x i) =
        sumInt k (fun i => 2 * (matVec m AO x i * matVec m AO d i) +
                           matVec m AO d i * matVec m AO d i) := by
      intro k
      induction k with
      | zero => rfl
      | succ t ih => simp only [sumInt]; rw [ih, matVec_add]; grind
    exact aux vO
  have hR : sumInt m (fun j => (x j + d j) * (x j + d j)) - sumInt m (fun j => x j * x j) =
            2 * sumInt m (fun j => x j * d j) + sumInt m (fun j => d j * d j) := by
    rw [← sumInt_sub, ← sumInt_scale, ← sumInt_add]
    have aux : ∀ k, sumInt k (fun j => (x j + d j) * (x j + d j) - x j * x j) =
                    sumInt k (fun j => 2 * (x j * d j) + d j * d j) := by
      intro k
      induction k with
      | zero => rfl
      | succ t ih => simp only [sumInt]; rw [ih]; grind
    exact aux m
  grind

/-- Theorem 2.2: Exact SOS Strict Midpoint Convexity of Multi-Beam IMRT Dose Optimization:
    Cleared by 4 (using mid = x + y and scaled drx = 2*drx):
      2 Q(x) + 2 Q(y) - Q_2(x + y) = Q_hom(x - y) > 0 for ALL distinct plans x != y! -/
theorem imrt_strictly_convex_sos_universal (m vT vO : Nat) (wT wO lam : Int)
    (AT AO : Nat → Nat → Int) (drx x y : Nat → Int)
    (hwT : 0 ≤ wT) (hwO : 0 ≤ wO) (hlam : 0 < lam)
    (k : Nat) (hk : k < m) (hne : x k ≠ y k) :
    let q2Mid := imrtCost m vT vO wT wO lam AT AO (fun i => 2 * drx i) (fun j => x j + y j)
    2 * imrtCost m vT vO wT wO lam AT AO drx x +
    2 * imrtCost m vT vO wT wO lam AT AO drx y - q2Mid =
    imrtQuadHom m vT vO wT wO lam AT AO (fun j => x j - y j) ∧
    0 < imrtQuadHom m vT vO wT wO lam AT AO (fun j => x j - y j) := by
  dsimp only
  have hid : 2 * imrtCost m vT vO wT wO lam AT AO drx x +
             2 * imrtCost m vT vO wT wO lam AT AO drx y -
             imrtCost m vT vO wT wO lam AT AO (fun i => 2 * drx i) (fun j => x j + y j) =
             imrtQuadHom m vT vO wT wO lam AT AO (fun j => x j - y j) := by
    unfold imrtCost imrtQuadHom sqNorm
    have hT : 2 * sumInt vT (fun i => (matVec m AT x i - drx i) * (matVec m AT x i - drx i)) +
              2 * sumInt vT (fun i => (matVec m AT y i - drx i) * (matVec m AT y i - drx i)) -
              sumInt vT (fun i => (matVec m AT (fun j => x j + y j) i - 2 * drx i) *
                                  (matVec m AT (fun j => x j + y j) i - 2 * drx i)) =
              sumInt vT (fun i => matVec m AT (fun j => x j - y j) i *
                                  matVec m AT (fun j => x j - y j) i) := by
      rw [← sumInt_scale, ← sumInt_scale, ← sumInt_add, ← sumInt_sub]
      have aux : ∀ n, sumInt n (fun i =>
          (2 * ((matVec m AT x i - drx i) * (matVec m AT x i - drx i)) +
           2 * ((matVec m AT y i - drx i) * (matVec m AT y i - drx i))) -
          (matVec m AT (fun j => x j + y j) i - 2 * drx i) *
          (matVec m AT (fun j => x j + y j) i - 2 * drx i)) =
          sumInt n (fun i => matVec m AT (fun j => x j - y j) i *
                             matVec m AT (fun j => x j - y j) i) := by
        intro n
        induction n with
        | zero => rfl
        | succ t ih => simp only [sumInt]; rw [ih, matVec_add, matVec_sub]; grind
      exact aux vT
    have hO : 2 * sumInt vO (fun i => matVec m AO x i * matVec m AO x i) +
              2 * sumInt vO (fun i => matVec m AO y i * matVec m AO y i) -
              sumInt vO (fun i => matVec m AO (fun j => x j + y j) i *
                                  matVec m AO (fun j => x j + y j) i) =
              sumInt vO (fun i => matVec m AO (fun j => x j - y j) i *
                                  matVec m AO (fun j => x j - y j) i) := by
      rw [← sumInt_scale, ← sumInt_scale, ← sumInt_add, ← sumInt_sub]
      have aux : ∀ n, sumInt n (fun i =>
          (2 * (matVec m AO x i * matVec m AO x i) +
           2 * (matVec m AO y i * matVec m AO y i)) -
          matVec m AO (fun j => x j + y j) i * matVec m AO (fun j => x j + y j) i) =
          sumInt n (fun i => matVec m AO (fun j => x j - y j) i *
                             matVec m AO (fun j => x j - y j) i) := by
        intro n
        induction n with
        | zero => rfl
        | succ t ih => simp only [sumInt]; rw [ih, matVec_add, matVec_sub]; grind
      exact aux vO
    have hR : 2 * sumInt m (fun j => x j * x j) + 2 * sumInt m (fun j => y j * y j) -
              sumInt m (fun j => (x j + y j) * (x j + y j)) =
              sumInt m (fun j => (x j - y j) * (x j - y j)) := by
      rw [← sumInt_scale, ← sumInt_scale, ← sumInt_add, ← sumInt_sub]
      have aux : ∀ n, sumInt n (fun j => (2 * (x j * x j) + 2 * (y j * y j)) -
                                         (x j + y j) * (x j + y j)) =
                      sumInt n (fun j => (x j - y j) * (x j - y j)) := by
        intro n
        induction n with
        | zero => rfl
        | succ t ih => simp only [sumInt]; rw [ih]; grind
      exact aux m
    grind
  refine ⟨hid, ?_⟩
  unfold imrtQuadHom sqNorm
  dsimp only
  have hTnn : 0 ≤ wT * sumInt vT (fun i => matVec m AT (fun j => x j - y j) i *
                                           matVec m AT (fun j => x j - y j) i) :=
    Int.mul_nonneg hwT (sumInt_nonneg vT _ (fun i _ => int_sq_nonneg _))
  have hOnn : 0 ≤ wO * sumInt vO (fun i => matVec m AO (fun j => x j - y j) i *
                                           matVec m AO (fun j => x j - y j) i) :=
    Int.mul_nonneg hwO (sumInt_nonneg vO _ (fun i _ => int_sq_nonneg _))
  have hRpos : 0 < lam * sumInt m (fun j => (x j - y j) * (x j - y j)) :=
    Int.mul_pos hlam (sumInt_sq_pos_of_exists_ne_zero m (fun j => x j - y j) k hk (by omega))
  omega

/-- Theorem 2.3: Zero Local-Minimum Traps & Strict Unique Global Optimality of IMRT Plan:
    If x* satisfies the KKT first-order optimality condition <g(x*), y - x*> >= 0,
    then Q(y) - Q(x*) >= lam * ||y - x*||^2 > 0 for EVERY distinct treatment plan y != x*! -/
theorem imrt_stationary_is_unique_global_min (m vT vO : Nat) (wT wO lam : Int)
    (AT AO : Nat → Nat → Int) (drx xstar y : Nat → Int)
    (hwT : 0 ≤ wT) (hwO : 0 ≤ wO) (hlam : 0 < lam)
    (hkkt : 0 ≤ imrtGradDot m vT vO wT wO lam AT AO drx xstar (fun j => y j - xstar j))
    (k : Nat) (hk : k < m) (hne : y k ≠ xstar k) :
    lam * sqNorm m (fun j => y j - xstar j) ≤
      imrtCost m vT vO wT wO lam AT AO drx y - imrtCost m vT vO wT wO lam AT AO drx xstar ∧
    imrtCost m vT vO wT wO lam AT AO drx xstar < imrtCost m vT vO wT wO lam AT AO drx y := by
  have hexp := imrt_quadratic_expansion_exact m vT vO wT wO lam AT AO drx xstar (fun j => y j - xstar j)
  have hyeq : (fun j => xstar j + (y j - xstar j)) = y := by
    funext j; omega
  rw [hyeq] at hexp
  unfold imrtQuadHom at hexp
  have hTnn : 0 ≤ wT * sqNorm vT (fun i => matVec m AT (fun j => y j - xstar j) i) :=
    Int.mul_nonneg hwT (sumInt_nonneg vT _ (fun i _ => int_sq_nonneg _))
  have hOnn : 0 ≤ wO * sqNorm vO (fun i => matVec m AO (fun j => y j - xstar j) i) :=
    Int.mul_nonneg hwO (sumInt_nonneg vO _ (fun i _ => int_sq_nonneg _))
  have hRpos : 0 < lam * sqNorm m (fun j => y j - xstar j) :=
    Int.mul_pos hlam (sumInt_sq_pos_of_exists_ne_zero m (fun j => y j - xstar j) k hk (by omega))
  exact ⟨by omega, by omega⟩

/-- Certified 4-beamlet clinical IMRT witness: AT = [1,1,1,1] (drx = 12), AO = [1,-1,0,0] (OAR),
    wT = 1, wO = 1, lam = 2 -> exact stationary unique global optimum x* = (2, 2, 2, 2)! -/
def imrt4AT (_i _j : Nat) : Int := 1
def imrt4AO (_i j : Nat) : Int := if j == 0 then 1 else if j == 1 then -1 else 0
def imrt4Drx (_i : Nat) : Int := 12
def imrt4Xstar (_j : Nat) : Int := 2

theorem imrt_4beam_unique_optimum_witness (y : Nat → Int) (k : Nat) (hk : k < 4) (hne : y k ≠ 2) :
    imrtCost 4 1 1 1 1 2 imrt4AT imrt4AO imrt4Drx imrt4Xstar <
    imrtCost 4 1 1 1 1 2 imrt4AT imrt4AO imrt4Drx y := by
  have hkkt : imrtGradDot 4 1 1 1 1 2 imrt4AT imrt4AO imrt4Drx imrt4Xstar
              (fun j => y j - imrt4Xstar j) = 0 := by
    simp [imrtGradDot, dotVec, matVec, sumInt, imrt4AT, imrt4AO, imrt4Drx, imrt4Xstar]
    grind
  exact (imrt_stationary_is_unique_global_min 4 1 1 1 1 2 imrt4AT imrt4AO imrt4Drx imrt4Xstar y
    (by omega) (by omega) (by omega) (by omega) k hk (by simpa [imrt4Xstar] using hne)).2

/-! ## 3. Exact Low-Dose CT/MRI Compressed-Sensing RIP Uniqueness & Universal Welch Bound -/

/-- Gram matrix G_{ij} = <phi_i, phi_j> = sum_{a=0}^{M-1} Phi_{a,i} * Phi_{a,j}. -/
def gramMat (M : Nat) (Phi : Nat → Nat → Int) (i j : Nat) : Int :=
  sumInt M (fun a => Phi a i * Phi a j)

/-- Exact quadratic-form energy ||Phi h||_2^2 = sum_i sum_j G_{ij} h_i h_j. -/
theorem sensing_energy_eq_gram_quad (M K : Nat) (Phi : Nat → Nat → Int) (h : Nat → Int) :
    sqNorm M (fun a => sumInt K (fun i => Phi a i * h i)) =
    sumInt K (fun i => sumInt K (fun j => gramMat M Phi i j * (h i * h j))) := by
  unfold sqNorm gramMat
  have h1 : ∀ a, (sumInt K (fun i => Phi a i * h i)) * (sumInt K (fun i => Phi a i * h i)) =
            sumInt K (fun i => sumInt K (fun j => (Phi a i * Phi a j) * (h i * h j))) := by
    intro a
    have step1 : (sumInt K (fun i => Phi a i * h i)) * (sumInt K (fun j => Phi a j * h j)) =
                 sumInt K (fun i => (Phi a i * h i) * sumInt K (fun j => Phi a j * h j)) := by
      have haux : ∀ m, (sumInt m (fun i => Phi a i * h i)) * (sumInt K (fun j => Phi a j * h j)) =
                       sumInt m (fun i => (Phi a i * h i) * sumInt K (fun j => Phi a j * h j)) := by
        intro m; induction m with
        | zero => simp [sumInt]
        | succ t ih => simp only [sumInt]; grind
      exact haux K
    rw [step1]
    have step2 : ∀ n, sumInt n (fun i => (Phi a i * h i) * sumInt K (fun j => Phi a j * h j)) =
                      sumInt n (fun i => sumInt K (fun j => (Phi a i * Phi a j) * (h i * h j))) := by
      intro n
      induction n with
      | zero => rfl
      | succ t ih =>
        simp only [sumInt]
        rw [ih, ← sumInt_scale]
        have inner : ∀ m, sumInt m (fun j => (Phi a t * h t) * (Phi a j * h j)) =
                          sumInt m (fun j => (Phi a t * Phi a j) * (h t * h j)) := by
          intro m
          induction m with
          | zero => rfl
          | succ s ihs => simp only [sumInt]; rw [ihs]; grind
        rw [inner K]
    exact step2 K
  have h2 : sumInt M (fun a => (sumInt K (fun i => Phi a i * h i)) *
                               (sumInt K (fun i => Phi a i * h i))) =
            sumInt M (fun a => sumInt K (fun i => sumInt K (fun j =>
              (Phi a i * Phi a j) * (h i * h j)))) := by
    have aux : ∀ m, sumInt m (fun a => (sumInt K (fun i => Phi a i * h i)) *
                                       (sumInt K (fun i => Phi a i * h i))) =
                    sumInt m (fun a => sumInt K (fun i => sumInt K (fun j =>
                      (Phi a i * Phi a j) * (h i * h j)))) := by
      intro m
      induction m with
      | zero => rfl
      | succ t ih => simp only [sumInt]; rw [ih, h1 t]
    exact aux M
  rw [h2, sumInt_swap]
  have aux2 : ∀ n, sumInt n (fun i => sumInt M (fun a => sumInt K (fun j =>
                     (Phi a i * Phi a j) * (h i * h j)))) =
                   sumInt n (fun i => sumInt K (fun j =>
                     sumInt M (fun a => Phi a i * Phi a j) * (h i * h j))) := by
    intro n
    induction n with
    | zero => rfl
    | succ t ih =>
      simp only [sumInt]
      rw [ih, sumInt_swap M K (fun a j => (Phi a t * Phi a j) * (h t * h j))]
      have inner : ∀ m, sumInt m (fun j => sumInt M (fun a => (Phi a t * Phi a j) * (h t * h j))) =
                        sumInt m (fun j => sumInt M (fun a => Phi a t * Phi a j) * (h t * h j)) := by
        intro m
        induction m with
        | zero => rfl
        | succ s ihs =>
          simp only [sumInt]
          rw [ihs]
          have hsc : sumInt M (fun a => (Phi a t * Phi a s) * (h t * h s)) =
                     (h t * h s) * sumInt M (fun a => Phi a t * Phi a s) := by
            rw [← sumInt_scale]
            have hcomm : ∀ p, sumInt p (fun a => (Phi a t * Phi a s) * (h t * h s)) =
                              sumInt p (fun a => (h t * h s) * (Phi a t * Phi a s)) := by
              intro p
              induction p with
              | zero => rfl
              | succ q ihq => simp only [sumInt]; rw [ihq]; grind
            exact hcomm M
          rw [hsc]; grind
      rw [inner K]
  exact aux2 K

/-- Helper: |g| <= m -> -m * (a^2 + b^2) <= 2 * g * a * b <= m * (a^2 + b^2). -/
theorem offdiag_amgm_bound (g m a b : Int) (hg1 : -m ≤ g) (hg2 : g ≤ m) :
    -(m * (a * a + b * b)) ≤ 2 * (g * (a * b)) ∧
    2 * (g * (a * b)) ≤ m * (a * a + b * b) := by
  have h1 : 0 ≤ (m - g) * ((a + b) * (a + b)) := Int.mul_nonneg (by omega) (int_sq_nonneg _)
  have h2 : 0 ≤ (m + g) * ((a - b) * (a - b)) := Int.mul_nonneg (by omega) (int_sq_nonneg _)
  have h3 : 0 ≤ (m - g) * ((a - b) * (a - b)) := Int.mul_nonneg (by omega) (int_sq_nonneg _)
  have h4 : 0 ≤ (m + g) * ((a + b) * (a + b)) := Int.mul_nonneg (by omega) (int_sq_nonneg _)
  have hid1 : (m - g) * ((a + b) * (a + b)) + (m + g) * ((a - b) * (a - b)) =
              2 * (m * (a * a + b * b) - 2 * (g * (a * b))) := by grind
  have hid2 : (m - g) * ((a - b) * (a - b)) + (m + g) * ((a + b) * (a + b)) =
              2 * (m * (a * a + b * b) + 2 * (g * (a * b))) := by grind
  exact ⟨by omega, by omega⟩

/-- Theorem 3.1: Exact Mutual-Coherence Restricted Isometry Property (RIP) Lower & Upper Bounds:
    For ANY K-column sub-dictionary with diagonal norm G_{ii} = c and off-diagonal |G_{ij}| <= m_mu:
      (c - (K - 1) * m_mu) * ||h||^2 <= sum_{i,j} G_{ij} h_i h_j <= (c + (K - 1) * m_mu) * ||h||^2! -/
theorem cs_coherence_rip_bounds (K : Nat) (G : Nat → Nat → Int) (c m_mu : Int) (h : Nat → Int)
    (hdiag : ∀ i, i < K → G i i = c)
    (hoff : ∀ i j, i < K → j < K → i ≠ j → -m_mu ≤ G i j ∧ G i j ≤ m_mu) :
    (c - (Int.ofNat K - 1) * m_mu) * sqNorm K h ≤
      sumInt K (fun i => sumInt K (fun j => G i j * (h i * h j))) ∧
    sumInt K (fun i => sumInt K (fun j => G i j * (h i * h j))) ≤
      (c + (Int.ofNat K - 1) * m_mu) * sqNorm K h := by
  have hlow_cell : ∀ i j, i < K → j < K →
      (if i == j then 2 * c * (h i * h i) else -(m_mu * (h i * h i + h j * h j))) ≤
      2 * (G i j * (h i * h j)) := by
    intro i j hi hj
    by_cases heq : i = j
    · subst heq
      have hbeq : (i == i) = true := beq_iff_eq.mpr rfl
      simp only [hbeq, ↓reduceIte, hdiag i hi]
      grind
    · have hbeq : (i == j) = false := by
        cases hb : (i == j)
        · rfl
        · exact absurd (beq_iff_eq.mp hb) heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have ho := hoff i j hi hj heq
      exact (offdiag_amgm_bound (G i j) m_mu (h i) (h j) ho.1 ho.2).1
  have hhi_cell : ∀ i j, i < K → j < K →
      2 * (G i j * (h i * h j)) ≤
      (if i == j then 2 * c * (h i * h i) else m_mu * (h i * h i + h j * h j)) := by
    intro i j hi hj
    by_cases heq : i = j
    · subst heq
      have hbeq : (i == i) = true := beq_iff_eq.mpr rfl
      simp only [hbeq, ↓reduceIte, hdiag i hi]
      grind
    · have hbeq : (i == j) = false := by
        cases hb : (i == j)
        · rfl
        · exact absurd (beq_iff_eq.mp hb) heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have ho := hoff i j hi hj heq
      exact (offdiag_amgm_bound (G i j) m_mu (h i) (h j) ho.1 ho.2).2
  have hsum_sign : ∀ s : Int,
      sumInt K (fun i => sumInt K (fun j =>
        if i == j then 2 * c * (h i * h i) else s * (m_mu * (h i * h i + h j * h j)))) =
      2 * (c + s * (Int.ofNat K - 1) * m_mu) * sqNorm K h := by
    intro s
    have hsplit : ∀ i, i < K →
        sumInt K (fun j => if i == j then 2 * c * (h i * h i)
                           else s * (m_mu * (h i * h i + h j * h j))) =
        (2 * c - 2 * s * m_mu) * (h i * h i) +
        s * m_mu * (Int.ofNat K * (h i * h i) + sqNorm K h) := by
      intro i hi
      have hdecomp : ∀ m, m ≤ K →
          sumInt m (fun j => if i == j then 2 * c * (h i * h i)
                             else s * (m_mu * (h i * h i + h j * h j))) =
          (if i < m then (2 * c - 2 * s * m_mu) * (h i * h i) else 0) +
          sumInt m (fun j => s * (m_mu * (h i * h i + h j * h j))) := by
        intro m
        induction m with
        | zero => intro _; simp [sumInt]
        | succ t ih =>
          intro hle
          simp only [sumInt]
          rw [ih (by omega)]
          by_cases heq : i = t
          · subst heq
            have hbeq : (i == i) = true := beq_iff_eq.mpr rfl
            have hlt1 : i < i + 1 := Nat.lt_succ_self i
            have hlt2 : ¬ (i < i) := Nat.lt_irrefl i
            simp only [hbeq, hlt1, hlt2, ↓reduceIte]
            grind
          · have hbeq : (i == t) = false := by
              cases hb : (i == t)
              · rfl
              · exact absurd (beq_iff_eq.mp hb) heq
            by_cases hlt : i < t
            · have hlt' : i < t + 1 := Nat.lt_succ_of_lt hlt
              simp only [hbeq, Bool.false_eq_true, hlt, hlt', ↓reduceIte]
              grind
            · have hlt' : ¬ (i < t + 1) := by omega
              simp only [hbeq, Bool.false_eq_true, hlt, hlt', ↓reduceIte]
              grind
      rw [hdecomp K (Nat.le_refl K)]
      simp only [hi, ↓reduceIte]
      have hlin : sumInt K (fun j => s * (m_mu * (h i * h i + h j * h j))) =
                  s * m_mu * (Int.ofNat K * (h i * h i) + sqNorm K h) := by
        unfold sqNorm
        have hstep : sumInt K (fun j => s * (m_mu * (h i * h i + h j * h j))) =
                     (s * m_mu) * sumInt K (fun j => h i * h i + h j * h j) := by
          rw [← sumInt_scale]
          have aux : ∀ m, sumInt m (fun j => s * (m_mu * (h i * h i + h j * h j))) =
                          sumInt m (fun j => (s * m_mu) * (h i * h i + h j * h j)) := by
            intro m; induction m with
            | zero => rfl
            | succ t ih => simp only [sumInt]; rw [ih]; grind
          exact aux K
        rw [hstep, sumInt_add, sumInt_const]
      rw [hlin]
    have houter : sumInt K (fun i => sumInt K (fun j =>
        if i == j then 2 * c * (h i * h i) else s * (m_mu * (h i * h i + h j * h j)))) =
        sumInt K (fun i => (2 * c - 2 * s * m_mu) * (h i * h i) +
                           s * m_mu * (Int.ofNat K * (h i * h i) + sqNorm K h)) := by
      have aux : ∀ m, m ≤ K →
          sumInt m (fun i => sumInt K (fun j =>
            if i == j then 2 * c * (h i * h i) else s * (m_mu * (h i * h i + h j * h j)))) =
          sumInt m (fun i => (2 * c - 2 * s * m_mu) * (h i * h i) +
                             s * m_mu * (Int.ofNat K * (h i * h i) + sqNorm K h)) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ t ih =>
          intro hle
          simp only [sumInt]
          rw [ih (by omega), hsplit t (by omega)]
      exact aux K (Nat.le_refl K)
    rw [houter, sumInt_add, sumInt_scale, sumInt_scale, sumInt_add, sumInt_scale, sumInt_const]
    unfold sqNorm
    grind
  have h2sum : sumInt K (fun i => sumInt K (fun j => 2 * (G i j * (h i * h j)))) =
               2 * sumInt K (fun i => sumInt K (fun j => G i j * (h i * h j))) := by
    rw [← sumInt_scale]
    have aux : ∀ m, sumInt m (fun i => sumInt K (fun j => 2 * (G i j * (h i * h j)))) =
                    sumInt m (fun i => 2 * sumInt K (fun j => G i j * (h i * h j))) := by
      intro m; induction m with
      | zero => rfl
      | succ t ih => simp only [sumInt]; rw [ih, sumInt_scale K 2 (fun j => G t j * (h t * h j))]
    exact aux K
  have hlow := sumInt_le K _ _ (fun i hi => sumInt_le K _ _ (fun j hj => hlow_cell i j hi hj))
  have hhi := sumInt_le K _ _ (fun i hi => sumInt_le K _ _ (fun j hj => hhi_cell i j hi hj))
  have hsm1 := hsum_sign (-1)
  have hsp1 := hsum_sign 1
  have hl_eq : sumInt K (fun i => sumInt K (fun j =>
      if i == j then 2 * c * (h i * h i) else -(m_mu * (h i * h i + h j * h j)))) =
      sumInt K (fun i => sumInt K (fun j =>
      if i == j then 2 * c * (h i * h i) else (-1) * (m_mu * (h i * h i + h j * h j)))) := by
    have aux : ∀ m, sumInt m (fun i => sumInt K (fun j =>
        if i == j then 2 * c * (h i * h i) else -(m_mu * (h i * h i + h j * h j)))) =
        sumInt m (fun i => sumInt K (fun j =>
        if i == j then 2 * c * (h i * h i) else (-1) * (m_mu * (h i * h i + h j * h j)))) := by
      intro m; induction m with
      | zero => rfl
      | succ t ih =>
        simp only [sumInt]; rw [ih]
        have inn : ∀ p, sumInt p (fun j => if t == j then 2 * c * (h t * h t) else -(m_mu * (h t * h t + h j * h j))) =
                        sumInt p (fun j => if t == j then 2 * c * (h t * h t) else (-1) * (m_mu * (h t * h t + h j * h j))) := by
          intro p; induction p with
          | zero => rfl
          | succ q ihq => simp only [sumInt]; rw [ihq]; by_cases hb : (t == q) = true <;> simp [hb]
        rw [inn K]
    exact aux K
  have hh_eq : sumInt K (fun i => sumInt K (fun j =>
      if i == j then 2 * c * (h i * h i) else m_mu * (h i * h i + h j * h j))) =
      sumInt K (fun i => sumInt K (fun j =>
      if i == j then 2 * c * (h i * h i) else (1) * (m_mu * (h i * h i + h j * h j)))) := by
    have aux : ∀ m, sumInt m (fun i => sumInt K (fun j =>
        if i == j then 2 * c * (h i * h i) else m_mu * (h i * h i + h j * h j))) =
        sumInt m (fun i => sumInt K (fun j =>
        if i == j then 2 * c * (h i * h i) else (1) * (m_mu * (h i * h i + h j * h j)))) := by
      intro m; induction m with
      | zero => rfl
      | succ t ih =>
        simp only [sumInt]; rw [ih]
        have inn : ∀ p, sumInt p (fun j => if t == j then 2 * c * (h t * h t) else m_mu * (h t * h t + h j * h j)) =
                        sumInt p (fun j => if t == j then 2 * c * (h t * h t) else (1) * (m_mu * (h t * h t + h j * h j))) := by
          intro p; induction p with
          | zero => rfl
          | succ q ihq => simp only [sumInt]; rw [ihq]; by_cases hb : (t == q) = true <;> simp [hb]
        rw [inn K]
    exact aux K
  rw [hl_eq, hsm1, h2sum] at hlow
  rw [hh_eq, hsp1, h2sum] at hhi
  exact ⟨by grind, by grind⟩

/-- Theorem 3.2: Exact Donoho-Elad / Tropp Low-Dose CT/MRI Unique Sparse Recovery Theorem:
    If K = 2s satisfies (K - 1) * m_mu < c (equivalently 2s < 1 + 1/mu), then ANY K-sparse
    difference h = x1 - x2 with identical measurements ||Phi h||^2 = 0 MUST be identically zero! -/
theorem cs_unique_sparse_recovery_from_coherence (M K : Nat) (Phi : Nat → Nat → Int)
    (c m_mu : Int) (h : Nat → Int)
    (hrip : (Int.ofNat K - 1) * m_mu < c)
    (hdiag : ∀ i, i < K → gramMat M Phi i i = c)
    (hoff : ∀ i j, i < K → j < K → i ≠ j → -m_mu ≤ gramMat M Phi i j ∧ gramMat M Phi i j ≤ m_mu)
    (hmeas : sqNorm M (fun a => sumInt K (fun i => Phi a i * h i)) = 0) :
    ∀ k, k < K → h k = 0 := by
  have hlb := (cs_coherence_rip_bounds K (gramMat M Phi) c m_mu h hdiag hoff).1
  rw [← sensing_energy_eq_gram_quad, hmeas] at hlb
  intro k hk
  by_cases hzero : h k = 0
  · exact hzero
  · exfalso
    have hsq : 0 < sqNorm K h := sumInt_sq_pos_of_exists_ne_zero K h k hk hzero
    have hpos : 0 < (c - (Int.ofNat K - 1) * m_mu) * sqNorm K h := Int.mul_pos (by omega) hsq
    omega

/-- Theorem 3.3: Exact Gram-Matrix Frobenius Lower Bound (Foundation of the Universal Welch Bound):
    For ANY M x N sensing matrix Phi with equal-norm columns ||phi_j||^2 = c:
      M * sum_{i=0}^{N-1} sum_{j=0}^{N-1} G_{ij}^2 >= (N * c)^2! -/
theorem welch_gram_frobenius_lower_bound (M N : Nat) (Phi : Nat → Nat → Int) (c : Int)
    (hcol : ∀ j, j < N → gramMat M Phi j j = c) :
    (Int.ofNat N * c) * (Int.ofNat N * c) ≤
    Int.ofNat M * sumInt N (fun i => sumInt N (fun j => gramMat M Phi i j * gramMat M Phi i j)) := by
  let S : Nat → Nat → Int := fun a b => sumInt N (fun j => Phi a j * Phi b j)
  have hfrob : sumInt N (fun i => sumInt N (fun j => gramMat M Phi i j * gramMat M Phi i j)) =
               sumInt M (fun a => sumInt M (fun b => S a b * S a b)) := by
    have hL : ∀ i j, gramMat M Phi i j * gramMat M Phi i j =
              sumInt M (fun a => sumInt M (fun b => (Phi a i * Phi b i) * (Phi a j * Phi b j))) := by
      intro i j
      unfold gramMat
      have s1 : (sumInt M (fun a => Phi a i * Phi a j)) * (sumInt M (fun b => Phi b i * Phi b j)) =
                sumInt M (fun a => (Phi a i * Phi a j) * sumInt M (fun b => Phi b i * Phi b j)) := by
        have haux : ∀ m, (sumInt m (fun a => Phi a i * Phi a j)) * (sumInt M (fun b => Phi b i * Phi b j)) =
                         sumInt m (fun a => (Phi a i * Phi a j) * sumInt M (fun b => Phi b i * Phi b j)) := by
          intro m; induction m with
          | zero => simp [sumInt]
          | succ t ih => simp only [sumInt]; grind
        exact haux M
      rw [s1]
      have s2 : ∀ m, sumInt m (fun a => (Phi a i * Phi a j) * sumInt M (fun b => Phi b i * Phi b j)) =
                     sumInt m (fun a => sumInt M (fun b => (Phi a i * Phi b i) * (Phi a j * Phi b j))) := by
        intro m; induction m with
        | zero => rfl
        | succ t ih =>
          simp only [sumInt]; rw [ih, ← sumInt_scale]
          have inn : ∀ p, sumInt p (fun b => (Phi t i * Phi t j) * (Phi b i * Phi b j)) =
                          sumInt p (fun b => (Phi t i * Phi b i) * (Phi t j * Phi b j)) := by
            intro p; induction p with
            | zero => rfl
            | succ q ihq => simp only [sumInt]; rw [ihq]; grind
          rw [inn M]
      exact s2 M
    have hR : ∀ a b, S a b * S a b =
              sumInt N (fun i => sumInt N (fun j => (Phi a i * Phi b i) * (Phi a j * Phi b j))) := by
      intro a b
      dsimp only [S]
      have s1 : (sumInt N (fun i => Phi a i * Phi b i)) * (sumInt N (fun j => Phi a j * Phi b j)) =
                sumInt N (fun i => (Phi a i * Phi b i) * sumInt N (fun j => Phi a j * Phi b j)) := by
        have haux : ∀ n, (sumInt n (fun i => Phi a i * Phi b i)) * (sumInt N (fun j => Phi a j * Phi b j)) =
                         sumInt n (fun i => (Phi a i * Phi b i) * sumInt N (fun j => Phi a j * Phi b j)) := by
          intro n; induction n with
          | zero => simp [sumInt]
          | succ t ih => simp only [sumInt]; grind
        exact haux N
      rw [s1]
      have s2 : ∀ n, sumInt n (fun i => (Phi a i * Phi b i) * sumInt N (fun j => Phi a j * Phi b j)) =
                     sumInt n (fun i => sumInt N (fun j => (Phi a i * Phi b i) * (Phi a j * Phi b j))) := by
        intro n; induction n with
        | zero => rfl
        | succ t ih => simp only [sumInt]; rw [ih, ← sumInt_scale]
      exact s2 N
    have h1 : sumInt N (fun i => sumInt N (fun j => gramMat M Phi i j * gramMat M Phi i j)) =
              sumInt N (fun i => sumInt N (fun j => sumInt M (fun a => sumInt M (fun b =>
                (Phi a i * Phi b i) * (Phi a j * Phi b j))))) := by
      have aux : ∀ n, sumInt n (fun i => sumInt N (fun j => gramMat M Phi i j * gramMat M Phi i j)) =
                      sumInt n (fun i => sumInt N (fun j => sumInt M (fun a => sumInt M (fun b =>
                        (Phi a i * Phi b i) * (Phi a j * Phi b j))))) := by
        intro n; induction n with
        | zero => rfl
        | succ t ih =>
          simp only [sumInt]; rw [ih]
          have inn : ∀ p, sumInt p (fun j => gramMat M Phi t j * gramMat M Phi t j) =
                          sumInt p (fun j => sumInt M (fun a => sumInt M (fun b =>
                            (Phi a t * Phi b t) * (Phi a j * Phi b j)))) := by
            intro p; induction p with
            | zero => rfl
            | succ q ihq => simp only [sumInt]; rw [ihq, hL t q]
          rw [inn N]
      exact aux N
    have h2 : sumInt M (fun a => sumInt M (fun b => S a b * S a b)) =
              sumInt M (fun a => sumInt M (fun b => sumInt N (fun i => sumInt N (fun j =>
                (Phi a i * Phi b i) * (Phi a j * Phi b j))))) := by
      have aux : ∀ m, sumInt m (fun a => sumInt M (fun b => S a b * S a b)) =
                      sumInt m (fun a => sumInt M (fun b => sumInt N (fun i => sumInt N (fun j =>
                        (Phi a i * Phi b i) * (Phi a j * Phi b j))))) := by
        intro m; induction m with
        | zero => rfl
        | succ t ih =>
          simp only [sumInt]; rw [ih]
          have inn : ∀ p, sumInt p (fun b => S t b * S t b) =
                          sumInt p (fun b => sumInt N (fun i => sumInt N (fun j =>
                            (Phi t i * Phi b i) * (Phi t j * Phi b j)))) := by
            intro p; induction p with
            | zero => rfl
            | succ q ihq => simp only [sumInt]; rw [ihq, hR t q]
          rw [inn M]
      exact aux M
    rw [h1, h2]
    -- Four-fold finite sum swap: i,j,a,b -> a,b,i,j
    have sw1 : ∀ i, sumInt N (fun j => sumInt M (fun a => sumInt M (fun b =>
                      (Phi a i * Phi b i) * (Phi a j * Phi b j)))) =
                    sumInt M (fun a => sumInt N (fun j => sumInt M (fun b =>
                      (Phi a i * Phi b i) * (Phi a j * Phi b j)))) :=
      fun i => sumInt_swap N M _
    have hs1 : sumInt N (fun i => sumInt N (fun j => sumInt M (fun a => sumInt M (fun b =>
                 (Phi a i * Phi b i) * (Phi a j * Phi b j))))) =
               sumInt M (fun a => sumInt N (fun i => sumInt M (fun b => sumInt N (fun j =>
                 (Phi a i * Phi b i) * (Phi a j * Phi b j))))) := by
      have p1 : sumInt N (fun i => sumInt N (fun j => sumInt M (fun a => sumInt M (fun b =>
                  (Phi a i * Phi b i) * (Phi a j * Phi b j))))) =
                sumInt N (fun i => sumInt M (fun a => sumInt N (fun j => sumInt M (fun b =>
                  (Phi a i * Phi b i) * (Phi a j * Phi b j))))) := by
        have aux : ∀ n, sumInt n (fun i => sumInt N (fun j => sumInt M (fun a => sumInt M (fun b =>
                          (Phi a i * Phi b i) * (Phi a j * Phi b j))))) =
                        sumInt n (fun i => sumInt M (fun a => sumInt N (fun j => sumInt M (fun b =>
                          (Phi a i * Phi b i) * (Phi a j * Phi b j))))) := by
          intro n; induction n with
          | zero => rfl
          | succ t ih => simp only [sumInt]; rw [ih, sw1 t]
        exact aux N
      rw [p1, sumInt_swap]
      have aux2 : ∀ m, sumInt m (fun a => sumInt N (fun i => sumInt N (fun j => sumInt M (fun b =>
                         (Phi a i * Phi b i) * (Phi a j * Phi b j))))) =
                       sumInt m (fun a => sumInt N (fun i => sumInt M (fun b => sumInt N (fun j =>
                         (Phi a i * Phi b i) * (Phi a j * Phi b j))))) := by
        intro m; induction m with
        | zero => rfl
        | succ t ih =>
          simp only [sumInt]; rw [ih]
          have inn : ∀ n, sumInt n (fun i => sumInt N (fun j => sumInt M (fun b =>
                            (Phi t i * Phi b i) * (Phi t j * Phi b j)))) =
                          sumInt n (fun i => sumInt M (fun b => sumInt N (fun j =>
                            (Phi t i * Phi b i) * (Phi t j * Phi b j)))) := by
            intro n; induction n with
            | zero => rfl
            | succ q ihq =>
              simp only [sumInt]
              rw [ihq, sumInt_swap N M (fun j b => (Phi t q * Phi b q) * (Phi t j * Phi b j))]
          rw [inn N]
      exact aux2 M
    rw [hs1]
    have aux3 : ∀ m, sumInt m (fun a => sumInt N (fun i => sumInt M (fun b => sumInt N (fun j =>
                       (Phi a i * Phi b i) * (Phi a j * Phi b j))))) =
                     sumInt m (fun a => sumInt M (fun b => sumInt N (fun i => sumInt N (fun j =>
                       (Phi a i * Phi b i) * (Phi a j * Phi b j))))) := by
      intro m; induction m with
      | zero => rfl
      | succ t ih =>
        simp only [sumInt]
        rw [ih, sumInt_swap N M (fun i b => sumInt N (fun j => (Phi t i * Phi b i) * (Phi t j * Phi b j)))]
    exact aux3 M
  rw [hfrob]
  have hdiag_le : sumInt M (fun a => S a a * S a a) ≤
                  sumInt M (fun a => sumInt M (fun b => S a b * S a b)) := by
    apply sumInt_le
    intro a ha
    have hpick : ∀ m, a < m → S a a * S a a ≤ sumInt m (fun b => S a b * S a b) := by
      intro m
      induction m with
      | zero => intro hlt; omega
      | succ t ih =>
        intro hlt
        simp only [sumInt]
        by_cases heq : a = t
        · subst heq
          have hnn := sumInt_nonneg a (fun b => S a b * S a b) (fun b _ => int_sq_nonneg _)
          omega
        · have h1 := ih (by omega)
          have h2 := int_sq_nonneg (S a t)
          omega
    exact hpick M ha
  have htr : sumInt M (fun a => S a a) = Int.ofNat N * c := by
    dsimp only [S]
    rw [sumInt_swap]
    have haux : ∀ n, n ≤ N → sumInt n (fun j => sumInt M (fun a => Phi a j * Phi a j)) =
                             sumInt n (fun _ => c) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ t ih =>
        intro hle
        simp only [sumInt]
        rw [ih (by omega)]
        have hc := hcol t (by omega)
        unfold gramMat at hc
        omega
    rw [haux N (Nat.le_refl N), sumInt_const]
  have hcs := (sumInt_cauchy_schwarz_sos M (fun a => S a a)).2
  rw [htr] at hcs
  have hM : 0 ≤ Int.ofNat M := Int.natCast_nonneg M
  have hmul := Int.mul_nonneg hM (by omega : 0 ≤ sumInt M (fun a => sumInt M (fun b => S a b * S a b)) -
                                                 sumInt M (fun a => S a a * S a a))
  grind

/-- Theorem 3.4: Exact Universal Welch Coherence Lower Bound for Low-Dose CT/MRI Sensing Matrices:
    For ANY M x N matrix Phi (0 < N) with column norms ||phi_j||^2 = c and max off-diagonal |G_{ij}| <= m_mu:
      M * (N - 1) * m_mu^2 >= (N - M) * c^2  (i.e. mu^2 >= (N - M) / (M * (N - 1)))! -/
theorem welch_coherence_lower_bound_universal (M N : Nat) (Phi : Nat → Nat → Int) (c m_mu : Int)
    (hN : 0 < N)
    (hcol : ∀ j, j < N → gramMat M Phi j j = c)
    (hoff : ∀ i j, i < N → j < N → i ≠ j → -m_mu ≤ gramMat M Phi i j ∧ gramMat M Phi i j ≤ m_mu) :
    (Int.ofNat N - Int.ofNat M) * (c * c) ≤
    Int.ofNat M * (Int.ofNat N - 1) * (m_mu * m_mu) := by
  have hlb := welch_gram_frobenius_lower_bound M N Phi c hcol
  have hub_cell : ∀ i j, i < N → j < N →
      gramMat M Phi i j * gramMat M Phi i j ≤ if i == j then c * c else m_mu * m_mu := by
    intro i j hi hj
    by_cases heq : i = j
    · subst heq
      have hbeq : (i == i) = true := beq_iff_eq.mpr rfl
      simp only [hbeq, ↓reduceIte, hcol i hi]
      exact Int.le_refl _
    · have hbeq : (i == j) = false := by
        cases hb : (i == j)
        · rfl
        · exact absurd (beq_iff_eq.mp hb) heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have ho := hoff i j hi hj heq
      have hp : 0 ≤ (m_mu - gramMat M Phi i j) * (m_mu + gramMat M Phi i j) :=
        Int.mul_nonneg (by omega) (by omega)
      grind
  have hub_row : ∀ i, i < N →
      sumInt N (fun j => if i == j then c * c else m_mu * m_mu) =
      c * c + (Int.ofNat N - 1) * (m_mu * m_mu) := by
    intro i hi
    have haux : ∀ m, m ≤ N →
        sumInt m (fun j => if i == j then c * c else m_mu * m_mu) =
        (if i < m then c * c - m_mu * m_mu else 0) + Int.ofNat m * (m_mu * m_mu) := by
      intro m
      induction m with
      | zero => intro _; simp [sumInt]
      | succ t ih =>
        intro hle
        simp only [sumInt]
        rw [ih (by omega)]
        by_cases heq : i = t
        · subst heq
          have hbeq : (i == i) = true := beq_iff_eq.mpr rfl
          have hlt1 : i < i + 1 := Nat.lt_succ_self i
          have hlt2 : ¬ (i < i) := Nat.lt_irrefl i
          simp only [hbeq, hlt1, hlt2, ↓reduceIte]
          grind
        · have hbeq : (i == t) = false := by
            cases hb : (i == t)
            · rfl
            · exact absurd (beq_iff_eq.mp hb) heq
          by_cases hlt : i < t
          · have hlt' : i < t + 1 := Nat.lt_succ_of_lt hlt
            simp only [hbeq, Bool.false_eq_true, hlt, hlt', ↓reduceIte]
            grind
          · have hlt' : ¬ (i < t + 1) := by omega
            simp only [hbeq, Bool.false_eq_true, hlt, hlt', ↓reduceIte]
            grind
    rw [haux N (Nat.le_refl N)]
    simp only [hi, ↓reduceIte]
    grind
  have hub : sumInt N (fun i => sumInt N (fun j => gramMat M Phi i j * gramMat M Phi i j)) ≤
             Int.ofNat N * (c * c + (Int.ofNat N - 1) * (m_mu * m_mu)) := by
    have h1 := sumInt_le N _ _ (fun i hi => sumInt_le N _ _ (fun j hj => hub_cell i j hi hj))
    have h2 : sumInt N (fun i => sumInt N (fun j => if i == j then c * c else m_mu * m_mu)) =
              Int.ofNat N * (c * c + (Int.ofNat N - 1) * (m_mu * m_mu)) := by
      have aux : ∀ m, m ≤ N →
          sumInt m (fun i => sumInt N (fun j => if i == j then c * c else m_mu * m_mu)) =
          sumInt m (fun _ => c * c + (Int.ofNat N - 1) * (m_mu * m_mu)) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ t ih => simp only [sumInt]; intro hle; rw [ih (by omega), hub_row t (by omega)]
      rw [aux N (Nat.le_refl N), sumInt_const]
    omega
  have hM : 0 ≤ Int.ofNat M := Int.natCast_nonneg M
  have hmul := Int.mul_nonneg hM (by omega : 0 ≤ Int.ofNat N * (c * c + (Int.ofNat N - 1) * (m_mu * m_mu)) -
    sumInt N (fun i => sumInt N (fun j => gramMat M Phi i j * gramMat M Phi i j)))
  have htot : (Int.ofNat N * c) * (Int.ofNat N * c) ≤
              Int.ofNat M * (Int.ofNat N * (c * c + (Int.ofNat N - 1) * (m_mu * m_mu))) := by
    grind
  have hfac : Int.ofNat N * (Int.ofNat M * (Int.ofNat N - 1) * (m_mu * m_mu) -
                             (Int.ofNat N - Int.ofNat M) * (c * c)) =
              Int.ofNat M * (Int.ofNat N * (c * c + (Int.ofNat N - 1) * (m_mu * m_mu))) -
              (Int.ofNat N * c) * (Int.ofNat N * c) := by grind
  have hNp : 0 < Int.ofNat N := by grind
  by_cases hok : (Int.ofNat N - Int.ofNat M) * (c * c) ≤
                 Int.ofNat M * (Int.ofNat N - 1) * (m_mu * m_mu)
  · exact hok
  · exfalso
    have hm2 := Int.mul_pos hNp (by omega : 0 < -(Int.ofNat M * (Int.ofNat N - 1) * (m_mu * m_mu) -
                                                  (Int.ofNat N - Int.ofNat M) * (c * c)))
    have hprod_neg : Int.ofNat N * (Int.ofNat M * (Int.ofNat N - 1) * (m_mu * m_mu) -
                                    (Int.ofNat N - Int.ofNat M) * (c * c)) < 0 := by grind
    omega

/-- Exact 3x4 Equiangular Tight Frame (ETF) sensing matrix achieving Welch equality mu = 1/3. -/
def etf3x4 (a j : Nat) : Int :=
  match a, j with
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1
  | _, _ => 0

/-- Theorem 3.5: Certified 3x4 Equiangular Tight Frame achieves EXACT Welch Equality (mu = 1/3)
    and certifies unique 1-sparse recovery (2s = 2 < 1 + 1/mu = 4)! -/
theorem etf_3x4_achieves_welch_equality :
    (gramMat 3 etf3x4 0 0 = 3 ∧ gramMat 3 etf3x4 1 1 = 3 ∧
     gramMat 3 etf3x4 2 2 = 3 ∧ gramMat 3 etf3x4 3 3 = 3) ∧
    (gramMat 3 etf3x4 0 1 = -1 ∧ gramMat 3 etf3x4 0 2 = -1 ∧ gramMat 3 etf3x4 0 3 = -1 ∧
     gramMat 3 etf3x4 1 2 = -1 ∧ gramMat 3 etf3x4 1 3 = -1 ∧ gramMat 3 etf3x4 2 3 = -1) ∧
    (3 * (4 - 1) * (1 * 1) = (4 - 3) * (3 * 3)) := by
  decide

/-! ## 4. Lossless NVFP4 E2M1 2:4 Sparse IMRT Beamlet Dose-Matrix Codec Exactness -/

def nvfp4EncImrt (v : Int) : Nat :=
  if v == 1 then 2 else if v == -1 then 10 else 0

def nvfp4DecImrt (nib : Nat) : Int :=
  if nib == 2 then 1 else if nib == 10 then -1 else 0

theorem nvfp4_e2m1_imrt_lossless_ternary (v : Int) (hv : v = -1 ∨ v = 0 ∨ v = 1) :
    nvfp4DecImrt (nvfp4EncImrt v) = v := by
  rcases hv with rfl | rfl | rfl <;> decide

def dotImrt : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => a * b + dotImrt rest

theorem sm121_imrt_three_arm_exact :
    ∀ xs : List (Int × Int),
      dotImrt (xs.map (fun p => (-p.1, p.2))) = - dotImrt xs ∧
      dotImrt (xs.map (fun p => (0, p.2))) = 0 := by
  intro xs
  induction xs with
  | nil => simp [dotImrt]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.map, dotImrt]
    exact ⟨by grind, by grind⟩

/-! ## 5. Six Structural Broken-Model Negative Controls (neg_ctrl_*) -/

/-- NC1: Applying hypofractionation (larger dose/fraction d2 = 30 > d1 = 20) to a high-alpha/beta
    tumor (rT = 100 > rO = 30) strictly INCREASES OAR damage at equal tumor BED! -/
theorem neg_ctrl_1_hypofrac_hurts_oar_high_ab_tumor :
    bedScaled 39 20 100 = bedScaled 24 30 100 ∧
    bedScaled 39 20 30 < bedScaled 24 30 30 := by
  decide

/-- NC2: Removing Tikhonov regularization (lam = 0) with collinear beamlets breaks IMRT uniqueness:
    distinct plans x1 = (2,0) and x2 = (0,2) yield IDENTICAL cost Q(x1) = Q(x2). -/
theorem neg_ctrl_2_unregularized_collinear_imrt_nonunique :
    let AT : Nat → Nat → Int := fun _ _ => 1
    let AO : Nat → Nat → Int := fun _ _ => 0
    let drx : Nat → Int := fun _ => 2
    let x1 : Nat → Int := fun j => if j == 0 then 2 else 0
    let x2 : Nat → Int := fun j => if j == 1 then 2 else 0
    x1 0 ≠ x2 0 ∧
    imrtCost 2 1 1 1 1 0 AT AO drx x1 = imrtCost 2 1 1 1 1 0 AT AO drx x2 := by
  decide

/-- NC3: Setting an unphysical negative OAR penalty weight (wO = -5 < 0) destroys IMRT convexity:
    2 Q(x) + 2 Q(y) - Q_2(x + y) < 0! -/
theorem neg_ctrl_3_negative_oar_weight_breaks_convexity :
    let AT : Nat → Nat → Int := fun _ _ => 0
    let AO : Nat → Nat → Int := fun _ _ => 1
    let drx : Nat → Int := fun _ => 0
    let x : Nat → Int := fun _ => 2
    let y : Nat → Int := fun _ => 0
    2 * imrtCost 1 1 1 1 (-5) 1 AT AO drx x +
    2 * imrtCost 1 1 1 1 (-5) 1 AT AO drx y -
    imrtCost 1 1 1 1 (-5) 1 AT AO (fun i => 2 * drx i) (fun j => x j + y j) < 0 := by
  decide

/-- NC4: Right at the Donoho-Elad sharpness boundary 2s = 4 = 1 + 1/mu on the 3x4 ETF (mu = 1/3),
    two DISTINCT 2-sparse images x1 = (1,1,0,0) and x2 = (0,0,-1,-1) produce IDENTICAL measurements! -/
theorem neg_ctrl_4_coherence_boundary_2sparse_nonunique :
    let x1 : Nat → Int := fun j => if j < 2 then 1 else 0
    let x2 : Nat → Int := fun j => if j < 2 then 0 else -1
    x1 0 ≠ x2 0 ∧
    sqNorm 3 (fun a => sumInt 4 (fun j => etf3x4 a j * (x1 j - x2 j))) = 0 := by
  decide

/-- NC5: Claiming a 3x4 unit-norm dictionary with coherence strictly below the Welch bound
    (m_mu = 0 < 1 at c = 3) violates M * (N - 1) * m_mu^2 >= (N - M) * c^2! -/
theorem neg_ctrl_5_sub_welch_coherence_impossible :
    (3 : Int) * (4 - 1) * (0 * 0) < (4 - 3) * (3 * 3) := by
  decide

/-- NC6: Collinear sensing columns (mu = 1, m_mu = c = 3) break uniqueness even for 1-sparse images:
    distinct 1-sparse images (1, 0) and (0, 1) have identical measurements. -/
theorem neg_ctrl_6_collinear_columns_break_1sparse_uniqueness :
    let Phi : Nat → Nat → Int := fun _ _ => 1
    let x1 : Nat → Int := fun j => if j == 0 then 1 else 0
    let x2 : Nat → Int := fun j => if j == 1 then 1 else 0
    x1 0 ≠ x2 0 ∧
    sqNorm 3 (fun a => sumInt 2 (fun j => Phi a j * (x1 j - x2 j))) = 0 := by
  decide

end PhysRadiotherapyImaging
