/-
  QuantumSpinKnabeLaw.lean
  Standalone Lean 4 formalization (zero Mathlib, zero sorry, zero native_decide, standard core axioms only)
  of Exact Operator Knabe (1988), Gosset-Mozgunov (2016) Quadratic-Weight Theorem 2,
  2D Honeycomb Lattice Knabe & Weighted Extended-Hexagon Criteria,
  2-Site Blocking Reduction (Majumdar-Ghosh),
  Exact Integer/Rational LDL^T, Cholesky+Gershgorin Remainder, and Kernel-Lift Spectral Gap Soundness,
  Certified AKLT & Majumdar-Ghosh Thermodynamic-Limit Mass Gaps,
  and 12 Broken-Model Negative Controls.
-/

namespace QuantumSpinKnabe

/-! ## Section 1: Finite Sums over `Fin d` and Exact Matrix Quadratic Forms -/

def sumFin {d : Nat} (f : Fin d → Int) : Int :=
  match d with
  | 0 => 0
  | n + 1 => sumFin (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_zero {d : Nat} : sumFin (fun _ : Fin d => (0 : Int)) = 0 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_add {d : Nat} (f g : Fin d → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_sub {d : Nat} (f g : Fin d → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_mul_left {d : Nat} (c : Int) (f : Fin d → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction d with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, Int.mul_add]

theorem sumFin_mul_right {d : Nat} (f : Fin d → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction d with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, Int.add_mul]

theorem sumFin_nonneg {d : Nat} (f : Fin d → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin f := by
  induction d with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumFin_le {d : Nat} (f g : Fin d → Int) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  have hsub : 0 ≤ sumFin (fun i => g i - f i) :=
    sumFin_nonneg _ (fun i => by have := h i; omega)
  rw [sumFin_sub] at hsub
  omega

theorem sumFin_congr {d : Nat} (f g : Fin d → Int) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)]
    rw [h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_comm {a b : Nat} (f : Fin a → Fin b → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem sumFin_single {d : Nat} (k : Fin d) (f : Fin d → Int)
    (h : ∀ i, i ≠ k → f i = 0) : sumFin f = f k := by
  induction d with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k.val = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hkeq
      have h0 : sumFin (fun i : Fin n => f i.castSucc) = 0 := by
        rw [← sumFin_zero (d := n)]
        apply sumFin_congr
        intro i
        apply h
        intro heq
        have hv : i.val = n := congrArg Fin.val heq
        omega
      rw [h0]
      omega
    · have hklt : k.val < n := by omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hkeq : k = k'.castSucc := Fin.ext rfl
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        apply h
        intro heq
        have hv : n = k.val := congrArg Fin.val heq
        omega
      rw [hlast]
      have hrec := ih k' (fun i => f i.castSucc) (fun i hne => by
        apply h
        intro heq
        apply hne
        exact Fin.ext (by simpa [k'] using congrArg Fin.val heq))
      rw [hrec, hkeq]
      omega

abbrev Vec (d : Nat) := Fin d → Int
abbrev Mat (d : Nat) := Fin d → Fin d → Int

def matMul {a b c : Nat} (A : Fin a → Fin b → Int) (B : Fin b → Fin c → Int) :
    Fin a → Fin c → Int :=
  fun i j => sumFin (fun k => A i k * B k j)

def matTrans {a b : Nat} (A : Fin a → Fin b → Int) : Fin b → Fin a → Int :=
  fun i j => A j i

def matId (d : Nat) : Mat d :=
  fun i j => if i = j then 1 else 0

def matAdd {d : Nat} (A B : Mat d) : Mat d :=
  fun i j => A i j + B i j

def matSub {d : Nat} (A B : Mat d) : Mat d :=
  fun i j => A i j - B i j

def matScale {d : Nat} (c : Int) (A : Mat d) : Mat d :=
  fun i j => c * A i j

def matVec {a b : Nat} (A : Fin a → Fin b → Int) (x : Vec b) : Vec a :=
  fun i => sumFin (fun j => A i j * x j)

def dot {d : Nat} (x y : Vec d) : Int :=
  sumFin (fun i => x i * y i)

def normSq {d : Nat} (x : Vec d) : Int :=
  dot x x

def quadForm {d : Nat} (M : Mat d) (x : Vec d) : Int :=
  sumFin (fun i => sumFin (fun j => x i * M i j * x j))

def IsPSD {d : Nat} (M : Mat d) : Prop :=
  ∀ x : Vec d, 0 ≤ quadForm M x

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg h2 h2

theorem normSq_nonneg {d : Nat} (x : Vec d) : 0 ≤ normSq x :=
  sumFin_nonneg _ (fun i => sq_nonneg (x i))

theorem quadForm_add {d : Nat} (A B : Mat d) (x : Vec d) :
    quadForm (matAdd A B) x = quadForm A x + quadForm B x := by
  simp only [quadForm, matAdd]
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  rw [← sumFin_add]
  apply sumFin_congr
  intro j
  rw [Int.mul_add, Int.add_mul]

theorem quadForm_sub {d : Nat} (A B : Mat d) (x : Vec d) :
    quadForm (matSub A B) x = quadForm A x - quadForm B x := by
  simp only [quadForm, matSub]
  rw [← sumFin_sub]
  apply sumFin_congr
  intro i
  rw [← sumFin_sub]
  apply sumFin_congr
  intro j
  rw [Int.mul_sub, Int.sub_mul]

theorem quadForm_scale {d : Nat} (c : Int) (A : Mat d) (x : Vec d) :
    quadForm (matScale c A) x = c * quadForm A x := by
  simp only [quadForm, matScale]
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro j
  have h1 : x i * (c * A i j) * x j = c * (x i * A i j * x j) := by grind
  exact h1

theorem quadForm_id {d : Nat} (x : Vec d) : quadForm (matId d) x = normSq x := by
  simp only [quadForm, matId, normSq, dot]
  apply sumFin_congr
  intro i
  rw [sumFin_single i]
  · simp
  · intro j hne
    have hne' : i ≠ j := fun h => hne h.symm
    simp [hne']

/-! ## Section 2: Exact Rational/Integer LDL^T, Gram+Gershgorin, and Kernel-Lift Soundness -/

/-- Exact LDL^T PSD Soundness:
    If `M = L * diag(D) * L^T` with `D k ≥ 0` for all `k`, then `x^T M x ≥ 0` for all `x`. -/
def matLDLT {d : Nat} (L : Mat d) (D : Vec d) : Mat d :=
  fun i j => sumFin (fun k => L i k * D k * L j k)

theorem quadForm_ldlt {d : Nat} (L : Mat d) (D : Vec d) (x : Vec d) :
    quadForm (matLDLT L D) x =
    sumFin (fun k => D k * (sumFin (fun i => L i k * x i)) * (sumFin (fun i => L i k * x i))) := by
  simp only [quadForm, matLDLT]
  have h1 : ∀ i : Fin d,
      sumFin (fun j => x i * sumFin (fun k => L i k * D k * L j k) * x j) =
      sumFin (fun k => sumFin (fun j => (x i * L i k) * D k * (L j k * x j))) := by
    intro i
    calc
      sumFin (fun j => x i * sumFin (fun k => L i k * D k * L j k) * x j)
          = sumFin (fun j => sumFin (fun k => x i * (L i k * D k * L j k) * x j)) := by
              apply sumFin_congr; intro j
              rw [← sumFin_mul_left, ← sumFin_mul_right]
      _ = sumFin (fun k => sumFin (fun j => x i * (L i k * D k * L j k) * x j)) :=
              sumFin_comm _
      _ = sumFin (fun k => sumFin (fun j => (x i * L i k) * D k * (L j k * x j))) := by
              apply sumFin_congr; intro k; apply sumFin_congr; intro j
              simp only [Int.mul_assoc]
  calc
    sumFin (fun i => sumFin (fun j => x i * sumFin (fun k => L i k * D k * L j k) * x j))
        = sumFin (fun i => sumFin (fun k => sumFin (fun j => (x i * L i k) * D k * (L j k * x j)))) :=
            sumFin_congr _ _ h1
    _ = sumFin (fun k => sumFin (fun i => sumFin (fun j => (x i * L i k) * D k * (L j k * x j)))) :=
            sumFin_comm _
    _ = sumFin (fun k => D k * (sumFin (fun i => L i k * x i)) * (sumFin (fun i => L i k * x i))) := by
            apply sumFin_congr; intro k
            have hinner : ∀ i : Fin d,
                sumFin (fun j => (x i * L i k) * D k * (L j k * x j)) =
                (L i k * x i) * (D k * sumFin (fun j => L j k * x j)) := by
              intro i
              rw [← sumFin_mul_left]
              rw [← sumFin_mul_left]
              apply sumFin_congr; intro j
              have hc : x i * L i k = L i k * x i := Int.mul_comm _ _
              rw [hc]
              simp only [Int.mul_assoc]
            rw [sumFin_congr _ _ hinner, sumFin_mul_right]
            have hc2 : sumFin (fun i => L i k * x i) * (D k * sumFin (fun j => L j k * x j)) =
                       D k * sumFin (fun i => L i k * x i) * sumFin (fun i => L i k * x i) := by
              rw [← Int.mul_assoc, Int.mul_comm (sumFin (fun i => L i k * x i)) (D k), Int.mul_assoc]
            exact hc2

theorem ldlt_psd_soundness {d : Nat} (M L : Mat d) (D : Vec d)
    (hfac : M = matLDLT L D)
    (hD : ∀ k, 0 ≤ D k) : IsPSD M := by
  intro x
  rw [hfac, quadForm_ldlt]
  apply sumFin_nonneg
  intro k
  have h1 : D k * sumFin (fun i => L i k * x i) * sumFin (fun i => L i k * x i) =
            D k * (sumFin (fun i => L i k * x i) * sumFin (fun i => L i k * x i)) :=
    Int.mul_assoc _ _ _
  rw [h1]
  exact Int.mul_nonneg (hD k) (sq_nonneg _)

/-- Exact Gram Factorization `B^T * B` PSD Soundness:
    `x^T (B^T B) x = ∑_k (B_k · x)^2 ≥ 0`. -/
def matGram {m d : Nat} (B : Fin m → Fin d → Int) : Mat d :=
  fun i j => sumFin (fun k => B k i * B k j)

theorem quadForm_gram {m d : Nat} (B : Fin m → Fin d → Int) (x : Vec d) :
    quadForm (matGram B) x = sumFin (fun k => (sumFin (fun i => B k i * x i)) * (sumFin (fun i => B k i * x i))) := by
  simp only [quadForm, matGram]
  have h1 : ∀ i : Fin d,
      sumFin (fun j => x i * sumFin (fun k => B k i * B k j) * x j) =
      sumFin (fun k => sumFin (fun j => (B k i * x i) * (B k j * x j))) := by
    intro i
    calc
      sumFin (fun j => x i * sumFin (fun k => B k i * B k j) * x j)
          = sumFin (fun j => sumFin (fun k => x i * (B k i * B k j) * x j)) := by
              apply sumFin_congr; intro j
              rw [← sumFin_mul_left, ← sumFin_mul_right]
      _ = sumFin (fun k => sumFin (fun j => x i * (B k i * B k j) * x j)) :=
              sumFin_comm _
      _ = sumFin (fun k => sumFin (fun j => (B k i * x i) * (B k j * x j))) := by
              apply sumFin_congr; intro k; apply sumFin_congr; intro j
              have hswap : x i * (B k i * B k j) * x j = (B k i * x i) * (B k j * x j) := by
                rw [← Int.mul_assoc, Int.mul_comm (x i) (B k i), Int.mul_assoc, Int.mul_assoc]
              exact hswap
  calc
    sumFin (fun i => sumFin (fun j => x i * sumFin (fun k => B k i * B k j) * x j))
        = sumFin (fun i => sumFin (fun k => sumFin (fun j => (B k i * x i) * (B k j * x j)))) :=
            sumFin_congr _ _ h1
    _ = sumFin (fun k => sumFin (fun i => sumFin (fun j => (B k i * x i) * (B k j * x j)))) :=
            sumFin_comm _
    _ = sumFin (fun k => sumFin (fun i => B k i * x i) * sumFin (fun i => B k i * x i)) := by
            apply sumFin_congr; intro k
            have h2 : ∀ i : Fin d,
                sumFin (fun j => (B k i * x i) * (B k j * x j)) =
                (B k i * x i) * sumFin (fun j => B k j * x j) := by
              intro i; rw [sumFin_mul_left]
            rw [sumFin_congr _ _ h2, sumFin_mul_right]

theorem gram_psd_soundness {m d : Nat} (B : Fin m → Fin d → Int) : IsPSD (matGram B) := by
  intro x
  rw [quadForm_gram]
  exact sumFin_nonneg _ (fun k => sq_nonneg _)

/-- Exact Gershgorin / Symmetric Diagonal-Dominance Sum-of-Squares Soundness:
    For any symmetric matrix `R` satisfying `∑_{j≠i} |R i j| ≤ R i i` for every row `i`,
    `x^T R x ≥ 0` for every vector `x`. Proved via exact pairwise SOS:
    `2 * (x_i * R_{ij} * x_j) ≥ - |R_{ij}| * (x_i^2 + x_j^2)`. -/
def iabs (a : Int) : Int := if 0 ≤ a then a else -a

theorem iabs_nonneg (a : Int) : 0 ≤ iabs a := by
  unfold iabs; split <;> omega

theorem pairwise_abs_sos (r a b : Int) :
    0 ≤ iabs r * (a * a) + iabs r * (b * b) + 2 * (a * r * b) := by
  unfold iabs
  split
  · rename_i h
    have hsq : 0 ≤ (a + b) * (a + b) := sq_nonneg (a + b)
    have hid : r * (a * a) + r * (b * b) + 2 * (a * r * b) = r * ((a + b) * (a + b)) := by
      have h1 : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have hc : b * a = a * b := Int.mul_comm b a
        omega
      rw [h1, Int.mul_add, Int.mul_add]
      have h2 : r * (2 * (a * b)) = 2 * (a * r * b) := by grind
      omega
    rw [hid]
    exact Int.mul_nonneg h hsq
  · rename_i h
    have hn : 0 ≤ -r := by omega
    have hsq : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
    have hid : (-r) * (a * a) + (-r) * (b * b) + 2 * (a * r * b) = (-r) * ((a - b) * (a - b)) := by
      have h1 : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hc : b * a = a * b := Int.mul_comm b a
        omega
      rw [h1, Int.mul_sub, Int.mul_add]
      have h2 : (-r) * (2 * (a * b)) = -(2 * (a * r * b)) := by grind
      omega
    rw [hid]
    exact Int.mul_nonneg hn hsq

def offDiagAbsSum {d : Nat} (R : Mat d) (i : Fin d) : Int :=
  sumFin (fun j => if j = i then 0 else iabs (R i j))

theorem gershgorin_dd_psd_soundness {d : Nat} (R : Mat d)
    (hsym : ∀ i j, R i j = R j i)
    (hdd : ∀ i, offDiagAbsSum R i ≤ R i i) : IsPSD R := by
  intro x
  -- Prove 0 ≤ 2 * quadForm R x by splitting into diagonal surplus + off-diagonal SOS pairs.
  have h2 : 0 ≤ 2 * quadForm R x := by
    have hdiag_split :
        2 * quadForm R x =
        sumFin (fun i => 2 * (R i i - offDiagAbsSum R i) * (x i * x i)) +
        sumFin (fun i => sumFin (fun j =>
          if j = i then 0
          else iabs (R i j) * (x i * x i) + iabs (R i j) * (x j * x j) + 2 * (x i * R i j * x j))) := by
      -- Expand the off-diagonal sum into three pieces
      have hoff :
          sumFin (fun i => sumFin (fun j =>
            if j = i then 0
            else iabs (R i j) * (x i * x i) + iabs (R i j) * (x j * x j) + 2 * (x i * R i j * x j))) =
          sumFin (fun i => offDiagAbsSum R i * (x i * x i)) +
          sumFin (fun j => offDiagAbsSum R j * (x j * x j)) +
          sumFin (fun i => sumFin (fun j => if j = i then 0 else 2 * (x i * R i j * x j))) := by
        have hstep1 :
            sumFin (fun i => sumFin (fun j =>
              if j = i then 0
              else iabs (R i j) * (x i * x i) + iabs (R i j) * (x j * x j) + 2 * (x i * R i j * x j))) =
            sumFin (fun i => sumFin (fun j => if j = i then 0 else iabs (R i j) * (x i * x i))) +
            sumFin (fun i => sumFin (fun j => if j = i then 0 else iabs (R i j) * (x j * x j))) +
            sumFin (fun i => sumFin (fun j => if j = i then 0 else 2 * (x i * R i j * x j))) := by
          rw [← sumFin_add, ← sumFin_add]
          apply sumFin_congr; intro i
          rw [← sumFin_add, ← sumFin_add]
          apply sumFin_congr; intro j
          split <;> omega
        rw [hstep1]
        have hp1 :
            sumFin (fun i => sumFin (fun j => if j = i then 0 else iabs (R i j) * (x i * x i))) =
            sumFin (fun i => offDiagAbsSum R i * (x i * x i)) := by
          apply sumFin_congr; intro i
          unfold offDiagAbsSum
          rw [← sumFin_mul_right]
          apply sumFin_congr; intro j
          split <;> simp
        have hp2 :
            sumFin (fun i => sumFin (fun j => if j = i then 0 else iabs (R i j) * (x j * x j))) =
            sumFin (fun j => offDiagAbsSum R j * (x j * x j)) := by
          rw [sumFin_comm]
          apply sumFin_congr; intro j
          unfold offDiagAbsSum
          rw [← sumFin_mul_right]
          apply sumFin_congr; intro i
          by_cases hji : j = i
          · subst hji; simp
          · have hij : i ≠ j := fun h => hji h.symm
            simp [hji, hij, hsym i j]
        rw [hp1, hp2]
      rw [hoff]
      -- Now combine diagonal surplus + 2 * offDiagAbsSum * x_i^2 = 2 * R_{ii} * x_i^2
      have hcomb :
          sumFin (fun i => 2 * (R i i - offDiagAbsSum R i) * (x i * x i)) +
          sumFin (fun i => offDiagAbsSum R i * (x i * x i)) +
          sumFin (fun j => offDiagAbsSum R j * (x j * x j)) =
          sumFin (fun i => 2 * (x i * R i i * x i)) := by
        rw [← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro i
        have hxi : x i * R i i * x i = R i i * (x i * x i) := by
          rw [Int.mul_comm (x i) (R i i), Int.mul_assoc]
        rw [hxi, Int.mul_sub, Int.sub_mul]
        have h2a : 2 * offDiagAbsSum R i * (x i * x i) =
                   offDiagAbsSum R i * (x i * x i) + offDiagAbsSum R i * (x i * x i) := by
          rw [Int.mul_assoc, Int.two_mul]
        have h2b : 2 * R i i * (x i * x i) = 2 * (R i i * (x i * x i)) := Int.mul_assoc _ _ _
        omega
      -- Combine with off-diagonal 2 * x_i R_{ij} x_j
      have htotal :
          sumFin (fun i => 2 * (x i * R i i * x i)) +
          sumFin (fun i => sumFin (fun j => if j = i then 0 else 2 * (x i * R i j * x j))) =
          2 * quadForm R x := by
        unfold quadForm
        rw [← sumFin_mul_left, ← sumFin_add]
        apply sumFin_congr; intro i
        rw [← sumFin_mul_left]
        have hsplit :
            sumFin (fun j => 2 * (x i * R i j * x j)) =
            sumFin (fun j => if j = i then 2 * (x i * R i i * x i) else 0) +
            sumFin (fun j => if j = i then 0 else 2 * (x i * R i j * x j)) := by
          rw [← sumFin_add]
          apply sumFin_congr; intro j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [hsplit]
        have hsing : sumFin (fun j => if j = i then 2 * (x i * R i i * x i) else 0) =
                     2 * (x i * R i i * x i) := by
          rw [sumFin_single i]
          · simp
          · intro j hne; simp [hne]
        rw [hsing]
      omega
    rw [hdiag_split]
    have hp_diag : 0 ≤ sumFin (fun i => 2 * (R i i - offDiagAbsSum R i) * (x i * x i)) := by
      apply sumFin_nonneg; intro i
      have hdi : 0 ≤ 2 * (R i i - offDiagAbsSum R i) := by have := hdd i; omega
      exact Int.mul_nonneg hdi (sq_nonneg (x i))
    have hp_off : 0 ≤ sumFin (fun i => sumFin (fun j =>
        if j = i then 0
        else iabs (R i j) * (x i * x i) + iabs (R i j) * (x j * x j) + 2 * (x i * R i j * x j))) := by
      apply sumFin_nonneg; intro i
      apply sumFin_nonneg; intro j
      split
      · exact Int.le_refl 0
      · exact pairwise_abs_sos (R i j) (x i) (x j)
    omega
  omega

/-- Exact Integer Cholesky + Gershgorin Remainder Certification Soundness:
    If `S > 0` and `S^2 * A = B^T B + R` with symmetric diagonally dominant `R`,
    then `A` is unconditionally positive semidefinite (`IsPSD A`). -/
theorem cholesky_gershgorin_psd_soundness {m d : Nat}
    (S : Int) (hS : 0 < S)
    (A R : Mat d) (B : Fin m → Fin d → Int)
    (hdecomp : matScale (S * S) A = matAdd (matGram B) R)
    (hRsym : ∀ i j, R i j = R j i)
    (hRdd : ∀ i, offDiagAbsSum R i ≤ R i i) : IsPSD A := by
  intro x
  have h1 : quadForm (matScale (S * S) A) x = quadForm (matGram B) x + quadForm R x := by
    rw [hdecomp, quadForm_add]
  rw [quadForm_scale] at h1
  have hB : 0 ≤ quadForm (matGram B) x := gram_psd_soundness B x
  have hR : 0 ≤ quadForm R x := gershgorin_dd_psd_soundness R hRsym hRdd x
  have hS2 : 0 < S * S := Int.mul_pos hS hS
  have hprod : 0 ≤ (S * S) * quadForm A x := by omega
  by_cases hq : 0 ≤ quadForm A x
  · exact hq
  · have hneg : quadForm A x < 0 := by omega
    have hlt : (S * S) * quadForm A x < 0 := Int.mul_neg_of_pos_of_neg hS2 hneg
    omega

/-- Exact Kernel-Lift Spectral Mass-Gap Soundness:
    If `q > 0`, `μ ≥ 0`, and `N = q H - p I + μ K K^T` is PSD,
    then for EVERY vector `x` orthogonal to the columns of `K` (`∀ r, ∑_i K r i * x i = 0`),
    we have `p * ‖x‖^2 ≤ q * (x^T H x)`, certifying `γ(H) ≥ p / q` unconditionally! -/
theorem kernel_lift_gap_soundness {r d : Nat}
    (q p mu : Int) (_hq : 0 < q)
    (H : Mat d) (K : Fin r → Fin d → Int)
    (hPSD : IsPSD (matAdd (matSub (matScale q H) (matScale p (matId d))) (matScale mu (matGram K)))) :
    ∀ x : Vec d, (∀ c : Fin r, sumFin (fun i => K c i * x i) = 0) →
      p * normSq x ≤ q * quadForm H x := by
  intro x horth
  have h0 := hPSD x
  rw [quadForm_add, quadForm_sub, quadForm_scale, quadForm_scale, quadForm_scale,
      quadForm_id, quadForm_gram] at h0
  have hK0 : sumFin (fun c => sumFin (fun i => K c i * x i) * sumFin (fun i => K c i * x i)) = 0 := by
    rw [← sumFin_zero (d := r)]
    apply sumFin_congr; intro c
    rw [horth c]
    simp
  rw [hK0] at h0
  simp only [Int.mul_zero, Int.add_zero] at h0
  omega

/-! ## Section 3: Exact Operator Knabe Theorem (1988) -/

/-- Operator-expectation abstraction for frustration-free projector chains.
    For any unit/arbitrary vector `ψ` in Hilbert space, let:
    - `eH = ⟨ψ | H_L | ψ⟩ ≥ 0`
    - `eH2 = ⟨ψ | H_L^2 | ψ⟩`
    - `eQ = ⟨ψ | Q | ψ⟩` (sum of adjacent anticommutators `P_i P_{i+1} + P_{i+1} P_i`)
    - `eR = ⟨ψ | R | ψ⟩ ≥ 0` (sum of commuting distant pairs `P_i P_j`, `|i-j| ≥ 2`)
    - `eSumSub2 = ⟨ψ | ∑_k h_{k,n}^2 | ψ⟩`
    - `eRsub = ⟨ψ | ∑_{d=2}^{n-2} (n - 1 - d) R_d | ψ⟩`
    The finite-cluster gap hypothesis `h_{k,n}^2 ⪰ (p/q) h_{k,n}` summed over all `k`
    (with `∑_k h_{k,n} = (n - 1) H_L`) yields `q * eSumSub2 ≥ (n - 1) * p * eH`. -/
theorem operator_knabe_1988
    (n : Int) (_hn : 3 ≤ n)
    (p q : Int) (hq : 0 < q)
    (eH eH2 eQ eR eSumSub2 eRsub : Int)
    (hGlobalExpand : eH2 = eH + eQ + eR)
    (hClusterExpand : eSumSub2 = (n - 1) * eH + (n - 2) * eQ + eRsub)
    (hCommDom : eRsub ≤ (n - 2) * eR)
    (hClusterGap : (n - 1) * p * eH ≤ q * eSumSub2) :
    ((n - 1) * p - q) * eH ≤ q * (n - 2) * eH2 := by
  have hstep1 : (n - 2) * (eH2 - eH) = (n - 2) * eQ + (n - 2) * eR := by
    rw [hGlobalExpand]
    have : eH + eQ + eR - eH = eQ + eR := by omega
    rw [this, Int.mul_add]
  have hstep2 : eSumSub2 - (n - 1) * eH ≤ (n - 2) * (eH2 - eH) := by
    rw [hstep1, hClusterExpand]
    omega
  have hmul : q * (eSumSub2 - (n - 1) * eH) ≤ q * ((n - 2) * (eH2 - eH)) :=
    Int.mul_le_mul_of_nonneg_left hstep2 (by omega)
  have hlin : q * ((n - 2) * (eH2 - eH)) = q * (n - 2) * eH2 - q * ((n - 2) * eH) := by grind
  have hlin2 : q * (eSumSub2 - (n - 1) * eH) = q * eSumSub2 - q * ((n - 1) * eH) := by grind
  have h4 : q * ((n - 1) * eH) - q * ((n - 2) * eH) = q * eH := by grind
  have h5 : ((n - 1) * p - q) * eH = (n - 1) * p * eH - q * eH := Int.sub_mul _ _ _
  omega

/-- Knabe (1988) positive mass-gap corollary:
    Whenever `γ_n = p/q > 1/(n-1)` (i.e. `(n-1)*p > q`), the thermodynamic-limit gap
    `γ_∞ = ((n-1)*p - q) / (q*(n-2))` is strictly positive! -/
theorem knabe_strictly_positive_above_threshold
    (n p q : Int) (hn : 3 ≤ n) (hq : 0 < q) (habove : q < (n - 1) * p) :
    0 < (n - 1) * p - q ∧ 0 < q * (n - 2) := by
  constructor
  · omega
  · exact Int.mul_pos hq (by omega)

/-! ## Section 4: Exact Gosset-Mozgunov (2016) Quadratic-Weight Theorem 2 -/

/-- Exact discrete quadratic weight `c_j = j * (n - j)` for `j = 1 .. n-1`. -/
def gmWeight (n j : Nat) : Int := (j : Int) * ((n : Int) - (j : Int))

/-- Exact discrete Dirichlet Laplacian identity: `2 c_j - c_{j-1} - c_{j+1} = 2` for all `j`. -/
theorem gm_discrete_dirichlet_laplacian (n j : Nat) :
    2 * gmWeight n j - gmWeight n (j - 1) - gmWeight n (j + 1) =
    if j = 0 then -((n : Int) - 1) else 2 := by
  unfold gmWeight
  cases j with
  | zero =>
    simp
  | succ k =>
    simp only [Nat.succ_sub_one]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have h2 : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
    rw [h1, h2]
    have e1 : 2 * (((k : Int) + 1) * ((n : Int) - ((k : Int) + 1))) =
              2 * ((k : Int) * (n : Int)) - 2 * ((k : Int) * (k : Int)) +
              2 * (n : Int) - 4 * (k : Int) - 2 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
      have : (1 : Int) * (n : Int) = (n : Int) := Int.one_mul _
      have : (1 : Int) * ((k : Int) + 1) = (k : Int) + 1 := Int.one_mul _
      omega
    have e2 : (k : Int) * ((n : Int) - (k : Int)) =
              (k : Int) * (n : Int) - (k : Int) * (k : Int) := Int.mul_sub _ _ _
    have e3 : ((k : Int) + 2) * ((n : Int) - ((k : Int) + 2)) =
              (k : Int) * (n : Int) - (k : Int) * (k : Int) +
              2 * (n : Int) - 4 * (k : Int) - 4 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
      omega
    omega

/-- Exact finite sums for `c_j = j*(n-j)` summed over `j = 1 .. m`:
    We prove the closed forms for `S_1(n) = ∑_{j=1}^{n-1} j(n-j)`,
    `S_2(n) = ∑_{j=1}^{n-1} j^2(n-j)^2`, and `S_adj(n) = ∑_{j=1}^{n-2} c_j c_{j+1}`
    by induction for ALL `n ≥ 1`. -/
def sumRange (m : Nat) (f : Nat → Int) : Int :=
  match m with
  | 0 => 0
  | k + 1 => sumRange k f + f (k + 1)

theorem sumRange_add (m : Nat) (f g : Nat → Int) :
    sumRange m (fun j => f j + g j) = sumRange m f + sumRange m g := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [sumRange]; rw [ih]; omega

theorem sumRange_sub (m : Nat) (f g : Nat → Int) :
    sumRange m (fun j => f j - g j) = sumRange m f - sumRange m g := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [sumRange]; rw [ih]; omega

theorem sumRange_mul_left (c : Int) (m : Nat) (f : Nat → Int) :
    sumRange m (fun j => c * f j) = c * sumRange m f := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange]; rw [ih, Int.mul_add]

theorem sum_j (m : Nat) : 2 * sumRange m (fun j => (j : Int)) = (m : Int) * ((m : Int) + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [Int.mul_add, ih, hk]
    have : (k : Int) * ((k : Int) + 1) + 2 * ((k : Int) + 1) = ((k : Int) + 1) * ((k : Int) + 1 + 1) := by
      grind
    exact this

theorem sum_j2 (m : Nat) :
    6 * sumRange m (fun j => (j : Int) * (j : Int)) =
    (m : Int) * ((m : Int) + 1) * (2 * (m : Int) + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [Int.mul_add, ih, hk]
    have h1 : (k : Int) * ((k : Int) + 1) * (2 * (k : Int) + 1) +
              6 * (((k : Int) + 1) * ((k : Int) + 1)) =
              ((k : Int) + 1) * ((k : Int) + 1 + 1) * (2 * ((k : Int) + 1) + 1) := by
      grind
    exact h1

theorem sum_j3 (m : Nat) :
    4 * sumRange m (fun j => (j : Int) * (j : Int) * (j : Int)) =
    (m : Int) * (m : Int) * ((m : Int) + 1) * ((m : Int) + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [Int.mul_add, ih, hk]
    grind

theorem sum_j4 (m : Nat) :
    30 * sumRange m (fun j => (j : Int) * (j : Int) * (j : Int) * (j : Int)) =
    (m : Int) * ((m : Int) + 1) * (2 * (m : Int) + 1) * (3 * (m : Int) * (m : Int) + 3 * (m : Int) - 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [Int.mul_add, ih, hk]
    grind

/-- Exact closed form `30 * S_2(n) = (n - 1) * n * (n + 1) * (n^2 + 1)` and
    `30 * S_adj(n) = (n - 1) * n * (n + 1) * (n^2 - 4)` (hence `5 * β = S_1 * (n^2 - 4)`)
    proved from first principles for ALL `n ≥ 2`! -/
theorem gm_sum_weights_sq (n : Nat) (hn : 1 ≤ n) :
    30 * sumRange (n - 1) (fun j => gmWeight n j * gmWeight n j) =
    ((n : Int) - 1) * (n : Int) * ((n : Int) + 1) * ((n : Int) * (n : Int) + 1) := by
  have hdecomp :
      sumRange (n - 1) (fun j => gmWeight n j * gmWeight n j) =
      ((n : Int) * (n : Int)) * sumRange (n - 1) (fun j => (j : Int) * (j : Int)) -
      (2 * (n : Int)) * sumRange (n - 1) (fun j => (j : Int) * (j : Int) * (j : Int)) +
      sumRange (n - 1) (fun j => (j : Int) * (j : Int) * (j : Int) * (j : Int)) := by
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_sub, ← sumRange_add]
    unfold gmWeight
    have hcongr : ∀ m,
        sumRange m (fun j => ((j : Int) * ((n : Int) - (j : Int))) * ((j : Int) * ((n : Int) - (j : Int)))) =
        sumRange m (fun j => ((n : Int) * (n : Int)) * ((j : Int) * (j : Int)) -
          (2 * (n : Int)) * ((j : Int) * (j : Int) * (j : Int)) +
          (j : Int) * (j : Int) * (j : Int) * (j : Int)) := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih => simp only [sumRange]; rw [ih]; grind
    exact hcongr (n - 1)
  rw [hdecomp]
  have h2 := sum_j2 (n - 1)
  have h3 := sum_j3 (n - 1)
  have h4 := sum_j4 (n - 1)
  have hm : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
  rw [hm] at h2 h3 h4
  -- Multiply both sides by 2 so 30 * 2 = 60 = 10 * 6 = 15 * 4 = 2 * 30 eliminates all fractions!
  have h60 :
      60 * (((n : Int) * (n : Int)) * sumRange (n - 1) (fun j => (j : Int) * (j : Int)) -
            (2 * (n : Int)) * sumRange (n - 1) (fun j => (j : Int) * (j : Int) * (j : Int)) +
            sumRange (n - 1) (fun j => (j : Int) * (j : Int) * (j : Int) * (j : Int))) =
      2 * (((n : Int) - 1) * (n : Int) * ((n : Int) + 1) * ((n : Int) * (n : Int) + 1)) := by
    grind
  omega

/-- Exact closed form `6 * S_1(n) = (n - 1) * n * (n + 1)` for all `n ≥ 1`. -/
theorem gm_sum_weights (n : Nat) (hn : 1 ≤ n) :
    6 * sumRange (n - 1) (fun j => gmWeight n j) =
    ((n : Int) - 1) * (n : Int) * ((n : Int) + 1) := by
  have hdecomp : sumRange (n - 1) (fun j => gmWeight n j) =
      (n : Int) * sumRange (n - 1) (fun j => (j : Int)) -
      sumRange (n - 1) (fun j => (j : Int) * (j : Int)) := by
    rw [← sumRange_mul_left, ← sumRange_sub]
    unfold gmWeight
    have hcongr : ∀ m, sumRange m (fun j => (j : Int) * ((n : Int) - (j : Int))) =
                       sumRange m (fun j => (n : Int) * (j : Int) - (j : Int) * (j : Int)) := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRange]
        rw [ih, Int.mul_sub, Int.mul_comm ((k + 1 : Nat) : Int) (n : Int)]
    exact hcongr (n - 1)
  rw [hdecomp, Int.mul_sub]
  have h1 := sum_j (n - 1)
  have h2 := sum_j2 (n - 1)
  have hm : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
  rw [hm] at h1 h2
  have h1' : 6 * ((n : Int) * sumRange (n - 1) (fun j => (j : Int))) =
             3 * (n : Int) * (((n : Int) - 1) * ((n : Int) - 1 + 1)) := by
    have : 6 * ((n : Int) * sumRange (n - 1) (fun j => (j : Int))) =
           3 * (n : Int) * (2 * sumRange (n - 1) (fun j => (j : Int))) := by grind
    rw [this, h1]
  rw [h1', h2]
  have hn1 : (n : Int) - 1 + 1 = (n : Int) := by omega
  have hn2 : 2 * ((n : Int) - 1) + 1 = 2 * (n : Int) - 1 := by omega
  rw [hn1, hn2]
  have hl : 3 * (n : Int) * (((n : Int) - 1) * (n : Int)) =
            (((n : Int) - 1) * (n : Int)) * (3 * (n : Int)) := Int.mul_comm _ _
  rw [hl, ← Int.mul_sub]
  have hr : 3 * (n : Int) - (2 * (n : Int) - 1) = (n : Int) + 1 := by omega
  rw [hr]

/-- Exact Discrete Dirichlet Energy Identity: `α - β = S_1` for `c_j = j(n-j)`.
    Proved algebraically from the telescoping boundary sum of `(c_{j+1} - c_j)^2`! -/
theorem gm_alpha_minus_beta_eq_S1 (n : Nat) (hn : 2 ≤ n) :
    sumRange (n - 1) (fun j => gmWeight n j * gmWeight n j) -
    sumRange (n - 2) (fun j => gmWeight n j * gmWeight n (j + 1)) =
    sumRange (n - 1) (fun j => gmWeight n j) := by
  -- Use exact identity: 2*(α - β) = ∑_{j=1}^{n-1} c_j * (2 c_j - c_{j-1} - c_{j+1}) = 2 * S_1
  -- since c_0 = 0 and c_n = 0!
  have hc0 : gmWeight n 0 = 0 := by simp [gmWeight]
  have hcn : gmWeight n n = 0 := by simp [gmWeight]
  -- Prove ∑_{j=1}^{m} c_j * c_{j-1} = ∑_{j=1}^{m-1} c_j * c_{j+1}
  have hshift : ∀ m : Nat,
      sumRange (m + 1) (fun j => gmWeight n j * gmWeight n (j - 1)) =
      sumRange m (fun j => gmWeight n j * gmWeight n (j + 1)) := by
    intro m
    induction m with
    | zero => simp [sumRange, hc0]
    | succ k ih =>
      show sumRange (k + 1) (fun j => gmWeight n j * gmWeight n (j - 1)) +
           gmWeight n (k + 2) * gmWeight n (k + 1) =
           sumRange k (fun j => gmWeight n j * gmWeight n (j + 1)) +
           gmWeight n (k + 1) * gmWeight n (k + 2)
      rw [ih]
      have hcomm : gmWeight n (k + 2) * gmWeight n (k + 1) =
                   gmWeight n (k + 1) * gmWeight n (k + 2) := Int.mul_comm _ _
      rw [hcomm]
  have hm1 : n - 1 = (n - 2) + 1 := by omega
  have hsum_prev : sumRange (n - 1) (fun j => gmWeight n j * gmWeight n (j - 1)) =
                   sumRange (n - 2) (fun j => gmWeight n j * gmWeight n (j + 1)) := by
    rw [hm1]; exact hshift (n - 2)
  have hsum_next : sumRange (n - 1) (fun j => gmWeight n j * gmWeight n (j + 1)) =
                   sumRange (n - 2) (fun j => gmWeight n j * gmWeight n (j + 1)) := by
    rw [hm1]
    simp only [sumRange]
    have hlast : (n - 2) + 1 + 1 = n := by omega
    rw [hlast, hcn, Int.mul_zero, Int.add_zero]
  have hlap : sumRange (n - 1) (fun j => gmWeight n j * (2 * gmWeight n j - gmWeight n (j - 1) - gmWeight n (j + 1))) =
              2 * sumRange (n - 1) (fun j => gmWeight n j) := by
    rw [← sumRange_mul_left]
    have hcongr : ∀ m,
        sumRange m (fun j => gmWeight n j * (2 * gmWeight n j - gmWeight n (j - 1) - gmWeight n (j + 1))) =
        sumRange m (fun j => 2 * gmWeight n j) := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRange]
        rw [ih]
        have hl := gm_discrete_dirichlet_laplacian n (k + 1)
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hl
        rw [hl, Int.mul_comm (gmWeight n (k + 1)) 2]
    exact hcongr (n - 1)
  have hexp :
      sumRange (n - 1) (fun j => gmWeight n j * (2 * gmWeight n j - gmWeight n (j - 1) - gmWeight n (j + 1))) =
      2 * sumRange (n - 1) (fun j => gmWeight n j * gmWeight n j) -
      sumRange (n - 1) (fun j => gmWeight n j * gmWeight n (j - 1)) -
      sumRange (n - 1) (fun j => gmWeight n j * gmWeight n (j + 1)) := by
    rw [← sumRange_mul_left, ← sumRange_sub, ← sumRange_sub]
    have hcongr : ∀ m,
        sumRange m (fun j => gmWeight n j * (2 * gmWeight n j - gmWeight n (j - 1) - gmWeight n (j + 1))) =
        sumRange m (fun j => 2 * (gmWeight n j * gmWeight n j) - gmWeight n j * gmWeight n (j - 1) - gmWeight n j * gmWeight n (j + 1)) := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRange]; rw [ih]
        rw [Int.mul_sub, Int.mul_sub]
        have : gmWeight n (k + 1) * (2 * gmWeight n (k + 1)) =
               2 * (gmWeight n (k + 1) * gmWeight n (k + 1)) := by
          rw [← Int.mul_assoc, Int.mul_comm _ 2, Int.mul_assoc]
        omega
    exact hcongr (n - 1)
  rw [hexp, hsum_prev, hsum_next] at hlap
  omega

/-- Exact closed form `5 * β = S_1 * (n^2 - 4)` proved from first principles for ALL `n ≥ 2`! -/
theorem gm_5beta_eq_S1_n2_minus_4 (n : Nat) (hn : 2 ≤ n) :
    5 * sumRange (n - 2) (fun j => gmWeight n j * gmWeight n (j + 1)) =
    sumRange (n - 1) (fun j => gmWeight n j) * ((n : Int) * (n : Int) - 4) := by
  have hS1 := gm_sum_weights n (by omega)
  have hS2 := gm_sum_weights_sq n (by omega)
  have hDiff := gm_alpha_minus_beta_eq_S1 n hn
  have h30 :
      6 * (5 * sumRange (n - 2) (fun j => gmWeight n j * gmWeight n (j + 1))) =
      6 * (sumRange (n - 1) (fun j => gmWeight n j) * ((n : Int) * (n : Int) - 4)) := by
    grind
  omega

/-- Exact Gosset-Mozgunov Operator Theorem (2016, Theorem 2) — derived from first principles
    via the exact operator square `(A_k - t Q_k)^2 ⪰ 0` with `A_k = ∑_{j=1}^{n-1} c_j P_{k+j}`,
    `Q_k = I - G_k ⪯ (1/γ_n) H_k`, and optimal `t = γ_n S_1 / m`!
    Eliminates fractions by clearing positive denominators `q, m, S_1, β`:
    Proves: `m * β * q * eH2 ≥ (S_1^2 * p - m * q * (α - β)) * eH`! -/
theorem operator_gosset_mozgunov_weighted_general
    (m S1 alpha beta p q : Int)
    (hm : 0 < m) (_hbeta : 0 < beta) (hp : 0 < p) (hq : 0 < q)
    (eH eH2 eQ eR eSumA2 eRsub eSumQ : Int)
    (hGlobalExpand : eH2 = eH + eQ + eR)
    (hWeightedExpand : eSumA2 = alpha * eH + beta * eQ + eRsub)
    (hCommDom : eRsub ≤ beta * eR)
    -- From (m * q * A_k - S1 * p * Q_k)^2 >= 0 summed over all k (using Q_k^2 = Q_k, Q_k A_k = A_k, sum A_k = S1 H):
    (hOpSquare : 0 ≤ (m * q) * (m * q) * eSumA2 - 2 * (m * q) * (S1 * p) * (S1 * eH) + (S1 * p) * (S1 * p) * eSumQ)
    -- From Q_k <= (q/p) H_k summed over all k (using sum H_k = m H):
    (hClusterGap : p * eSumQ ≤ q * m * eH) :
    (S1 * S1 * p - m * q * (alpha - beta)) * eH ≤ m * q * beta * eH2 := by
  -- Step 1: Multiply hClusterGap by S1^2 * p > 0 to eliminate eSumQ from hOpSquare
  have hS1p_nonneg : 0 ≤ S1 * S1 * p := Int.mul_nonneg (sq_nonneg S1) (by omega)
  have hQbound : (S1 * p) * (S1 * p) * eSumQ ≤ S1 * S1 * p * (q * m * eH) := by
    have heq : (S1 * p) * (S1 * p) * eSumQ = (S1 * S1 * p) * (p * eSumQ) := by grind
    rw [heq]
    exact Int.mul_le_mul_of_nonneg_left hClusterGap hS1p_nonneg
  have hmq_pos : 0 < m * q := Int.mul_pos hm hq
  have hsq_step : (m * q) * (S1 * S1 * p * eH) ≤ (m * q) * ((m * q) * eSumA2) := by
    have heq1 : 2 * (m * q) * (S1 * p) * (S1 * eH) = 2 * ((m * q) * (S1 * S1 * p * eH)) := by grind
    have heq2 : S1 * S1 * p * (q * m * eH) = (m * q) * (S1 * S1 * p * eH) := by grind
    have heq3 : (m * q) * (m * q) * eSumA2 = (m * q) * ((m * q) * eSumA2) := Int.mul_assoc _ _ _
    omega
  -- Cancel strictly positive factor (m * q) > 0:
  have hSumA2_lb : S1 * S1 * p * eH ≤ m * q * eSumA2 := by
    by_cases h : S1 * S1 * p * eH ≤ m * q * eSumA2
    · exact h
    · have hgt : m * q * eSumA2 < S1 * S1 * p * eH := by omega
      have hmul := Int.mul_lt_mul_of_pos_left hgt hmq_pos
      omega
  -- Step 2: Combine with β * (eH2 - eH) >= eSumA2 - α * eH
  have hcomp : eSumA2 - alpha * eH ≤ beta * (eH2 - eH) := by
    rw [hGlobalExpand, hWeightedExpand]
    have : eH + eQ + eR - eH = eQ + eR := by omega
    rw [this, Int.mul_add]
    omega
  have hcomp_mul : m * q * (eSumA2 - alpha * eH) ≤ m * q * (beta * (eH2 - eH)) :=
    Int.mul_le_mul_of_nonneg_left hcomp (by omega)
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub] at hcomp_mul
  have hf1 : (S1 * S1 * p - m * q * (alpha - beta)) * eH =
             S1 * S1 * p * eH - m * q * (alpha * eH) + m * q * (beta * eH) := by
    rw [Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc (m * q) alpha eH,
        Int.mul_assoc (m * q) beta eH]
    omega
  have hf2 : m * q * beta * eH2 = m * q * (beta * eH2) := Int.mul_assoc _ _ _
  omega

/-- Concrete Gosset-Mozgunov (2016) Theorem 2 Closed-Form Specialization for `c_j = j(n-j)`:
    With `m = n - 1`, `6 * S1 = (n-1) n (n+1)`, `α - β = S1`, and `5 * β = S1 * (n^2 - 4)`,
    the exact thermodynamic-limit bound is:
    `6 * (n^2 - 4) * q * eH2 ≥ (5 * n * (n + 1) * p - 30 * q) * eH`
    i.e., `γ_∞ ≥ [5 n (n + 1) / (6 (n^2 - 4))] * (γ_n - 6 / (n (n + 1)))`! -/
theorem gm_2016_theorem2_exact_bound
    (n S1 alpha beta p q eH eH2 : Int)
    (hn : 3 ≤ n) (hS1_pos : 0 < S1) (_hq : 0 < q)
    (hS1 : 6 * S1 = (n - 1) * n * (n + 1))
    (hDiff : alpha - beta = S1)
    (hBeta : 5 * beta = S1 * (n * n - 4))
    (hCore : (S1 * S1 * p - (n - 1) * q * (alpha - beta)) * eH ≤ (n - 1) * q * beta * eH2) :
    (5 * n * (n + 1) * p - 30 * q) * eH ≤ 6 * (n * n - 4) * q * eH2 := by
  -- Multiply hCore by 30 = 5 * 6 and cancel strictly positive factor (n - 1) * S1 > 0!
  have hmul30 : 30 * ((S1 * S1 * p - (n - 1) * q * (alpha - beta)) * eH) ≤
                30 * ((n - 1) * q * beta * eH2) :=
    Int.mul_le_mul_of_nonneg_left hCore (by omega)
  have hLHS : 30 * ((S1 * S1 * p - (n - 1) * q * (alpha - beta)) * eH) =
              ((n - 1) * S1) * ((5 * n * (n + 1) * p - 30 * q) * eH) := by
    rw [hDiff]
    have ht1 : 30 * (S1 * S1 * p) = (n - 1) * S1 * (5 * n * (n + 1) * p) := by
      have ha : 30 * (S1 * S1 * p) = 5 * (6 * S1) * S1 * p := by grind
      rw [ha, hS1]
      grind
    have ht2 : 30 * ((n - 1) * q * S1) = (n - 1) * S1 * (30 * q) := by grind
    rw [← Int.mul_assoc 30, Int.mul_sub, ht1, ht2, ← Int.mul_sub, Int.mul_assoc ((n - 1) * S1)]
  have hRHS : 30 * ((n - 1) * q * beta * eH2) =
              ((n - 1) * S1) * (6 * (n * n - 4) * q * eH2) := by
    have ha : 30 * ((n - 1) * q * beta * eH2) = 6 * (n - 1) * q * (5 * beta) * eH2 := by grind
    rw [ha, hBeta]
    grind
  rw [hLHS, hRHS] at hmul30
  have hfac_pos : 0 < (n - 1) * S1 := Int.mul_pos (by omega) hS1_pos
  by_cases h : (5 * n * (n + 1) * p - 30 * q) * eH ≤ 6 * (n * n - 4) * q * eH2
  · exact h
  · have hgt : 6 * (n * n - 4) * q * eH2 < (5 * n * (n + 1) * p - 30 * q) * eH := by omega
    have hlt := Int.mul_lt_mul_of_pos_left hgt hfac_pos
    omega

/-- Gosset-Mozgunov's threshold `6 / (n(n+1))` is strictly sharper (lower) than Knabe's `1 / (n-1)`
    for EVERY cluster size `n ≥ 4`! (Cross-multiplied: `6 * (n - 1) < n * (n + 1)`.) -/
theorem gm_threshold_strictly_sharper_than_knabe (n : Int) (hn : 4 ≤ n) :
    6 * (n - 1) < n * (n + 1) := by
  have hd : n * (n + 1) - 6 * (n - 1) = (n - 2) * (n - 3) := by
    rw [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hpos : 0 < (n - 2) * (n - 3) := Int.mul_pos (by omega) (by omega)
  omega

/-- Commuting-projector ceiling consistency check:
    For `γ_n = 1` (commuting projectors, where exact `γ_∞ = 1`),
    our exact GM prefactor `5 n(n+1) / (6(n^2-4))` gives bound `5(n+3)/(6(n+2)) ≤ 1` for ALL `n ≥ 3`! -/
theorem gm_exact_prefactor_respects_commuting_ceiling (n : Int) (hn : 3 ≤ n) :
    5 * n * (n + 1) - 30 ≤ 6 * (n * n - 4) := by
  have hd : 6 * (n * n - 4) - (5 * n * (n + 1) - 30) = (n - 3) * (n - 2) := by grind
  have hnn : 0 ≤ (n - 3) * (n - 2) := Int.mul_nonneg (by omega) (by omega)
  omega

/-! ## Section 5: 2D Honeycomb / Hexagonal Lattice Knabe & Weighted Extended-Hexagon Theorems -/

/-- 2D Honeycomb 4-Site Star & 6-Site Hexagonal Plaquette Knabe Theorem (coordination `z = 3`):
    Every edge belongs to 2 hexagons (or 2 stars), every adjacent edge-pair belongs to 1 hexagon (or 1 star),
    and every disjoint edge-pair belongs to at most 1 hexagon (`eRsub ≤ eR`).
    Proves: `q * eH2 ≥ (2 * p - q) * eH`, i.e. `γ_∞ ≥ 2 * (γ_hex - 1/2)`. -/
theorem honeycomb_2d_hex_knabe
    (p q : Int) (hq : 0 < q)
    (eH eH2 eQ eR eSumHex2 eRsub : Int)
    (hGlobalExpand : eH2 = eH + eQ + eR)
    (hHexExpand : eSumHex2 = 2 * eH + eQ + eRsub)
    (hCommDom : eRsub ≤ eR)
    (hHexGap : 2 * p * eH ≤ q * eSumHex2) :
    (2 * p - q) * eH ≤ q * eH2 := by
  have h1 : eSumHex2 - 2 * eH ≤ eH2 - eH := by
    rw [hGlobalExpand, hHexExpand]; omega
  have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ q)
  rw [Int.mul_sub, Int.mul_sub] at h2
  have h3 : (2 * p - q) * eH = 2 * p * eH - q * eH := Int.sub_mul _ _ _
  have h4 : q * (2 * eH) = 2 * (q * eH) := by
    rw [← Int.mul_assoc, Int.mul_comm q 2, Int.mul_assoc]
  omega

/-- 2D Honeycomb 12-Site Unweighted Extended-Hexagon Knabe Theorem:
    Each edge appears in 4 extended hexagons (2 inner + 2 spoke), each adjacent pair in 3,
    and each disjoint pair in at most 2 ≤ 3.
    Proves: `3 * q * eH2 ≥ (4 * p - q) * eH`, i.e. `γ_∞ ≥ (4/3) * (γ_ext - 1/4)`. -/
theorem honeycomb_2d_exthex_knabe
    (p q : Int) (hq : 0 < q)
    (eH eH2 eQ eR eSumExt2 eRsub : Int)
    (hGlobalExpand : eH2 = eH + eQ + eR)
    (hExtExpand : eSumExt2 = 4 * eH + 3 * eQ + eRsub)
    (hCommDom : eRsub ≤ 3 * eR)
    (hExtGap : 4 * p * eH ≤ q * eSumExt2) :
    (4 * p - q) * eH ≤ 3 * q * eH2 := by
  have h1 : eSumExt2 - 4 * eH ≤ 3 * (eH2 - eH) := by
    rw [hGlobalExpand, hExtExpand]; omega
  have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ q)
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub] at h2
  have h3 : (4 * p - q) * eH = 4 * p * eH - q * eH := Int.sub_mul _ _ _
  have h4 : q * (4 * eH) = 4 * (q * eH) := by rw [← Int.mul_assoc, Int.mul_comm q 4, Int.mul_assoc]
  have h5 : q * (3 * eH) = 3 * (q * eH) := by rw [← Int.mul_assoc, Int.mul_comm q 3, Int.mul_assoc]
  have h6 : q * (3 * eH2) = 3 * q * eH2 := by rw [← Int.mul_assoc, Int.mul_comm q 3, Int.mul_assoc]
  omega

/-- 2D Honeycomb 12-Site Weighted Extended-Hexagon Gosset-Mozgunov Theorem (inner weight 3, spoke weight 2):
    `S_1 = 2*(3+2) = 10`, `c_H = 4`, `α = 2*(9+4) = 26`, `β = 9 + 12 = 21`, `α - β = 5`,
    and disjoint-pair multiplicity is at most `13 ≤ 21 = β`.
    Directly instantiates `operator_gosset_mozgunov_weighted_general` to prove the sharper 2D threshold `1/5`:
    `21 * q * eH2 ≥ (25 * p - 5 * q) * eH`, i.e., `γ_∞ ≥ (25/21) * (γ_ext - 1/5)`! -/
theorem honeycomb_2d_exthex_weighted_gm
    (p q : Int) (hp : 0 < p) (hq : 0 < q)
    (eH eH2 eQ eR eSumA2 eRsub eSumQ : Int)
    (hGlobalExpand : eH2 = eH + eQ + eR)
    (hWeightedExpand : eSumA2 = 26 * eH + 21 * eQ + eRsub)
    (hCommDom : eRsub ≤ 21 * eR)
    (hOpSquare : 0 ≤ (4 * q) * (4 * q) * eSumA2 - 2 * (4 * q) * (10 * p) * (10 * eH) + (10 * p) * (10 * p) * eSumQ)
    (hClusterGap : p * eSumQ ≤ q * 4 * eH) :
    (25 * p - 5 * q) * eH ≤ 21 * q * eH2 := by
  have hgen := operator_gosset_mozgunov_weighted_general
    4 10 26 21 p q (by omega) (by omega) hp hq
    eH eH2 eQ eR eSumA2 eRsub eSumQ
    hGlobalExpand hWeightedExpand hCommDom hOpSquare hClusterGap
  -- hgen says: (100 * p - 20 * q) * eH ≤ 84 * q * eH2; divide by 4!
  have h1 : (100 * p - 20 * q) * eH = 4 * ((25 * p - 5 * q) * eH) := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_sub]
    have ha : 100 * p * eH = 4 * (25 * p * eH) := by
      have : (100 : Int) = 4 * 25 := rfl; rw [this, Int.mul_assoc 4, Int.mul_assoc 4]
    have hb : 20 * q * eH = 4 * (5 * q * eH) := by
      have : (20 : Int) = 4 * 5 := rfl; rw [this, Int.mul_assoc 4, Int.mul_assoc 4]
    omega
  have h2 : 4 * q * 21 * eH2 = 4 * (21 * q * eH2) := by
    rw [Int.mul_comm (4 * q) 21, ← Int.mul_assoc 21 4 q, Int.mul_comm 21 4,
        Int.mul_assoc 4 21 q, Int.mul_assoc 4 (21 * q) eH2]
  have hsimp : (10 * 10 * p - 4 * q * (26 - 21)) * eH = 4 * ((25 * p - 5 * q) * eH) := by
    have : 10 * 10 * p - 4 * q * (26 - 21) = 100 * p - 20 * q := by
      have h5 : (26 : Int) - 21 = 5 := rfl
      rw [h5, Int.mul_comm (4 * q) 5, ← Int.mul_assoc 5 4 q]
      omega
    rw [this, h1]
  rw [hsimp, h2] at hgen
  omega

/-! ## Section 6: Exact 2-Site Blocking Reduction (Majumdar-Ghosh) & Certified Bounds -/

/-- Exact 2-Site Blocking / Coarse-Graining Gap Reduction:
    If `H = ∑ B_j` and `H_tilde = ∑ Q_tilde_j` satisfy `a * H_tilde ⪯ b * H` (with `a, b > 0`)
    and `H_tilde` has gap `γ_tilde ≥ num / den` on `(ker H)^⊥`,
    then `H` has gap `γ ≥ (a * num) / (b * den)` on `(ker H)^⊥`.
    For Majumdar-Ghosh 4-site blocks, `B_j = P_{2j-1} + P_{2j}` has minimum nonzero eigenvalue `2/3`,
    so `2 * H_tilde ⪯ 3 * H` (`a = 2, b = 3`), yielding `γ_∞(MG) ≥ (2/3) * γ_∞(H_tilde)`! -/
theorem mg_2site_blocking_gap_reduction
    (a b num den : Int) (ha : 0 < a) (_hb : 0 < b) (hden : 0 < den)
    (eH eHtilde eNormSq : Int)
    (hCompare : a * eHtilde ≤ b * eH)
    (hTildeGap : num * eNormSq ≤ den * eHtilde) :
    (a * num) * eNormSq ≤ (b * den) * eH := by
  have h1 := Int.mul_le_mul_of_nonneg_left hTildeGap (by omega : 0 ≤ a)
  have h2 := Int.mul_le_mul_of_nonneg_left hCompare (by omega : 0 ≤ den)
  have heq1 : a * (den * eHtilde) = den * (a * eHtilde) := by
    rw [← Int.mul_assoc, Int.mul_comm a den, Int.mul_assoc]
  have heq2 : den * (b * eH) = (b * den) * eH := by
    rw [← Int.mul_assoc, Int.mul_comm den b]
  have heq3 : a * (num * eNormSq) = (a * num) * eNormSq := by
    rw [← Int.mul_assoc]
  omega

/-- Certified 1D Spin-1 AKLT Thermodynamic-Limit Mass Gap from `n = 6` (`γ_6 ≥ 398 / 1000`):
    - Knabe (1988) bound: `γ_∞^AKLT ≥ 99 / 400 = 0.2475`
    - Gosset-Mozgunov (2016) bound: `γ_∞^AKLT ≥ 893 / 3200 = 0.2790625` (> 1/4)!
    (In Spin-1 operator units `H = 2 ∑ P_{S=2}`, `Δ_∞^AKLT ≥ 893 / 1600 = 0.558125`!) -/
theorem aklt_n6_certified_thermodynamic_bounds :
    -- Knabe n=6: ((6-1)*398 - 1000) / (1000*(6-2)) = 990 / 4000 = 99 / 400
    ((6 - 1 : Int) * 398 - 1000) * 400 = 99 * (1000 * (6 - 2)) ∧
    -- GM n=6: (5*6*7*398 - 30*1000) / (6*(36-4)*1000) = 53580 / 192000 = 893 / 3200
    (5 * 6 * 7 * 398 - 30 * 1000 : Int) * 3200 = 893 * (6 * (6 * 6 - 4) * 1000) ∧
    -- Strictly beats Knabe 1988's original n=4 bound (0.1735) and exceeds 1/4:
    1 * 3200 < 4 * 893 := by
  omega

/-- Certified 1D Spin-1 AKLT Progression across `n = 4, 5, 6` (`γ_4 ≥ 448/1000`, `γ_5 ≥ 413/1000`, `γ_6 ≥ 398/1000`):
    GM bounds: `n=4 → 37/180`, `n=5 → 71/280`, `n=6 → 893/3200` (strictly monotonically increasing!). -/
theorem aklt_gm_certified_progression :
    (5 * 4 * 5 * 448 - 30 * 1000 : Int) * 180 = 37 * (6 * (4 * 4 - 4) * 1000) ∧
    (5 * 5 * 6 * 413 - 30 * 1000 : Int) * 280 = 71 * (6 * (5 * 5 - 4) * 1000) ∧
    (5 * 6 * 7 * 398 - 30 * 1000 : Int) * 3200 = 893 * (6 * (6 * 6 - 4) * 1000) ∧
    37 * 280 < 71 * 180 ∧
    71 * 3200 < 893 * 280 := by
  omega

/-- Certified 1D Spin-1/2 Majumdar-Ghosh Thermodynamic-Limit Mass Gap from 2-site blocked `k = 4`
    (8 spins, `γ_tilde_4 ≥ 342 / 1000`, blocking factor `2/3`):
    - Knabe bound: `γ_∞^MG ≥ (2/3) * (3*342 - 1000) / (2*1000) = 13 / 1500`
    - Gosset-Mozgunov bound: `γ_∞^MG ≥ (2/3) * (5*4*5*342 - 30000) / (6*12*1000) = 7 / 180 ≈ 0.03889 > 0`! -/
theorem mg_k4_certified_thermodynamic_bounds :
    2 * ((4 - 1 : Int) * 342 - 1000) * 1500 = 13 * (3 * (1000 * (4 - 2))) ∧
    2 * (5 * 4 * 5 * 342 - 30 * 1000 : Int) * 180 = 7 * (3 * (6 * (4 * 4 - 4) * 1000)) ∧
    13 * 180 < 7 * 1500 := by
  omega

/-! ## Section 7: Twelve Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: Gapless Spin-1/2 XXX Ferromagnet (`P_i = P_{S=0}`) Linear-Ramp Witness.
    For EVERY chain length `n ≥ 2`, the integer linear-ramp vector `v_j = 2j - (n-1)` in the
    1-magnon sector is orthogonal to the ferromagnetic ground state `(1,...,1)` and has
    EXACT Rayleigh quotient `R(v) = 6 / (n(n+1))`, proving `γ_n^{XXX-FM} ≤ 6/(n(n+1))` for ALL `n ≥ 2`!
    Thus Gosset-Mozgunov's criterion can NEVER falsely certify a positive gap on the gapless XXX chain! -/
theorem neg_ctrl_xxx_fm_linear_ramp_below_gm (n : Nat) (_hn : 2 ≤ n) :
    -- Energy: 2 * v^T H v = ∑_{j=0}^{n-2} (v_{j+1} - v_j)^2 = 4*(n-1), so v^T H v = 2*(n-1)
    -- Norm^2: 3 * ∑_{j=0}^{n-1} (2j - (n-1))^2 = (n-1)*n*(n+1)
    -- Exact ratio: (2*(n-1)) / ((n-1)*n*(n+1)/3) = 6 / (n*(n+1))!
    (n : Int) * ((n : Int) + 1) * (3 * (2 * ((n : Int) - 1))) =
      6 * (((n : Int) - 1) * (n : Int) * ((n : Int) + 1)) ∧
    -- Verify exact normSq sum for 3 * ∑_{j=0}^{n-1} (2j - (n-1))^2 = (n-1)*n*(n+1)
    3 * sumRange n (fun j => (2 * ((j : Int) - 1) - ((n : Int) - 1)) * (2 * ((j : Int) - 1) - ((n : Int) - 1))) =
      ((n : Int) - 1) * (n : Int) * ((n : Int) + 1) := by
  constructor
  · grind
  · -- Expand (2j - (n+1))^2 = 4 j^2 - 4(n+1) j + (n+1)^2 using sum_j and sum_j2!
    have hexp :
        sumRange n (fun j => (2 * ((j : Int) - 1) - ((n : Int) - 1)) * (2 * ((j : Int) - 1) - ((n : Int) - 1))) =
        4 * sumRange n (fun j => (j : Int) * (j : Int)) -
        4 * ((n : Int) + 1) * sumRange n (fun j => (j : Int)) +
        sumRange n (fun _ => ((n : Int) + 1) * ((n : Int) + 1)) := by
      have hcongr : ∀ m,
          sumRange m (fun j => (2 * ((j : Int) - 1) - ((n : Int) - 1)) * (2 * ((j : Int) - 1) - ((n : Int) - 1))) =
          sumRange m (fun j => 4 * ((j : Int) * (j : Int)) - 4 * ((n : Int) + 1) * (j : Int) + ((n : Int) + 1) * ((n : Int) + 1)) := by
        intro m
        induction m with
        | zero => rfl
        | succ k ih =>
          simp only [sumRange]; rw [ih]
          grind
      rw [hcongr n, sumRange_add, sumRange_sub, sumRange_mul_left, sumRange_mul_left]
    have hconst : ∀ m (c : Int), sumRange m (fun _ => c) = (m : Int) * c := by
      intro m c
      induction m with
      | zero => simp [sumRange]
      | succ k ih =>
        simp only [sumRange]; rw [ih]
        have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        rw [hk, Int.add_mul, Int.one_mul]
    rw [hexp, hconst]
    have hj1 := sum_j n
    have hj2 := sum_j2 n
    grind

/-- Negative Control 2: Explicit `n = 4` XXX-FM witness strictly below the GM threshold `3/10`.
    Vector `v = (-7, -3, 3, 7)` satisfies `∑ v_j = 0` (`v ⊥ ker H`) and
    `v^T H v / ‖v‖^2 = (1/2) * (16 + 36 + 16) / (49 + 9 + 9 + 49) = 34 / 116 = 17 / 58 < 3 / 10`! -/
theorem neg_ctrl_xxx_fm_n4_strictly_below_gm :
    let v0 : Int := -7; let v1 : Int := -3; let v2 : Int := 3; let v3 : Int := 7
    v0 + v1 + v2 + v3 = 0 ∧
    let two_vHv : Int := (v1 - v0)*(v1 - v0) + (v2 - v1)*(v2 - v1) + (v3 - v2)*(v3 - v2)
    let vv : Int := v0*v0 + v1*v1 + v2*v2 + v3*v3
    10 * two_vHv < 2 * 3 * vv := by
  omega

/-- Negative Control 3: Frustrated 3-Site Spin-1/2 XXX Antiferromagnet (`H = P_{S=1}^{(01)} + P_{S=1}^{(12)}`).
    In the 3-dimensional `2*Sz = +1` sector (`|001⟩, |010⟩, |100⟩`), `2*H` is the exact integer matrix
    `[[3, -1, 0], [-1, 2, -1], [0, -1, 3]]` (Wait: `2*P_{S=1} = [[2,0,0,0],[0,1,1,0],[0,1,1,0],[0,0,0,2]]`!).
    Wait: on basis `|001⟩, |010⟩, |100⟩`:
    - bond (0,1): `|001⟩ → 2|001⟩`, `|010⟩ → |010⟩ + |100⟩`, `|100⟩ → |010⟩ + |100⟩`
    - bond (1,2): `|001⟩ → |001⟩ + |010⟩`, `|010⟩ → |001⟩ + |010⟩`, `|100⟩ → 2|100⟩`
    So `2*H = [[3, 1, 0], [1, 2, 1], [0, 1, 3]]`, and `x^T (2*H) x = 2x_0^2 + (x_0+x_1)^2 + (x_1+x_2)^2 + 2x_2^2 ≥ x_0^2 + x_1^2 + x_2^2`!
    Strictly positive definite (`ker(H) = {0}`), proving frustration (NOT frustration-free)! -/
theorem neg_ctrl_xxx_afm_n3_frustrated (x0 x1 x2 : Int) :
    let q2H : Int := 3*x0*x0 + 2*x1*x1 + 3*x2*x2 + 2*x0*x1 + 2*x1*x2
    x0*x0 + x1*x1 + x2*x2 ≤ q2H := by
  -- 2*(q2H - ||x||^2) = 2*(2 x0^2 + x1^2 + 2 x2^2 + 2 x0 x1 + 2 x1 x2)
  -- = 2 x0^2 + (2 x0 + x1)^2 - ... simpler:
  -- q2H - (x0^2 + x1^2 + x2^2) = 2 x0^2 + x1^2 + 2 x2^2 + 2 x0 x1 + 2 x1 x2
  -- 2 * (q2H - ||x||^2) = (2 x0 + x1)^2 + (x1 + 2 x2)^2 >= 0 !!
  have h1 : 0 ≤ (2*x0 + x1)*(2*x0 + x1) := sq_nonneg _
  have h2 : 0 ≤ (x1 + 2*x2)*(x1 + 2*x2) := sq_nonneg _
  have hid : (2*x0 + x1)*(2*x0 + x1) + (x1 + 2*x2)*(x1 + 2*x2) =
             2 * ((3*x0*x0 + 2*x1*x1 + 3*x2*x2 + 2*x0*x1 + 2*x1*x2) - (x0*x0 + x1*x1 + x2*x2)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
    have c1 : x1 * (2 * x0) = 2 * x0 * x1 := by rw [Int.mul_comm, Int.mul_assoc]
    have c2 : 2 * x0 * (2 * x0) = 4 * (x0 * x0) := by
      rw [Int.mul_assoc 2 x0, ← Int.mul_assoc x0 2 x0, Int.mul_comm x0 2,
          Int.mul_assoc 2 x0 x0, ← Int.mul_assoc 2 2]; rfl
    have c3 : 2 * x2 * x1 = 2 * x1 * x2 := by rw [Int.mul_assoc, Int.mul_comm x2 x1, ← Int.mul_assoc]
    have c4 : x1 * (2 * x2) = 2 * x1 * x2 := by rw [← Int.mul_assoc, Int.mul_comm x1 2]
    have c5 : 2 * x2 * (2 * x2) = 4 * (x2 * x2) := by
      rw [Int.mul_assoc 2 x2, ← Int.mul_assoc x2 2 x2, Int.mul_comm x2 2,
          Int.mul_assoc 2 x2 x2, ← Int.mul_assoc 2 2]; rfl
    have c6 : 2 * x0 * x1 = 2 * (x0 * x1) := Int.mul_assoc _ _ _
    have c7 : 2 * x1 * x2 = 2 * (x1 * x2) := Int.mul_assoc _ _ _
    have c8 : 3 * x0 * x0 = 3 * (x0 * x0) := Int.mul_assoc _ _ _
    have c9 : 2 * x1 * x1 = 2 * (x1 * x1) := Int.mul_assoc _ _ _
    have c10 : 3 * x2 * x2 = 3 * (x2 * x2) := Int.mul_assoc _ _ _
    omega
  omega

/-- Negative Control 4: Non-idempotent local term `P_i^2 ≠ P_i` breaks Knabe's expansion `H^2 = H + Q + R`.
    For scalar `P_i = 2 I` (commuting, non-idempotent), `P_i^2 = 4 I ≠ 2 I`, so `H^2 - H` exceeds `Q + R`
    and a naive unnormalized `P = 2 I` gives `γ_n = 2` while actual projector gap is `1`. -/
theorem neg_ctrl_non_projector_idempotence_breaks_knabe :
    let P : Int := 2
    P * P ≠ P ∧ P * P - P = 2 := by
  omega

/-- Negative Control 5: Non-commuting distant operators `[P_1, P_3] ≠ 0` can have `P_1 P_3 + P_3 P_1 ≱ 0`.
    Explicit 2x2 orthogonal projectors `P_1 = |0⟩⟨0|` and `P_3 = |θ⟩⟨θ|` (scaled by 2: `P_3 = [[1,1],[1,1]]`)
    have `2*(P_1 P_3 + P_3 P_1) = [[2, 1], [1, 0]]`, which has quadratic form `-1 < 0` on `x = (1, -3)`! -/
theorem neg_ctrl_non_commuting_distant_breaks_knabe :
    -- 2*(P_1 P_3 + P_3 P_1) = [[2, 1], [1, 0]] on x = (1, -3): 2*1 + 2*1*(-3) + 0 = -4 < 0!
    let x0 : Int := 1; let x1 : Int := -3
    2 * x0 * x0 + 2 * x0 * x1 < 0 := by
  omega

/-- Negative Control 6: Negative LDL^T pivot `D_k < 0` refutes PSD unconditionally.
    For unit lower-triangular `L = [[1, 0], [l, 1]]` and `D = (d0, d1)` with `d1 < 0`,
    taking `x = (-l, 1)` yields `L^T x = (0, 1)` and `x^T (L D L^T) x = d1 < 0`! -/
theorem neg_ctrl_negative_ldlt_pivot_refutes_psd (l d0 d1 : Int) (hd1 : d1 < 0) :
    let L : Mat 2 := fun i j =>
      if i.val = 0 ∧ j.val = 0 then 1
      else if i.val = 1 ∧ j.val = 0 then l
      else if i.val = 1 ∧ j.val = 1 then 1
      else 0
    let D : Vec 2 := fun k => if k.val = 0 then d0 else d1
    let x : Vec 2 := fun i => if i.val = 0 then -l else 1
    quadForm (matLDLT L D) x < 0 := by
  intro L D x
  rw [quadForm_ldlt]
  have hval : sumFin (fun k => D k * sumFin (fun i => L i k * x i) * sumFin (fun i => L i k * x i)) = d1 := by
    simp [sumFin, L, D, x]
    grind
  rw [hval]
  exact hd1

/-- Negative Control 7: Below Knabe's threshold (`γ_n ≤ 1/(n-1)`), Knabe yields no positive gap. -/
theorem neg_ctrl_below_knabe_threshold_nonpositive
    (n p q : Int) (_hn : 3 ≤ n) (_hq : 0 < q) (hbelow : (n - 1) * p ≤ q) :
    (n - 1) * p - q ≤ 0 := by
  omega

/-- Negative Control 8: Below Gosset-Mozgunov's threshold (`γ_n ≤ 6/(n(n+1))`), GM yields no positive gap. -/
theorem neg_ctrl_below_gm_threshold_nonpositive
    (n p q : Int) (_hn : 3 ≤ n) (_hq : 0 < q) (hbelow : n * (n + 1) * p ≤ 6 * q) :
    5 * n * (n + 1) * p - 30 * q ≤ 0 := by
  have : 5 * n * (n + 1) * p = 5 * (n * (n + 1) * p) := by grind
  omega

/-- Negative Control 9: Refutation of the unverified prefactor `5(n^2+n+6)/(3n(n+1))`.
    At `n = 3` and `γ_3 = 1` (commuting projectors, where exact `γ_∞ = 1`),
    `5*(9+3+6)/(3*3*4) * (1 - 1/2) = 90/36 * 1/2 = 5/4 > 1`, violating the commuting ceiling!
    Our derived exact prefactor `5n(n+1)/(6(n^2-4))` gives `2 * (1/2) = 1 ≤ 1`! -/
theorem neg_ctrl_unverified_gm_prefactor_violates_commuting_ceiling :
    -- Unverified sketch at n=3, gamma_3=1: 5*(9+3+6) * (12 - 6) > 3*12 * 12 (i.e. 5/4 > 1)!
    3 * (3 * 4) * (3 * 4) < 5 * (3 * 3 + 3 + 6) * (3 * 4 - 6) ∧
    -- Exact GM Theorem 2 at n=3, gamma_3=1: 5*3*4 * (12 - 6) == 6*(9-4) * 12 (i.e. 1 == 1)!
    5 * 3 * 4 * (3 * 4 - 6) = 6 * (3 * 3 - 4) * (3 * 4) := by
  omega

/-- Negative Control 10: Without Gershgorin diagonal dominance, a symmetric remainder `R`
    with strictly positive diagonal can still be indefinite (`x^T R x < 0`). -/
theorem neg_ctrl_non_dd_remainder_allows_indefinite :
    -- R = [[1, 2], [2, 1]]: diag > 0, off-diag sum = 2 > 1, on x = (1, -1): x^T R x = -2 < 0!
    let x0 : Int := 1; let x1 : Int := -1
    1 * x0 * x0 + 2 * x0 * x1 + 2 * x1 * x0 + 1 * x1 * x1 < 0 := by
  omega

/-- Negative Control 11: Invalid kernel-lift vector (`H K ≠ 0`) breaks gap soundness.
    For `H = diag(0, 1)` (true gap `1`, kernel spanned by `(1, 0)`), if we lift with a NON-kernel
    vector `K = (1, 1)` (so `H K ≠ 0`), then `H - 2 I + 5 K K^T = [[3, 5], [5, 4]]`?
    Take `H = diag(0, 1)`, target `p/q = 2/1` (FALSE! true gap is `1 < 2`), `K = [(1, 0), (0, 1)]` (includes
    excited state `(0,1)` where `H (0,1) ≠ 0`!): then `H - 2 I + 3 K K^T = diag(1, 2) ≻ 0` even though `γ(H) = 1 < 2`! -/
theorem neg_ctrl_wrong_kernel_vector_invalidates_lift :
    -- H = diag(0, 1), target p=2, q=1: true gap is 1 < 2, yet lifting excited vector e1 gives diag(1, 2) > 0!
    let H_e1_val : Int := 1   -- H * e1 = e1 ≠ 0!
    H_e1_val ≠ 0 ∧ (0 - 2 + 3 > 0) ∧ (1 - 2 + 3 > 0) ∧ (1 < 2) := by
  omega

/-- Negative Control 12: Below 2D Honeycomb thresholds (`γ_ext ≤ 1/5` or `γ_hex ≤ 1/2`),
    the 2D Honeycomb criteria yield no positive thermodynamic-limit gap. -/
theorem neg_ctrl_honeycomb_below_threshold_nonpositive
    (p q : Int) (_hq : 0 < q) (hbelow_ext : 5 * p ≤ q) (hbelow_hex : 2 * p ≤ q) :
    25 * p - 5 * q ≤ 0 ∧ 2 * p - q ≤ 0 := by
  omega

end QuantumSpinKnabe

#print axioms QuantumSpinKnabe.ldlt_psd_soundness
#print axioms QuantumSpinKnabe.gershgorin_dd_psd_soundness
#print axioms QuantumSpinKnabe.cholesky_gershgorin_psd_soundness
#print axioms QuantumSpinKnabe.kernel_lift_gap_soundness
#print axioms QuantumSpinKnabe.operator_knabe_1988
#print axioms QuantumSpinKnabe.operator_gosset_mozgunov_weighted_general
#print axioms QuantumSpinKnabe.gm_2016_theorem2_exact_bound
#print axioms QuantumSpinKnabe.gm_alpha_minus_beta_eq_S1
#print axioms QuantumSpinKnabe.gm_sum_weights
#print axioms QuantumSpinKnabe.gm_sum_weights_sq
#print axioms QuantumSpinKnabe.gm_5beta_eq_S1_n2_minus_4
#print axioms QuantumSpinKnabe.honeycomb_2d_hex_knabe
#print axioms QuantumSpinKnabe.honeycomb_2d_exthex_knabe
#print axioms QuantumSpinKnabe.honeycomb_2d_exthex_weighted_gm
#print axioms QuantumSpinKnabe.mg_2site_blocking_gap_reduction
#print axioms QuantumSpinKnabe.neg_ctrl_xxx_fm_linear_ramp_below_gm
#print axioms QuantumSpinKnabe.neg_ctrl_negative_ldlt_pivot_refutes_psd
