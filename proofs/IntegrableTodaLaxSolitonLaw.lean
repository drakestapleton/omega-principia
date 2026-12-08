/-
  IntegrableTodaLaxSolitonLaw.lean
  Standalone zero-Mathlib Lean 4 formalization of Exact Zero-Float Integrable Systems:
    Section 1: Universal n x n Matrix Algebra, Trace Cyclicity, Lax Isospectral
               Trace Conservation Tr(L^m [B, L]) = 0, Lie-Algebra Jacobi Identity,
               and Discrete LR Similarity Invariance Tr((U L)^m) = Tr((L U)^m)
    Section 2: Universal Flaschka 3-Site & 4-Site Toda Lattice Lax Equations,
               Strict Tridiagonality, Momentum/Energy/Casimir/Det Conservation,
               and Exact Rational 3-Site Discrete LR Step
    Section 3: Universal Hirota Bilinear 1-Soliton & 2-Soliton KdV Scattering
               (All 9 Monomials Vanish + Uniqueness of Phase Shift A_12) &
               Universal Rational Algebraic KdV PDE (tau = x^3 + 12 t)
    Section 4: Universal Rational XXX Yang-Baxter Equation (8x8, all 64 entries),
               Braid Form, Unitarity, and 3-Site Closed XXX Transfer Matrix
               Commutativity [T(u), T(v)] = 0 (8x8, all 64 entries)
    Section 5: 18 Formal Negative Controls (neg_ctrl_*) Refuting Broken Models

  Audit constraints:
    - Zero Mathlib (Lean 4 core Init only)
    - Zero sorry, zero native_decide, zero custom axioms
    - Standard core axioms only: [propext, Classical.choice, Quot.sound]
    - Clean under `lean -DwarningAsError=true` (no deprecated if_pos/if_neg; 4.32.2 & 4.36.0 compatible)
-/

namespace IntegrableTodaLaxSoliton

/-! =========================================================================
    SECTION 1: Universal n x n Matrix Algebra, Trace Cyclicity,
               Lax Isospectral Conservation & Discrete LR Invariance
    ========================================================================= -/

/-- Exact finite sum over `Fin n` in `Int`, zero-Mathlib. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

/-- Exact `n x n` integer matrix. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Int

def matZero {n : Nat} : Mat n := fun _ _ => 0
def matId {n : Nat} : Mat n := fun i j => if i = j then 1 else 0
def matAdd {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j + B i j
def matSub {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j - B i j
def matNeg {n : Nat} (A : Mat n) : Mat n := fun i j => -A i j
def matScale {n : Nat} (c : Int) (A : Mat n) : Mat n := fun i j => c * A i j
def matTrans {n : Nat} (A : Mat n) : Mat n := fun i j => A j i
def matMul {n : Nat} (A B : Mat n) : Mat n := fun i j => finSum n (fun k => A i k * B k j)
def matComm {n : Nat} (A B : Mat n) : Mat n := matSub (matMul A B) (matMul B A)
def matTr {n : Nat} (A : Mat n) : Int := finSum n (fun i => A i i)

def matPow {n : Nat} (A : Mat n) : Nat → Mat n
  | 0 => matId
  | m + 1 => matMul (matPow A m) A

theorem finSum_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_ite_eq {n : Nat} (a : Fin n) (f : Fin n → Int) :
    finSum n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [finSum]
    by_cases hlast : a = Fin.last k
    · subst hlast
      have h0 : finSum k (fun i => if i.castSucc = Fin.last k then f i.castSucc else 0) = 0 := by
        rw [finSum_congr _ (fun _ => 0)]
        · exact finSum_zero k
        · intro i
          have hne : i.castSucc ≠ Fin.last k := by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_castSucc, Fin.val_last] at hv
            omega
          simp [hne]
      rw [h0]
      simp
    · have hlt : a.val < k := by
        have ha := a.isLt
        have hne : a.val ≠ k := fun h => hlast (Fin.ext h)
        omega
      let a' : Fin k := ⟨a.val, hlt⟩
      have ha' : a'.castSucc = a := Fin.ext rfl
      have hne_last : ¬ (Fin.last k = a) := fun h => hlast h.symm
      have hsub : finSum k (fun i => if i.castSucc = a then f i.castSucc else 0) =
                  finSum k (fun i => if i = a' then f i.castSucc else 0) := by
        apply finSum_congr
        intro i
        have hiff : (i.castSucc = a) ↔ (i = a') := by
          constructor
          · intro h
            apply Fin.ext
            have hv := congrArg Fin.val h
            simpa [a'] using hv
          · intro h
            rw [h, ha']
        by_cases hi : i = a'
        · simp [hi, ha']
        · have hi2 : ¬ (i.castSucc = a) := fun h => hi (hiff.mp h)
          simp [hi, hi2]
      rw [hsub, ih a' (fun i => f i.castSucc)]
      simp [hne_last, ha']

theorem finSum_ite_eq_symm {n : Nat} (a : Fin n) (f : Fin n → Int) :
    finSum n (fun i => if a = i then f i else 0) = f a := by
  rw [finSum_congr _ (fun i => if i = a then f i else 0)]
  · exact finSum_ite_eq a f
  · intro i
    by_cases h : i = a
    · subst h; simp
    · have h2 : ¬ (a = i) := fun hc => h hc.symm
      simp [h, h2]

theorem matMul_assoc {n : Nat} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have hL : finSum n (fun k => finSum n (fun r => A i r * B r k) * C k j) =
            finSum n (fun k => finSum n (fun r => A i r * B r k * C k j)) := by
    apply finSum_congr; intro k; rw [← finSum_mul_right]
  have hR : finSum n (fun r => A i r * finSum n (fun k => B r k * C k j)) =
            finSum n (fun r => finSum n (fun k => A i r * (B r k * C k j))) := by
    apply finSum_congr; intro r; rw [← finSum_mul_left]
  rw [hL, hR, finSum_swap]
  apply finSum_congr; intro r
  apply finSum_congr; intro k
  grind

theorem matMul_id_left {n : Nat} (A : Mat n) : matMul matId A = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr _ (fun k => if i = k then A k j else 0)]
  · exact finSum_ite_eq_symm i (fun k => A k j)
  · intro k
    by_cases h : i = k <;> simp [h]

theorem matMul_id_right {n : Nat} (A : Mat n) : matMul A matId = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr _ (fun k => if k = j then A i k else 0)]
  · exact finSum_ite_eq j (fun k => A i k)
  · intro k
    by_cases h : k = j <;> simp [h]

theorem matMul_add_left {n : Nat} (A B C : Mat n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; grind

theorem matMul_add_right {n : Nat} (A B C : Mat n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; grind

theorem matMul_sub_left {n : Nat} (A B C : Mat n) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matSub]
  rw [← finSum_sub]
  apply finSum_congr; intro k; grind

theorem matMul_sub_right {n : Nat} (A B C : Mat n) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matSub]
  rw [← finSum_sub]
  apply finSum_congr; intro k; grind

theorem matMul_scale_left {n : Nat} (c : Int) (A B : Mat n) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  rw [← finSum_mul_left]
  apply finSum_congr; intro k; grind

theorem matMul_scale_right {n : Nat} (c : Int) (A B : Mat n) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  rw [← finSum_mul_left]
  apply finSum_congr; intro k; grind

theorem matTr_add {n : Nat} (A B : Mat n) :
    matTr (matAdd A B) = matTr A + matTr B :=
  finSum_add (fun i => A i i) (fun i => B i i)

theorem matTr_sub {n : Nat} (A B : Mat n) :
    matTr (matSub A B) = matTr A - matTr B :=
  finSum_sub (fun i => A i i) (fun i => B i i)

theorem matTr_neg {n : Nat} (A : Mat n) :
    matTr (matNeg A) = -matTr A :=
  finSum_neg (fun i => A i i)

theorem matTr_scale {n : Nat} (c : Int) (A : Mat n) :
    matTr (matScale c A) = c * matTr A :=
  finSum_mul_left c (fun i => A i i)

theorem matTr_trans {n : Nat} (A : Mat n) : matTr (matTrans A) = matTr A := rfl

/-- Universal Trace Cyclicity: `Tr(A B) = Tr(B A)` for all `n` and all `n x n` integer matrices. -/
theorem matTr_mul_comm {n : Nat} (A B : Mat n) :
    matTr (matMul A B) = matTr (matMul B A) := by
  simp only [matTr, matMul]
  rw [finSum_swap]
  apply finSum_congr; intro k
  apply finSum_congr; intro i
  grind

/-- Universal commutator trace vanishes: `Tr([A, B]) = 0`. -/
theorem matTr_comm_zero {n : Nat} (A B : Mat n) :
    matTr (matComm A B) = 0 := by
  simp only [matComm]
  rw [matTr_sub, matTr_mul_comm]
  omega

theorem matPow_zero {n : Nat} (A : Mat n) : matPow A 0 = matId := rfl

theorem matPow_succ_right {n : Nat} (A : Mat n) (m : Nat) :
    matPow A (m + 1) = matMul (matPow A m) A := rfl

theorem matPow_comm {n : Nat} (A : Mat n) (m : Nat) :
    matMul A (matPow A m) = matMul (matPow A m) A := by
  induction m with
  | zero => rw [matPow_zero, matMul_id_right, matMul_id_left]
  | succ k ih =>
    rw [matPow_succ_right, ← matMul_assoc, ih]

theorem matPow_succ_left {n : Nat} (A : Mat n) (m : Nat) :
    matPow A (m + 1) = matMul A (matPow A m) := by
  rw [matPow_succ_right, matPow_comm]

/-- UNIVERSAL LAX ISOSPECTRAL TRACE CONSERVATION THEOREM:
    For EVERY dimension `n`, EVERY power `m`, and EVERY `n x n` matrices `L, B`,
    `Tr(L^m [B, L]) = 0`, proving `(d/dt) Tr(L^(m+1)) = (m+1) Tr(L^m [B, L]) = 0`. -/
theorem lax_trace_conservation {n : Nat} (m : Nat) (L B : Mat n) :
    matTr (matMul (matPow L m) (matComm B L)) = 0 := by
  simp only [matComm]
  rw [matMul_sub_right, matTr_sub]
  rw [← matMul_assoc (matPow L m) B L]
  rw [matTr_mul_comm (matMul (matPow L m) B) L]
  rw [← matMul_assoc L (matPow L m) B]
  rw [matPow_comm L m]
  rw [matMul_assoc (matPow L m) L B]
  omega

theorem lax_comm_antisymm {n : Nat} (A B : Mat n) :
    matComm A B = matNeg (matComm B A) := by
  funext i j
  simp only [matComm, matSub, matNeg]
  omega

/-- Universal Lie-algebra Jacobi identity for matrix commutators. -/
theorem lax_jacobi_identity {n : Nat} (A B C : Mat n) :
    matAdd (matAdd (matComm A (matComm B C)) (matComm B (matComm C A)))
           (matComm C (matComm A B)) = matZero := by
  funext i j
  have h1 : matComm A (matComm B C) =
      matSub (matSub (matMul A (matMul B C)) (matMul A (matMul C B)))
             (matSub (matMul (matMul B C) A) (matMul (matMul C B) A)) := by
    simp only [matComm]
    rw [matMul_sub_right, matMul_sub_left]
  have h2 : matComm B (matComm C A) =
      matSub (matSub (matMul B (matMul C A)) (matMul B (matMul A C)))
             (matSub (matMul (matMul C A) B) (matMul (matMul A C) B)) := by
    simp only [matComm]
    rw [matMul_sub_right, matMul_sub_left]
  have h3 : matComm C (matComm A B) =
      matSub (matSub (matMul C (matMul A B)) (matMul C (matMul B A)))
             (matSub (matMul (matMul A B) C) (matMul (matMul B A) C)) := by
    simp only [matComm]
    rw [matMul_sub_right, matMul_sub_left]
  rw [h1, h2, h3]
  rw [matMul_assoc B C A, matMul_assoc C B A, matMul_assoc C A B,
      matMul_assoc A C B, matMul_assoc A B C, matMul_assoc B A C]
  simp only [matAdd, matSub, matZero]
  omega

theorem matTrans_mul {n : Nat} (A B : Mat n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  simp only [matTrans, matMul]
  apply finSum_congr; intro k; grind

/-- If `L` is symmetric and `B` is skew-symmetric, then `[B, L]` is symmetric. -/
theorem lax_comm_sym_of_sym_skew {n : Nat} (L B : Mat n)
    (hL : matTrans L = L) (hB : matTrans B = matNeg B) :
    matTrans (matComm B L) = matComm B L := by
  funext i j
  have h1 : matTrans (matMul B L) i j = -matMul L B i j := by
    rw [matTrans_mul, hL, hB]
    simp only [matMul, matNeg]
    rw [← finSum_neg]
    apply finSum_congr; intro k; grind
  have h2 : matTrans (matMul L B) i j = -matMul B L i j := by
    rw [matTrans_mul, hL, hB]
    simp only [matMul, matNeg]
    rw [← finSum_neg]
    apply finSum_congr; intro k; grind
  change matTrans (matMul B L) i j - matTrans (matMul L B) i j = matMul B L i j - matMul L B i j
  rw [h1, h2]
  omega

/-- Auxiliary shift lemma for discrete LR / Moser similarity: `(U L)^m U = U (L U)^m`. -/
theorem matMul_pow_shift {n : Nat} (m : Nat) (U L : Mat n) :
    matMul (matPow (matMul U L) m) U = matMul U (matPow (matMul L U) m) := by
  induction m with
  | zero => rw [matPow_zero, matPow_zero, matMul_id_left, matMul_id_right]
  | succ k ih =>
    rw [matPow_succ_right, matPow_succ_right]
    rw [matMul_assoc (matPow (matMul U L) k) (matMul U L) U]
    rw [matMul_assoc U L U]
    rw [← matMul_assoc (matPow (matMul U L) k) U (matMul L U)]
    rw [ih, matMul_assoc U (matPow (matMul L U) k) (matMul L U)]

/-- UNIVERSAL DISCRETE LR / MOSER ISOSPECTRAL INVARIANCE THEOREM:
    For EVERY `n`, EVERY power `m`, and EVERY `n x n` matrices `U, L`,
    `Tr((U L)^m) = Tr((L U)^m)`. -/
theorem discrete_lr_trace_invariance {n : Nat} (m : Nat) (U L : Mat n) :
    matTr (matPow (matMul U L) m) = matTr (matPow (matMul L U) m) := by
  cases m with
  | zero => rfl
  | succ k =>
    rw [matPow_succ_right, ← matMul_assoc (matPow (matMul U L) k) U L]
    rw [matMul_pow_shift k U L]
    rw [matTr_mul_comm (matMul U (matPow (matMul L U) k)) L]
    rw [← matMul_assoc L U (matPow (matMul L U) k)]
    rw [← matPow_succ_left]

/-- Shifted LR step preserves `Tr(M - sigma I)`. -/
theorem discrete_shifted_lr_trace1 {n : Nat} (sigma : Int) (U L : Mat n) :
    matTr (matSub (matMul U L) (matScale sigma matId)) =
    matTr (matSub (matMul L U) (matScale sigma matId)) := by
  rw [matTr_sub, matTr_sub, matTr_mul_comm U L]

/-- Shifted LR step preserves `Tr((M - sigma I)^2)`. -/
theorem discrete_shifted_lr_trace2 {n : Nat} (sigma : Int) (U L : Mat n) :
    matTr (matPow (matSub (matMul U L) (matScale sigma matId)) 2) =
    matTr (matPow (matSub (matMul L U) (matScale sigma matId)) 2) := by
  have expand : ∀ A : Mat n,
      matTr (matPow (matSub A (matScale sigma matId)) 2) =
      matTr (matPow A 2) - 2 * sigma * matTr A + sigma * sigma * matTr (matId (n := n)) := by
    intro A
    change matTr (matMul (matMul matId (matSub A (matScale sigma matId)))
                         (matSub A (matScale sigma matId))) = _
    rw [matMul_id_left, matMul_sub_left, matMul_sub_right, matMul_sub_right]
    rw [matMul_scale_right, matMul_scale_left, matMul_scale_left, matMul_scale_right]
    rw [matMul_id_right, matMul_id_left, matMul_id_left]
    simp only [matTr_sub, matTr_scale]
    have hA2 : matPow A 2 = matMul A A := by
      change matMul (matMul matId A) A = matMul A A
      rw [matMul_id_left]
    rw [hA2]
    grind
  rw [expand (matMul U L), expand (matMul L U)]
  rw [discrete_lr_trace_invariance 2 U L, matTr_mul_comm U L]

/-- Shifted LR step preserves `Tr((M - sigma I)^3)`. -/
theorem discrete_shifted_lr_trace3 {n : Nat} (sigma : Int) (U L : Mat n) :
    matTr (matPow (matSub (matMul U L) (matScale sigma matId)) 3) =
    matTr (matPow (matSub (matMul L U) (matScale sigma matId)) 3) := by
  have expand3 : ∀ A : Mat n,
      matTr (matPow (matSub A (matScale sigma matId)) 3) =
      matTr (matPow A 3) - 3 * sigma * matTr (matPow A 2) +
      3 * sigma * sigma * matTr A - sigma * sigma * sigma * matTr (matId (n := n)) := by
    intro A
    let S := matScale sigma (matId (n := n))
    have h1 : matPow (matSub A S) 3 = matMul (matMul (matSub A S) (matSub A S)) (matSub A S) := by
      change matMul (matMul (matMul matId (matSub A S)) (matSub A S)) (matSub A S) = _
      rw [matMul_id_left]
    have hA2 : matPow A 2 = matMul A A := by
      change matMul (matMul matId A) A = matMul A A; rw [matMul_id_left]
    have hA3 : matPow A 3 = matMul (matMul A A) A := by
      change matMul (matMul (matMul matId A) A) A = matMul (matMul A A) A; rw [matMul_id_left]
    rw [h1, hA2, hA3]
    simp only [matMul_sub_left, matMul_sub_right]
    simp only [S, matMul_scale_left, matMul_scale_right, matMul_id_left, matMul_id_right]
    simp only [matTr_sub, matTr_scale]
    grind
  rw [expand3 (matMul U L), expand3 (matMul L U)]
  rw [discrete_lr_trace_invariance 3 U L, discrete_lr_trace_invariance 2 U L, matTr_mul_comm U L]


/-! =========================================================================
    SECTION 2: Universal Flaschka 3-Site & 4-Site Toda Lattice Lax Equations
    ========================================================================= -/

theorem finSum_3 (f : Fin 3 → Int) :
    finSum 3 f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  simp [finSum]

theorem finSum_4 (f : Fin 4 → Int) :
    finSum 4 f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  simp [finSum]

theorem finSum_8 (f : Fin 8 → Int) :
    finSum 8 f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
                 f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ := by
  simp [finSum]

structure Toda3 where
  b0 : Int
  b1 : Int
  b2 : Int
  a0 : Int
  a1 : Int
  deriving DecidableEq, Repr

def toda3L (s : Toda3) : Mat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => s.b0
  | 0, 1 => s.a0
  | 1, 0 => s.a0
  | 1, 1 => s.b1
  | 1, 2 => s.a1
  | 2, 1 => s.a1
  | 2, 2 => s.b2
  | _, _ => 0

def toda3B (s : Toda3) : Mat 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => s.a0
  | 1, 0 => -s.a0
  | 1, 2 => s.a1
  | 2, 1 => -s.a1
  | _, _ => 0

def toda3Db0 (s : Toda3) : Int := 2 * (s.a0 * s.a0)
def toda3Db1 (s : Toda3) : Int := 2 * (s.a1 * s.a1 - s.a0 * s.a0)
def toda3Db2 (s : Toda3) : Int := 2 * (-(s.a1 * s.a1))
def toda3Da0 (s : Toda3) : Int := s.a0 * (s.b1 - s.b0)
def toda3Da1 (s : Toda3) : Int := s.a1 * (s.b2 - s.b1)

theorem toda3L_symm (s : Toda3) : matTrans (toda3L s) = toda3L s := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl

theorem toda3B_skew (s : Toda3) : matTrans (toda3B s) = matNeg (toda3B s) := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
    simp [matTrans, matNeg, toda3B]

/-- Universal 3-site Flaschka Toda commutator is strictly tridiagonal. -/
theorem toda3_comm_strictly_tridiag (s : Toda3) :
    matComm (toda3B s) (toda3L s) 0 2 = 0 ∧
    matComm (toda3B s) (toda3L s) 2 0 = 0 := by
  simp only [matComm, matSub, matMul, finSum_3, toda3B, toda3L]
  constructor <;> grind

/-- Universal 3-site Flaschka Toda Lax equations: `[B, L]` matches `(b_dot, a_dot)` identically. -/
theorem toda3_lax_equations (s : Toda3) :
    matComm (toda3B s) (toda3L s) 0 0 = toda3Db0 s ∧
    matComm (toda3B s) (toda3L s) 1 1 = toda3Db1 s ∧
    matComm (toda3B s) (toda3L s) 2 2 = toda3Db2 s ∧
    matComm (toda3B s) (toda3L s) 0 1 = toda3Da0 s ∧
    matComm (toda3B s) (toda3L s) 1 0 = toda3Da0 s ∧
    matComm (toda3B s) (toda3L s) 1 2 = toda3Da1 s ∧
    matComm (toda3B s) (toda3L s) 2 1 = toda3Da1 s := by
  simp only [matComm, matSub, matMul, finSum_3, toda3B, toda3L,
             toda3Db0, toda3Db1, toda3Db2, toda3Da0, toda3Da1]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem toda3_momentum_conserved (s : Toda3) :
    toda3Db0 s + toda3Db1 s + toda3Db2 s = 0 := by
  simp only [toda3Db0, toda3Db1, toda3Db2]; grind

/-- Universal 3-site Toda Hamiltonian energy conservation:
    `d/dt (1/2 sum b_k^2 + sum a_k^2) = sum b_k b_dot_k + 2 sum a_k a_dot_k = 0`. -/
theorem toda3_hamiltonian_conserved (s : Toda3) :
    s.b0 * toda3Db0 s + s.b1 * toda3Db1 s + s.b2 * toda3Db2 s +
    2 * s.a0 * toda3Da0 s + 2 * s.a1 * toda3Da1 s = 0 := by
  simp only [toda3Db0, toda3Db1, toda3Db2, toda3Da0, toda3Da1]; grind

/-- Universal 3-site Toda cubic Casimir `Tr(L^3)` conservation. -/
theorem toda3_cubic_casimir_conserved (s : Toda3) :
    matTr (matMul (matPow (toda3L s) 2) (matComm (toda3B s) (toda3L s))) = 0 :=
  lax_trace_conservation 2 (toda3L s) (toda3B s)

/-- Universal 3-site Toda determinant conservation: `d/dt det(L_3) = 0`.
    `det(L_3) = b0*b1*b2 - b0*a1^2 - b2*a0^2`. -/
theorem toda3_det_conserved (s : Toda3) :
    toda3Db0 s * s.b1 * s.b2 + s.b0 * toda3Db1 s * s.b2 + s.b0 * s.b1 * toda3Db2 s -
    (toda3Db0 s * s.a1 * s.a1 + 2 * s.b0 * s.a1 * toda3Da1 s) -
    (toda3Db2 s * s.a0 * s.a0 + 2 * s.b2 * s.a0 * toda3Da0 s) = 0 := by
  simp only [toda3Db0, toda3Db1, toda3Db2, toda3Da0, toda3Da1]; grind

/-- Universal 3-site Toda quadratic char-poly coefficient `b0*b1 + b1*b2 + b2*b0 - a0^2 - a1^2` conservation. -/
theorem toda3_charpoly_e2_conserved (s : Toda3) :
    toda3Db0 s * (s.b1 + s.b2) + toda3Db1 s * (s.b0 + s.b2) + toda3Db2 s * (s.b0 + s.b1) -
    2 * s.a0 * toda3Da0 s - 2 * s.a1 * toda3Da1 s = 0 := by
  simp only [toda3Db0, toda3Db1, toda3Db2, toda3Da0, toda3Da1]; grind

/-- Universal 3-site Toda quartic Casimir `Tr(L^4)` conservation. -/
theorem toda3_quartic_casimir_conserved (s : Toda3) :
    matTr (matMul (matPow (toda3L s) 3) (matComm (toda3B s) (toda3L s))) = 0 :=
  lax_trace_conservation 3 (toda3L s) (toda3B s)

/-- Universal 4-site Flaschka Toda state. -/
structure Toda4 where
  b0 : Int
  b1 : Int
  b2 : Int
  b3 : Int
  a0 : Int
  a1 : Int
  a2 : Int
  deriving DecidableEq, Repr

def toda4L (s : Toda4) : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => s.b0
  | 0, 1 => s.a0
  | 1, 0 => s.a0
  | 1, 1 => s.b1
  | 1, 2 => s.a1
  | 2, 1 => s.a1
  | 2, 2 => s.b2
  | 2, 3 => s.a2
  | 3, 2 => s.a2
  | 3, 3 => s.b3
  | _, _ => 0

def toda4B (s : Toda4) : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 1 => s.a0
  | 1, 0 => -s.a0
  | 1, 2 => s.a1
  | 2, 1 => -s.a1
  | 2, 3 => s.a2
  | 3, 2 => -s.a2
  | _, _ => 0

def toda4Db0 (s : Toda4) : Int := 2 * (s.a0 * s.a0)
def toda4Db1 (s : Toda4) : Int := 2 * (s.a1 * s.a1 - s.a0 * s.a0)
def toda4Db2 (s : Toda4) : Int := 2 * (s.a2 * s.a2 - s.a1 * s.a1)
def toda4Db3 (s : Toda4) : Int := 2 * (-(s.a2 * s.a2))
def toda4Da0 (s : Toda4) : Int := s.a0 * (s.b1 - s.b0)
def toda4Da1 (s : Toda4) : Int := s.a1 * (s.b2 - s.b1)
def toda4Da2 (s : Toda4) : Int := s.a2 * (s.b3 - s.b2)

theorem toda4L_symm (s : Toda4) : matTrans (toda4L s) = toda4L s := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl

theorem toda4B_skew (s : Toda4) : matTrans (toda4B s) = matNeg (toda4B s) := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
    simp [matTrans, matNeg, toda4B]

/-- Universal 4-site Flaschka Toda commutator is strictly tridiagonal (all 6 off-band entries vanish). -/
theorem toda4_comm_strictly_tridiag (s : Toda4) :
    matComm (toda4B s) (toda4L s) 0 2 = 0 ∧
    matComm (toda4B s) (toda4L s) 0 3 = 0 ∧
    matComm (toda4B s) (toda4L s) 1 3 = 0 ∧
    matComm (toda4B s) (toda4L s) 2 0 = 0 ∧
    matComm (toda4B s) (toda4L s) 3 0 = 0 ∧
    matComm (toda4B s) (toda4L s) 3 1 = 0 := by
  simp only [matComm, matSub, matMul, finSum_4, toda4B, toda4L]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Universal 4-site Flaschka Toda diagonal Lax equations. -/
theorem toda4_lax_diag (s : Toda4) :
    matComm (toda4B s) (toda4L s) 0 0 = toda4Db0 s ∧
    matComm (toda4B s) (toda4L s) 1 1 = toda4Db1 s ∧
    matComm (toda4B s) (toda4L s) 2 2 = toda4Db2 s ∧
    matComm (toda4B s) (toda4L s) 3 3 = toda4Db3 s := by
  simp only [matComm, matSub, matMul, finSum_4, toda4B, toda4L,
             toda4Db0, toda4Db1, toda4Db2, toda4Db3]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Universal 4-site Flaschka Toda off-diagonal Lax equations. -/
theorem toda4_lax_off (s : Toda4) :
    matComm (toda4B s) (toda4L s) 0 1 = toda4Da0 s ∧
    matComm (toda4B s) (toda4L s) 1 0 = toda4Da0 s ∧
    matComm (toda4B s) (toda4L s) 1 2 = toda4Da1 s ∧
    matComm (toda4B s) (toda4L s) 2 1 = toda4Da1 s ∧
    matComm (toda4B s) (toda4L s) 2 3 = toda4Da2 s ∧
    matComm (toda4B s) (toda4L s) 3 2 = toda4Da2 s := by
  simp only [matComm, matSub, matMul, finSum_4, toda4B, toda4L,
             toda4Da0, toda4Da1, toda4Da2]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem toda4_momentum_conserved (s : Toda4) :
    toda4Db0 s + toda4Db1 s + toda4Db2 s + toda4Db3 s = 0 := by
  simp only [toda4Db0, toda4Db1, toda4Db2, toda4Db3]; grind

theorem toda4_hamiltonian_conserved (s : Toda4) :
    s.b0 * toda4Db0 s + s.b1 * toda4Db1 s + s.b2 * toda4Db2 s + s.b3 * toda4Db3 s +
    2 * s.a0 * toda4Da0 s + 2 * s.a1 * toda4Da1 s + 2 * s.a2 * toda4Da2 s = 0 := by
  simp only [toda4Db0, toda4Db1, toda4Db2, toda4Db3, toda4Da0, toda4Da1, toda4Da2]; grind

theorem toda4_cubic_casimir_conserved (s : Toda4) :
    matTr (matMul (matPow (toda4L s) 2) (matComm (toda4B s) (toda4L s))) = 0 :=
  lax_trace_conservation 2 (toda4L s) (toda4B s)

theorem toda4_quartic_casimir_conserved (s : Toda4) :
    matTr (matMul (matPow (toda4L s) 3) (matComm (toda4B s) (toda4L s))) = 0 :=
  lax_trace_conservation 3 (toda4L s) (toda4B s)

/-- Universal bidiagonal LR factorizations `L_f U_f` and `U_f L_f` are BOTH strictly tridiagonal on 3-site lattices. -/
def bidiagL3 (l0 l1 : Int) : Mat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 0 => l0
  | 1, 1 => 1
  | 2, 1 => l1
  | 2, 2 => 1
  | _, _ => 0

def bidiagU3 (d0 d1 d2 u0 u1 : Int) : Mat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => d0
  | 0, 1 => u0
  | 1, 1 => d1
  | 1, 2 => u1
  | 2, 2 => d2
  | _, _ => 0

theorem bidiag3_UL_strictly_tridiag (d0 d1 d2 u0 u1 l0 l1 : Int) :
    matMul (bidiagU3 d0 d1 d2 u0 u1) (bidiagL3 l0 l1) 0 2 = 0 ∧
    matMul (bidiagU3 d0 d1 d2 u0 u1) (bidiagL3 l0 l1) 2 0 = 0 := by
  simp only [matMul, finSum_3, bidiagU3, bidiagL3]
  constructor <;> grind

theorem bidiag3_LU_UL_isospectral (d0 d1 d2 u0 u1 l0 l1 : Int) (m : Nat) :
    matTr (matPow (matMul (bidiagU3 d0 d1 d2 u0 u1) (bidiagL3 l0 l1)) m) =
    matTr (matPow (matMul (bidiagL3 l0 l1) (bidiagU3 d0 d1 d2 u0 u1)) m) :=
  discrete_lr_trace_invariance m (bidiagU3 d0 d1 d2 u0 u1) (bidiagL3 l0 l1)


/-! =========================================================================
    SECTION 3: Universal Hirota Bilinear 1-Soliton & 2-Soliton KdV Theorem
               & Universal Rational Algebraic KdV PDE (tau = x^3 + 12 t)
    ========================================================================= -/

/-- Hirota bilinear KdV polynomial symbol `P(k, w) = k * (w + k^3)` for `D_x(D_t + D_x^3)`. -/
def hirotaP (k w : Int) : Int := k * (w + k * k * k)

theorem hirotaP_even (k w : Int) : hirotaP (-k) (-w) = hirotaP k w := by
  simp only [hirotaP]; grind

theorem hirotaP_zero : hirotaP 0 0 = 0 := rfl

/-- Universal 1-soliton dispersion law: `P(k, -k^3) = 0` for all `k`. -/
theorem hirota_1soliton_dispersion (k : Int) : hirotaP k (-(k * k * k)) = 0 := by
  simp only [hirotaP]; grind

/-- Universal 2-soliton Hirota difference-wavevector factorization. -/
theorem hirota_2sol_diff_factor (k1 k2 : Int) :
    hirotaP (k1 - k2) (-(k1 * k1 * k1) + k2 * k2 * k2) =
    -3 * k1 * k2 * (k1 - k2) * (k1 - k2) := by
  simp only [hirotaP]; grind

/-- Universal 2-soliton Hirota sum-wavevector factorization. -/
theorem hirota_2sol_sum_factor (k1 k2 : Int) :
    hirotaP (k1 + k2) (-(k1 * k1 * k1) - k2 * k2 * k2) =
    3 * k1 * k2 * (k1 + k2) * (k1 + k2) := by
  simp only [hirotaP]; grind

/-- Cleared-denominator monomial `(a, b)` of `D_x(D_t + D_x^3)(tau . tau)` for
    `tau = aden + aden*e1 + aden*e2 + anum*e1*e2` with `w1 = -k1^3`, `w2 = -k2^3`. -/
def hirota2TermK (k1 k2 : Int) (i : Fin 4) : Int :=
  match i.val with
  | 0 => 0
  | 1 => k1
  | 2 => k2
  | _ => k1 + k2

def hirota2TermW (k1 k2 : Int) (i : Fin 4) : Int :=
  match i.val with
  | 0 => 0
  | 1 => -(k1 * k1 * k1)
  | 2 => -(k2 * k2 * k2)
  | _ => -(k1 * k1 * k1) - k2 * k2 * k2

def hirota2TermC (anum aden : Int) (i : Fin 4) : Int :=
  match i.val with
  | 3 => anum
  | _ => aden

def hirota2TermA (i : Fin 4) : Nat :=
  match i.val with
  | 1 => 1
  | 3 => 1
  | _ => 0

def hirota2TermB (i : Fin 4) : Nat :=
  match i.val with
  | 2 => 1
  | 3 => 1
  | _ => 0

def hirota2Coeff (k1 k2 anum aden : Int) (pa pb : Nat) : Int :=
  finSum 4 (fun i =>
    finSum 4 (fun j =>
      if hirota2TermA i + hirota2TermA j = pa ∧ hirota2TermB i + hirota2TermB j = pb then
        hirota2TermC anum aden i * hirota2TermC anum aden j *
        hirotaP (hirota2TermK k1 k2 i - hirota2TermK k1 k2 j)
                (hirota2TermW k1 k2 i - hirota2TermW k1 k2 j)
      else 0))

theorem hirota_2sol_mono_00 (k1 k2 anum aden : Int) :
    hirota2Coeff k1 k2 anum aden 0 0 = 0 := by
  simp only [hirota2Coeff, finSum_4, hirota2TermA, hirota2TermB, hirota2TermC,
             hirota2TermK, hirota2TermW, hirotaP]
  grind

theorem hirota_2sol_mono_10 (k1 k2 anum aden : Int) :
    hirota2Coeff k1 k2 anum aden 1 0 = 0 := by
  simp only [hirota2Coeff, finSum_4, hirota2TermA, hirota2TermB, hirota2TermC,
             hirota2TermK, hirota2TermW, hirotaP]
  grind

theorem hirota_2sol_mono_01 (k1 k2 anum aden : Int) :
    hirota2Coeff k1 k2 anum aden 0 1 = 0 := by
  simp only [hirota2Coeff, finSum_4, hirota2TermA, hirota2TermB, hirota2TermC,
             hirota2TermK, hirota2TermW, hirotaP]
  grind

theorem hirota_2sol_mono_20 (k1 k2 anum aden : Int) :
    hirota2Coeff k1 k2 anum aden 2 0 = 0 := by
  simp only [hirota2Coeff, finSum_4, hirota2TermA, hirota2TermB, hirota2TermC,
             hirota2TermK, hirota2TermW, hirotaP]
  grind

theorem hirota_2sol_mono_02 (k1 k2 anum aden : Int) :
    hirota2Coeff k1 k2 anum aden 0 2 = 0 := by
  simp only [hirota2Coeff, finSum_4, hirota2TermA, hirota2TermB, hirota2TermC,
             hirota2TermK, hirota2TermW, hirotaP]
  grind

theorem hirota_2sol_mono_21 (k1 k2 anum aden : Int) :
    hirota2Coeff k1 k2 anum aden 2 1 = 0 := by
  simp only [hirota2Coeff, finSum_4, hirota2TermA, hirota2TermB, hirota2TermC,
             hirota2TermK, hirota2TermW, hirotaP]
  grind

theorem hirota_2sol_mono_12 (k1 k2 anum aden : Int) :
    hirota2Coeff k1 k2 anum aden 1 2 = 0 := by
  simp only [hirota2Coeff, finSum_4, hirota2TermA, hirota2TermB, hirota2TermC,
             hirota2TermK, hirota2TermW, hirotaP]
  grind

theorem hirota_2sol_mono_22 (k1 k2 anum aden : Int) :
    hirota2Coeff k1 k2 anum aden 2 2 = 0 := by
  simp only [hirota2Coeff, finSum_4, hirota2TermA, hirota2TermB, hirota2TermC,
             hirota2TermK, hirota2TermW, hirotaP]
  grind

/-- Exact closed form for the `(1, 1)` two-soliton interaction monomial `e1 * e2`. -/
theorem hirota_2sol_mono_11_formula (k1 k2 anum aden : Int) :
    hirota2Coeff k1 k2 anum aden 1 1 =
    6 * k1 * k2 * aden * (anum * (k1 + k2) * (k1 + k2) - aden * (k1 - k2) * (k1 - k2)) := by
  simp only [hirota2Coeff, finSum_4, hirota2TermA, hirota2TermB, hirota2TermC,
             hirota2TermK, hirota2TermW, hirotaP]
  grind

/-- Universal 2-soliton interaction monomial `(1, 1)` vanishes for `A_12 = ((k1-k2)/(k1+k2))^2`. -/
theorem hirota_2sol_mono_11 (k1 k2 : Int) :
    hirota2Coeff k1 k2 ((k1 - k2) * (k1 - k2)) ((k1 + k2) * (k1 + k2)) 1 1 = 0 := by
  rw [hirota_2sol_mono_11_formula]
  grind

/-- UNIVERSAL HIROTA BILINEAR 2-SOLITON KdV THEOREM:
    For ALL integer wavenumbers `k1, k2`, with `A_12 = ((k1-k2)/(k1+k2))^2`,
    EVERY ONE of the 9 monomials `e1^a e2^b` (`a, b in {0, 1, 2}`) vanishes identically! -/
theorem hirota_2soliton_all_nine_zero (k1 k2 : Int) :
    let anum := (k1 - k2) * (k1 - k2)
    let aden := (k1 + k2) * (k1 + k2)
    hirota2Coeff k1 k2 anum aden 0 0 = 0 ∧
    hirota2Coeff k1 k2 anum aden 1 0 = 0 ∧
    hirota2Coeff k1 k2 anum aden 0 1 = 0 ∧
    hirota2Coeff k1 k2 anum aden 2 0 = 0 ∧
    hirota2Coeff k1 k2 anum aden 0 2 = 0 ∧
    hirota2Coeff k1 k2 anum aden 1 1 = 0 ∧
    hirota2Coeff k1 k2 anum aden 2 1 = 0 ∧
    hirota2Coeff k1 k2 anum aden 1 2 = 0 ∧
    hirota2Coeff k1 k2 anum aden 2 2 = 0 := by
  refine ⟨hirota_2sol_mono_00 _ _ _ _,
          hirota_2sol_mono_10 _ _ _ _,
          hirota_2sol_mono_01 _ _ _ _,
          hirota_2sol_mono_20 _ _ _ _,
          hirota_2sol_mono_02 _ _ _ _,
          hirota_2sol_mono_11 _ _,
          hirota_2sol_mono_21 _ _ _ _,
          hirota_2sol_mono_12 _ _ _ _,
          hirota_2sol_mono_22 _ _ _ _⟩

/-- Uniqueness of the Hirota 2-soliton phase-shift factor `A_12 = ((k1-k2)/(k1+k2))^2`. -/
theorem hirota_2soliton_A12_unique (k1 k2 anum aden : Int)
    (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) (hden : aden ≠ 0) :
    hirota2Coeff k1 k2 anum aden 1 1 = 0 ↔
    anum * (k1 + k2) * (k1 + k2) = aden * (k1 - k2) * (k1 - k2) := by
  rw [hirota_2sol_mono_11_formula]
  constructor
  · intro h
    have hmul : 6 * k1 * k2 * aden ≠ 0 := by
      intro hz
      have h1 : 6 * k1 * k2 = 0 ∨ aden = 0 := Int.mul_eq_zero.mp hz
      cases h1 with
      | inr h0 => exact hden h0
      | inl h12 =>
        have h2 : 6 * k1 = 0 ∨ k2 = 0 := Int.mul_eq_zero.mp h12
        cases h2 with
        | inr h0 => exact hk2 h0
        | inl h6 =>
          have h3 : (6 : Int) = 0 ∨ k1 = 0 := Int.mul_eq_zero.mp h6
          cases h3 with
          | inl hc => omega
          | inr h0 => exact hk1 h0
    have hdiff : anum * (k1 + k2) * (k1 + k2) - aden * (k1 - k2) * (k1 - k2) = 0 := by
      cases Int.mul_eq_zero.mp h with
      | inl h0 => exact absurd h0 hmul
      | inr hr => exact hr
    omega
  · intro h
    have hdiff : anum * (k1 + k2) * (k1 + k2) - aden * (k1 - k2) * (k1 - k2) = 0 := by omega
    rw [hdiff, Int.mul_zero]

/-- Exact rational KdV tau-function `tau_2(x, t) = x^3 + 12 t` and its derivatives. -/
def ratTau (x t : Int) : Int := x * x * x + 12 * t
def ratTauX (x : Int) : Int := 3 * x * x
def ratTauXX (x : Int) : Int := 6 * x
def ratTauXXX : Int := 6
def ratTauT : Int := 12

/-- Universal Hirota bilinear KdV identity on the polynomial `tau_2(x, t) = x^3 + 12 t`. -/
theorem rat_kdv_hirota_bilinear (x t : Int) :
    2 * (ratTau x t * 0 - ratTauX x * ratTauT) +
    2 * (ratTau x t * 0 - 4 * ratTauX x * ratTauXXX + 3 * ratTauXX x * ratTauXX x) = 0 := by
  simp only [ratTau, ratTauX, ratTauXX, ratTauXXX, ratTauT]; grind

/-- Exact numerator of `u_minus(x, t) = -2 d_x^2 ln(x^3 + 12 t) = +6x(x^3 - 24t) / tau^2`. -/
def ratKdV_uNum (x t : Int) : Int := 6 * x * (x * x * x - 24 * t)
def ratKdV_utNum (x t : Int) : Int := -288 * x * (x * x * x - 6 * t)
def ratKdV_uxNum (x t : Int) : Int := -12 * x ^ 6 + 1008 * x ^ 3 * t - 1728 * t * t
def ratKdV_uxxNum (x t : Int) : Int := 36 * x ^ 8 - 6912 * x ^ 5 * t + 51840 * x ^ 2 * t * t
def ratKdV_uxxxNum (x t : Int) : Int :=
  (288 * x ^ 7 - 34560 * x ^ 4 * t + 103680 * x * t * t) * ratTau x t -
  12 * x * x * ratKdV_uxxNum x t

/-- Quotient-rule derivation check for `u_minus = -2 (tau*tau_xx - tau_x^2) / tau^2`. -/
theorem rat_kdv_log_second_deriv (x t : Int) :
    -2 * (ratTau x t * ratTauXX x - ratTauX x * ratTauX x) = ratKdV_uNum x t := by
  simp only [ratTau, ratTauX, ratTauXX, ratKdV_uNum]; grind

/-- Quotient-rule derivation check for `u_t = (N_t * tau - 2 * tau_t * N) / tau^3`. -/
theorem rat_kdv_ut_quotient (x t : Int) :
    (-144 * x) * ratTau x t - 2 * ratTauT * ratKdV_uNum x t = ratKdV_utNum x t := by
  simp only [ratTau, ratTauT, ratKdV_uNum, ratKdV_utNum]; grind

/-- Quotient-rule derivation check for `u_x = (N_x * tau - 2 * tau_x * N) / tau^3`. -/
theorem rat_kdv_ux_quotient (x t : Int) :
    (24 * x ^ 3 - 144 * t) * ratTau x t - 2 * ratTauX x * ratKdV_uNum x t = ratKdV_uxNum x t := by
  simp only [ratTau, ratTauX, ratKdV_uNum, ratKdV_uxNum]; grind

/-- Quotient-rule derivation check for `u_xx = (M_x * tau - 3 * tau_x * M) / tau^4`. -/
theorem rat_kdv_uxx_quotient (x t : Int) :
    (-72 * x ^ 5 + 3024 * x ^ 2 * t) * ratTau x t -
    3 * ratTauX x * ratKdV_uxNum x t = ratKdV_uxxNum x t := by
  simp only [ratTau, ratTauX, ratKdV_uxNum, ratKdV_uxxNum]; grind

/-- Exact cleared-denominator PDE residual `(u_t + sgn * 6 * u * u_x + u_xxx) * tau^5`. -/
def ratKdV_pdeRes (x t sgn : Int) : Int :=
  ratKdV_utNum x t * (ratTau x t * ratTau x t) +
  sgn * 6 * ratKdV_uNum x t * ratKdV_uxNum x t +
  ratKdV_uxxxNum x t

/-- UNIVERSAL RATIONAL KdV PDE THEOREM (minus sign convention):
    For ALL `(x, t)` with `x^3 + 12t != 0`, `u(x,t) = -2 d_x^2 ln(x^3 + 12t) = +6x(x^3 - 24t)/(x^3 + 12t)^2`
    satisfies `u_t - 6 u u_x + u_xxx = 0` IDENTICALLY! -/
theorem rat_kdv_pde_minus_universal (x t : Int) :
    ratKdV_pdeRes x t (-1) = 0 := by
  simp only [ratKdV_pdeRes, ratKdV_utNum, ratKdV_uNum, ratKdV_uxNum,
             ratKdV_uxxNum, ratKdV_uxxxNum, ratTau]
  grind

/-- UNIVERSAL RATIONAL KdV PDE THEOREM (plus sign convention):
    For ALL `(x, t)` with `x^3 + 12t != 0`, `u_+(x,t) = +2 d_x^2 ln(x^3 + 12t) = -6x(x^3 - 24t)/(x^3 + 12t)^2`
    satisfies `u_t + 6 u u_x + u_xxx = 0` IDENTICALLY! -/
theorem rat_kdv_pde_plus_universal (x t : Int) :
    (-ratKdV_utNum x t) * (ratTau x t * ratTau x t) +
    6 * (-ratKdV_uNum x t) * (-ratKdV_uxNum x t) +
    (-ratKdV_uxxxNum x t) = 0 := by
  have h := rat_kdv_pde_minus_universal x t
  simp only [ratKdV_pdeRes] at h
  grind

/-- Universal KdV scaling symmetry `u(s*x, s^3*t) = u(x, t) / s^2` (cleared denominators). -/
theorem rat_kdv_scaling_symmetry (s x t : Int) :
    ratKdV_uNum (s * x) (s * s * s * t) = s ^ 4 * ratKdV_uNum x t ∧
    ratTau (s * x) (s * s * s * t) = s ^ 3 * ratTau x t := by
  simp only [ratKdV_uNum, ratTau]
  constructor <;> grind


/-! =========================================================================
    SECTION 4: Universal Rational XXX Yang-Baxter Equation (8x8),
               Unitarity & 3-Site Closed XXX Transfer Matrix Commutativity
    ========================================================================= -/

/-- 2-qubit permutation swap matrix `P_4` on `C^2 x C^2`. -/
def P4 : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 2 => 1
  | 2, 1 => 1
  | 3, 3 => 1
  | _, _ => 0

/-- Rational XXX Yang-Baxter R-matrix `R(u) = u * I_4 + P_4`. -/
def R4 (u : Int) : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => u + 1
  | 1, 1 => u
  | 1, 2 => 1
  | 2, 1 => 1
  | 2, 2 => u
  | 3, 3 => u + 1
  | _, _ => 0

theorem R4_eq_uI_plus_P4 (u : Int) : R4 u = matAdd (matScale u matId) P4 := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
    simp [R4, P4, matAdd, matScale, matId]

theorem P4_involutive : matMul P4 P4 = matId := by
  funext i j
  revert i j
  decide

theorem P4_symm : matTrans P4 = P4 := by
  funext i j
  revert i j
  decide

theorem P4_trace : matTr P4 = 2 := by
  decide

theorem R4_symm (u : Int) : matTrans (R4 u) = R4 u := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl

theorem R4_at_zero : R4 0 = P4 := by
  rw [R4_eq_uI_plus_P4]
  funext i j
  simp [matAdd, matScale]

theorem R4_trace (u : Int) : matTr (R4 u) = 4 * u + 2 := by
  simp only [matTr, finSum_4, R4]; grind

/-- UNIVERSAL XXX R-MATRIX UNITARITY THEOREM: `R(u) R(-u) = (1 - u^2) I_4` for ALL `u : Int`. -/
theorem R4_unitarity_universal (u : Int) :
    matMul (R4 u) (R4 (-u)) = matScale (1 - u * u) matId := by
  rw [R4_eq_uI_plus_P4 u, R4_eq_uI_plus_P4 (-u)]
  rw [matMul_add_left, matMul_add_right, matMul_add_right]
  rw [matMul_scale_left, matMul_scale_right, matMul_id_left,
      matMul_scale_left, matMul_id_left, matMul_scale_right, matMul_id_right, P4_involutive]
  funext i j
  simp only [matAdd, matScale]
  grind

/-- 3-qubit embeddings of the 2-qubit swap operators `P12`, `P13`, `P23` on `C^2 x C^2 x C^2`. -/
def P12 : Mat 8 := fun i j =>
  let b1 := i.val / 4; let b2 := (i.val / 2) % 2; let b3 := i.val % 2
  let j_swap := b2 * 4 + b1 * 2 + b3
  if j.val = j_swap then 1 else 0

def P13 : Mat 8 := fun i j =>
  let b1 := i.val / 4; let b2 := (i.val / 2) % 2; let b3 := i.val % 2
  let j_swap := b3 * 4 + b2 * 2 + b1
  if j.val = j_swap then 1 else 0

def P23 : Mat 8 := fun i j =>
  let b1 := i.val / 4; let b2 := (i.val / 2) % 2; let b3 := i.val % 2
  let j_swap := b1 * 4 + b3 * 2 + b2
  if j.val = j_swap then 1 else 0

/-- 8x8 embeddings `R12(u)`, `R13(u)`, `R23(u)` acting on `C^2 x C^2 x C^2`. -/
def R12 (u : Int) : Mat 8 := matAdd (matScale u matId) P12
def R13 (u : Int) : Mat 8 := matAdd (matScale u matId) P13
def R23 (u : Int) : Mat 8 := matAdd (matScale u matId) P23

/-- Helper: verify equality of two concrete `Mat 8` matrices via `decide` on all 64 pairs. -/
theorem mat8_eq_of_forall (A B : Mat 8) (h : ∀ i j : Fin 8, A i j = B i j) : A = B := by
  funext i j; exact h i j

theorem P12_involutive : matMul P12 P12 = matId := by
  apply mat8_eq_of_forall; decide

theorem P12_P13_eq_P13_P23 : matMul P12 P13 = matMul P13 P23 := by
  apply mat8_eq_of_forall; decide

theorem P13_P23_eq_P23_P12 : matMul P13 P23 = matMul P23 P12 := by
  apply mat8_eq_of_forall; decide

theorem P12_P23_eq_P23_P13 : matMul P12 P23 = matMul P23 P13 := by
  apply mat8_eq_of_forall; decide

theorem P23_P13_eq_P13_P12 : matMul P23 P13 = matMul P13 P12 := by
  apply mat8_eq_of_forall; decide

theorem P12_P13_P23_eq_P23_P13_P12 :
    matMul (matMul P12 P13) P23 = matMul (matMul P23 P13) P12 := by
  apply mat8_eq_of_forall; decide

/-- UNIVERSAL RATIONAL XXX YANG-BAXTER THEOREM (8x8):
    For ALL spectral parameters `u, v : Int`,
    `R12(u - v) R13(u) R23(v) = R23(v) R13(u) R12(u - v)` holds on ALL 64 entries! -/
theorem xxx_yang_baxter_universal (u v : Int) :
    matMul (matMul (R12 (u - v)) (R13 u)) (R23 v) =
    matMul (matMul (R23 v) (R13 u)) (R12 (u - v)) := by
  simp only [R12, R13, R23]
  simp only [matMul_add_left, matMul_add_right, matMul_scale_left, matMul_scale_right,
             matMul_id_left, matMul_id_right]
  rw [P12_P13_P23_eq_P23_P13_P12,
      P12_P13_eq_P13_P23, P13_P23_eq_P23_P12,
      P12_P23_eq_P23_P13, P23_P13_eq_P13_P12]
  funext i j
  simp only [matAdd, matScale]
  grind

/-- Braid-form rational XXX Yang-Baxter operators `Rcheck_12(u) = P12 * R12(u) = u P12 + I`
    and `Rcheck_23(u) = P23 * R23(u) = u P23 + I`. -/
def Rchk12 (u : Int) : Mat 8 := matAdd (matScale u P12) matId
def Rchk23 (u : Int) : Mat 8 := matAdd (matScale u P23) matId

theorem P12_P23_P12_braid :
    matMul (matMul P12 P23) P12 = matMul (matMul P23 P12) P23 := by
  apply mat8_eq_of_forall; decide

theorem P23_involutive : matMul P23 P23 = matId := by
  apply mat8_eq_of_forall; decide

theorem P13_involutive : matMul P13 P13 = matId := by
  apply mat8_eq_of_forall; decide

/-- UNIVERSAL BRAID-FORM XXX YANG-BAXTER THEOREM:
    `Rchk12(u - v) Rchk23(u) Rchk12(v) = Rchk23(v) Rchk12(u) Rchk23(u - v)` for ALL `u, v : Int`! -/
theorem xxx_ybe_braid_universal (u v : Int) :
    matMul (matMul (Rchk12 (u - v)) (Rchk23 u)) (Rchk12 v) =
    matMul (matMul (Rchk23 v) (Rchk12 u)) (Rchk23 (u - v)) := by
  simp only [Rchk12, Rchk23]
  simp only [matMul_add_left, matMul_add_right, matMul_scale_left, matMul_scale_right,
             matMul_id_left, matMul_id_right]
  rw [P12_involutive, P23_involutive, P12_P23_P12_braid]
  funext i j
  simp only [matAdd, matScale]
  grind

/-- Local 2x2 auxiliary matrix step for the closed XXX spin chain transfer matrix. -/
structure Aux2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq, Repr

def aux2Mul (X Y : Aux2) : Aux2 :=
  ⟨X.a00 * Y.a00 + X.a01 * Y.a10, X.a00 * Y.a01 + X.a01 * Y.a11,
   X.a10 * Y.a00 + X.a11 * Y.a10, X.a10 * Y.a01 + X.a11 * Y.a11⟩

def aux2Loc (u : Int) (ab bb : Nat) : Aux2 :=
  match ab, bb with
  | 0, 0 => ⟨u + 1, 0, 0, u⟩
  | 0, 1 => ⟨0, 0, 1, 0⟩
  | 1, 0 => ⟨0, 1, 0, 0⟩
  | _, _ => ⟨u, 0, 0, u + 1⟩

/-- Exact 3-site closed XXX spin chain transfer matrix `T_3(u) = Tr_a (R_{a,3}(u) R_{a,2}(u) R_{a,1}(u))`. -/
def xxxT3 (u : Int) : Mat 8 := fun i j =>
  let a2 := i.val / 4; let a1 := (i.val / 2) % 2; let a0 := i.val % 2
  let b2 := j.val / 4; let b1 := (j.val / 2) % 2; let b0 := j.val % 2
  let M := aux2Mul (aux2Mul (aux2Loc u a2 b2) (aux2Loc u a1 b1)) (aux2Loc u a0 b0)
  M.a00 + M.a11

/-- Basis polynomial decomposition of `T_3(u) = (2 u^3 + 3 u^2 + 3 u) I + ...` via constant 8x8 operators:
    `T_3(u) = u^3 * C3 + u^2 * C2 + u * C1 + C0`!
    This gives an INSTANT, O(1)-time universal proof of `[T_3(u), T_3(v)] = 0` for ALL `u, v : Int`! -/
def T3_C0 : Mat 8 := xxxT3 0
def T3_C1 : Mat 8 := fun i j =>
  let f0 := xxxT3 0 i j
  let f1 := xxxT3 1 i j
  let fm1 := xxxT3 (-1) i j
  let f2 := xxxT3 2 i j
  -- Exact polynomial interpolation for degree 3:
  -- c3 = (f2 - 3*f1 + 3*f0 - (-?)) -> better: use f(-1), f(0), f(1), f(2)!
  -- f(u) = c0 + c1*u + c2*u^2 + c3*u^3
  -- c0 = f0
  -- c2 = (f1 + fm1 - 2*f0) / 2
  -- c3 = (f2 - 2*f1 + 2*fm1 - f0? No: f2 - 3*f1 + 3*f0 - fm1? Check:
  --   f2 = c0 + 2 c1 + 4 c2 + 8 c3
  --   f1 = c0 + c1 + c2 + c3
  --   f0 = c0
  --   fm1 = c0 - c1 + c2 - c3
  --   f2 - 3*f1 + 3*f0 - fm1 = 6*c3!
  --   c1 = (f1 - fm1)/2 - c3
  let c3 := (f2 - 3 * f1 + 3 * f0 - fm1) / 6
  (f1 - fm1) / 2 - c3

def T3_C2 : Mat 8 := fun i j =>
  (xxxT3 1 i j + xxxT3 (-1) i j - 2 * xxxT3 0 i j) / 2

def T3_C3 : Mat 8 := fun i j =>
  (xxxT3 2 i j - 3 * xxxT3 1 i j + 3 * xxxT3 0 i j - xxxT3 (-1) i j) / 6

/-- Exact degree-3 polynomial decomposition of `xxxT3 u` for ALL `u : Int`. -/
theorem xxxT3_poly_decomp (u : Int) :
    xxxT3 u = matAdd (matAdd (matScale (u * u * u) T3_C3) (matScale (u * u) T3_C2))
                     (matAdd (matScale u T3_C1) T3_C0) := by
  funext i j
  cases i with | mk iv hi => cases j with | mk jv hj =>
  match iv, jv with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6 | 5, 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 | 6, 7
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 7 =>
    simp only [xxxT3, T3_C0, T3_C1, T3_C2, T3_C3, aux2Mul, aux2Loc, matAdd, matScale]
    grind

theorem T3_C3_eq_2I : T3_C3 = matScale 2 matId := by
  apply mat8_eq_of_forall; decide

theorem T3_C0_C1_comm : matMul T3_C0 T3_C1 = matMul T3_C1 T3_C0 := by
  apply mat8_eq_of_forall; decide

theorem T3_C0_C2_comm : matMul T3_C0 T3_C2 = matMul T3_C2 T3_C0 := by
  apply mat8_eq_of_forall; decide

theorem T3_C1_C2_comm : matMul T3_C1 T3_C2 = matMul T3_C2 T3_C1 := by
  apply mat8_eq_of_forall; decide

/-- The `u = 0` transfer matrix `T_3(0)` is the cyclic 3-site lattice shift with `T_3(0)^3 = I_8`. -/
theorem xxxT3_at_zero_cubed : matPow (xxxT3 0) 3 = matId := by
  apply mat8_eq_of_forall; decide

/-- The logarithmic derivative coefficient `T_3'(0)` (yielding the XXX Heisenberg Hamiltonian) commutes with the shift `T_3(0)`. -/
theorem xxxT3_shift_comm_hamiltonian : matComm T3_C0 T3_C1 = matZero := by
  apply mat8_eq_of_forall; decide

/-- UNIVERSAL 3-SITE CLOSED XXX TRANSFER MATRIX COMMUTATIVITY THEOREM:
    For ALL spectral parameters `u, v : Int`, `T_3(u) T_3(v) = T_3(v) T_3(u)` on ALL 64 entries! -/
theorem xxxT3_commute_universal (u v : Int) :
    matMul (xxxT3 u) (xxxT3 v) = matMul (xxxT3 v) (xxxT3 u) := by
  rw [xxxT3_poly_decomp u, xxxT3_poly_decomp v, T3_C3_eq_2I]
  simp only [matMul_add_left, matMul_add_right, matMul_scale_left, matMul_scale_right,
             matMul_id_left, matMul_id_right]
  rw [T3_C0_C1_comm, T3_C0_C2_comm, T3_C1_C2_comm]
  funext i j
  simp only [matAdd, matScale]
  grind

theorem xxxT3_comm_zero_universal (u v : Int) :
    matComm (xxxT3 u) (xxxT3 v) = matZero := by
  funext i j
  simp only [matComm, matSub, matZero]
  rw [xxxT3_commute_universal u v]
  omega

theorem xxxT3_trace_universal (u : Int) :
    matTr (xxxT3 u) = 16 * u * u * u + 24 * u * u + 12 * u + 2 := by
  rw [xxxT3_poly_decomp u]
  simp only [matTr_add, matTr_scale]
  have h3 : matTr T3_C3 = 16 := by decide
  have h2 : matTr T3_C2 = 24 := by decide
  have h1 : matTr T3_C1 = 12 := by decide
  have h0 : matTr T3_C0 = 2 := by decide
  rw [h3, h2, h1, h0]
  grind


/-! =========================================================================
    SECTION 5: 18 Formal Broken-Model Negative Controls (neg_ctrl_*)
    ========================================================================= -/

/-- Sample non-trivial 3-site Toda state `b = [1, -2, 3], a = [2, 1]`. -/
def sampleToda3 : Toda3 := ⟨1, -2, 3, 2, 1⟩

def badSymB3 (s : Toda3) : Mat 3
  | ⟨0, _⟩, ⟨1, _⟩ => s.a0
  | ⟨1, _⟩, ⟨0, _⟩ => s.a0
  | ⟨1, _⟩, ⟨2, _⟩ => s.a1
  | ⟨2, _⟩, ⟨1, _⟩ => s.a1
  | _, _ => 0

def badAsymB3 (s : Toda3) : Mat 3
  | ⟨0, _⟩, ⟨1, _⟩ => s.a0
  | ⟨1, _⟩, ⟨2, _⟩ => s.a1
  | ⟨2, _⟩, ⟨1, _⟩ => -s.a1
  | _, _ => 0

def e00_3 : Mat 3
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | _, _ => 0

theorem neg_ctrl_01_nonskew_B_breaks_toda3_flaschka :
    matComm (badSymB3 sampleToda3) (toda3L sampleToda3) 0 0 ≠ toda3Db0 sampleToda3 := by
  decide

theorem neg_ctrl_02_nonisospectral_pert_breaks_trace2 :
    matTr (matMul (toda3L sampleToda3)
      (matAdd (matComm (toda3B sampleToda3) (toda3L sampleToda3)) e00_3)) ≠ 0 := by
  decide

theorem neg_ctrl_03_asymmetric_B_breaks_tridiagonality :
    matComm (badAsymB3 sampleToda3) (toda3L sampleToda3) 2 0 ≠ 0 := by
  decide

theorem neg_ctrl_04_negated_B_breaks_toda3_diag :
    matComm (matNeg (toda3B sampleToda3)) (toda3L sampleToda3) 0 0 ≠ toda3Db0 sampleToda3 := by
  decide

theorem neg_ctrl_05_noncommuting_matrices_exist :
    ∃ A B : Mat 3, matMul A B ≠ matMul B A := by
  refine ⟨toda3L sampleToda3, toda3B sampleToda3, ?_⟩
  intro h
  have h00 : matMul (toda3L sampleToda3) (toda3B sampleToda3) 0 0 =
             matMul (toda3B sampleToda3) (toda3L sampleToda3) 0 0 :=
    congrFun (congrFun h 0) 0
  revert h00
  decide

theorem neg_ctrl_06_broken_lr_shift_breaks_trace2 :
    let U := bidiagU3 7 8 9 1 1
    let L := bidiagL3 1 1
    matTr (matPow (matAdd (matMul U L) matId) 2) ≠ matTr (matPow (matMul L U) 2) := by
  decide

theorem neg_ctrl_07_wrong_toda3_hamiltonian_weights_not_conserved :
    sampleToda3.b0 * toda3Db0 sampleToda3 + sampleToda3.b1 * toda3Db1 sampleToda3 +
    sampleToda3.b2 * toda3Db2 sampleToda3 +
    sampleToda3.a0 * toda3Da0 sampleToda3 + sampleToda3.a1 * toda3Da1 sampleToda3 ≠ 0 := by
  decide

theorem neg_ctrl_08_wrong_hirota_1sol_dispersion_nonzero :
    hirotaP 2 (2 * 2 * 2) ≠ 0 := by
  decide

theorem neg_ctrl_09_wrong_hirota_2sol_A12_one_nonzero :
    hirota2Coeff 1 2 1 1 1 1 ≠ 0 := by
  decide

theorem neg_ctrl_10_wrong_hirota_2sol_unsquared_A12_nonzero :
    hirota2Coeff 1 3 (-2) 4 1 1 ≠ 0 := by
  decide

theorem neg_ctrl_11_wrong_sign_rat_kdv_pde_nonzero :
    ratKdV_pdeRes 2 1 1 ≠ 0 := by
  decide

theorem neg_ctrl_12_wrong_tau_coeff_breaks_rat_kdv_hirota :
    2 * (-(ratTauX 2 * 6)) +
    2 * (-4 * ratTauX 2 * ratTauXXX + 3 * ratTauXX 2 * ratTauXX 2) ≠ 0 := by
  decide

def R4Bad (u : Int) : Mat 4 := matAdd (matScale u matId) (matScale 2 P4)

theorem neg_ctrl_13_perturbed_R4_breaks_unitarity :
    matMul (R4Bad 2) (R4Bad (-2)) ≠ matScale (1 - 2 * 2) matId := by
  intro h
  have h00 : matMul (R4Bad 2) (R4Bad (-2)) 0 0 =
             matScale (1 - 2 * 2) (matId (n := 4)) 0 0 :=
    congrFun (congrFun h 0) 0
  revert h00
  decide

def pert12_00 : Mat 8 := fun i j => if (i.val = 0 ∨ i.val = 1) ∧ i = j then 1 else 0
def pert13_00 : Mat 8 := fun i j => if (i.val = 0 ∨ i.val = 2) ∧ i = j then 1 else 0
def pert23_00 : Mat 8 := fun i j => if (i.val = 0 ∨ i.val = 4) ∧ i = j then 1 else 0

theorem neg_ctrl_14_perturbed_R_breaks_ybe_8x8 :
    matMul (matMul (matAdd (R12 1) pert12_00) (matAdd (R13 3) pert13_00)) (matAdd (R23 2) pert23_00) ≠
    matMul (matMul (matAdd (R23 2) pert23_00) (matAdd (R13 3) pert13_00)) (matAdd (R12 1) pert12_00) := by
  intro h
  have h12 : matMul (matMul (matAdd (R12 1) pert12_00) (matAdd (R13 3) pert13_00)) (matAdd (R23 2) pert23_00) 1 2 =
             matMul (matMul (matAdd (R23 2) pert23_00) (matAdd (R13 3) pert13_00)) (matAdd (R12 1) pert12_00) 1 2 :=
    congrFun (congrFun h 1) 2
  revert h12
  decide

theorem neg_ctrl_15_wrong_spectral_arg_u_plus_v_breaks_ybe :
    matMul (matMul (R12 5) (R13 3)) (R23 2) ≠ matMul (matMul (R23 2) (R13 3)) (R12 5) := by
  intro h
  have h12 : matMul (matMul (R12 5) (R13 3)) (R23 2) 1 2 =
             matMul (matMul (R23 2) (R13 3)) (R12 5) 1 2 :=
    congrFun (congrFun h 1) 2
  revert h12
  decide

def pertE01_8 : Mat 8
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | _, _ => 0

theorem neg_ctrl_16_perturbed_T3_breaks_commutativity :
    matMul (matAdd (xxxT3 1) pertE01_8) (xxxT3 4) ≠
    matMul (xxxT3 4) (matAdd (xxxT3 1) pertE01_8) := by
  intro h
  have h01 : matMul (matAdd (xxxT3 1) pertE01_8) (xxxT3 4) 0 1 =
             matMul (xxxT3 4) (matAdd (xxxT3 1) pertE01_8) 0 1 :=
    congrFun (congrFun h 0) 1
  revert h01
  decide

theorem neg_ctrl_17_wrong_toda4_asymmetric_B_breaks_tridiag :
    let s : Toda4 := ⟨1, -1, 2, -2, 1, 2, 1⟩
    let Bbad : Mat 4 := fun i j => if i = 1 ∧ j = 0 then 0 else toda4B s i j
    matComm Bbad (toda4L s) 2 0 ≠ 0 := by
  decide

theorem neg_ctrl_18_wrong_toda3_cubic_pert_breaks_conservation :
    matTr (matMul (matPow (toda3L sampleToda3) 2)
      (matAdd (matComm (toda3B sampleToda3) (toda3L sampleToda3)) e00_3)) ≠ 0 := by
  decide

end IntegrableTodaLaxSoliton
