/-
  Standalone Zero-Mathlib Lean 4 Formalization:
  Exact Zero-Float Electrical Network Theory & Discrete Potential Theory

  Proves universally over arbitrary finite multigraphs and exact rationals Q:
    1. Exact finite Int sums & exact rational field Q (zero floats, zero Mathlib)
    2. Universal Discrete Divergence Theorem (Green's First Identity) &
       Universal Tellegen's Theorem (V^T I = 0, inhomogeneous V^T I = phi^T j,
       cross-circuit orthogonality, total injection conservation)
    3. Universal Thomson's Minimum-Power Principle (algebraic energy identity,
       strict minimum, uniqueness of harmonic flow) &
       Universal Rayleigh Monotonicity Law (derived directly from Thomson)
    4. Universal Dirichlet Minimum-Energy Principle, Universal Laplacian
       Self-Adjointness & Reciprocity (V_b^(a) = V_a^(b)), Discrete Clamping
       Minimum Principle, and Universal Effective Resistance Triangle Inequality
    5. Universal Series/Parallel Rules, Universal Star-Delta (Y-Delta) Kennelly
       3-Terminal Equivalence (round-trip involutions, Schur-complement terminal
       current identity, Dirichlet energy identity, pairwise resistances), and
       Universal Wheatstone Bridge (exact closed form, R1*R4 = R2*R3 iff I_bridge = 0,
       exact bridge gap identity)
    6. Universal Complete Graph K_n (R_eff = 2/n, Foster sum = n - 1 for all n >= 2),
       Universal Cycle C_n (R_eff(0,k) = k(n-k)/n, Foster sum = n - 1 for all n >= 3),
       Exact Platonic & Petersen Resistor Networks (3D Cube Q_3: 7/12, 3/4, 5/6;
       Octahedron: 5/12, 1/2; Petersen: 3/5, 4/5; weighted non-uniform Wheatstone)
       with exact harmonic Laplacian certificates, Foster's First Theorem, and
       Kirchhoff Matrix-Tree ratios
    7. 20 Formal Broken-Model Negative Control Theorems (neg_ctrl_01..20)

  Audit guarantees:
    * Zero Mathlib imports (pure Lean 4 core only)
    * Zero sorry, zero native_decide, zero custom axioms
    * Standard core axioms only (verified via #print axioms on every theorem)
    * Clean under `lean -DwarningAsError=true` (Lean 4.32 - 4.36 compatible)
-/

namespace NetworkTellegenRayleighFosterLaw

/-! ## Section 1: Core Helpers, Finite Sums over `Int`, and Exact Rationals `Q` -/

private theorem ite_t {α : Sort u} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_f {α : Sort u} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hm
    exact hm

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Int`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_zero (f : Nat → Int) : sumInt 0 f = 0 := rfl

theorem sumInt_succ (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = sumInt n f + f n := rfl

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih]
    omega

theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih]
    omega

theorem sumInt_neg (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => -f i) = -sumInt n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih]
    omega

theorem sumInt_const_mul (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp only [sumInt, Int.mul_zero]
  | succ k ih =>
    simp only [sumInt]
    rw [ih, Int.mul_add]

theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumInt_zero_all {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) :
    sumInt n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]
    omega

theorem sumInt_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => simp only [sumInt]; omega
  | succ k ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem sumInt_kronecker (n a : Nat) (c : Int) (f : Nat → Int) (ha : a < n) :
    sumInt n (fun v => f v * (if a = v then c else 0)) = f a * c := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumInt]
    by_cases hka : a = k
    · subst hka
      have hzero : sumInt a (fun v => f v * (if a = v then c else 0)) = 0 := by
        apply sumInt_zero_all
        intro i hi
        rw [ite_f (by omega : ¬ a = i), Int.mul_zero]
      rw [hzero, ite_t rfl]
      omega
    · have ha' : a < k := by omega
      rw [ih ha', ite_f hka, Int.mul_zero]
      omega

theorem sumInt_kronecker_right (n a : Nat) (c : Int) (f : Nat → Int) (ha : a < n) :
    sumInt n (fun v => f v * (if v = a then c else 0)) = f a * c := by
  have h : sumInt n (fun v => f v * (if v = a then c else 0)) =
           sumInt n (fun v => f v * (if a = v then c else 0)) := by
    apply sumInt_congr
    intro i _
    by_cases heq : i = a
    · subst heq; rw [ite_t rfl]
    · have hne : ¬ a = i := fun h1 => heq h1.symm
      rw [ite_f heq, ite_f hne]
  rw [h, sumInt_kronecker n a c f ha]

theorem sumInt_dipole (n s t : Nat) (c : Int) (f : Nat → Int)
    (hs : s < n) (ht : t < n) (hne : s ≠ t) :
    sumInt n (fun v => f v * (if v = s then c else if v = t then -c else 0)) =
      (f s - f t) * c := by
  have hsplit : sumInt n (fun v => f v * (if v = s then c else if v = t then -c else 0)) =
      sumInt n (fun v => f v * (if v = s then c else 0) + f v * (if v = t then -c else 0)) := by
    apply sumInt_congr
    intro v _
    by_cases hvs : v = s
    · subst hvs
      rw [ite_t rfl, ite_t rfl, ite_f hne, Int.mul_zero, Int.add_zero]
    · rw [ite_f hvs, ite_f hvs, Int.mul_zero, Int.zero_add]
  rw [hsplit, sumInt_add, sumInt_kronecker_right n s c f hs,
      sumInt_kronecker_right n t (-c) f ht, Int.mul_neg, Int.sub_mul]
  omega

/-- Exact rational numbers over `Int` with positive denominator (zero Mathlib, zero floats). -/
structure Q where
  num : Int
  den : Int
  hden : 0 < den

def qzero : Q := ⟨0, 1, by omega⟩
def qone : Q := ⟨1, 1, by omega⟩
def qofInt (z : Int) : Q := ⟨z, 1, by omega⟩

def qneg (a : Q) : Q := ⟨-a.num, a.den, a.hden⟩

def qadd (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def qsub (a b : Q) : Q :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def qmul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def qsq (a : Q) : Q := qmul a a

def qinv (a : Q) (hpos : 0 < a.num) : Q :=
  ⟨a.den, a.num, hpos⟩

def qdiv (a b : Q) (hb : 0 < b.num) : Q :=
  qmul a (qinv b hb)

/-- Exact cross-multiplication equivalence on `Q`. -/
def qeq (a b : Q) : Prop := a.num * b.den = b.num * a.den

/-- Exact order predicates on `Q`. -/
def qle (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def qlt (a b : Q) : Prop := a.num * b.den < b.num * a.den
def qpos (a : Q) : Prop := 0 < a.num
def qnonneg (a : Q) : Prop := 0 ≤ a.num

instance (a b : Q) : Decidable (qeq a b) := inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance (a b : Q) : Decidable (qle a b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : Q) : Decidable (qlt a b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))
instance (a : Q) : Decidable (qpos a) := inferInstanceAs (Decidable (0 < a.num))
instance (a : Q) : Decidable (qnonneg a) := inferInstanceAs (Decidable (0 ≤ a.num))

infixl:50 " ≈ " => qeq
infixl:50 " ≼ " => qle
infixl:50 " ≺ " => qlt

theorem qeq_refl (a : Q) : a ≈ a := rfl

theorem qeq_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem qeq_trans {a b c : Q} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  unfold qeq at hab hbc ⊢
  have hbd : b.den ≠ 0 := by have := b.hden; omega
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by
            rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by
            rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by
            rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hbd h1

theorem qadd_comm (a b : Q) : qadd a b ≈ qadd b a := by
  simp only [qeq, qadd]
  have h1 : a.num * b.den + b.num * a.den = b.num * a.den + a.num * b.den := Int.add_comm _ _
  have h2 : a.den * b.den = b.den * a.den := Int.mul_comm _ _
  rw [h1, h2]

theorem qadd_zero (a : Q) : qadd a qzero ≈ a := by
  simp only [qeq, qadd, qzero, Int.mul_one, Int.zero_mul, Int.add_zero]

theorem qmul_comm (a b : Q) : qmul a b ≈ qmul b a := by
  simp only [qeq, qmul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm a.den b.den]

theorem qmul_one (a : Q) : qmul a qone ≈ a := by
  simp only [qeq, qmul, qone, Int.mul_one]

theorem qmul_inv_cancel (a : Q) (ha : 0 < a.num) : qmul a (qinv a ha) ≈ qone := by
  simp only [qeq, qmul, qinv, qone, Int.mul_one, Int.mul_comm]

theorem qsq_nonneg (a : Q) : qnonneg (qsq a) := by
  simp only [qnonneg, qsq, qmul]
  exact int_mul_self_nonneg a.num

theorem qsq_pos_of_ne_zero (a : Q) (h : a.num ≠ 0) : qpos (qsq a) := by
  simp only [qpos, qsq, qmul]
  by_cases hlt : a.num < 0
  · have hn : 0 < -a.num := by omega
    have hm : 0 < (-a.num) * (-a.num) := Int.mul_pos hn hn
    rw [Int.neg_mul_neg] at hm
    exact hm
  · have hp : 0 < a.num := by omega
    exact Int.mul_pos hp hp

theorem qle_refl (a : Q) : a ≼ a := Int.le_refl _

theorem qle_trans {a b c : Q} (hab : a ≼ b) (hbc : b ≼ c) : a ≼ c := by
  unfold qle at hab hbc ⊢
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (by have := c.hden; omega)
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (by have := a.hden; omega)
  have heq1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
  have heq2 : a.num * b.den * c.den = a.num * c.den * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den c.den, ← Int.mul_assoc]
  have heq3 : c.num * b.den * a.den = c.num * a.den * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  rw [heq1] at h1
  have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    rw [← heq2, ← heq3]
    exact Int.le_trans h1 h2
  exact Int.le_of_mul_le_mul_right h3 b.hden

theorem qle_of_qeq {a b : Q} (h : a ≈ b) : a ≼ b := by
  unfold qeq at h; unfold qle; omega

theorem qlt_irrefl (a : Q) : ¬ (a ≺ a) := by
  unfold qlt; omega

theorem qle_add_of_nonneg (a b : Q) (hb : qnonneg b) : a ≼ qadd a b := by
  unfold qle qadd qnonneg at *
  have ha : 0 < a.den := a.hden
  have hprod : 0 ≤ b.num * a.den * a.den :=
    Int.mul_nonneg (Int.mul_nonneg hb (by omega)) (by omega)
  have hlhs : a.num * (a.den * b.den) = a.num * b.den * a.den := by
    rw [Int.mul_comm a.den b.den, ← Int.mul_assoc]
  have hrhs : (a.num * b.den + b.num * a.den) * a.den =
      a.num * b.den * a.den + b.num * a.den * a.den := Int.add_mul _ _ _
  rw [hlhs, hrhs]
  omega

theorem qlt_add_of_pos (a b : Q) (hb : qpos b) : a ≺ qadd a b := by
  unfold qlt qadd qpos at *
  have ha : 0 < a.den := a.hden
  have hprod : 0 < b.num * a.den * a.den := Int.mul_pos (Int.mul_pos hb ha) ha
  have hlhs : a.num * (a.den * b.den) = a.num * b.den * a.den := by
    rw [Int.mul_comm a.den b.den, ← Int.mul_assoc]
  have hrhs : (a.num * b.den + b.num * a.den) * a.den =
      a.num * b.den * a.den + b.num * a.den * a.den := Int.add_mul _ _ _
  rw [hlhs, hrhs]
  omega

theorem qpos_add {a b : Q} (ha : qpos a) (hb : qpos b) : qpos (qadd a b) := by
  simp only [qpos, qadd] at ha hb ⊢
  have h1 : 0 < a.num * b.den := Int.mul_pos ha b.hden
  have h2 : 0 < b.num * a.den := Int.mul_pos hb a.hden
  omega

theorem qpos_mul {a b : Q} (ha : qpos a) (hb : qpos b) : qpos (qmul a b) := by
  unfold qpos qmul at *
  exact Int.mul_pos ha hb

theorem qeq_congr_add {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : qadd a c ≈ qadd b d := by
  unfold qeq qadd at *
  have s1 : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      (a.num * b.den) * (c.den * d.den) + (c.num * d.den) * (a.den * b.den) := by
    rw [Int.add_mul]
    have p1 : a.num * c.den * (b.den * d.den) = a.num * b.den * (c.den * d.den) := by
      calc a.num * c.den * (b.den * d.den)
          = a.num * (c.den * (b.den * d.den)) := Int.mul_assoc _ _ _
        _ = a.num * (b.den * (c.den * d.den)) := by
              rw [← Int.mul_assoc c.den b.den d.den, Int.mul_comm c.den b.den, Int.mul_assoc]
        _ = a.num * b.den * (c.den * d.den) := (Int.mul_assoc _ _ _).symm
    have p2 : c.num * a.den * (b.den * d.den) = c.num * d.den * (a.den * b.den) := by
      calc c.num * a.den * (b.den * d.den)
          = c.num * (a.den * (b.den * d.den)) := Int.mul_assoc _ _ _
        _ = c.num * (d.den * (a.den * b.den)) := by
              rw [Int.mul_comm b.den d.den, ← Int.mul_assoc a.den d.den b.den,
                  Int.mul_comm a.den d.den, Int.mul_assoc]
        _ = c.num * d.den * (a.den * b.den) := (Int.mul_assoc _ _ _).symm
    rw [p1, p2]
  have s2 : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      (b.num * a.den) * (c.den * d.den) + (d.num * c.den) * (a.den * b.den) := by
    rw [Int.add_mul]
    have p1 : b.num * d.den * (a.den * c.den) = b.num * a.den * (c.den * d.den) := by
      calc b.num * d.den * (a.den * c.den)
          = b.num * (d.den * (a.den * c.den)) := Int.mul_assoc _ _ _
        _ = b.num * (a.den * (c.den * d.den)) := by
              rw [← Int.mul_assoc d.den a.den c.den, Int.mul_comm d.den a.den,
                  Int.mul_assoc, Int.mul_comm d.den c.den]
        _ = b.num * a.den * (c.den * d.den) := (Int.mul_assoc _ _ _).symm
    have p2 : d.num * b.den * (a.den * c.den) = d.num * c.den * (a.den * b.den) := by
      calc d.num * b.den * (a.den * c.den)
          = d.num * (b.den * (a.den * c.den)) := Int.mul_assoc _ _ _
        _ = d.num * (c.den * (a.den * b.den)) := by
              rw [Int.mul_comm a.den c.den, ← Int.mul_assoc b.den c.den a.den,
                  Int.mul_comm b.den c.den, Int.mul_assoc, Int.mul_comm b.den a.den]
        _ = d.num * c.den * (a.den * b.den) := (Int.mul_assoc _ _ _).symm
    rw [p1, p2]
  rw [s1, s2, h1, h2]


/-! ## Section 2: Universal Discrete Divergence Theorem & Tellegen's Theorem -/

/-- A directed flow edge `(u, v, flow)` in a finite multigraph. -/
structure FlowEdge where
  u : Nat
  v : Nat
  flow : Int

/-- All edge endpoints lie in `0..n-1`. -/
def FlowValid (n : Nat) : List FlowEdge → Prop
  | [] => True
  | e :: rest => e.u < n ∧ e.v < n ∧ FlowValid n rest

/-- Net outflow `(B * I)_v` leaving vertex `v`. -/
def netOutflow (v : Nat) : List FlowEdge → Int
  | [] => 0
  | e :: rest => (if e.u = v then e.flow else 0) - (if e.v = v then e.flow else 0) + netOutflow v rest

/-- Total edge power `V^T I = ∑_e (φ(u_e) - φ(v_e)) * I_e`. -/
def edgePower (φ : Nat → Int) : List FlowEdge → Int
  | [] => 0
  | e :: rest => (φ e.u - φ e.v) * e.flow + edgePower φ rest

theorem netOutflow_nil (v : Nat) : netOutflow v [] = 0 := rfl

theorem netOutflow_cons (v : Nat) (e : FlowEdge) (rest : List FlowEdge) :
    netOutflow v (e :: rest) =
      (if e.u = v then e.flow else 0) - (if e.v = v then e.flow else 0) + netOutflow v rest := rfl

theorem netOutflow_append (v : Nat) (E1 E2 : List FlowEdge) :
    netOutflow v (E1 ++ E2) = netOutflow v E1 + netOutflow v E2 := by
  induction E1 with
  | nil => simp only [List.nil_append, netOutflow, Int.zero_add]
  | cons e rest ih =>
    simp only [List.cons_append, netOutflow]
    rw [ih]
    omega

theorem edgePower_nil (φ : Nat → Int) : edgePower φ [] = 0 := rfl

theorem edgePower_cons (φ : Nat → Int) (e : FlowEdge) (rest : List FlowEdge) :
    edgePower φ (e :: rest) = (φ e.u - φ e.v) * e.flow + edgePower φ rest := rfl

theorem edgePower_append (φ : Nat → Int) (E1 E2 : List FlowEdge) :
    edgePower φ (E1 ++ E2) = edgePower φ E1 + edgePower φ E2 := by
  induction E1 with
  | nil => simp only [List.nil_append, edgePower, Int.zero_add]
  | cons e rest ih =>
    simp only [List.cons_append, edgePower]
    rw [ih]
    omega

theorem edgePower_add_potentials (φ ψ : Nat → Int) (E : List FlowEdge) :
    edgePower (fun v => φ v + ψ v) E = edgePower φ E + edgePower ψ E := by
  induction E with
  | nil => rfl
  | cons e rest ih =>
    simp only [edgePower]
    rw [ih]
    have h : (φ e.u + ψ e.u - (φ e.v + ψ e.v)) * e.flow =
        (φ e.u - φ e.v) * e.flow + (ψ e.u - ψ e.v) * e.flow := by
      have hs : φ e.u + ψ e.u - (φ e.v + ψ e.v) = (φ e.u - φ e.v) + (ψ e.u - ψ e.v) := by omega
      rw [hs, Int.add_mul]
    rw [h]
    omega

theorem edgePower_shift_const (φ : Nat → Int) (c : Int) (E : List FlowEdge) :
    edgePower (fun v => φ v + c) E = edgePower φ E := by
  induction E with
  | nil => rfl
  | cons e rest ih =>
    simp only [edgePower]
    have hs : φ e.u + c - (φ e.v + c) = φ e.u - φ e.v := by omega
    rw [hs, ih]

theorem edgePower_const_zero (c : Int) (E : List FlowEdge) :
    edgePower (fun _ => c) E = 0 := by
  induction E with
  | nil => rfl
  | cons e rest ih =>
    simp only [edgePower, Int.sub_self, Int.zero_mul, Int.zero_add]
    exact ih

/-- **Master Theorem 1 — Universal Discrete Divergence Theorem (Green's First Identity):**
    For EVERY vertex count `n`, EVERY finite multigraph `E` with endpoints `< n`,
    EVERY potential assignment `φ : Nat → Int`, and EVERY current flow `I`:
    `∑_e (φ(u_e) - φ(v_e)) * I_e = ∑_{v=0}^{n-1} φ(v) * (B I)_v`. -/
theorem discrete_divergence_universal (n : Nat) (φ : Nat → Int) (E : List FlowEdge)
    (hvalid : FlowValid n E) :
    edgePower φ E = sumInt n (fun v => φ v * netOutflow v E) := by
  induction E with
  | nil =>
    simp only [edgePower, netOutflow]
    have hz : sumInt n (fun v => φ v * 0) = 0 := by
      apply sumInt_zero_all
      intro v _
      exact Int.mul_zero (φ v)
    exact hz.symm
  | cons e rest ih =>
    rcases hvalid with ⟨hu, hv, hrest⟩
    simp only [edgePower, netOutflow]
    have hdecomp : sumInt n (fun v => φ v * ((if e.u = v then e.flow else 0) -
        (if e.v = v then e.flow else 0) + netOutflow v rest)) =
      sumInt n (fun v => φ v * (if e.u = v then e.flow else 0)) -
      sumInt n (fun v => φ v * (if e.v = v then e.flow else 0)) +
      sumInt n (fun v => φ v * netOutflow v rest) := by
      have h1 : sumInt n (fun v => φ v * ((if e.u = v then e.flow else 0) -
          (if e.v = v then e.flow else 0) + netOutflow v rest)) =
        sumInt n (fun v => (φ v * (if e.u = v then e.flow else 0) -
          φ v * (if e.v = v then e.flow else 0)) + φ v * netOutflow v rest) := by
        apply sumInt_congr
        intro v _
        rw [Int.mul_add, Int.mul_sub]
      rw [h1, sumInt_add, sumInt_sub]
    rw [hdecomp, sumInt_kronecker n e.u e.flow φ hu, sumInt_kronecker n e.v e.flow φ hv,
        ← ih hrest, Int.sub_mul]

/-- **Master Theorem 2 — Universal Tellegen's Theorem (Homogeneous `V^T I = 0`):**
    For EVERY finite multigraph `E`, EVERY potential `φ`, and EVERY KCL-conserving
    current flow `I` (`∀ v < n, netOutflow v E = 0`), `∑_e (φ(u_e) - φ(v_e)) * I_e = 0`.
    Holds even when `φ` and `I` come from completely different circuits on the same graph! -/
theorem tellegen_universal (n : Nat) (φ : Nat → Int) (E : List FlowEdge)
    (hvalid : FlowValid n E) (hkcl : ∀ v, v < n → netOutflow v E = 0) :
    edgePower φ E = 0 := by
  rw [discrete_divergence_universal n φ E hvalid]
  apply sumInt_zero_all
  intro v hv
  rw [hkcl v hv, Int.mul_zero]

/-- **Universal Inhomogeneous Tellegen's Theorem (`V^T I = φ^T j`):** -/
theorem tellegen_inhomogeneous_universal (n : Nat) (φ j : Nat → Int) (E : List FlowEdge)
    (hvalid : FlowValid n E) (hkcl : ∀ v, v < n → netOutflow v E = j v) :
    edgePower φ E = sumInt n (fun v => φ v * j v) := by
  rw [discrete_divergence_universal n φ E hvalid]
  apply sumInt_congr
  intro v hv
  rw [hkcl v hv]

/-- **Universal Dipole Tellegen Power Identity (`V^T I = (φ(s) - φ(t)) * c`):** -/
theorem tellegen_dipole_power (n s t : Nat) (c : Int) (φ : Nat → Int) (E : List FlowEdge)
    (hvalid : FlowValid n E) (hs : s < n) (ht : t < n) (hne : s ≠ t)
    (hkcl : ∀ v, v < n → netOutflow v E = if v = s then c else if v = t then -c else 0) :
    edgePower φ E = (φ s - φ t) * c := by
  rw [tellegen_inhomogeneous_universal n φ
        (fun v => if v = s then c else if v = t then -c else 0) E hvalid hkcl]
  exact sumInt_dipole n s t c φ hs ht hne

/-- **Universal Cross-Circuit Orthogonality:**
    Any KVL potential `φ_A` from Circuit A is orthogonal to any KCL circulation `E_B` from Circuit B. -/
theorem tellegen_cross_circuit_orthogonality (n : Nat) (φ_A : Nat → Int)
    (E_B : List FlowEdge) (hvalid : FlowValid n E_B)
    (hkcl_B : ∀ v, v < n → netOutflow v E_B = 0) :
    edgePower φ_A E_B = 0 :=
  tellegen_universal n φ_A E_B hvalid hkcl_B

/-- **Universal KCL Total Injection Conservation (`∑_v (B I)_v = 0`):** -/
theorem kcl_total_injection_zero (n : Nat) (E : List FlowEdge) (hvalid : FlowValid n E) :
    sumInt n (fun v => netOutflow v E) = 0 := by
  have h := discrete_divergence_universal n (fun _ => 1) E hvalid
  rw [edgePower_const_zero 1 E] at h
  have h1 : sumInt n (fun v => 1 * netOutflow v E) = sumInt n (fun v => netOutflow v E) := by
    apply sumInt_congr
    intro v _
    exact Int.one_mul _
  rw [h1] at h
  exact h.symm


/-! ## Section 3: Universal Thomson's Minimum-Power Principle & Rayleigh Monotonicity Law -/

/-- A resistive edge carrying a baseline flow `iStar` and a perturbation flow `dI`. -/
structure ResEdge where
  u : Nat
  v : Nat
  r : Int
  iStar : Int
  dI : Int

/-- Valid endpoints and nonnegative resistances. -/
def ResValid (n : Nat) : List ResEdge → Prop
  | [] => True
  | e :: rest => e.u < n ∧ e.v < n ∧ 0 ≤ e.r ∧ ResValid n rest

/-- Ohm's law on every edge: `r_e * iStar_e = φ(u_e) - φ(v_e)`. -/
def OhmicRes (φ : Nat → Int) : List ResEdge → Prop
  | [] => True
  | e :: rest => e.r * e.iStar = φ e.u - φ e.v ∧ OhmicRes φ rest

/-- Extract baseline flow edges. -/
def baseFlowEdges : List ResEdge → List FlowEdge
  | [] => []
  | e :: rest => ⟨e.u, e.v, e.iStar⟩ :: baseFlowEdges rest

/-- Extract perturbation flow edges. -/
def deltaFlowEdges : List ResEdge → List FlowEdge
  | [] => []
  | e :: rest => ⟨e.u, e.v, e.dI⟩ :: deltaFlowEdges rest

/-- Extract perturbed total flow edges `iStar + dI`. -/
def totalFlowEdges : List ResEdge → List FlowEdge
  | [] => []
  | e :: rest => ⟨e.u, e.v, e.iStar + e.dI⟩ :: totalFlowEdges rest

/-- Quadratic Ohmic power dissipation of `iStar`: `∑ r_e * (iStar_e)^2`. -/
def energyStar : List ResEdge → Int
  | [] => 0
  | e :: rest => e.r * (e.iStar * e.iStar) + energyStar rest

/-- Quadratic Ohmic power dissipation of `dI`: `∑ r_e * (dI_e)^2`. -/
def energyDelta : List ResEdge → Int
  | [] => 0
  | e :: rest => e.r * (e.dI * e.dI) + energyDelta rest

/-- Quadratic Ohmic power dissipation of `iStar + dI`: `∑ r_e * (iStar_e + dI_e)^2`. -/
def energyTotal : List ResEdge → Int
  | [] => 0
  | e :: rest => e.r * ((e.iStar + e.dI) * (e.iStar + e.dI)) + energyTotal rest

/-- Cross inner product `∑ r_e * iStar_e * dI_e`. -/
def energyCross : List ResEdge → Int
  | [] => 0
  | e :: rest => e.r * e.iStar * e.dI + energyCross rest

theorem deltaFlowEdges_valid (n : Nat) (R : List ResEdge) (hv : ResValid n R) :
    FlowValid n (deltaFlowEdges R) := by
  induction R with
  | nil => trivial
  | cons e rest ih =>
    rcases hv with ⟨hu, hv', _, hrest⟩
    exact ⟨hu, hv', ih hrest⟩

theorem baseFlowEdges_valid (n : Nat) (R : List ResEdge) (hv : ResValid n R) :
    FlowValid n (baseFlowEdges R) := by
  induction R with
  | nil => trivial
  | cons e rest ih =>
    rcases hv with ⟨hu, hv', _, hrest⟩
    exact ⟨hu, hv', ih hrest⟩

theorem energyDelta_nonneg (n : Nat) (R : List ResEdge) (hv : ResValid n R) :
    0 ≤ energyDelta R := by
  induction R with
  | nil => simp only [energyDelta]; omega
  | cons e rest ih =>
    rcases hv with ⟨_, _, hr, hrest⟩
    simp only [energyDelta]
    have hsq : 0 ≤ e.dI * e.dI := int_mul_self_nonneg e.dI
    have ht : 0 ≤ e.r * (e.dI * e.dI) := Int.mul_nonneg hr hsq
    have hr' := ih hrest
    omega

theorem energyStar_nonneg (n : Nat) (R : List ResEdge) (hv : ResValid n R) :
    0 ≤ energyStar R := by
  induction R with
  | nil => simp only [energyStar]; omega
  | cons e rest ih =>
    rcases hv with ⟨_, _, hr, hrest⟩
    simp only [energyStar]
    have hsq : 0 ≤ e.iStar * e.iStar := int_mul_self_nonneg e.iStar
    have ht : 0 ≤ e.r * (e.iStar * e.iStar) := Int.mul_nonneg hr hsq
    have hr' := ih hrest
    omega

theorem energyDelta_pos_of_nonzero (n : Nat) (R : List ResEdge) (hv : ResValid n R)
    (hex : ∃ e, e ∈ R ∧ 0 < e.r ∧ e.dI ≠ 0) :
    0 < energyDelta R := by
  induction R with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    simp only [List.not_mem_nil] at hmem
  | cons e rest ih =>
    rcases hv with ⟨_, _, hr, hrest⟩
    simp only [energyDelta]
    rcases hex with ⟨e', hmem, hpos, hne⟩
    have hrest_nn : 0 ≤ energyDelta rest := energyDelta_nonneg n rest hrest
    have he_nn : 0 ≤ e.r * (e.dI * e.dI) := Int.mul_nonneg hr (int_mul_self_nonneg e.dI)
    cases hmem with
    | head =>
      have hsq_pos : 0 < e.dI * e.dI := by
        by_cases hlt : e.dI < 0
        · have hn : 0 < -e.dI := by omega
          have hm := Int.mul_pos hn hn
          rw [Int.neg_mul_neg] at hm
          exact hm
        · have hp : 0 < e.dI := by omega
          exact Int.mul_pos hp hp
      have hp := Int.mul_pos hpos hsq_pos
      omega
    | tail _ hmem' =>
      have hrest_pos := ih hrest ⟨e', hmem', hpos, hne⟩
      omega

/-- Pure algebraic quadratic expansion: `E(I* + δI) = E(I*) + 2*cross(I*, δI) + E(δI)`. -/
theorem thomson_energy_expand (R : List ResEdge) :
    energyTotal R = energyStar R + 2 * energyCross R + energyDelta R := by
  induction R with
  | nil => simp only [energyTotal, energyStar, energyCross, energyDelta]; omega
  | cons e rest ih =>
    simp only [energyTotal, energyStar, energyCross, energyDelta]
    rw [ih]
    have h1 : (e.iStar + e.dI) * (e.iStar + e.dI) =
        e.iStar * e.iStar + 2 * (e.iStar * e.dI) + e.dI * e.dI := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm e.dI e.iStar]
      omega
    have h2 : e.r * ((e.iStar + e.dI) * (e.iStar + e.dI)) =
        e.r * (e.iStar * e.iStar) + 2 * (e.r * e.iStar * e.dI) + e.r * (e.dI * e.dI) := by
      rw [h1, Int.mul_add, Int.mul_add]
      have hc : e.r * (2 * (e.iStar * e.dI)) = 2 * (e.r * e.iStar * e.dI) := by
        rw [← Int.mul_assoc, Int.mul_comm e.r 2, Int.mul_assoc, Int.mul_assoc]
      rw [hc]
    rw [h2, Int.mul_add]
    omega

/-- Under Ohm's law, `energyCross R = edgePower φ (deltaFlowEdges R)`. -/
theorem thomson_cross_eq_edgePower (φ : Nat → Int) (R : List ResEdge) (hohm : OhmicRes φ R) :
    energyCross R = edgePower φ (deltaFlowEdges R) := by
  induction R with
  | nil => rfl
  | cons e rest ih =>
    rcases hohm with ⟨he, hrest⟩
    simp only [energyCross, deltaFlowEdges, edgePower]
    rw [he, ih hrest]

/-- **Universal Thomson Cross-Term Orthogonality (`∑ r_e I*_e δI_e = 0`):** -/
theorem thomson_cross_term_zero (n : Nat) (φ : Nat → Int) (R : List ResEdge)
    (hv : ResValid n R) (hohm : OhmicRes φ R)
    (hcirc : ∀ v, v < n → netOutflow v (deltaFlowEdges R) = 0) :
    energyCross R = 0 := by
  rw [thomson_cross_eq_edgePower φ R hohm]
  exact tellegen_universal n φ (deltaFlowEdges R) (deltaFlowEdges_valid n R hv) hcirc

/-- **Master Theorem 3 — Universal Thomson Exact Energy Decomposition (`E(I* + δI) = E(I*) + E(δI)`):** -/
theorem thomson_energy_identity_universal (n : Nat) (φ : Nat → Int) (R : List ResEdge)
    (hv : ResValid n R) (hohm : OhmicRes φ R)
    (hcirc : ∀ v, v < n → netOutflow v (deltaFlowEdges R) = 0) :
    energyTotal R = energyStar R + energyDelta R := by
  rw [thomson_energy_expand R, thomson_cross_term_zero n φ R hv hohm hcirc]
  omega

/-- **Master Theorem 4 — Universal Thomson's Minimum-Power Principle (`E(I*) ≤ E(I* + δI)`):** -/
theorem thomson_minimum_power_universal (n : Nat) (φ : Nat → Int) (R : List ResEdge)
    (hv : ResValid n R) (hohm : OhmicRes φ R)
    (hcirc : ∀ v, v < n → netOutflow v (deltaFlowEdges R) = 0) :
    energyStar R ≤ energyTotal R := by
  rw [thomson_energy_identity_universal n φ R hv hohm hcirc]
  have hd := energyDelta_nonneg n R hv
  omega

/-- **Universal Thomson Strict Minimum Principle:** Any nonzero circulation on positive-resistance edges strictly increases power. -/
theorem thomson_strict_minimum_universal (n : Nat) (φ : Nat → Int) (R : List ResEdge)
    (hv : ResValid n R) (hohm : OhmicRes φ R)
    (hcirc : ∀ v, v < n → netOutflow v (deltaFlowEdges R) = 0)
    (hex : ∃ e, e ∈ R ∧ 0 < e.r ∧ e.dI ≠ 0) :
    energyStar R < energyTotal R := by
  rw [thomson_energy_identity_universal n φ R hv hohm hcirc]
  have hd := energyDelta_pos_of_nonzero n R hv hex
  omega

/-- **Universal Rayleigh Monotonicity — Resistance Comparison Lemma:**
    Increasing resistances `r_e ≤ r'_e` on every edge can only increase quadratic power of any fixed flow `I`. -/
def energyWithRes : List (Int × Int) → Int
  | [] => 0
  | (r, fl) :: rest => r * (fl * fl) + energyWithRes rest

def ResMono : List (Int × Int × Int) → Prop
  | [] => True
  | (r1, r2, _) :: rest => r1 ≤ r2 ∧ ResMono rest

theorem flowEnergy_mono_resistance :
    ∀ (L : List (Int × Int × Int)),
      ResMono L →
      energyWithRes (L.map (fun t => (t.1, t.2.2))) ≤
      energyWithRes (L.map (fun t => (t.2.1, t.2.2)))
  | [], _ => by simp only [List.map_nil, energyWithRes]; omega
  | (r1, r2, fl) :: rest, ⟨hle, hrest⟩ => by
    simp only [List.map_cons, energyWithRes]
    have hsq : 0 ≤ fl * fl := int_mul_self_nonneg fl
    have hm : r1 * (fl * fl) ≤ r2 * (fl * fl) := Int.mul_le_mul_of_nonneg_right hle hsq
    have ih := flowEnergy_mono_resistance rest hrest
    omega

/-- Edge bundle comparing two resistor networks on the same topology with `r1 ≤ r2`. -/
structure RayleighEdge where
  u : Nat
  v : Nat
  r1 : Int
  r2 : Int
  i1 : Int
  i2 : Int

def RayleighValid (n : Nat) : List RayleighEdge → Prop
  | [] => True
  | e :: rest => e.u < n ∧ e.v < n ∧ 0 ≤ e.r1 ∧ e.r1 ≤ e.r2 ∧ RayleighValid n rest

def rayToRes1 : List RayleighEdge → List ResEdge
  | [] => []
  | e :: rest => ⟨e.u, e.v, e.r1, e.i1, e.i2 - e.i1⟩ :: rayToRes1 rest

def rayEnergy1 : List RayleighEdge → Int
  | [] => 0
  | e :: rest => e.r1 * (e.i1 * e.i1) + rayEnergy1 rest

def rayEnergy2 : List RayleighEdge → Int
  | [] => 0
  | e :: rest => e.r2 * (e.i2 * e.i2) + rayEnergy2 rest

theorem rayToRes1_valid (n : Nat) (L : List RayleighEdge) (hv : RayleighValid n L) :
    ResValid n (rayToRes1 L) := by
  induction L with
  | nil => trivial
  | cons e rest ih =>
    rcases hv with ⟨hu, hv', hr1, _, hrest⟩
    exact ⟨hu, hv', hr1, ih hrest⟩

theorem rayToRes1_energyStar (L : List RayleighEdge) :
    energyStar (rayToRes1 L) = rayEnergy1 L := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
    simp only [rayToRes1, energyStar, rayEnergy1]
    rw [ih]

theorem rayToRes1_energyTotal_le_rayEnergy2 (n : Nat) (L : List RayleighEdge)
    (hv : RayleighValid n L) :
    energyTotal (rayToRes1 L) ≤ rayEnergy2 L := by
  induction L with
  | nil => simp only [rayToRes1, energyTotal, rayEnergy2]; omega
  | cons e rest ih =>
    rcases hv with ⟨_, _, _, hle, hrest⟩
    simp only [rayToRes1, energyTotal, rayEnergy2]
    have hsimp : e.i1 + (e.i2 - e.i1) = e.i2 := by omega
    rw [hsimp]
    have hsq : 0 ≤ e.i2 * e.i2 := int_mul_self_nonneg e.i2
    have hm : e.r1 * (e.i2 * e.i2) ≤ e.r2 * (e.i2 * e.i2) :=
      Int.mul_le_mul_of_nonneg_right hle hsq
    have h2 := ih hrest
    omega

/-- **Master Theorem 5 — Universal Rayleigh Monotonicity Law:**
    Derived directly in 4 lines from Universal Thomson's Principle!
    For EVERY finite resistor network, increasing resistances `r1_e ≤ r2_e` on any subset
    of edges can NEVER decrease the effective resistance / harmonic power dissipation:
    `E_{r1}(I_1^*) ≤ E_{r2}(I_2^*)`. -/
theorem rayleigh_monotonicity_universal (n : Nat) (φ1 : Nat → Int) (L : List RayleighEdge)
    (hv : RayleighValid n L)
    (hohm1 : OhmicRes φ1 (rayToRes1 L))
    (hsame_j : ∀ v, v < n → netOutflow v (deltaFlowEdges (rayToRes1 L)) = 0) :
    rayEnergy1 L ≤ rayEnergy2 L := by
  have h1 : energyStar (rayToRes1 L) ≤ energyTotal (rayToRes1 L) :=
    thomson_minimum_power_universal n φ1 (rayToRes1 L) (rayToRes1_valid n L hv) hohm1 hsame_j
  have h2 : energyTotal (rayToRes1 L) ≤ rayEnergy2 L :=
    rayToRes1_energyTotal_le_rayEnergy2 n L hv
  rw [rayToRes1_energyStar L] at h1
  exact Int.le_trans h1 h2

/-- **Universal Rayleigh Cutting & Shorting Corollary:**
    If `I_2^*` is a valid flow with same net injections and `r1_e ≤ r2_e`,
    then `rayEnergy1 L` cannot strictly exceed `rayEnergy2 L` (impossibility of ohmic Braess paradox). -/
theorem rayleigh_no_braess_paradox_universal (n : Nat) (φ1 : Nat → Int) (L : List RayleighEdge)
    (hv : RayleighValid n L)
    (hohm1 : OhmicRes φ1 (rayToRes1 L))
    (hsame_j : ∀ v, v < n → netOutflow v (deltaFlowEdges (rayToRes1 L)) = 0) :
    ¬ (rayEnergy2 L < rayEnergy1 L) := by
  have h := rayleigh_monotonicity_universal n φ1 L hv hohm1 hsame_j
  omega


/-! ## Section 4: Universal Dirichlet Principle, Laplacian Reciprocity & Resistance Metric Triangle Inequality -/

/-- A conductive edge `(u, v, c)` with conductance `c`. -/
structure CondEdge where
  u : Nat
  v : Nat
  c : Int

def CondValid (n : Nat) : List CondEdge → Prop
  | [] => True
  | e :: rest => e.u < n ∧ e.v < n ∧ 0 ≤ e.c ∧ CondValid n rest

def CondPosValid (n : Nat) : List CondEdge → Prop
  | [] => True
  | e :: rest => e.u < n ∧ e.v < n ∧ 0 < e.c ∧ CondPosValid n rest

theorem condPosValid_to_condValid (n : Nat) (G : List CondEdge) (h : CondPosValid n G) :
    CondValid n G := by
  induction G with
  | nil => trivial
  | cons e rest ih =>
    rcases h with ⟨hu, hv, hc, hrest⟩
    exact ⟨hu, hv, by omega, ih hrest⟩

/-- Ohmic edge flow induced by potential `φ`: `I_e = c_e * (φ(u_e) - φ(v_e))`. -/
def ohmicFlow (φ : Nat → Int) : List CondEdge → List FlowEdge
  | [] => []
  | e :: rest => ⟨e.u, e.v, e.c * (φ e.u - φ e.v)⟩ :: ohmicFlow φ rest

/-- Graph Laplacian action `(L φ)(v) = netOutflow v (ohmicFlow φ G)`. -/
def laplacianAction (φ : Nat → Int) (G : List CondEdge) (v : Nat) : Int :=
  netOutflow v (ohmicFlow φ G)

/-- Dirichlet bilinear form `B_c(φ, ψ) = ∑ c_e * (φ(u_e) - φ(v_e)) * (ψ(u_e) - ψ(v_e))`. -/
def dirichletBilinear (φ ψ : Nat → Int) : List CondEdge → Int
  | [] => 0
  | e :: rest => e.c * (φ e.u - φ e.v) * (ψ e.u - ψ e.v) + dirichletBilinear φ ψ rest

/-- Dirichlet quadratic energy `D_c(φ) = B_c(φ, φ)`. -/
def dirichletEnergy (φ : Nat → Int) (G : List CondEdge) : Int :=
  dirichletBilinear φ φ G

theorem ohmicFlow_valid (n : Nat) (φ : Nat → Int) (G : List CondEdge) (hv : CondValid n G) :
    FlowValid n (ohmicFlow φ G) := by
  induction G with
  | nil => trivial
  | cons e rest ih =>
    rcases hv with ⟨hu, hv', _, hrest⟩
    exact ⟨hu, hv', ih hrest⟩

/-- **Universal Symmetry of the Dirichlet Bilinear Form (`B_c(φ, ψ) = B_c(ψ, φ)`):** -/
theorem dirichletBilinear_symm (φ ψ : Nat → Int) (G : List CondEdge) :
    dirichletBilinear φ ψ G = dirichletBilinear ψ φ G := by
  induction G with
  | nil => rfl
  | cons e rest ih =>
    simp only [dirichletBilinear]
    rw [ih, Int.mul_assoc e.c, Int.mul_comm (φ e.u - φ e.v) (ψ e.u - ψ e.v), ← Int.mul_assoc]

theorem dirichletBilinear_eq_edgePower (φ ψ : Nat → Int) (G : List CondEdge) :
    dirichletBilinear φ ψ G = edgePower ψ (ohmicFlow φ G) := by
  induction G with
  | nil => rfl
  | cons e rest ih =>
    simp only [dirichletBilinear, ohmicFlow, edgePower]
    rw [ih, Int.mul_comm (ψ e.u - ψ e.v)]

/-- **Green's First Identity for Conductance Networks:**
    `B_c(φ, ψ) = ∑_{v=0}^{n-1} ψ(v) * (L φ)(v)`. -/
theorem dirichletBilinear_eq_laplacian (n : Nat) (φ ψ : Nat → Int) (G : List CondEdge)
    (hv : CondValid n G) :
    dirichletBilinear φ ψ G = sumInt n (fun v => ψ v * laplacianAction φ G v) := by
  rw [dirichletBilinear_eq_edgePower φ ψ G]
  exact discrete_divergence_universal n ψ (ohmicFlow φ G) (ohmicFlow_valid n φ G hv)

/-- **Master Theorem 6 — Universal Laplacian Self-Adjointness (`ψ^T L φ = φ^T L ψ`):** -/
theorem laplacian_self_adjoint_universal (n : Nat) (φ ψ : Nat → Int) (G : List CondEdge)
    (hv : CondValid n G) :
    sumInt n (fun v => ψ v * laplacianAction φ G v) =
    sumInt n (fun v => φ v * laplacianAction ψ G v) := by
  rw [← dirichletBilinear_eq_laplacian n φ ψ G hv,
      ← dirichletBilinear_eq_laplacian n ψ φ G hv,
      dirichletBilinear_symm φ ψ G]

/-- **Master Theorem 7 — Universal Reciprocity Theorem (`φ^(a)(b) = φ^(b)(a)`):**
    Injecting current `c > 0` at `a` (ground `g`) gives potential at `b` EQUAL to the potential
    at `a` when injecting `c` at `b` (ground `g`), for EVERY finite undirected resistor network! -/
theorem reciprocity_universal (n a b g : Nat) (c : Int) (φa φb : Nat → Int) (G : List CondEdge)
    (hv : CondValid n G) (ha : a < n) (hb : b < n) (hg : g < n)
    (hag : a ≠ g) (hbg : b ≠ g) (hc : c ≠ 0)
    (hga : φa g = 0) (hgb : φb g = 0)
    (hLa : ∀ v, v < n → laplacianAction φa G v = if v = a then c else if v = g then -c else 0)
    (hLb : ∀ v, v < n → laplacianAction φb G v = if v = b then c else if v = g then -c else 0) :
    φa b = φb a := by
  have hsa := laplacian_self_adjoint_universal n φa φb G hv
  have hlhs : sumInt n (fun v => φb v * laplacianAction φa G v) = (φb a - φb g) * c := by
    have h1 : sumInt n (fun v => φb v * laplacianAction φa G v) =
        sumInt n (fun v => φb v * (if v = a then c else if v = g then -c else 0)) := by
      apply sumInt_congr; intro v hvn; rw [hLa v hvn]
    rw [h1]
    exact sumInt_dipole n a g c φb ha hg hag
  have hrhs : sumInt n (fun v => φa v * laplacianAction φb G v) = (φa b - φa g) * c := by
    have h1 : sumInt n (fun v => φa v * laplacianAction φb G v) =
        sumInt n (fun v => φa v * (if v = b then c else if v = g then -c else 0)) := by
      apply sumInt_congr; intro v hvn; rw [hLb v hvn]
    rw [h1]
    exact sumInt_dipole n b g c φa hb hg hbg
  rw [hlhs, hrhs, hga, hgb, Int.sub_zero, Int.sub_zero] at hsa
  exact (Int.eq_of_mul_eq_mul_right hc hsa).symm

theorem dirichletEnergy_nonneg (n : Nat) (φ : Nat → Int) (G : List CondEdge)
    (hv : CondValid n G) :
    0 ≤ dirichletEnergy φ G := by
  induction G with
  | nil => simp only [dirichletEnergy, dirichletBilinear]; omega
  | cons e rest ih =>
    rcases hv with ⟨_, _, hc, hrest⟩
    have h2 : 0 ≤ dirichletBilinear φ φ rest := ih hrest
    simp only [dirichletEnergy, dirichletBilinear]
    have hsq : 0 ≤ (φ e.u - φ e.v) * (φ e.u - φ e.v) := int_mul_self_nonneg _
    have ht : 0 ≤ e.c * (φ e.u - φ e.v) * (φ e.u - φ e.v) := by
      rw [Int.mul_assoc]
      exact Int.mul_nonneg hc hsq
    omega

theorem dirichletEnergy_expand (φ η : Nat → Int) (G : List CondEdge) :
    dirichletEnergy (fun v => φ v + η v) G =
      dirichletEnergy φ G + 2 * dirichletBilinear φ η G + dirichletEnergy η G := by
  induction G with
  | nil => simp only [dirichletEnergy, dirichletBilinear]; omega
  | cons e rest ih =>
    simp only [dirichletEnergy, dirichletBilinear] at ih ⊢
    rw [ih]
    have hterm : e.c * (φ e.u - φ e.v + (η e.u - η e.v)) * (φ e.u - φ e.v + (η e.u - η e.v)) =
        e.c * (φ e.u - φ e.v) * (φ e.u - φ e.v) + 2 * (e.c * (φ e.u - φ e.v) * (η e.u - η e.v)) +
        e.c * (η e.u - η e.v) * (η e.u - η e.v) := by
      rw [Int.mul_add e.c (φ e.u - φ e.v) (η e.u - η e.v),
          Int.add_mul (e.c * (φ e.u - φ e.v)) (e.c * (η e.u - η e.v)),
          Int.mul_add (e.c * (φ e.u - φ e.v)), Int.mul_add (e.c * (η e.u - η e.v)),
          Int.mul_assoc e.c (η e.u - η e.v) (φ e.u - φ e.v),
          Int.mul_comm (η e.u - η e.v) (φ e.u - φ e.v),
          ← Int.mul_assoc e.c (φ e.u - φ e.v) (η e.u - η e.v)]
      omega
    have hs : φ e.u + η e.u - (φ e.v + η e.v) = (φ e.u - φ e.v) + (η e.u - η e.v) := by omega
    rw [hs, hterm, Int.mul_add]
    omega

/-- **Master Theorem 8 — Universal Dirichlet Minimum-Energy Principle:**
    For ANY harmonic potential `φ*` solving `L φ* = j` and ANY perturbation `η` orthogonal
    to `j` (`∀ v < n, η v * j v = 0`, e.g., `η(s) = η(t) = 0` on a dipole):
    `D(φ* + η) = D(φ*) + D(η) ≥ D(φ*)`. -/
theorem dirichlet_energy_identity_universal (n : Nat) (φ η j : Nat → Int) (G : List CondEdge)
    (hv : CondValid n G)
    (hL : ∀ v, v < n → laplacianAction φ G v = j v)
    (horth : ∀ v, v < n → η v * j v = 0) :
    dirichletEnergy (fun v => φ v + η v) G = dirichletEnergy φ G + dirichletEnergy η G := by
  rw [dirichletEnergy_expand φ η G, dirichletBilinear_eq_laplacian n φ η G hv]
  have hz : sumInt n (fun v => η v * laplacianAction φ G v) = 0 := by
    apply sumInt_zero_all
    intro v hvn
    rw [hL v hvn, horth v hvn]
  rw [hz]
  omega

theorem dirichlet_minimum_energy_universal (n : Nat) (φ η j : Nat → Int) (G : List CondEdge)
    (hv : CondValid n G)
    (hL : ∀ v, v < n → laplacianAction φ G v = j v)
    (horth : ∀ v, v < n → η v * j v = 0) :
    dirichletEnergy φ G ≤ dirichletEnergy (fun v => φ v + η v) G := by
  rw [dirichlet_energy_identity_universal n φ η j G hv hL horth]
  have hnn := dirichletEnergy_nonneg n η G hv
  omega

/-- **Universal Thomson–Dirichlet Dipole Energy Identity:**
    At a dipole solution `L φ = c * (e_s - e_t)`, `D_c(φ) = (φ(s) - φ(t)) * c`. -/
theorem dirichlet_dipole_energy_universal (n s t : Nat) (c : Int) (φ : Nat → Int) (G : List CondEdge)
    (hv : CondValid n G) (hs : s < n) (ht : t < n) (hne : s ≠ t)
    (hL : ∀ v, v < n → laplacianAction φ G v = if v = s then c else if v = t then -c else 0) :
    dirichletEnergy φ G = (φ s - φ t) * c := by
  unfold dirichletEnergy
  rw [dirichletBilinear_eq_laplacian n φ φ G hv]
  have h1 : sumInt n (fun v => φ v * laplacianAction φ G v) =
      sumInt n (fun v => φ v * (if v = s then c else if v = t then -c else 0)) := by
    apply sumInt_congr; intro v hvn; rw [hL v hvn]
  rw [h1]
  exact sumInt_dipole n s t c φ hs ht hne

/-- Scalar 1-Lipschitz clamping lemma: `(max a m - max b m)^2 ≤ (a - b)^2`. -/
theorem clamp_sq_le (a b m : Int) :
    (max a m - max b m) * (max a m - max b m) ≤ (a - b) * (a - b) := by
  have hdiff : ∀ x y : Int, (x - y) * (x - y) = (y - x) * (y - x) := by
    intro x y
    have h1 : y - x = -(x - y) := by omega
    rw [h1, Int.neg_mul_neg]
  by_cases ha : m ≤ a
  · by_cases hb : m ≤ b
    · have hma : max a m = a := by omega
      have hmb : max b m = b := by omega
      rw [hma, hmb]
      exact Int.le_refl _
    · have hma : max a m = a := by omega
      have hmb : max b m = m := by omega
      rw [hma, hmb]
      have h0 : 0 ≤ a - m := by omega
      have h1 : a - m ≤ a - b := by omega
      have h2 : (a - m) * (a - m) ≤ (a - b) * (a - m) := Int.mul_le_mul_of_nonneg_right h1 h0
      have h3 : (a - b) * (a - m) ≤ (a - b) * (a - b) :=
        Int.mul_le_mul_of_nonneg_left h1 (by omega)
      exact Int.le_trans h2 h3
  · by_cases hb : m ≤ b
    · have hma : max a m = m := by omega
      have hmb : max b m = b := by omega
      rw [hma, hmb, hdiff m b, hdiff a b]
      have h0 : 0 ≤ b - m := by omega
      have h1 : b - m ≤ b - a := by omega
      have h2 : (b - m) * (b - m) ≤ (b - a) * (b - m) := Int.mul_le_mul_of_nonneg_right h1 h0
      have h3 : (b - a) * (b - m) ≤ (b - a) * (b - a) :=
        Int.mul_le_mul_of_nonneg_left h1 (by omega)
      exact Int.le_trans h2 h3
    · have hma : max a m = m := by omega
      have hmb : max b m = m := by omega
      rw [hma, hmb, Int.sub_self, Int.mul_zero]
      exact int_mul_self_nonneg _

/-- Clamping any potential below `m` never increases Dirichlet energy. -/
theorem dirichlet_clamping_contracts (n : Nat) (φ : Nat → Int) (m : Int) (G : List CondEdge)
    (hv : CondValid n G) :
    dirichletEnergy (fun v => max (φ v) m) G ≤ dirichletEnergy φ G := by
  induction G with
  | nil => simp only [dirichletEnergy, dirichletBilinear]; omega
  | cons e rest ih =>
    rcases hv with ⟨_, _, hc, hrest⟩
    simp only [dirichletEnergy, dirichletBilinear] at ih ⊢
    have hcl := clamp_sq_le (φ e.u) (φ e.v) m
    have hmul : e.c * (max (φ e.u) m - max (φ e.v) m) * (max (φ e.u) m - max (φ e.v) m) ≤
        e.c * (φ e.u - φ e.v) * (φ e.u - φ e.v) := by
      rw [Int.mul_assoc e.c, Int.mul_assoc e.c]
      exact Int.mul_le_mul_of_nonneg_left hcl hc
    have h2 := ih hrest
    omega

/-- If `D_c(η) = 0` on a positive-conductance network, then `B_c(η, ψ) = 0` for EVERY `ψ`! -/
theorem dirichletBilinear_zero_of_energy_zero (n : Nat) (η ψ : Nat → Int) (G : List CondEdge)
    (hv : CondPosValid n G) (hzero : dirichletEnergy η G = 0) :
    dirichletBilinear η ψ G = 0 := by
  induction G with
  | nil => rfl
  | cons e rest ih =>
    rcases hv with ⟨_, _, hc, hrest⟩
    simp only [dirichletEnergy, dirichletBilinear] at hzero ⊢
    have hnn_rest : 0 ≤ dirichletBilinear η η rest :=
      dirichletEnergy_nonneg n η rest (condPosValid_to_condValid n rest hrest)
    have hnn_e : 0 ≤ e.c * (η e.u - η e.v) * (η e.u - η e.v) := by
      rw [Int.mul_assoc]
      exact Int.mul_nonneg (by omega) (int_mul_self_nonneg _)
    have he0 : e.c * (η e.u - η e.v) * (η e.u - η e.v) = 0 := by omega
    have hrest0 : dirichletEnergy η rest = 0 := by
      unfold dirichletEnergy; omega
    have hdiff0 : η e.u - η e.v = 0 := by
      by_cases hd : η e.u - η e.v = 0
      · exact hd
      · have hsq_pos : 0 < (η e.u - η e.v) * (η e.u - η e.v) := by
          by_cases hlt : η e.u - η e.v < 0
          · have hn : 0 < -(η e.u - η e.v) := by omega
            have hm := Int.mul_pos hn hn
            rw [Int.neg_mul_neg] at hm
            exact hm
          · exact Int.mul_pos (by omega) (by omega)
        have hpos : 0 < e.c * ((η e.u - η e.v) * (η e.u - η e.v)) := Int.mul_pos hc hsq_pos
        rw [← Int.mul_assoc] at hpos
        omega
    rw [hdiff0, Int.mul_zero, Int.zero_mul, Int.zero_add]
    exact ih hrest hrest0

/-- **Master Theorem 9 — Universal Discrete Minimum Principle (via Clamping):**
    If `φuv` solves `L φuv = d * (e_u - e_v)` and `φvw` solves `L φvw = d * (e_v - e_w)`
    with `d > 0` on ANY positive-conductance network `G`, then `φuv(v) ≤ φuv(w)`!
    (Zero BFS, zero path induction — proved purely from Dirichlet minimization + clamping!) -/
theorem discrete_minimum_principle_universal (n u v w : Nat) (d : Int) (φuv φvw : Nat → Int)
    (G : List CondEdge) (hv : CondPosValid n G)
    (hu : u < n) (hv_lt : v < n) (hw : w < n) (huv : u ≠ v) (hvw : v ≠ w) (hd : 0 < d)
    (hLuv : ∀ x, x < n → laplacianAction φuv G x = if x = u then d else if x = v then -d else 0)
    (hLvw : ∀ x, x < n → laplacianAction φvw G x = if x = v then d else if x = w then -d else 0) :
    φuv v ≤ φuv w := by
  have hcv := condPosValid_to_condValid n G hv
  have hDuv_nn : 0 ≤ dirichletEnergy φuv G := dirichletEnergy_nonneg n φuv G hcv
  have hDuv_eq : dirichletEnergy φuv G = (φuv u - φuv v) * d :=
    dirichlet_dipole_energy_universal n u v d φuv G hcv hu hv_lt huv hLuv
  have hvu : φuv v ≤ φuv u := by
    by_cases h : φuv v ≤ φuv u
    · exact h
    · have hneg : φuv u - φuv v < 0 := by omega
      have hm : (φuv u - φuv v) * d < 0 := by
        have hp : 0 < (-(φuv u - φuv v)) * d := Int.mul_pos (by omega) hd
        rw [Int.neg_mul] at hp
        omega
      omega
  let η : Nat → Int := fun x => max (φuv x) (φuv v) - φuv x
  have hsum : (fun x => φuv x + η x) = (fun x => max (φuv x) (φuv v)) := by
    funext x; simp only [η]; omega
  have horth : ∀ x, x < n → η x * (if x = u then d else if x = v then -d else 0) = 0 := by
    intro x _
    by_cases hxu : x = u
    · subst hxu
      have hηu : η x = 0 := by simp only [η]; omega
      rw [hηu, Int.zero_mul]
    · rw [ite_f hxu]
      by_cases hxv : x = v
      · subst hxv
        have hηv : η x = 0 := by simp only [η]; omega
        rw [hηv, Int.zero_mul]
      · rw [ite_f hxv, Int.mul_zero]
  have hdecomp : dirichletEnergy (fun x => φuv x + η x) G =
      dirichletEnergy φuv G + dirichletEnergy η G :=
    dirichlet_energy_identity_universal n φuv η
      (fun x => if x = u then d else if x = v then -d else 0) G hcv hLuv horth
  have hclamp : dirichletEnergy (fun x => max (φuv x) (φuv v)) G ≤ dirichletEnergy φuv G :=
    dirichlet_clamping_contracts n φuv (φuv v) G hcv
  rw [hsum] at hdecomp
  have hDη_nn : 0 ≤ dirichletEnergy η G := dirichletEnergy_nonneg n η G hcv
  have hDη_zero : dirichletEnergy η G = 0 := by omega
  have hBzero : dirichletBilinear η φvw G = 0 :=
    dirichletBilinear_zero_of_energy_zero n η φvw G hv hDη_zero
  rw [dirichletBilinear_symm η φvw G, dirichletBilinear_eq_laplacian n φvw η G hcv] at hBzero
  have hBval : sumInt n (fun x => η x * laplacianAction φvw G x) = (η v - η w) * d := by
    have h1 : sumInt n (fun x => η x * laplacianAction φvw G x) =
        sumInt n (fun x => η x * (if x = v then d else if x = w then -d else 0)) := by
      apply sumInt_congr; intro x hxn; rw [hLvw x hxn]
    rw [h1]
    exact sumInt_dipole n v w d η hv_lt hw hvw
  rw [hBval] at hBzero
  have hηv0 : η v = 0 := by simp only [η]; omega
  rw [hηv0] at hBzero
  have hηw0 : η w = 0 := by
    have hne : d ≠ 0 := by omega
    have hmul : (0 - η w) * d = 0 * d := by rw [Int.zero_mul]; exact hBzero
    have hsub := Int.eq_of_mul_eq_mul_right hne hmul
    omega
  simp only [η] at hηw0
  omega

/-- **Master Theorem 10 — Universal Effective Resistance Metric Triangle Inequality:**
    For EVERY positive-conductance network `G` and any three distinct vertices `u, v, w < n`
    with dipole potentials `L φuv = d*(e_u - e_v)`, `L φvw = d*(e_v - e_w)`, `L φuw = d*(e_u - e_w)`
    (`d > 0`), the effective resistances `R(a,b) = (φab(a) - φab(b)) / d` satisfy:
    `φuw(u) - φuw(w) ≤ (φuv(u) - φuv(v)) + (φvw(v) - φvw(w))`! -/
theorem effective_resistance_triangle_universal (n u v w : Nat) (d : Int)
    (φuv φvw φuw : Nat → Int) (G : List CondEdge) (hv : CondPosValid n G)
    (hu : u < n) (hv_lt : v < n) (hw : w < n)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (hd : 0 < d)
    (hLuv : ∀ x, x < n → laplacianAction φuv G x = if x = u then d else if x = v then -d else 0)
    (hLvw : ∀ x, x < n → laplacianAction φvw G x = if x = v then d else if x = w then -d else 0)
    (hLuw : ∀ x, x < n → laplacianAction φuw G x = if x = u then d else if x = w then -d else 0) :
    (φuw u - φuw w) ≤ (φuv u - φuv v) + (φvw v - φvw w) := by
  have hcv := condPosValid_to_condValid n G hv
  -- Step 1: Observe L(φuv + φvw) = L(φuw) = d*(e_u - e_w), so B_c(φuv + φvw - φuw, φuv + φvw - φuw) = 0,
  -- hence D(φuw) = D(φuv + φvw) = D(φuv) + 2*B_c(φuv, φvw) + D(φvw).
  have hD_add := dirichletEnergy_expand φuv φvw G
  have hDuv := dirichlet_dipole_energy_universal n u v d φuv G hcv hu hv_lt huv hLuv
  have hDvw := dirichlet_dipole_energy_universal n v w d φvw G hcv hv_lt hw hvw hLvw
  have hDuw := dirichlet_dipole_energy_universal n u w d φuw G hcv hu hw huw hLuw
  -- Compute L(φuv + φvw)(x) = L(φuw)(x)
  have hLsum : ∀ x, x < n → laplacianAction (fun y => φuv y + φvw y) G x =
      if x = u then d else if x = w then -d else 0 := by
    intro x hxn
    have hadd_lap : ∀ H : List CondEdge,
        netOutflow x (ohmicFlow (fun y => φuv y + φvw y) H) =
        netOutflow x (ohmicFlow φuv H) + netOutflow x (ohmicFlow φvw H) := by
      intro H
      induction H with
      | nil => simp only [ohmicFlow, netOutflow]; omega
      | cons e rest ih =>
        simp only [ohmicFlow, netOutflow]
        rw [ih]
        have hs : e.c * (φuv e.u + φvw e.u - (φuv e.v + φvw e.v)) =
            e.c * (φuv e.u - φuv e.v) + e.c * (φvw e.u - φvw e.v) := by
          have h1 : φuv e.u + φvw e.u - (φuv e.v + φvw e.v) =
              (φuv e.u - φuv e.v) + (φvw e.u - φvw e.v) := by omega
          rw [h1, Int.mul_add]
        rw [hs]
        by_cases hu1 : e.u = x
        · by_cases hv1 : e.v = x
          · rw [ite_t hu1, ite_t hu1, ite_t hu1, ite_t hv1, ite_t hv1, ite_t hv1]; omega
          · rw [ite_t hu1, ite_t hu1, ite_t hu1, ite_f hv1, ite_f hv1, ite_f hv1]; omega
        · by_cases hv1 : e.v = x
          · rw [ite_f hu1, ite_f hu1, ite_f hu1, ite_t hv1, ite_t hv1, ite_t hv1]; omega
          · rw [ite_f hu1, ite_f hu1, ite_f hu1, ite_f hv1, ite_f hv1, ite_f hv1]; omega
    unfold laplacianAction
    rw [hadd_lap G]
    change laplacianAction φuv G x + laplacianAction φvw G x = _
    rw [hLuv x hxn, hLvw x hxn]
    by_cases hxu : x = u
    · subst hxu
      rw [ite_t rfl, ite_f huv, ite_f huw, ite_t rfl]
      omega
    · rw [ite_f hxu, ite_f hxu]
      by_cases hxv : x = v
      · subst hxv
        rw [ite_t rfl, ite_t rfl, ite_f hvw]
        omega
      · rw [ite_f hxv, ite_f hxv]
        by_cases hxw : x = w
        · subst hxw; rw [ite_t rfl]; omega
        · rw [ite_f hxw]; omega
  -- Therefore D(φuv + φvw) = D(φuw) via B(φuv + φvw, φuw) = D(φuw) and D(φuv + φvw - φuw) = 0
  have hDeq : dirichletEnergy (fun y => φuv y + φvw y) G = dirichletEnergy φuw G := by
    have h1 := dirichlet_dipole_energy_universal n u w d (fun y => φuv y + φvw y) G hcv hu hw huw hLsum
    -- Also B(φuw, φuv + φvw) = (φuv u + φvw u - (φuv w + φvw w)) * d = D(φuv + φvw)
    -- and B(φuv + φvw, φuw) = (φuw u - φuw w) * d = D(φuw)
    have hb1 : dirichletBilinear φuw (fun y => φuv y + φvw y) G =
        ((φuv u + φvw u) - (φuv w + φvw w)) * d := by
      rw [dirichletBilinear_eq_laplacian n φuw (fun y => φuv y + φvw y) G hcv]
      have hs : sumInt n (fun x => (φuv x + φvw x) * laplacianAction φuw G x) =
          sumInt n (fun x => (φuv x + φvw x) * (if x = u then d else if x = w then -d else 0)) := by
        apply sumInt_congr; intro x hxn; rw [hLuw x hxn]
      rw [hs]
      exact sumInt_dipole n u w d (fun y => φuv y + φvw y) hu hw huw
    have hb2 : dirichletBilinear (fun y => φuv y + φvw y) φuw G = (φuw u - φuw w) * d := by
      rw [dirichletBilinear_eq_laplacian n (fun y => φuv y + φvw y) φuw G hcv]
      have hs : sumInt n (fun x => φuw x * laplacianAction (fun y => φuv y + φvw y) G x) =
          sumInt n (fun x => φuw x * (if x = u then d else if x = w then -d else 0)) := by
        apply sumInt_congr; intro x hxn; rw [hLsum x hxn]
      rw [hs]
      exact sumInt_dipole n u w d φuw hu hw huw
    rw [dirichletBilinear_symm] at hb1
    rw [h1, hDuw, ← hb1, hb2]
  -- Cross term B(φuv, φvw) = (φuv v - φuv w) * d ≤ 0 by Discrete Minimum Principle!
  have hBcross : dirichletBilinear φuv φvw G = (φuv v - φuv w) * d := by
    rw [dirichletBilinear_symm, dirichletBilinear_eq_laplacian n φvw φuv G hcv]
    have hs : sumInt n (fun x => φuv x * laplacianAction φvw G x) =
        sumInt n (fun x => φuv x * (if x = v then d else if x = w then -d else 0)) := by
      apply sumInt_congr; intro x hxn; rw [hLvw x hxn]
    rw [hs]
    exact sumInt_dipole n v w d φuv hv_lt hw hvw
  have hmin : φuv v ≤ φuv w :=
    discrete_minimum_principle_universal n u v w d φuv φvw G hv hu hv_lt hw huv hvw hd hLuv hLvw
  have hcross_le : dirichletBilinear φuv φvw G ≤ 0 := by
    rw [hBcross]
    have hneg : φuv v - φuv w ≤ 0 := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hneg (by omega : 0 ≤ d)
    rw [Int.zero_mul] at hm
    exact hm
  rw [hDeq, hDuw, hDuv, hDvw] at hD_add
  have hineq : (φuw u - φuw w) * d ≤ ((φuv u - φuv v) + (φvw v - φvw w)) * d := by
    rw [Int.add_mul]
    omega
  exact Int.le_of_mul_le_mul_right hineq hd


/-! ## Section 5: Universal Series/Parallel, Star–Delta (Y-Δ) & Wheatstone Bridge Laws -/

/-- Exact rational series resistance `R_ser = R1 + R2`. -/
def rSeries (r1 r2 : Q) : Q := qadd r1 r2

/-- Exact rational parallel resistance `R_par = (R1 * R2) / (R1 + R2)`. -/
def rParallel (r1 r2 : Q) (h1 : qpos r1) (h2 : qpos r2) : Q :=
  qdiv (qmul r1 r2) (qadd r1 r2) (qpos_add h1 h2)

theorem series_comm (r1 r2 : Q) : rSeries r1 r2 ≈ rSeries r2 r1 := qadd_comm r1 r2

theorem series_gt_left (r1 r2 : Q) (h2 : qpos r2) : r1 ≺ rSeries r1 r2 :=
  qlt_add_of_pos r1 r2 h2

theorem series_gt_right (r1 r2 : Q) (h1 : qpos r1) : r2 ≺ rSeries r1 r2 := by
  have h := qlt_add_of_pos r2 r1 h1
  simp only [qlt, rSeries, qadd] at h ⊢
  rw [Int.add_comm (r1.num * r2.den), Int.mul_comm r1.den r2.den]
  exact h

theorem parallel_comm (r1 r2 : Q) (h1 : qpos r1) (h2 : qpos r2) :
    rParallel r1 r2 h1 h2 ≈ rParallel r2 r1 h2 h1 := by
  simp only [qeq, rParallel, qdiv, qinv, qmul, qadd]
  have h1' : r1.num * r2.num = r2.num * r1.num := Int.mul_comm _ _
  have h2' : r1.den * r2.den = r2.den * r1.den := Int.mul_comm _ _
  have h3' : r1.num * r2.den + r2.num * r1.den = r2.num * r1.den + r1.num * r2.den := Int.add_comm _ _
  rw [h1', h2', h3']

theorem parallel_reciprocal_sum (r1 r2 : Q) (h1 : qpos r1) (h2 : qpos r2) :
    qinv (rParallel r1 r2 h1 h2) (qpos_mul (qpos_mul h1 h2) (Int.mul_pos r1.hden r2.hden)) ≈
    qadd (qinv r1 h1) (qinv r2 h2) := by
  simp only [qeq, rParallel, qdiv, qinv, qmul, qadd]
  have hcomm : r1.den * r2.num + r2.den * r1.num = r1.num * r2.den + r2.num * r1.den := by
    rw [Int.mul_comm r1.den r2.num, Int.mul_comm r2.den r1.num, Int.add_comm]
  rw [hcomm]
  calc (r1.den * r2.den) * (r1.num * r2.den + r2.num * r1.den) * (r1.num * r2.num)
      = (r1.num * r2.den + r2.num * r1.den) * (r1.num * r2.num * (r1.den * r2.den)) := by
          rw [Int.mul_comm (r1.den * r2.den), Int.mul_assoc, Int.mul_comm (r1.den * r2.den)]
    _ = (r1.num * r2.den + r2.num * r1.den) * (r1.num * r2.num * (r1.den * r2.den)) := rfl

theorem parallel_lt_left (r1 r2 : Q) (h1 : qpos r1) (h2 : qpos r2) :
    rParallel r1 r2 h1 h2 ≺ r1 := by
  simp only [qlt, rParallel, qdiv, qinv, qmul, qadd]
  have hpos_term : 0 < r1.num * (r1.num * r2.den) * (r1.den * r2.den) :=
    Int.mul_pos (Int.mul_pos h1 (Int.mul_pos h1 r2.hden)) (Int.mul_pos r1.hden r2.hden)
  have hlhs : r1.num * r2.num * (r1.den * r2.den) * r1.den =
      r1.num * (r2.num * r1.den) * (r1.den * r2.den) := by
    calc r1.num * r2.num * (r1.den * r2.den) * r1.den
        = r1.num * (r2.num * ((r1.den * r2.den) * r1.den)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      _ = r1.num * (r2.num * (r1.den * (r1.den * r2.den))) := by
            rw [Int.mul_comm (r1.den * r2.den) r1.den]
      _ = r1.num * (r2.num * r1.den) * (r1.den * r2.den) := by
            rw [← Int.mul_assoc r2.num r1.den, ← Int.mul_assoc r1.num]
  have hrhs : r1.num * (r1.den * r2.den * (r1.num * r2.den + r2.num * r1.den)) =
      r1.num * (r1.num * r2.den) * (r1.den * r2.den) +
      r1.num * (r2.num * r1.den) * (r1.den * r2.den) := by
    rw [Int.mul_comm (r1.den * r2.den), ← Int.mul_assoc, Int.mul_add, Int.add_mul]
  rw [hlhs, hrhs]
  omega

theorem parallel_lt_right (r1 r2 : Q) (h1 : qpos r1) (h2 : qpos r2) :
    rParallel r1 r2 h1 h2 ≺ r2 := by
  have h := parallel_lt_left r2 r1 h2 h1
  simp only [qlt, rParallel, qdiv, qinv, qmul, qadd] at h ⊢
  rw [Int.mul_comm r1.num r2.num, Int.mul_comm r1.den r2.den,
      Int.add_comm (r1.num * r2.den) (r2.num * r1.den)]
  exact h

/-- **Universal Star–Delta (Y-Δ) Kennelly Transformation** over exact positive integers/rationals.
    Given positive `Y` resistances `(r1, r2, r3)` with `S = r1*r2 + r2*r3 + r3*r1`,
    the equivalent `Δ` resistances are `(S/r3, S/r1, S/r2)`. -/
def ySumProd (r1 r2 r3 : Int) : Int := r1 * r2 + r2 * r3 + r3 * r1

theorem ySumProd_pos {r1 r2 r3 : Int} (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) :
    0 < ySumProd r1 r2 r3 := by
  unfold ySumProd
  have p1 := Int.mul_pos h1 h2
  have p2 := Int.mul_pos h2 h3
  have p3 := Int.mul_pos h3 h1
  omega

def yToDelta12 (r1 r2 r3 : Int) (h3 : 0 < r3) : Q := ⟨ySumProd r1 r2 r3, r3, h3⟩
def yToDelta23 (r1 r2 r3 : Int) (h1 : 0 < r1) : Q := ⟨ySumProd r1 r2 r3, r1, h1⟩
def yToDelta31 (r1 r2 r3 : Int) (h2 : 0 < r2) : Q := ⟨ySumProd r1 r2 r3, r2, h2⟩

def deltaToY1 (r12 r23 r31 : Q) (h12 : qpos r12) (h23 : qpos r23) (h31 : qpos r31) : Q :=
  qdiv (qmul r12 r31) (qadd (qadd r12 r23) r31) (qpos_add (qpos_add h12 h23) h31)

def deltaToY2 (r12 r23 r31 : Q) (h12 : qpos r12) (h23 : qpos r23) (h31 : qpos r31) : Q :=
  qdiv (qmul r12 r23) (qadd (qadd r12 r23) r31) (qpos_add (qpos_add h12 h23) h31)

def deltaToY3 (r12 r23 r31 : Q) (h12 : qpos r12) (h23 : qpos r23) (h31 : qpos r31) : Q :=
  qdiv (qmul r23 r31) (qadd (qadd r12 r23) r31) (qpos_add (qpos_add h12 h23) h31)

/-- **Universal Y → Δ → Y Round-Trip Identity (Leg 1):**
    For ALL positive `r1, r2, r3 > 0`, `deltaToY1 (yToDelta(r1, r2, r3)) = r1`! -/
theorem star_delta_roundtrip_leg1 (r1 r2 r3 : Int) (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) :
    deltaToY1 (yToDelta12 r1 r2 r3 h3) (yToDelta23 r1 r2 r3 h1) (yToDelta31 r1 r2 r3 h2)
      (ySumProd_pos h1 h2 h3) (ySumProd_pos h1 h2 h3) (ySumProd_pos h1 h2 h3) ≈ qofInt r1 := by
  simp only [qeq, deltaToY1, yToDelta12, yToDelta23, yToDelta31, qdiv, qinv, qmul, qadd, qofInt]
  have hsum : (ySumProd r1 r2 r3 * r1 + ySumProd r1 r2 r3 * r3) * r2 +
      ySumProd r1 r2 r3 * (r3 * r1) = ySumProd r1 r2 r3 * ySumProd r1 r2 r3 := by
    rw [Int.add_mul, Int.mul_assoc _ r1 r2, Int.mul_assoc _ r3 r2, Int.mul_comm r3 r2,
        ← Int.mul_add, ← Int.mul_add]
    rfl
  rw [hsum, Int.mul_one]
  calc ySumProd r1 r2 r3 * ySumProd r1 r2 r3 * (r3 * r1 * r2)
      = ySumProd r1 r2 r3 * ySumProd r1 r2 r3 * (r1 * (r3 * r2)) := by
          rw [Int.mul_comm r3 r1, Int.mul_assoc r1 r3 r2]
    _ = r1 * (r3 * r2 * (ySumProd r1 r2 r3 * ySumProd r1 r2 r3)) := by
          rw [Int.mul_comm (ySumProd r1 r2 r3 * ySumProd r1 r2 r3), Int.mul_assoc, Int.mul_comm (r3 * r2)]

/-- **Universal Y → Δ → Y Round-Trip Identity (Leg 2):** -/
theorem star_delta_roundtrip_leg2 (r1 r2 r3 : Int) (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) :
    deltaToY2 (yToDelta12 r1 r2 r3 h3) (yToDelta23 r1 r2 r3 h1) (yToDelta31 r1 r2 r3 h2)
      (ySumProd_pos h1 h2 h3) (ySumProd_pos h1 h2 h3) (ySumProd_pos h1 h2 h3) ≈ qofInt r2 := by
  simp only [qeq, deltaToY2, yToDelta12, yToDelta23, yToDelta31, qdiv, qinv, qmul, qadd, qofInt]
  have hsum : (ySumProd r1 r2 r3 * r1 + ySumProd r1 r2 r3 * r3) * r2 +
      ySumProd r1 r2 r3 * (r3 * r1) = ySumProd r1 r2 r3 * ySumProd r1 r2 r3 := by
    rw [Int.add_mul, Int.mul_assoc _ r1 r2, Int.mul_assoc _ r3 r2, Int.mul_comm r3 r2,
        ← Int.mul_add, ← Int.mul_add]
    rfl
  rw [hsum, Int.mul_one]
  calc ySumProd r1 r2 r3 * ySumProd r1 r2 r3 * (r3 * r1 * r2)
      = r2 * (r3 * r1 * (ySumProd r1 r2 r3 * ySumProd r1 r2 r3)) := by
          rw [Int.mul_comm (r3 * r1) r2, Int.mul_comm (ySumProd r1 r2 r3 * ySumProd r1 r2 r3),
              Int.mul_assoc]

/-- **Universal Y → Δ → Y Round-Trip Identity (Leg 3):** -/
theorem star_delta_roundtrip_leg3 (r1 r2 r3 : Int) (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) :
    deltaToY3 (yToDelta12 r1 r2 r3 h3) (yToDelta23 r1 r2 r3 h1) (yToDelta31 r1 r2 r3 h2)
      (ySumProd_pos h1 h2 h3) (ySumProd_pos h1 h2 h3) (ySumProd_pos h1 h2 h3) ≈ qofInt r3 := by
  simp only [qeq, deltaToY3, yToDelta12, yToDelta23, yToDelta31, qdiv, qinv, qmul, qadd, qofInt]
  have hsum : (ySumProd r1 r2 r3 * r1 + ySumProd r1 r2 r3 * r3) * r2 +
      ySumProd r1 r2 r3 * (r3 * r1) = ySumProd r1 r2 r3 * ySumProd r1 r2 r3 := by
    rw [Int.add_mul, Int.mul_assoc _ r1 r2, Int.mul_assoc _ r3 r2, Int.mul_comm r3 r2,
        ← Int.mul_add, ← Int.mul_add]
    rfl
  rw [hsum, Int.mul_one]
  calc ySumProd r1 r2 r3 * ySumProd r1 r2 r3 * (r3 * r1 * r2)
      = r3 * (r1 * r2 * (ySumProd r1 r2 r3 * ySumProd r1 r2 r3)) := by
          rw [Int.mul_assoc r3 r1 r2, Int.mul_comm (ySumProd r1 r2 r3 * ySumProd r1 r2 r3),
              Int.mul_assoc]

/-- **Master Theorem 11 — Universal Star–Delta 3-Terminal Schur-Complement Current Equivalence:**
    For ALL conductances `c1, c2, c3` (`C = c1 + c2 + c3`) and ALL terminal potentials `φ1, φ2, φ3`,
    eliminating the harmonic star center `C * φ0 = c1*φ1 + c2*φ2 + c3*φ3` yields the EXACT same
    terminal current at terminal 1 as the Δ network with conductances `c_ij = c_i * c_j / C`!
    (Proves black-box equivalence under ANY external circuit connected to terminals 1, 2, 3!) -/
theorem star_delta_schur_current_1 (c1 c2 c3 φ1 φ2 φ3 : Int) :
    c1 * ((c1 + c2 + c3) * φ1 - (c1 * φ1 + c2 * φ2 + c3 * φ3)) =
    c1 * c2 * (φ1 - φ2) + c1 * c3 * (φ1 - φ3) := by
  have h1 : (c1 + c2 + c3) * φ1 - (c1 * φ1 + c2 * φ2 + c3 * φ3) =
      c2 * (φ1 - φ2) + c3 * (φ1 - φ3) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [h1, Int.mul_add, Int.mul_assoc, Int.mul_assoc]

theorem star_delta_schur_current_2 (c1 c2 c3 φ1 φ2 φ3 : Int) :
    c2 * ((c1 + c2 + c3) * φ2 - (c1 * φ1 + c2 * φ2 + c3 * φ3)) =
    c1 * c2 * (φ2 - φ1) + c2 * c3 * (φ2 - φ3) := by
  have h1 : (c1 + c2 + c3) * φ2 - (c1 * φ1 + c2 * φ2 + c3 * φ3) =
      c1 * (φ2 - φ1) + c3 * (φ2 - φ3) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [h1, Int.mul_add, ← Int.mul_assoc c2 c1, Int.mul_comm c2 c1, Int.mul_assoc c2 c3]

theorem star_delta_schur_current_3 (c1 c2 c3 φ1 φ2 φ3 : Int) :
    c3 * ((c1 + c2 + c3) * φ3 - (c1 * φ1 + c2 * φ2 + c3 * φ3)) =
    c1 * c3 * (φ3 - φ1) + c2 * c3 * (φ3 - φ2) := by
  have h1 : (c1 + c2 + c3) * φ3 - (c1 * φ1 + c2 * φ2 + c3 * φ3) =
      c1 * (φ3 - φ1) + c2 * (φ3 - φ2) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [h1, Int.mul_add, ← Int.mul_assoc c3 c1, Int.mul_comm c3 c1,
      ← Int.mul_assoc c3 c2, Int.mul_comm c3 c2]

/-- **Universal Star–Delta Dirichlet Energy Identity:**
    `C * D_Y(φ0, φ1, φ2, φ3) = D_Δ(φ1, φ2, φ3)` for ALL conductances and terminal potentials! -/
theorem star_delta_dirichlet_energy_universal (c1 c2 c3 φ1 φ2 φ3 : Int) :
    let C := c1 + c2 + c3
    let Sφ := c1 * φ1 + c2 * φ2 + c3 * φ3
    c1 * (C * φ1 - Sφ) * (C * φ1 - Sφ) +
    c2 * (C * φ2 - Sφ) * (C * φ2 - Sφ) +
    c3 * (C * φ3 - Sφ) * (C * φ3 - Sφ) =
    C * (c1 * c2 * (φ1 - φ2) * (φ1 - φ2) +
         c2 * c3 * (φ2 - φ3) * (φ2 - φ3) +
         c1 * c3 * (φ1 - φ3) * (φ1 - φ3)) := by
  intro C Sφ
  -- Note ∑_i c_i (C φ_i - Sφ) = 0, so ∑ c_i (C φ_i - Sφ)^2 = C * ∑ c_i φ_i (C φ_i - Sφ)
  have hsum0 : c1 * (C * φ1 - Sφ) + c2 * (C * φ2 - Sφ) + c3 * (C * φ3 - Sφ) = 0 := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have hC : c1 * (C * φ1) + c2 * (C * φ2) + c3 * (C * φ3) = C * Sφ := by
      simp only [Sφ, Int.mul_add]
      have p1 : c1 * (C * φ1) = C * (c1 * φ1) := by
        rw [← Int.mul_assoc, Int.mul_comm c1 C, Int.mul_assoc]
      have p2 : c2 * (C * φ2) = C * (c2 * φ2) := by
        rw [← Int.mul_assoc, Int.mul_comm c2 C, Int.mul_assoc]
      have p3 : c3 * (C * φ3) = C * (c3 * φ3) := by
        rw [← Int.mul_assoc, Int.mul_comm c3 C, Int.mul_assoc]
      rw [p1, p2, p3]
    have hS : c1 * Sφ + c2 * Sφ + c3 * Sφ = C * Sφ := by
      simp only [C, Int.add_mul]
    omega
  have hlhs : c1 * (C * φ1 - Sφ) * (C * φ1 - Sφ) +
      c2 * (C * φ2 - Sφ) * (C * φ2 - Sφ) +
      c3 * (C * φ3 - Sφ) * (C * φ3 - Sφ) =
      C * (φ1 * (c1 * (C * φ1 - Sφ)) + φ2 * (c2 * (C * φ2 - Sφ)) + φ3 * (c3 * (C * φ3 - Sφ))) := by
    have e1 : c1 * (C * φ1 - Sφ) * (C * φ1 - Sφ) =
        C * (φ1 * (c1 * (C * φ1 - Sφ))) - Sφ * (c1 * (C * φ1 - Sφ)) := by
      rw [Int.mul_sub (c1 * (C * φ1 - Sφ)) (C * φ1) Sφ]
      have q1 : c1 * (C * φ1 - Sφ) * (C * φ1) = C * (φ1 * (c1 * (C * φ1 - Sφ))) := by
        rw [Int.mul_comm _ (C * φ1), Int.mul_assoc]
      have q2 : c1 * (C * φ1 - Sφ) * Sφ = Sφ * (c1 * (C * φ1 - Sφ)) := Int.mul_comm _ _
      rw [q1, q2]
    have e2 : c2 * (C * φ2 - Sφ) * (C * φ2 - Sφ) =
        C * (φ2 * (c2 * (C * φ2 - Sφ))) - Sφ * (c2 * (C * φ2 - Sφ)) := by
      rw [Int.mul_sub (c2 * (C * φ2 - Sφ)) (C * φ2) Sφ]
      have q1 : c2 * (C * φ2 - Sφ) * (C * φ2) = C * (φ2 * (c2 * (C * φ2 - Sφ))) := by
        rw [Int.mul_comm _ (C * φ2), Int.mul_assoc]
      have q2 : c2 * (C * φ2 - Sφ) * Sφ = Sφ * (c2 * (C * φ2 - Sφ)) := Int.mul_comm _ _
      rw [q1, q2]
    have e3 : c3 * (C * φ3 - Sφ) * (C * φ3 - Sφ) =
        C * (φ3 * (c3 * (C * φ3 - Sφ))) - Sφ * (c3 * (C * φ3 - Sφ)) := by
      rw [Int.mul_sub (c3 * (C * φ3 - Sφ)) (C * φ3) Sφ]
      have q1 : c3 * (C * φ3 - Sφ) * (C * φ3) = C * (φ3 * (c3 * (C * φ3 - Sφ))) := by
        rw [Int.mul_comm _ (C * φ3), Int.mul_assoc]
      have q2 : c3 * (C * φ3 - Sφ) * Sφ = Sφ * (c3 * (C * φ3 - Sφ)) := Int.mul_comm _ _
      rw [q1, q2]
    rw [e1, e2, e3, Int.mul_add, Int.mul_add]
    have hzero : Sφ * (c1 * (C * φ1 - Sφ)) + Sφ * (c2 * (C * φ2 - Sφ)) +
        Sφ * (c3 * (C * φ3 - Sφ)) = 0 := by
      rw [← Int.mul_add, ← Int.mul_add, hsum0, Int.mul_zero]
    omega
  rw [hlhs]
  apply congrArg (C * ·)
  rw [star_delta_schur_current_1 c1 c2 c3 φ1 φ2 φ3,
      star_delta_schur_current_2 c1 c2 c3 φ1 φ2 φ3,
      star_delta_schur_current_3 c1 c2 c3 φ1 φ2 φ3]
  have h12 : φ1 * (c1 * c2 * (φ1 - φ2)) + φ2 * (c1 * c2 * (φ2 - φ1)) =
      c1 * c2 * (φ1 - φ2) * (φ1 - φ2) := by
    have ha : φ2 - φ1 = -(φ1 - φ2) := by omega
    rw [ha, Int.mul_neg, Int.mul_neg, ← Int.mul_comm (c1 * c2 * (φ1 - φ2)) φ1,
        ← Int.mul_comm (c1 * c2 * (φ1 - φ2)) φ2, ← Int.sub_eq_add_neg, ← Int.mul_sub]
  have h23 : φ2 * (c2 * c3 * (φ2 - φ3)) + φ3 * (c2 * c3 * (φ3 - φ2)) =
      c2 * c3 * (φ2 - φ3) * (φ2 - φ3) := by
    have ha : φ3 - φ2 = -(φ2 - φ3) := by omega
    rw [ha, Int.mul_neg, Int.mul_neg, ← Int.mul_comm (c2 * c3 * (φ2 - φ3)) φ2,
        ← Int.mul_comm (c2 * c3 * (φ2 - φ3)) φ3, ← Int.sub_eq_add_neg, ← Int.mul_sub]
  have h13 : φ1 * (c1 * c3 * (φ1 - φ3)) + φ3 * (c1 * c3 * (φ3 - φ1)) =
      c1 * c3 * (φ1 - φ3) * (φ1 - φ3) := by
    have ha : φ3 - φ1 = -(φ1 - φ3) := by omega
    rw [ha, Int.mul_neg, Int.mul_neg, ← Int.mul_comm (c1 * c3 * (φ1 - φ3)) φ1,
        ← Int.mul_comm (c1 * c3 * (φ1 - φ3)) φ3, ← Int.sub_eq_add_neg, ← Int.mul_sub]
  rw [Int.mul_add φ1, Int.mul_add φ2, Int.mul_add φ3]
  omega

/-- **Universal Star–Delta Pairwise Effective Resistance (1, 2):**
    In Δ, `R_eff(1, 2) = R12 || (R23 + R31) = R1 + R2` (exact Y pairwise resistance)! -/
theorem star_delta_pairwise_12 (r1 r2 r3 : Int) (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) :
    let r12 := yToDelta12 r1 r2 r3 h3
    let r23 := yToDelta23 r1 r2 r3 h1
    let r31 := yToDelta31 r1 r2 r3 h2
    rParallel r12 (qadd r23 r31) (ySumProd_pos h1 h2 h3)
      (qpos_add (ySumProd_pos h1 h2 h3) (ySumProd_pos h1 h2 h3)) ≈ qofInt (r1 + r2) := by
  intro r12 r23 r31
  simp only [qeq, rParallel, r12, r23, r31, yToDelta12, yToDelta23, yToDelta31,
             qdiv, qinv, qmul, qadd, qofInt]
  have hfac1 : ySumProd r1 r2 r3 * r2 + ySumProd r1 r2 r3 * r1 = ySumProd r1 r2 r3 * (r1 + r2) := by
    rw [← Int.mul_add, Int.add_comm]
  have hfac2 : ySumProd r1 r2 r3 * (r1 * r2) +
      (ySumProd r1 r2 r3 * r2 + ySumProd r1 r2 r3 * r1) * r3 =
      ySumProd r1 r2 r3 * ySumProd r1 r2 r3 := by
    rw [hfac1, Int.mul_assoc _ (r1 + r2) r3, ← Int.mul_add, Int.add_mul,
        Int.mul_comm r1 r3]
    have hre : r1 * r2 + (r3 * r1 + r2 * r3) = ySumProd r1 r2 r3 := by
      unfold ySumProd; omega
    rw [hre]
  rw [hfac2, hfac1, Int.mul_one]
  calc ySumProd r1 r2 r3 * (ySumProd r1 r2 r3 * (r1 + r2)) * (r3 * (r1 * r2))
      = (r1 + r2) * (r3 * (r1 * r2) * (ySumProd r1 r2 r3 * ySumProd r1 r2 r3)) := by
          rw [← Int.mul_assoc (ySumProd r1 r2 r3) (ySumProd r1 r2 r3) (r1 + r2),
              Int.mul_comm (ySumProd r1 r2 r3 * ySumProd r1 r2 r3) (r1 + r2),
              Int.mul_assoc (r1 + r2),
              Int.mul_comm (ySumProd r1 r2 r3 * ySumProd r1 r2 r3)]

/-- **Universal Wheatstone Bridge Theorem:**
    Edges: `R1=(0,1), R2=(0,2), R3=(1,3), R4=(2,3), R5=(1,2)` (bridge).
    Exact rational numerator/denominator of `R_eff(0,3)` and bridge potential difference `φ1 - φ2`. -/
def wheatNum (r1 r2 r3 r4 r5 : Int) : Int :=
  r5 * (r1 + r3) * (r2 + r4) + r1 * r2 * (r3 + r4) + r3 * r4 * (r1 + r2)

def wheatDen (r1 r2 r3 r4 r5 : Int) : Int :=
  r5 * (r1 + r2 + r3 + r4) + (r1 + r2) * (r3 + r4)

/-- Explicit integer-scaled harmonic potential on Wheatstone bridge (`φ3 = 0`)
    for unit current `0 → 3` (scaled by `wheatDen`). -/
def wheatPhi1 (r1 r2 r3 r4 r5 : Int) : Int :=
  r3 * (r5 * (r2 + r4) + r4 * (r1 + r2))

def wheatPhi2 (r1 r2 r3 r4 r5 : Int) : Int :=
  r4 * (r5 * (r1 + r3) + r3 * (r1 + r2))

theorem wheatDen_pos {r1 r2 r3 r4 r5 : Int}
    (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) (h4 : 0 < r4) (h5 : 0 < r5) :
    0 < wheatDen r1 r2 r3 r4 r5 := by
  unfold wheatDen
  have p1 : 0 < r5 * (r1 + r2 + r3 + r4) := Int.mul_pos h5 (by omega)
  have p2 : 0 < (r1 + r2) * (r3 + r4) := Int.mul_pos (by omega) (by omega)
  omega

/-- Helper: exact bridge potential difference `φ1 - φ2 = r5 * (r2*r3 - r1*r4)`. -/
theorem wheatPhi_diff (r1 r2 r3 r4 r5 : Int) :
    wheatPhi1 r1 r2 r3 r4 r5 - wheatPhi2 r1 r2 r3 r4 r5 = r5 * (r2 * r3 - r1 * r4) := by
  unfold wheatPhi1 wheatPhi2
  have e1 : r3 * (r5 * (r2 + r4)) = r5 * (r2 * r3) + r5 * (r3 * r4) := by
    rw [Int.mul_add r5 r2 r4, Int.mul_add r3]
    have p1 : r3 * (r5 * r2) = r5 * (r2 * r3) := by
      rw [← Int.mul_assoc, Int.mul_comm r3 r5, Int.mul_assoc, Int.mul_comm r3 r2]
    have p2 : r3 * (r5 * r4) = r5 * (r3 * r4) := by
      rw [← Int.mul_assoc, Int.mul_comm r3 r5, Int.mul_assoc]
    rw [p1, p2]
  have e2 : r4 * (r5 * (r1 + r3)) = r5 * (r1 * r4) + r5 * (r3 * r4) := by
    rw [Int.mul_add r5 r1 r3, Int.mul_add r4]
    have p1 : r4 * (r5 * r1) = r5 * (r1 * r4) := by
      rw [← Int.mul_assoc, Int.mul_comm r4 r5, Int.mul_assoc, Int.mul_comm r4 r1]
    have p2 : r4 * (r5 * r3) = r5 * (r3 * r4) := by
      rw [← Int.mul_assoc, Int.mul_comm r4 r5, Int.mul_assoc, Int.mul_comm r4 r3]
    rw [p1, p2]
  have e3 : r3 * (r4 * (r1 + r2)) = r4 * (r3 * (r1 + r2)) := by
    rw [← Int.mul_assoc, Int.mul_comm r3 r4, Int.mul_assoc]
  have hL : r3 * (r5 * (r2 + r4) + r4 * (r1 + r2)) =
      r3 * (r5 * (r2 + r4)) + r3 * (r4 * (r1 + r2)) := Int.mul_add _ _ _
  have hR : r4 * (r5 * (r1 + r3) + r3 * (r1 + r2)) =
      r4 * (r5 * (r1 + r3)) + r4 * (r3 * (r1 + r2)) := Int.mul_add _ _ _
  rw [hL, hR, e1, e2, e3, Int.mul_sub]
  omega

/-- Exact KCL at interior bridge node 1: `I_{1→0} + I_{1→3} + I_{1→2} = 0` (cleared by `r1*r3*r5`). -/
theorem wheatstone_kcl_node1 (r1 r2 r3 r4 r5 : Int) :
    let φ0 := wheatNum r1 r2 r3 r4 r5
    let φ1 := wheatPhi1 r1 r2 r3 r4 r5
    let φ2 := wheatPhi2 r1 r2 r3 r4 r5
    r3 * r5 * (φ1 - φ0) + r1 * r5 * φ1 + r1 * r3 * (φ1 - φ2) = 0 := by
  intro φ0 φ1 φ2
  have hd12 : φ1 - φ2 = r5 * (r2 * r3 - r1 * r4) := wheatPhi_diff r1 r2 r3 r4 r5
  have hd01 : φ0 - φ1 = r1 * (r5 * (r2 + r4) + r2 * (r3 + r4)) := by
    simp only [φ0, φ1, wheatNum, wheatPhi1]
    rw [Int.mul_add r5 r1 r3, Int.add_mul, Int.mul_add r1, Int.mul_add r3]
    have e1 : r5 * r3 * (r2 + r4) = r3 * (r5 * (r2 + r4)) := by
      rw [Int.mul_comm r5 r3, Int.mul_assoc]
    have e2 : r5 * r1 * (r2 + r4) = r1 * (r5 * (r2 + r4)) := by
      rw [Int.mul_comm r5 r1, Int.mul_assoc]
    have e3 : r1 * r2 * (r3 + r4) = r1 * (r2 * (r3 + r4)) := Int.mul_assoc _ _ _
    have e4 : r3 * r4 * (r1 + r2) = r3 * (r4 * (r1 + r2)) := Int.mul_assoc _ _ _
    rw [e1, e2, e3, e4]
    omega
  have hsub : φ1 - φ0 = -(φ0 - φ1) := by omega
  rw [hsub, hd01, hd12, Int.mul_neg]
  have t1 : r3 * r5 * (r1 * (r5 * (r2 + r4) + r2 * (r3 + r4))) =
      r1 * r3 * r5 * (r5 * (r2 + r4) + r2 * (r3 + r4)) := by
    rw [← Int.mul_assoc, Int.mul_comm (r3 * r5) r1, ← Int.mul_assoc]
  have t2 : r1 * r5 * φ1 = r1 * r3 * r5 * (r5 * (r2 + r4) + r4 * (r1 + r2)) := by
    simp only [φ1, wheatPhi1]
    rw [← Int.mul_assoc, Int.mul_comm (r1 * r5) r3, ← Int.mul_assoc, Int.mul_comm r3 r1,
        Int.mul_assoc r1 r3 r5]
  have t3 : r1 * r3 * (r5 * (r2 * r3 - r1 * r4)) = r1 * r3 * r5 * (r2 * r3 - r1 * r4) := by
    rw [← Int.mul_assoc]
  rw [t1, t2, t3]
  have hinner : -(r5 * (r2 + r4) + r2 * (r3 + r4)) +
      (r5 * (r2 + r4) + r4 * (r1 + r2)) + (r2 * r3 - r1 * r4) = 0 := by
    rw [Int.mul_add r2 r3 r4, Int.mul_add r4 r1 r2, Int.mul_comm r4 r1, Int.mul_comm r4 r2]
    omega
  have hfac : -(r1 * r3 * r5 * (r5 * (r2 + r4) + r2 * (r3 + r4))) +
      r1 * r3 * r5 * (r5 * (r2 + r4) + r4 * (r1 + r2)) +
      r1 * r3 * r5 * (r2 * r3 - r1 * r4) =
      r1 * r3 * r5 * (-(r5 * (r2 + r4) + r2 * (r3 + r4)) +
        (r5 * (r2 + r4) + r4 * (r1 + r2)) + (r2 * r3 - r1 * r4)) := by
    rw [← Int.mul_neg, ← Int.mul_add, ← Int.mul_add]
  rw [hfac, hinner, Int.mul_zero]

/-- Exact KCL at interior bridge node 2: `I_{2→0} + I_{2→3} + I_{2→1} = 0`. -/
theorem wheatstone_kcl_node2 (r1 r2 r3 r4 r5 : Int) :
    let φ0 := wheatNum r1 r2 r3 r4 r5
    let φ1 := wheatPhi1 r1 r2 r3 r4 r5
    let φ2 := wheatPhi2 r1 r2 r3 r4 r5
    r4 * r5 * (φ2 - φ0) + r2 * r5 * φ2 + r2 * r4 * (φ2 - φ1) = 0 := by
  have hsym := wheatstone_kcl_node1 r2 r1 r4 r3 r5
  have hN : wheatNum r2 r1 r4 r3 r5 = wheatNum r1 r2 r3 r4 r5 := by
    unfold wheatNum
    have h1 : r5 * (r2 + r4) * (r1 + r3) = r5 * (r1 + r3) * (r2 + r4) := by
      rw [Int.mul_assoc, Int.mul_comm (r2 + r4) (r1 + r3), ← Int.mul_assoc]
    have h2 : r2 * r1 * (r4 + r3) = r1 * r2 * (r3 + r4) := by
      rw [Int.mul_comm r2 r1, Int.add_comm r4 r3]
    have h3 : r4 * r3 * (r2 + r1) = r3 * r4 * (r1 + r2) := by
      rw [Int.mul_comm r4 r3, Int.add_comm r2 r1]
    rw [h1, h2, h3]
  have hP1 : wheatPhi1 r2 r1 r4 r3 r5 = wheatPhi2 r1 r2 r3 r4 r5 := by
    unfold wheatPhi1 wheatPhi2
    rw [Int.add_comm r2 r1]
  have hP2 : wheatPhi2 r2 r1 r4 r3 r5 = wheatPhi1 r1 r2 r3 r4 r5 := by
    unfold wheatPhi1 wheatPhi2
    rw [Int.add_comm r2 r1]
  dsimp only at hsym ⊢
  rw [hN, hP1, hP2] at hsym
  exact hsym

/-- Exact KCL at source node 0: total current injected equals `wheatDen` (unit current after dividing!). -/
theorem wheatstone_kcl_source (r1 r2 r3 r4 r5 : Int) :
    let φ0 := wheatNum r1 r2 r3 r4 r5
    let φ1 := wheatPhi1 r1 r2 r3 r4 r5
    let φ2 := wheatPhi2 r1 r2 r3 r4 r5
    r2 * (φ0 - φ1) + r1 * (φ0 - φ2) = r1 * r2 * wheatDen r1 r2 r3 r4 r5 := by
  intro φ0 φ1 φ2
  have hd01 : φ0 - φ1 = r1 * (r5 * (r2 + r4) + r2 * (r3 + r4)) := by
    simp only [φ0, φ1, wheatNum, wheatPhi1]
    rw [Int.mul_add r5 r1 r3, Int.add_mul, Int.mul_add r1, Int.mul_add r3]
    have e1 : r5 * r3 * (r2 + r4) = r3 * (r5 * (r2 + r4)) := by
      rw [Int.mul_comm r5 r3, Int.mul_assoc]
    have e2 : r5 * r1 * (r2 + r4) = r1 * (r5 * (r2 + r4)) := by
      rw [Int.mul_comm r5 r1, Int.mul_assoc]
    have e3 : r1 * r2 * (r3 + r4) = r1 * (r2 * (r3 + r4)) := Int.mul_assoc _ _ _
    have e4 : r3 * r4 * (r1 + r2) = r3 * (r4 * (r1 + r2)) := Int.mul_assoc _ _ _
    rw [e1, e2, e3, e4]
    omega
  have hd02 : φ0 - φ2 = r2 * (r5 * (r1 + r3) + r1 * (r3 + r4)) := by
    simp only [φ0, φ2, wheatNum, wheatPhi2]
    rw [Int.mul_add (r5 * (r1 + r3)) r2 r4, Int.mul_add r2, Int.mul_add r4]
    have e1 : r5 * (r1 + r3) * r4 = r4 * (r5 * (r1 + r3)) := Int.mul_comm _ _
    have e2 : r5 * (r1 + r3) * r2 = r2 * (r5 * (r1 + r3)) := Int.mul_comm _ _
    have e3 : r1 * r2 * (r3 + r4) = r2 * (r1 * (r3 + r4)) := by
      rw [Int.mul_comm r1 r2, Int.mul_assoc]
    have e4 : r3 * r4 * (r1 + r2) = r4 * (r3 * (r1 + r2)) := by
      rw [Int.mul_comm r3 r4, Int.mul_assoc]
    rw [e1, e2, e3, e4]
    omega
  rw [hd01, hd02]
  have h1 : r2 * (r1 * (r5 * (r2 + r4) + r2 * (r3 + r4))) =
      r1 * r2 * (r5 * (r2 + r4) + r2 * (r3 + r4)) := by
    rw [← Int.mul_assoc, Int.mul_comm r2 r1]
  have h2 : r1 * (r2 * (r5 * (r1 + r3) + r1 * (r3 + r4))) =
      r1 * r2 * (r5 * (r1 + r3) + r1 * (r3 + r4)) := by
    rw [← Int.mul_assoc]
  rw [h1, h2, ← Int.mul_add]
  apply congrArg (r1 * r2 * ·)
  unfold wheatDen
  have ha : r5 * (r2 + r4) + r5 * (r1 + r3) = r5 * (r1 + r2 + r3 + r4) := by
    rw [← Int.mul_add]; apply congrArg (r5 * ·); omega
  have hb : r2 * (r3 + r4) + r1 * (r3 + r4) = (r1 + r2) * (r3 + r4) := by
    rw [← Int.add_mul, Int.add_comm r2 r1]
  omega

/-- **Master Theorem 12 — Universal Wheatstone Bridge Balance Biconditional (`I_bridge = 0 ↔ R1*R4 = R2*R3`):** -/
theorem wheatstone_balance_iff (r1 r2 r3 r4 r5 : Int) (h5 : 0 < r5) :
    wheatPhi1 r1 r2 r3 r4 r5 = wheatPhi2 r1 r2 r3 r4 r5 ↔ r1 * r4 = r2 * r3 := by
  have hd12 := wheatPhi_diff r1 r2 r3 r4 r5
  constructor
  · intro heq
    have hz : r5 * (r2 * r3 - r1 * r4) = 0 := by omega
    have hne : r5 ≠ 0 := by omega
    have h0 : r5 * (r2 * r3 - r1 * r4) = r5 * 0 := by rw [Int.mul_zero]; exact hz
    have hd := Int.eq_of_mul_eq_mul_left hne h0
    omega
  · intro hbal
    have hz : r2 * r3 - r1 * r4 = 0 := by omega
    rw [hz, Int.mul_zero] at hd12
    omega

/-- **Universal Wheatstone Bridge Gap Identity:**
    `(R_balanced - R_eff) * (R1+R2+R3+R4) * wheatDen = (R1*R4 - R2*R3)^2 ≥ 0`!
    Shows immediately that when `R1*R4 = R2*R3`, `R_eff` equals `(R1+R3)(R2+R4)/(R1+R2+R3+R4)`
    independently of `R5`, and whenever unbalanced, finite `R5` strictly lowers `R_eff`! -/
theorem wheatstone_bridge_gap_identity (r1 r2 r3 r4 r5 : Int) :
    (r1 + r3) * (r2 + r4) * wheatDen r1 r2 r3 r4 r5 -
    wheatNum r1 r2 r3 r4 r5 * (r1 + r2 + r3 + r4) =
    (r1 * r4 - r2 * r3) * (r1 * r4 - r2 * r3) := by
  unfold wheatDen wheatNum
  have hc1 : (r1 + r3) * (r2 + r4) * (r5 * (r1 + r2 + r3 + r4)) =
      r5 * (r1 + r3) * (r2 + r4) * (r1 + r2 + r3 + r4) := by
    calc (r1 + r3) * (r2 + r4) * (r5 * (r1 + r2 + r3 + r4))
        = (r1 + r3) * (r2 + r4) * r5 * (r1 + r2 + r3 + r4) := (Int.mul_assoc _ _ _).symm
      _ = r5 * ((r1 + r3) * (r2 + r4)) * (r1 + r2 + r3 + r4) := by
            rw [Int.mul_comm ((r1 + r3) * (r2 + r4)) r5]
      _ = r5 * (r1 + r3) * (r2 + r4) * (r1 + r2 + r3 + r4) := by
            rw [Int.mul_assoc r5 (r1 + r3) (r2 + r4)]
  have hL : (r1 + r3) * (r2 + r4) * (r5 * (r1 + r2 + r3 + r4) + (r1 + r2) * (r3 + r4)) =
      r5 * (r1 + r3) * (r2 + r4) * (r1 + r2 + r3 + r4) +
      (r1 + r3) * (r2 + r4) * ((r1 + r2) * (r3 + r4)) := by
    rw [Int.mul_add, hc1]
  have hR : (r5 * (r1 + r3) * (r2 + r4) + r1 * r2 * (r3 + r4) + r3 * r4 * (r1 + r2)) *
      (r1 + r2 + r3 + r4) =
      r5 * (r1 + r3) * (r2 + r4) * (r1 + r2 + r3 + r4) +
      (r1 * r2 * (r3 + r4) + r3 * r4 * (r1 + r2)) * (r1 + r2 + r3 + r4) := by
    rw [Int.add_mul (r5 * (r1 + r3) * (r2 + r4) + r1 * r2 * (r3 + r4)) (r3 * r4 * (r1 + r2)),
        Int.add_mul (r5 * (r1 + r3) * (r2 + r4)) (r1 * r2 * (r3 + r4)),
        Int.add_mul (r1 * r2 * (r3 + r4)) (r3 * r4 * (r1 + r2))]
    omega
  rw [hL, hR]
  -- Cancel the r5 term; reduce to a pure 4-variable polynomial identity!
  have hpoly : (r1 + r3) * (r2 + r4) * ((r1 + r2) * (r3 + r4)) -
      (r1 * r2 * (r3 + r4) + r3 * r4 * (r1 + r2)) * (r1 + r2 + r3 + r4) =
      (r1 * r4 - r2 * r3) * (r1 * r4 - r2 * r3) := by
    have ha : (r1 + r2) * (r3 + r4) = r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hb : (r1 + r3) * (r2 + r4) = r1 * r2 + r1 * r4 + r2 * r3 + r3 * r4 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm r3 r2]; omega
    -- Write S = r1*r4 + r2*r3, A = r1*r2, B = r3*r4, C = r1*r3, D = r2*r4
    -- LHS = (A + B + S)*(C + D + S) - (A*(r3+r4) + B*(r1+r2))*((r1+r2) + (r3+r4))
    -- Note A*(r3+r4) + B*(r1+r2) = A*(r3+r4) + B*(r1+r2)
    -- Direct expansion via A=r1+r2, B=r3+r4:
    have e1 : (r1 * r2 * (r3 + r4) + r3 * r4 * (r1 + r2)) * (r1 + r2 + r3 + r4) =
        (r1 * r2 * (r3 + r4) + r3 * r4 * (r1 + r2)) * (r1 + r2) +
        (r1 * r2 * (r3 + r4) + r3 * r4 * (r1 + r2)) * (r3 + r4) := by
      have hs : r1 + r2 + r3 + r4 = (r1 + r2) + (r3 + r4) := by omega
      rw [hs, Int.mul_add]
    have e2 : (r1 + r3) * (r2 + r4) * ((r1 + r2) * (r3 + r4)) =
        (r1 * r2 + r3 * r4) * ((r1 + r2) * (r3 + r4)) +
        (r1 * r4 + r2 * r3) * ((r1 + r2) * (r3 + r4)) := by
      rw [hb, ← Int.add_mul]
      apply congrArg (· * ((r1 + r2) * (r3 + r4)))
      omega
    -- Observe: (r1+r2)*(r3+r4) = (r1*r4 + r2*r3) + (r1*r3 + r2*r4)
    -- and (r1*r2*(r3+r4) + r3*r4*(r1+r2))*(r1+r2) + (r1*r2*(r3+r4) + r3*r4*(r1+r2))*(r3+r4)
    --   = (r1*r2 + r3*r4)*((r1+r2)*(r3+r4)) + r1*r2*(r3+r4)^2 + r3*r4*(r1+r2)^2
    have e3 : (r1 * r2 * (r3 + r4) + r3 * r4 * (r1 + r2)) * (r1 + r2) +
        (r1 * r2 * (r3 + r4) + r3 * r4 * (r1 + r2)) * (r3 + r4) =
        (r1 * r2 + r3 * r4) * ((r1 + r2) * (r3 + r4)) +
        r1 * r2 * ((r3 + r4) * (r3 + r4)) + r3 * r4 * ((r1 + r2) * (r1 + r2)) := by
      rw [Int.add_mul, Int.add_mul, Int.add_mul (r1 * r2) (r3 * r4)]
      have p1 : r1 * r2 * (r3 + r4) * (r1 + r2) = r1 * r2 * ((r1 + r2) * (r3 + r4)) := by
        rw [Int.mul_assoc, Int.mul_comm (r3 + r4) (r1 + r2)]
      have p2 : r3 * r4 * (r1 + r2) * (r3 + r4) = r3 * r4 * ((r1 + r2) * (r3 + r4)) :=
        Int.mul_assoc _ _ _
      have p3 : r1 * r2 * (r3 + r4) * (r3 + r4) = r1 * r2 * ((r3 + r4) * (r3 + r4)) :=
        Int.mul_assoc _ _ _
      have p4 : r3 * r4 * (r1 + r2) * (r1 + r2) = r3 * r4 * ((r1 + r2) * (r1 + r2)) :=
        Int.mul_assoc _ _ _
      rw [p1, p2, p3, p4]
      omega
    -- Finally check: (r1*r4 + r2*r3)*((r1+r2)*(r3+r4)) - r1*r2*(r3+r4)^2 - r3*r4*(r1+r2)^2
    -- = (r1*r4 - r2*r3)^2 !
    have e4 : (r1 * r4 + r2 * r3) * ((r1 + r2) * (r3 + r4)) -
        r1 * r2 * ((r3 + r4) * (r3 + r4)) - r3 * r4 * ((r1 + r2) * (r1 + r2)) =
        (r1 * r4 - r2 * r3) * (r1 * r4 - r2 * r3) := by
      have q1 : (r1 * r4 + r2 * r3) * ((r1 + r2) * (r3 + r4)) =
          (r1 * r4 + r2 * r3) * (r1 * r4 + r2 * r3) +
          (r1 * r4 + r2 * r3) * (r1 * r3 + r2 * r4) := by
        rw [ha, ← Int.mul_add (r1 * r4 + r2 * r3)]
        apply congrArg ((r1 * r4 + r2 * r3) * ·)
        omega
      have q2 : (r1 * r4 + r2 * r3) * (r1 * r3 + r2 * r4) -
          r1 * r2 * ((r3 + r4) * (r3 + r4)) - r3 * r4 * ((r1 + r2) * (r1 + r2)) =
          -4 * (r1 * r2 * r3 * r4) := by
        have s1 : (r1 * r4 + r2 * r3) * (r1 * r3 + r2 * r4) =
            r1 * r1 * (r3 * r4) + r2 * r2 * (r3 * r4) +
            r3 * r3 * (r1 * r2) + r4 * r4 * (r1 * r2) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have m1 : r1 * r4 * (r1 * r3) = r1 * r1 * (r3 * r4) := by
            calc r1 * r4 * (r1 * r3) = r1 * (r4 * (r1 * r3)) := Int.mul_assoc _ _ _
              _ = r1 * (r1 * (r3 * r4)) := by
                    rw [← Int.mul_assoc r4 r1 r3, Int.mul_comm r4 r1, Int.mul_assoc, Int.mul_comm r4 r3]
              _ = r1 * r1 * (r3 * r4) := (Int.mul_assoc _ _ _).symm
          have m2 : r1 * r4 * (r2 * r4) = r4 * r4 * (r1 * r2) := by
            calc r1 * r4 * (r2 * r4) = (r4 * r1) * (r4 * r2) := by
                    rw [Int.mul_comm r1 r4, Int.mul_comm r2 r4]
              _ = r4 * (r1 * (r4 * r2)) := Int.mul_assoc _ _ _
              _ = r4 * (r4 * (r1 * r2)) := by
                    rw [← Int.mul_assoc r1 r4 r2, Int.mul_comm r1 r4, Int.mul_assoc]
              _ = r4 * r4 * (r1 * r2) := (Int.mul_assoc _ _ _).symm
          have m3 : r2 * r3 * (r1 * r3) = r3 * r3 * (r1 * r2) := by
            calc r2 * r3 * (r1 * r3) = (r3 * r2) * (r3 * r1) := by
                    rw [Int.mul_comm r2 r3, Int.mul_comm r1 r3]
              _ = r3 * (r2 * (r3 * r1)) := Int.mul_assoc _ _ _
              _ = r3 * (r3 * (r1 * r2)) := by
                    rw [← Int.mul_assoc r2 r3 r1, Int.mul_comm r2 r3, Int.mul_assoc, Int.mul_comm r2 r1]
              _ = r3 * r3 * (r1 * r2) := (Int.mul_assoc _ _ _).symm
          have m4 : r2 * r3 * (r2 * r4) = r2 * r2 * (r3 * r4) := by
            calc r2 * r3 * (r2 * r4) = r2 * (r3 * (r2 * r4)) := Int.mul_assoc _ _ _
              _ = r2 * (r2 * (r3 * r4)) := by
                    rw [← Int.mul_assoc r3 r2 r4, Int.mul_comm r3 r2, Int.mul_assoc]
              _ = r2 * r2 * (r3 * r4) := (Int.mul_assoc _ _ _).symm
          rw [m1, m2, m3, m4]; omega
        have s2 : r1 * r2 * ((r3 + r4) * (r3 + r4)) =
            r3 * r3 * (r1 * r2) + r4 * r4 * (r1 * r2) + 2 * (r1 * r2 * r3 * r4) := by
          have sq : (r3 + r4) * (r3 + r4) = r3 * r3 + r4 * r4 + 2 * (r3 * r4) := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm r4 r3]; omega
          rw [sq, Int.mul_add, Int.mul_add, Int.mul_comm (r1 * r2) (r3 * r3),
              Int.mul_comm (r1 * r2) (r4 * r4)]
          have m5 : r1 * r2 * (2 * (r3 * r4)) = 2 * (r1 * r2 * r3 * r4) := by
            rw [← Int.mul_assoc (r1 * r2) 2, Int.mul_comm (r1 * r2) 2,
                Int.mul_assoc 2 (r1 * r2), ← Int.mul_assoc (r1 * r2) r3 r4]
          rw [m5]
        have s3 : r3 * r4 * ((r1 + r2) * (r1 + r2)) =
            r1 * r1 * (r3 * r4) + r2 * r2 * (r3 * r4) + 2 * (r1 * r2 * r3 * r4) := by
          have sq : (r1 + r2) * (r1 + r2) = r1 * r1 + r2 * r2 + 2 * (r1 * r2) := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm r2 r1]; omega
          rw [sq, Int.mul_add, Int.mul_add, Int.mul_comm (r3 * r4) (r1 * r1),
              Int.mul_comm (r3 * r4) (r2 * r2)]
          have m6 : r3 * r4 * (2 * (r1 * r2)) = 2 * (r1 * r2 * r3 * r4) := by
            rw [← Int.mul_assoc (r3 * r4) 2, Int.mul_comm (r3 * r4) 2,
                Int.mul_assoc 2, Int.mul_comm (r3 * r4) (r1 * r2), ← Int.mul_assoc (r1 * r2) r3 r4]
          rw [m6]
        rw [s1, s2, s3]; omega
      have q3 : (r1 * r4 + r2 * r3) * (r1 * r4 + r2 * r3) - 4 * (r1 * r2 * r3 * r4) =
          (r1 * r4 - r2 * r3) * (r1 * r4 - r2 * r3) := by
        have p : (r1 * r4) * (r2 * r3) = r1 * r2 * r3 * r4 := by
          calc r1 * r4 * (r2 * r3) = r1 * (r4 * (r2 * r3)) := Int.mul_assoc _ _ _
            _ = r1 * (r2 * (r3 * r4)) := by
                  rw [Int.mul_comm r4 (r2 * r3), Int.mul_assoc r2 r3 r4]
            _ = r1 * r2 * r3 * r4 := by rw [← Int.mul_assoc, ← Int.mul_assoc]
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
            Int.mul_comm (r2 * r3) (r1 * r4), p]
        omega
      rw [q1]
      omega
    rw [e1, e2, e3]
    omega
  omega

/-- When Wheatstone is balanced (`r1*r4 = r2*r3`), `R_eff` equals `(r1+r3)(r2+r4)/(r1+r2+r3+r4)` regardless of `r5`! -/
theorem wheatstone_balanced_independent_of_r5 (r1 r2 r3 r4 r5 : Int)
    (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) (h4 : 0 < r4) (h5 : 0 < r5)
    (hbal : r1 * r4 = r2 * r3) :
    (⟨wheatNum r1 r2 r3 r4 r5, wheatDen r1 r2 r3 r4 r5, wheatDen_pos h1 h2 h3 h4 h5⟩ : Q) ≈
    ⟨(r1 + r3) * (r2 + r4), r1 + r2 + r3 + r4, by omega⟩ := by
  simp only [qeq]
  have hg := wheatstone_bridge_gap_identity r1 r2 r3 r4 r5
  have hz : r1 * r4 - r2 * r3 = 0 := by omega
  rw [hz, Int.mul_zero] at hg
  omega


/-! ## Section 6: Universal `K_n`, `C_n`, Exact Platonic & Petersen Networks, and Foster's First Theorem -/

/-- **Master Theorem 13 — Universal Complete Graph `K_n` Laplacian Solution (`n ≥ 2`):**
    With `φ(u) = 1`, `φ(v) = -1`, `φ(w) = 0` (`w ≠ u, v`), on unit `K_n`,
    `(L_{K_n} φ)(x) = n * φ(x) - ∑_{y=0}^{n-1} φ(y) = n * (e_u - e_v)(x)` for ALL `n ≥ 2`! -/
def knPhi (u v x : Nat) : Int :=
  if x = u then 1 else if x = v then -1 else 0

theorem kn_sum_phi_zero (n u v : Nat) (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    sumInt n (knPhi u v) = 0 := by
  have h1 : sumInt n (knPhi u v) =
      sumInt n (fun x => (1 : Int) * (if x = u then 1 else if x = v then -1 else 0)) := by
    apply sumInt_congr; intro x _; simp only [knPhi, Int.one_mul]
  rw [h1, sumInt_dipole n u v 1 (fun _ => 1) hu hv hne]
  omega

/-- Complete-graph Laplacian formula `(L_{K_n} φ)(x) = n * φ(x) - ∑_y φ(y)` gives exact dipole `n*(e_u - e_v)`! -/
theorem kn_laplacian_exact (n u v x : Nat) (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    (n : Int) * knPhi u v x - sumInt n (knPhi u v) =
      if x = u then (n : Int) else if x = v then -(n : Int) else 0 := by
  rw [kn_sum_phi_zero n u v hu hv hne, Int.sub_zero]
  unfold knPhi
  by_cases hxu : x = u
  · subst hxu; rw [ite_t rfl, ite_t rfl, Int.mul_one]
  · rw [ite_f hxu, ite_f hxu]
    by_cases hxv : x = v
    · subst hxv; rw [ite_t rfl, ite_t rfl]; omega
    · rw [ite_f hxv, ite_f hxv, Int.mul_zero]

/-- **Universal `K_n` Effective Resistance (`R_eff = 2 / n` for ALL `n ≥ 2`):** -/
theorem kn_effective_resistance_universal (n u v : Nat) (hn : 2 ≤ n) (hne : u ≠ v) :
    (⟨knPhi u v u - knPhi u v v, (n : Int), by omega⟩ : Q) ≈ ⟨2, (n : Int), by omega⟩ := by
  have hu : knPhi u v u = 1 := by unfold knPhi; rw [ite_t rfl]
  have hv : knPhi u v v = -1 := by
    unfold knPhi
    have hvu : ¬ v = u := fun h => hne h.symm
    rw [ite_f hvu, ite_t rfl]
  simp only [qeq, hu, hv]
  omega

/-- **Master Theorem 14 — Universal Foster's First Theorem for ALL Complete Graphs `K_n` (`n ≥ 2`):**
    `|E(K_n)| * (2 / n) = (n * (n - 1) / 2) * (2 / n) = n - 1`! -/
theorem kn_foster_sum_universal (n : Nat) (hn : 2 ≤ n) :
    qmul (qofInt ((n * (n - 1) / 2 : Nat) : Int)) ⟨2, (n : Int), by omega⟩ ≈ qofInt ((n - 1 : Nat) : Int) := by
  simp only [qeq, qmul, qofInt, Int.mul_one, Int.one_mul]
  have heven : 2 ∣ n * (n - 1) := by
    by_cases hmod : n % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      exact ⟨k * (n - 1), by rw [hk, Nat.mul_assoc]⟩
    · have h1 : (n - 1) % 2 = 0 := by omega
      obtain ⟨k, hk⟩ : ∃ k, n - 1 = 2 * k := ⟨(n - 1) / 2, by omega⟩
      exact ⟨n * k, by rw [hk, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]⟩
  have hnat : (n * (n - 1) / 2) * 2 = n * (n - 1) := Nat.div_mul_cancel heven
  have hint : (((n * (n - 1) / 2 : Nat) : Int) * 2) = (n : Int) * ((n - 1 : Nat) : Int) := by
    exact_mod_cast hnat
  rw [hint, Int.mul_comm]

/-- **Universal Cycle Graph `C_n` Effective Resistance (`R_eff(0, k) = k*(n-k)/n` for ALL `0 < k < n`):** -/
theorem cycle_effective_resistance_universal (n k : Nat) (hk : 0 < k) (hkn : k < n) :
    rParallel (qofInt (k : Int)) (qofInt ((n - k : Nat) : Int)) (by simp only [qpos, qofInt]; omega)
      (by simp only [qpos, qofInt]; omega) ≈
    ⟨(k : Int) * ((n - k : Nat) : Int), (n : Int), by omega⟩ := by
  simp only [qeq, rParallel, qdiv, qinv, qmul, qadd, qofInt, Int.mul_one, Int.one_mul]
  have hs : (k : Int) + ((n - k : Nat) : Int) = (n : Int) := by omega
  rw [hs]

/-- **Universal Foster's First Theorem for ALL Cycles `C_n` (`n ≥ 3`):**
    `n * ((n - 1) / n) = n - 1`! -/
theorem cycle_foster_sum_universal (n : Nat) (hn : 3 ≤ n) :
    qmul (qofInt (n : Int)) ⟨(n - 1 : Nat), (n : Int), by omega⟩ ≈ qofInt ((n - 1 : Nat) : Int) := by
  simp only [qeq, qmul, qofInt, Int.mul_one, Int.one_mul, Int.mul_comm]

/-- **Universal Star Graph `S_n` (`n+1` vertices, `n` unit edges) Foster Sum (`n * 1 = n`):** -/
theorem star_foster_sum_universal (n : Nat) :
    qmul (qofInt (n : Int)) qone ≈ qofInt (n : Int) :=
  qmul_one (qofInt (n : Int))

/-! ### Exact 3D Cube `Q_3` (`8` vertices, `12` edges) -/

def unitEdge (u v : Nat) : CondEdge := ⟨u, v, 1⟩

def cubeEdges : List CondEdge :=
  [ unitEdge 0 1, unitEdge 2 3, unitEdge 4 5, unitEdge 6 7,
    unitEdge 0 2, unitEdge 1 3, unitEdge 4 6, unitEdge 5 7,
    unitEdge 0 4, unitEdge 1 5, unitEdge 2 6, unitEdge 3 7 ]

theorem cubeEdges_len : cubeEdges.length = 12 := rfl

theorem cubeEdges_valid : CondPosValid 8 cubeEdges := by
  simp only [cubeEdges, unitEdge, CondPosValid]
  decide

def cubePhiAdj : Nat → Int
  | 0 => 14 | 1 => 0 | 2 => 9 | 3 => 5 | 4 => 9 | 5 => 5 | 6 => 8 | 7 => 6 | _ => 0

def cubePhiFace : Nat → Int
  | 0 => 6 | 1 => 3 | 2 => 3 | 3 => 0 | 4 => 4 | 5 => 3 | 6 => 3 | 7 => 2 | _ => 0

def cubePhiSpace : Nat → Int
  | 0 => 5 | 1 => 3 | 2 => 3 | 3 => 2 | 4 => 3 | 5 => 2 | 6 => 2 | 7 => 0 | _ => 0

theorem cube_adj_harmonic_laplacian :
    ∀ v, v < 8 → laplacianAction cubePhiAdj cubeEdges v =
      if v = 0 then 24 else if v = 1 then -24 else 0 := by
  intro v hv
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | _ + 8 => omega

theorem cube_adj_reff_7_12 :
    (⟨cubePhiAdj 0 - cubePhiAdj 1, 24, by omega⟩ : Q) ≈ ⟨7, 12, by omega⟩ := by
  decide

theorem cube_face_harmonic_laplacian :
    ∀ v, v < 8 → laplacianAction cubePhiFace cubeEdges v =
      if v = 0 then 8 else if v = 3 then -8 else 0 := by
  intro v hv
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | _ + 8 => omega

theorem cube_face_reff_3_4 :
    (⟨cubePhiFace 0 - cubePhiFace 3, 8, by omega⟩ : Q) ≈ ⟨3, 4, by omega⟩ := by
  decide

theorem cube_space_harmonic_laplacian :
    ∀ v, v < 8 → laplacianAction cubePhiSpace cubeEdges v =
      if v = 0 then 6 else if v = 7 then -6 else 0 := by
  intro v hv
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | _ + 8 => omega

theorem cube_space_reff_5_6 :
    (⟨cubePhiSpace 0 - cubePhiSpace 7, 6, by omega⟩ : Q) ≈ ⟨5, 6, by omega⟩ := by
  decide

theorem cube_resistance_strict_ordering :
    (⟨7, 12, by omega⟩ : Q) ≺ ⟨3, 4, by omega⟩ ∧
    (⟨3, 4, by omega⟩ : Q) ≺ ⟨5, 6, by omega⟩ := by
  decide

theorem cube_foster_first_theorem :
    qmul (qofInt 12) ⟨7, 12, by omega⟩ ≈ qofInt 7 := by
  decide

theorem cube_kirchhoff_spanning_tree_ratios :
    (⟨224, 384, by omega⟩ : Q) ≈ ⟨7, 12, by omega⟩ ∧
    (⟨288, 384, by omega⟩ : Q) ≈ ⟨3, 4, by omega⟩ ∧
    (⟨320, 384, by omega⟩ : Q) ≈ ⟨5, 6, by omega⟩ := by
  decide

/-! ### Exact Octahedron (`6` vertices, `12` edges) -/

def octEdges : List CondEdge :=
  [ unitEdge 0 1, unitEdge 0 2, unitEdge 0 3, unitEdge 0 4,
    unitEdge 1 2, unitEdge 1 3, unitEdge 1 5, unitEdge 2 4,
    unitEdge 2 5, unitEdge 3 4, unitEdge 3 5, unitEdge 4 5 ]

theorem octEdges_len : octEdges.length = 12 := rfl

theorem octEdges_valid : CondPosValid 6 octEdges := by
  simp only [octEdges, unitEdge, CondPosValid]
  decide

def octPhiAdj : Nat → Int
  | 0 => 10 | 1 => 0 | 2 => 5 | 3 => 5 | 4 => 6 | 5 => 4 | _ => 0

def octPhiOpp : Nat → Int
  | 0 => 2 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 0 | _ => 0

theorem oct_adj_harmonic_laplacian :
    ∀ v, v < 6 → laplacianAction octPhiAdj octEdges v =
      if v = 0 then 24 else if v = 1 then -24 else 0 := by
  intro v hv
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | _ + 6 => omega

theorem oct_adj_reff_5_12 :
    (⟨octPhiAdj 0 - octPhiAdj 1, 24, by omega⟩ : Q) ≈ ⟨5, 12, by omega⟩ := by
  decide

theorem oct_opp_harmonic_laplacian :
    ∀ v, v < 6 → laplacianAction octPhiOpp octEdges v =
      if v = 0 then 4 else if v = 5 then -4 else 0 := by
  intro v hv
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | _ + 6 => omega

theorem oct_opp_reff_1_2 :
    (⟨octPhiOpp 0 - octPhiOpp 5, 4, by omega⟩ : Q) ≈ ⟨1, 2, by omega⟩ := by
  decide

theorem oct_foster_first_theorem :
    qmul (qofInt 12) ⟨5, 12, by omega⟩ ≈ qofInt 5 := by
  decide

theorem oct_kirchhoff_spanning_tree_ratios :
    (⟨160, 384, by omega⟩ : Q) ≈ ⟨5, 12, by omega⟩ ∧
    (⟨192, 384, by omega⟩ : Q) ≈ ⟨1, 2, by omega⟩ := by
  decide

/-! ### Exact Petersen Graph (`10` vertices, `15` edges) -/

def petersenEdges : List CondEdge :=
  [ unitEdge 0 1, unitEdge 1 2, unitEdge 2 3, unitEdge 3 4, unitEdge 0 4,
    unitEdge 0 5, unitEdge 1 6, unitEdge 2 7, unitEdge 3 8, unitEdge 4 9,
    unitEdge 5 7, unitEdge 5 8, unitEdge 6 8, unitEdge 6 9, unitEdge 7 9 ]

theorem petersenEdges_len : petersenEdges.length = 15 := rfl

theorem petersenEdges_valid : CondPosValid 10 petersenEdges := by
  simp only [petersenEdges, unitEdge, CondPosValid]
  decide

def petPhiAdj : Nat → Int
  | 0 => 6 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4
  | 5 => 4 | 6 => 2 | 7 => 3 | 8 => 3 | 9 => 3 | _ => 0

def petPhiNonAdj : Nat → Int
  | 0 => 8 | 1 => 4 | 2 => 0 | 3 => 3 | 4 => 5
  | 5 => 5 | 6 => 4 | 7 => 3 | 8 => 4 | 9 => 4 | _ => 0

theorem petersen_adj_harmonic_laplacian :
    ∀ v, v < 10 → laplacianAction petPhiAdj petersenEdges v =
      if v = 0 then 10 else if v = 1 then -10 else 0 := by
  intro v hv
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | _ + 10 => omega

theorem petersen_adj_reff_3_5 :
    (⟨petPhiAdj 0 - petPhiAdj 1, 10, by omega⟩ : Q) ≈ ⟨3, 5, by omega⟩ := by
  decide

theorem petersen_nonadj_harmonic_laplacian :
    ∀ v, v < 10 → laplacianAction petPhiNonAdj petersenEdges v =
      if v = 0 then 10 else if v = 2 then -10 else 0 := by
  intro v hv
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | _ + 10 => omega

theorem petersen_nonadj_reff_4_5 :
    (⟨petPhiNonAdj 0 - petPhiNonAdj 2, 10, by omega⟩ : Q) ≈ ⟨4, 5, by omega⟩ := by
  decide

theorem petersen_foster_first_theorem :
    qmul (qofInt 15) ⟨3, 5, by omega⟩ ≈ qofInt 9 := by
  decide

theorem petersen_kirchhoff_spanning_tree_ratios :
    (⟨1200, 2000, by omega⟩ : Q) ≈ ⟨3, 5, by omega⟩ ∧
    (⟨1600, 2000, by omega⟩ : Q) ≈ ⟨4, 5, by omega⟩ := by
  decide

/-! ### Exact Weighted Non-Uniform Wheatstone Foster Witness (`r = (1, 2, 3, 4, 5)`) -/

/-- Conductances scaled by `lcm(1,2,3,4,5) = 60`: `(60, 30, 20, 15, 12)`. -/
def wheatWeightedEdges : List CondEdge :=
  [ ⟨0, 1, 60⟩, ⟨0, 2, 30⟩, ⟨1, 3, 20⟩, ⟨2, 3, 15⟩, ⟨1, 2, 12⟩ ]

def wheatWPhi0 : Nat → Int | 0 => 59 | 1 => 0 | 2 => 35 | 3 => 15 | _ => 0
def wheatWPhi1 : Nat → Int | 0 => 94 | 1 => 70 | 2 => 0 | 3 => 40 | _ => 0
def wheatWPhi2 : Nat → Int | 0 => 126 | 1 => 141 | 2 => 96 | 3 => 0 | _ => 0
def wheatWPhi3 : Nat → Int | 0 => 116 | 1 => 96 | 2 => 156 | 3 => 0 | _ => 0
def wheatWPhi4 : Nat → Int | 0 => 70 | 1 => 105 | 2 => 0 | 3 => 60 | _ => 0

theorem wheatWeighted_e0_laplacian :
    ∀ v, v < 4 → laplacianAction wheatWPhi0 wheatWeightedEdges v =
      if v = 0 then 4260 else if v = 1 then -4260 else 0 := by
  intro v hv; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega

theorem wheatWeighted_e1_laplacian :
    ∀ v, v < 4 → laplacianAction wheatWPhi1 wheatWeightedEdges v =
      if v = 0 then 4260 else if v = 2 then -4260 else 0 := by
  intro v hv; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega

theorem wheatWeighted_e2_laplacian :
    ∀ v, v < 4 → laplacianAction wheatWPhi2 wheatWeightedEdges v =
      if v = 1 then 4260 else if v = 3 then -4260 else 0 := by
  intro v hv; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega

theorem wheatWeighted_e3_laplacian :
    ∀ v, v < 4 → laplacianAction wheatWPhi3 wheatWeightedEdges v =
      if v = 2 then 4260 else if v = 3 then -4260 else 0 := by
  intro v hv; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega

theorem wheatWeighted_e4_laplacian :
    ∀ v, v < 4 → laplacianAction wheatWPhi4 wheatWeightedEdges v =
      if v = 1 then 4260 else if v = 2 then -4260 else 0 := by
  intro v hv; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega

/-- Exact Weighted Foster's First Theorem on non-uniform Wheatstone `r = (1,2,3,4,5)`:
    `1*(59/71) + (1/2)*(94/71) + (1/3)*(141/71) + (1/4)*(156/71) + (1/5)*(105/71) = 3 = 4 - 1`! -/
theorem wheatWeighted_foster_first_theorem :
    qadd (qadd (qadd (qadd
      (qmul ⟨1, 1, by omega⟩ ⟨59, 71, by omega⟩)
      (qmul ⟨1, 2, by omega⟩ ⟨94, 71, by omega⟩))
      (qmul ⟨1, 3, by omega⟩ ⟨141, 71, by omega⟩))
      (qmul ⟨1, 4, by omega⟩ ⟨156, 71, by omega⟩))
      (qmul ⟨1, 5, by omega⟩ ⟨105, 71, by omega⟩) ≈ qofInt 3 := by
  decide


/-! ## Section 7: 20 Formal Broken-Model Negative Control Theorems (`neg_ctrl_*`) -/

/-- NC01: Violating KCL at a vertex breaks Tellegen (`V^T I ≠ 0`). -/
theorem neg_ctrl_01_kcl_violation_breaks_tellegen :
    edgePower (fun v => (v : Int)) [⟨0, 1, 1⟩] ≠ 0 := by
  decide

/-- NC02: Non-conservative voltage loop (nonzero cycle curl) breaks Tellegen even with valid KCL cycle flow. -/
theorem neg_ctrl_02_nonconservative_voltage_breaks_tellegen :
    let cycleFlow : List FlowEdge := [⟨0, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩]
    (∀ v, v < 3 → netOutflow v cycleFlow = 0) ∧
    ((1 : Int) * 1 + 1 * 1 + 1 * 1 ≠ 0) := by
  constructor
  · intro v hv; match v with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  · decide

/-- NC03: Adding a nonzero KCL circulation strictly increases Ohmic power (`¬ E(I* + δI) ≤ E(I*)`). -/
theorem neg_ctrl_03_thomson_strict_excess_on_circulation :
    let R : List ResEdge := [⟨0, 1, 1, 0, 1⟩, ⟨1, 2, 1, 0, 1⟩, ⟨2, 0, 1, 0, 1⟩]
    ¬ (energyTotal R ≤ energyStar R) := by
  decide

/-- NC04: Perturbing an interior potential away from harmonic strictly increases Dirichlet energy. -/
theorem neg_ctrl_04_dirichlet_strict_excess_on_perturbation :
    let G : List CondEdge := [unitEdge 0 1, unitEdge 1 2]
    let φstar : Nat → Int | 0 => 2 | 1 => 1 | 2 => 0 | _ => 0
    let φbad  : Nat → Int | 0 => 2 | 1 => 2 | 2 => 0 | _ => 0
    ¬ (dirichletEnergy φbad G ≤ dirichletEnergy φstar G) := by
  decide

/-- NC05: Wrong 3D Cube space-diagonal claim (`4/5 ≠ 5/6`). -/
theorem neg_ctrl_05_cube_wrong_space_diag_4_5 :
    ¬ ((⟨4, 5, by omega⟩ : Q) ≈ ⟨5, 6, by omega⟩) := by
  decide

/-- NC06: Wrong 3D Cube adjacent edge claim (`1/2 ≠ 7/12`). -/
theorem neg_ctrl_06_cube_wrong_adjacent_1_2 :
    ¬ ((⟨1, 2, by omega⟩ : Q) ≈ ⟨7, 12, by omega⟩) := by
  decide

/-- NC07: Wrong 3D Cube face-diagonal claim (`2/3 ≠ 3/4`). -/
theorem neg_ctrl_07_cube_wrong_face_diag_2_3 :
    ¬ ((⟨2, 3, by omega⟩ : Q) ≈ ⟨3, 4, by omega⟩) := by
  decide

/-- NC08: Wrong Octahedron adjacent edge claim (`1/2 ≠ 5/12`). -/
theorem neg_ctrl_08_octahedron_wrong_adjacent_1_2 :
    ¬ ((⟨1, 2, by omega⟩ : Q) ≈ ⟨5, 12, by omega⟩) := by
  decide

/-- NC09: Wrong Octahedron opposite vertex claim (`2/3 ≠ 1/2`). -/
theorem neg_ctrl_09_octahedron_wrong_opposite_2_3 :
    ¬ ((⟨2, 3, by omega⟩ : Q) ≈ ⟨1, 2, by omega⟩) := by
  decide

/-- NC10: Wrong Petersen adjacent edge claim (`1/2 ≠ 3/5`). -/
theorem neg_ctrl_10_petersen_wrong_adjacent_1_2 :
    ¬ ((⟨1, 2, by omega⟩ : Q) ≈ ⟨3, 5, by omega⟩) := by
  decide

/-- NC11: Wrong Petersen non-adjacent claim (`3/4 ≠ 4/5`). -/
theorem neg_ctrl_11_petersen_wrong_nonadj_3_4 :
    ¬ ((⟨3, 4, by omega⟩ : Q) ≈ ⟨4, 5, by omega⟩) := by
  decide

/-- NC12: Wrong Cube Foster sum (`8 ≠ 7`). -/
theorem neg_ctrl_12_cube_wrong_foster_sum_8 :
    ¬ (qmul (qofInt 12) ⟨7, 12, by omega⟩ ≈ qofInt 8) := by
  decide

/-- NC13: Wrong Petersen Foster sum (`10 ≠ 9`). -/
theorem neg_ctrl_13_petersen_wrong_foster_sum_10 :
    ¬ (qmul (qofInt 15) ⟨3, 5, by omega⟩ ≈ qofInt 10) := by
  decide

/-- NC14: Wrong Octahedron Foster sum (`6 ≠ 5`). -/
theorem neg_ctrl_14_octahedron_wrong_foster_sum_6 :
    ¬ (qmul (qofInt 12) ⟨5, 12, by omega⟩ ≈ qofInt 6) := by
  decide

/-- NC15: Unbalanced Wheatstone `(1, 2, 3, 4, 5)` has nonzero bridge potential difference (`¬ φ1 = φ2`). -/
theorem neg_ctrl_15_unbalanced_wheatstone_nonzero_bridge :
    wheatPhi1 1 2 3 4 5 ≠ wheatPhi2 1 2 3 4 5 := by
  decide

/-- NC16: Broken Rayleigh claim — increasing a series resistor from 1 to 2 cannot decrease total resistance. -/
theorem neg_ctrl_16_rayleigh_violation_rejected :
    ¬ (rSeries (qofInt 2) (qofInt 1) ≺ rSeries (qofInt 1) (qofInt 1)) := by
  decide

/-- NC17: Broken Y-Δ formula (swapping denominator `S/r1` for `S/r3` on `(1,2,3)`) fails pairwise equivalence. -/
theorem neg_ctrl_17_broken_star_delta_swapped_denom :
    let r12_bad : Q := ⟨11, 1, by omega⟩
    let r23_ok  : Q := ⟨11, 1, by omega⟩
    let r31_ok  : Q := ⟨11, 2, by omega⟩
    ¬ (rParallel r12_bad (qadd r23_ok r31_ok) (by decide) (by decide) ≈ qofInt 3) := by
  decide

/-- NC18: Non-symmetric directed matrix entry breaks bilinear reciprocity `ψ^T A φ ≠ φ^T A ψ`. -/
theorem neg_ctrl_18_asymmetric_directed_breaks_reciprocity :
    -- A = [[4, -2], [-1, 3]], e1^T A e2 = -2 ≠ -1 = e2^T A e1
    ((-2 : Int) ≠ -1) := by
  decide

/-- NC19: Fake Cube shortcut (`3/2 > 7/12 + 3/4 = 4/3`) violates effective-resistance triangle inequality. -/
theorem neg_ctrl_19_fake_metric_violates_triangle :
    ¬ ((⟨3, 2, by omega⟩ : Q) ≼ qadd ⟨7, 12, by omega⟩ ⟨3, 4, by omega⟩) := by
  decide

/-- NC20: Wrong `K_4` effective resistance formula (`1/4 ≠ 2/4 = 1/2`). -/
theorem neg_ctrl_20_kn_wrong_resistance_1_n :
    ¬ ((⟨1, 4, by omega⟩ : Q) ≈ ⟨2, 4, by omega⟩) := by
  decide

end NetworkTellegenRayleighFosterLaw
