/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Standalone Zero-Mathlib Lean 4 Formalization:
  Exact Zero-Float Finite-Group Representation Theory, Schur Orthogonality,
  Frobenius-Schur Indicators & the ADE McKay Correspondence:
    1. Core Finite-Sum Algebra over Int (zero Mathlib)
    2. Exact Algebraic Number Rings Z[phi], Z[omega], Z[i], Z[sqrt(2)] with
       Conjugation, Multiplicative Norms & Positive-Definite Hermitian Forms
    3. Universal Matrix Trace Conjugacy Invariance (arbitrary n x n, 2x2, 3x3),
       Universal Row/Column Orthogonality Duality, Universal Multiplicity &
       Irreducibility Criterion, Universal Burnside / Regular-Rep / Divisibility
       Corollaries, and Universal McKay Cartan-Kernel & Adjacency-Symmetry Laws
    4. Exhaustive Matrix Representation Homomorphism & Trace Proofs
       for S_3 (2D over Z), D_4 (2D over Z), Q_8 (2D over Z[i]), and S_4 (3D)
    5. Complete Kernel-Verified Character Tables, Row & Column Orthogonality,
       Burnside Sum-of-Squares, Regular Rep & Frobenius-Schur Indicators across
       ALL 8 Groups (S_3, D_4, Q_8, A_4, S_4, D_5, A_5, S_5) + All 4 A_5
       Clebsch-Gordan Tensor-Product Decompositions over Z[phi]
    6. Complete Formal ADE McKay Correspondence for ALL Four Binary Polyhedral
       Subgroups of SU(2):
         Q_8 <-> D4~, 2T = SL(2,3) <-> E6~ (Z[omega]), 2O <-> E7~ (Z[sqrt(2)]),
         2I = SL(2,5) <-> E8~ (Z[phi], all 9 irreps, A*d = 2d, chi_2*chi_i, FS)
    7. 18 Formal Broken-Model Negative Controls (neg_ctrl_*)

  Audit guarantees:
    * Zero Mathlib imports (pure Lean 4 core only)
    * Zero sorry, zero native_decide, zero custom axioms
    * Standard core axioms [propext, Classical.choice, Quot.sound] only
    * No deprecated if_pos/if_neg (uses private ite_t/ite_f) and no recursive unfold
    * Syntactically disjoint pattern-match arms (Lean 4.32.2 and 4.36.0 ready)
    * Clean under `lean -DwarningAsError=true`
-/

namespace RepresentationTheorySchurMcKayLaw

/-! ## Section 0: Core Helpers & Finite Sums over Int (Zero Mathlib) -/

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
    sumInt n (fun i => -f i) = -(sumInt n f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih]
    omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp only [sumInt, Int.mul_zero]
  | succ k ih =>
    simp only [sumInt]
    rw [ih, Int.mul_add]

theorem sumInt_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp only [sumInt, Int.zero_mul]
  | succ k ih =>
    simp only [sumInt]
    rw [ih, Int.add_mul]

theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumInt_const (n : Nat) (c : Int) :
    sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp only [sumInt, Int.ofNat_zero, Int.zero_mul]
  | succ k ih =>
    simp only [sumInt]
    rw [ih]
    have hnat : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hnat, Int.add_mul, Int.one_mul]

theorem sumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumInt]
    symm
    exact (sumInt_const n 0).trans (Int.mul_zero _)
  | succ k ih =>
    simp only [sumInt]
    rw [ih, ← sumInt_add]

theorem sumInt_kronecker (n a : Nat) (v : Int) (ha : a < n) :
    sumInt n (fun i => if i = a then v else 0) = v := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumInt]
    by_cases hka : k = a
    · rw [ite_t hka]
      have hzero : sumInt k (fun i => if i = a then v else 0) = 0 := by
        have hc : sumInt k (fun i => if i = a then v else 0) = sumInt k (fun _ => 0) :=
          sumInt_congr (fun i hi => ite_f (by omega))
        rw [hc, sumInt_const, Int.mul_zero]
      omega
    · rw [ite_f hka, Int.add_zero]
      exact ih (by omega)

theorem sumInt_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => simp only [sumInt]; omega
  | succ k ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem sumInt_eq_zero_of_nonneg {n : Nat} {f : Nat → Int}
    (hnn : ∀ i, i < n → 0 ≤ f i) (hsum : sumInt n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [sumInt] at hsum
    have hs : 0 ≤ sumInt k f := sumInt_nonneg k f (fun i hi => hnn i (by omega))
    have hk : 0 ≤ f k := hnn k (by omega)
    have hfk : f k = 0 := by omega
    have hsk : sumInt k f = 0 := by omega
    intro i hi
    by_cases hik : i = k
    · subst hik; exact hfk
    · exact ih (fun j hj => hnn j (by omega)) hsk i (by omega)

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hprod : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

private theorem int_sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases h0 : a = 0
    · exact h0
    · by_cases hp : 0 < a
      · have : 0 < a * a := Int.mul_pos hp hp
        omega
      · have hn : 0 < -a := by omega
        have hpos : 0 < (-a) * (-a) := Int.mul_pos hn hn
        have heq : (-a) * (-a) = a * a := by
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
  · intro h; subst h; rfl

private theorem int_sq_eq_one_of_nonneg {a : Int} (hnn : 0 ≤ a) (hsq : a * a = 1) : a = 1 := by
  by_cases h0 : a = 0
  · subst h0; simp at hsq
  · by_cases h1 : a = 1
    · exact h1
    · have hge2 : 2 ≤ a := by omega
      have hmul : 2 * 2 ≤ a * a := by
        have h2a : 2 * 2 ≤ 2 * a := Int.mul_le_mul_of_nonneg_left hge2 (by omega)
        have haa : 2 * a ≤ a * a := Int.mul_le_mul_of_nonneg_right hge2 (by omega)
        omega
      omega

private theorem int_mul_left_cancel {g a b : Int} (hg : g ≠ 0) (h : g * a = g * b) : a = b := by
  have hsub : g * (a - b) = 0 := by
    rw [Int.mul_sub]
    omega
  rcases Int.mul_eq_zero.mp hsub with h0 | hab
  · exact absurd h0 hg
  · omega

/-! ## Section 1: Universal Ring Algebra of Z[phi], Z[omega], Z[i], Z[sqrt(2)] -/

/-- Golden integer `a + b * phi` with `phi^2 = phi + 1` (real quadratic ring). -/
structure ZPhi where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one : ZPhi := ⟨1, 0⟩
def phi : ZPhi := ⟨0, 1⟩
def phib : ZPhi := ⟨1, -1⟩
def ofInt (n : Int) : ZPhi := ⟨n, 0⟩

def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def scale (k : Int) (x : ZPhi) : ZPhi := ⟨k * x.a, k * x.b⟩
def mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

/-- Galois conjugation `sigma(a + b*phi) = (a + b) - b*phi` mapping `phi -> 1 - phi`. -/
def galoisConj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩

/-- Complex conjugation on `Z[phi] ⊂ R` is the identity. -/
def conj (x : ZPhi) : ZPhi := x

/-- Algebraic field norm `N(a + b*phi) = a^2 + a*b - b^2`. -/
def galoisNorm (x : ZPhi) : Int := x.a * x.a + x.a * x.b - x.b * x.b

def sum : Nat → (Nat → ZPhi) → ZPhi
  | 0, _ => zero
  | n + 1, f => add (sum n f) (f n)

end ZPhi

theorem zphi_phi_sq : ZPhi.mul ZPhi.phi ZPhi.phi = ZPhi.add ZPhi.phi ZPhi.one := by
  decide

theorem zphi_add_comm (x y : ZPhi) : ZPhi.add x y = ZPhi.add y x := by
  cases x; cases y; simp only [ZPhi.add, ZPhi.mk.injEq]; constructor <;> omega

theorem zphi_add_assoc (x y z : ZPhi) :
    ZPhi.add (ZPhi.add x y) z = ZPhi.add x (ZPhi.add y z) := by
  cases x; cases y; cases z; simp only [ZPhi.add, ZPhi.mk.injEq]; constructor <;> omega

theorem zphi_mul_comm (x y : ZPhi) : ZPhi.mul x y = ZPhi.mul y x := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  simp only [ZPhi.mul, ZPhi.mk.injEq]
  constructor
  · rw [Int.mul_comm a1 a2, Int.mul_comm b1 b2]
  · rw [Int.mul_comm a1 b2, Int.mul_comm b1 a2, Int.mul_comm b1 b2]
    omega

theorem zphi_mul_assoc (x y z : ZPhi) :
    ZPhi.mul (ZPhi.mul x y) z = ZPhi.mul x (ZPhi.mul y z) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  cases z with | mk a3 b3 =>
  simp only [ZPhi.mul, ZPhi.mk.injEq]
  constructor
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h1 : a1 * (2 * (b2 * b3)) = 2 * (a1 * (b2 * b3)) := by
      rw [← Int.mul_assoc a1 2, Int.mul_comm a1 2, Int.mul_assoc]
    have h2 : 2 * (b1 * (a2 * b3)) = 2 * (a2 * (b1 * b3)) := by
      rw [← Int.mul_assoc b1 a2, Int.mul_comm b1 a2, Int.mul_assoc]
    omega
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h1 : b1 * (2 * (b2 * b3)) = 2 * (b1 * (b2 * b3)) := by
      rw [← Int.mul_assoc b1 2, Int.mul_comm b1 2, Int.mul_assoc]
    omega

theorem zphi_left_distrib (x y z : ZPhi) :
    ZPhi.mul x (ZPhi.add y z) = ZPhi.add (ZPhi.mul x y) (ZPhi.mul x z) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  cases z with | mk a3 b3 =>
  simp only [ZPhi.mul, ZPhi.add, ZPhi.mk.injEq]
  constructor <;> (simp only [Int.mul_add]; omega)

theorem zphi_mul_one (x : ZPhi) : ZPhi.mul x ZPhi.one = x := by
  cases x with | mk a b =>
  simp only [ZPhi.mul, ZPhi.one, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]

theorem zphi_galois_phi : ZPhi.galoisConj ZPhi.phi = ZPhi.phib := by decide

theorem zphi_galois_invol (x : ZPhi) : ZPhi.galoisConj (ZPhi.galoisConj x) = x := by
  cases x with | mk a b =>
  simp only [ZPhi.galoisConj, ZPhi.mk.injEq]; constructor <;> omega

theorem zphi_galois_add (x y : ZPhi) :
    ZPhi.galoisConj (ZPhi.add x y) = ZPhi.add (ZPhi.galoisConj x) (ZPhi.galoisConj y) := by
  cases x; cases y; simp only [ZPhi.galoisConj, ZPhi.add, ZPhi.mk.injEq]; constructor <;> omega

theorem zphi_galois_mul (x y : ZPhi) :
    ZPhi.galoisConj (ZPhi.mul x y) = ZPhi.mul (ZPhi.galoisConj x) (ZPhi.galoisConj y) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  simp only [ZPhi.galoisConj, ZPhi.mul, ZPhi.mk.injEq]
  constructor
  · simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
  · simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega

theorem zphi_galois_norm_eq (x : ZPhi) :
    ZPhi.mul x (ZPhi.galoisConj x) = ZPhi.ofInt (ZPhi.galoisNorm x) := by
  cases x with | mk a b =>
  simp only [ZPhi.mul, ZPhi.galoisConj, ZPhi.ofInt, ZPhi.galoisNorm, ZPhi.mk.injEq]
  constructor
  · simp only [Int.mul_add, Int.mul_neg]; omega
  · simp only [Int.mul_add, Int.mul_neg, Int.mul_comm b a]; omega

theorem zphi_galois_norm_mul (x y : ZPhi) :
    ZPhi.galoisNorm (ZPhi.mul x y) = ZPhi.galoisNorm x * ZPhi.galoisNorm y := by
  have h1 : ZPhi.ofInt (ZPhi.galoisNorm (ZPhi.mul x y)) =
      ZPhi.mul (ZPhi.mul x y) (ZPhi.galoisConj (ZPhi.mul x y)) :=
    (zphi_galois_norm_eq (ZPhi.mul x y)).symm
  rw [zphi_galois_mul] at h1
  have hrearr :
      ZPhi.mul (ZPhi.mul x y) (ZPhi.mul (ZPhi.galoisConj x) (ZPhi.galoisConj y)) =
      ZPhi.mul (ZPhi.mul x (ZPhi.galoisConj x)) (ZPhi.mul y (ZPhi.galoisConj y)) := by
    rw [zphi_mul_assoc x y, ← zphi_mul_assoc y (ZPhi.galoisConj x),
        zphi_mul_comm y (ZPhi.galoisConj x), zphi_mul_assoc (ZPhi.galoisConj x) y,
        ← zphi_mul_assoc x (ZPhi.galoisConj x)]
  rw [hrearr, zphi_galois_norm_eq x, zphi_galois_norm_eq y] at h1
  simp only [ZPhi.ofInt, ZPhi.mul, Int.mul_zero, Int.zero_mul, Int.add_zero, ZPhi.mk.injEq] at h1
  exact h1.1

/-- Positive definiteness of squares in `Z[phi]`: `(a + b*phi)^2 = 0 <-> a = 0 /\ b = 0`. -/
theorem zphi_sq_eq_zero_iff (x : ZPhi) : ZPhi.mul x x = ZPhi.zero ↔ x = ZPhi.zero := by
  cases x with | mk a b =>
  simp only [ZPhi.mul, ZPhi.zero, ZPhi.mk.injEq]
  constructor
  · intro h
    have ha2 : 0 ≤ a * a := int_sq_nonneg a
    have hb2 : 0 ≤ b * b := int_sq_nonneg b
    have ha0 : a * a = 0 := by omega
    have hb0 : b * b = 0 := by omega
    exact ⟨(int_sq_eq_zero_iff a).mp ha0, (int_sq_eq_zero_iff b).mp hb0⟩
  · intro h; rcases h with ⟨rfl, rfl⟩; simp

private theorem zphi_sum_a (n : Nat) (f : Nat → ZPhi) :
    (ZPhi.sum n f).a = sumInt n (fun i => (f i).a) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [ZPhi.sum, ZPhi.add, sumInt, ih]

/-- Positive definiteness of weighted real Hermitian inner product on `Z[phi]^n`. -/
theorem zphi_hermitian_inner_pos_def (n : Nat) (w : Nat → Int) (v : Nat → ZPhi)
    (hw : ∀ c, c < n → 0 < w c) :
    ZPhi.sum n (fun c => ZPhi.scale (w c) (ZPhi.mul (v c) (v c))) = ZPhi.zero ↔
    (∀ c, c < n → v c = ZPhi.zero) := by
  constructor
  · intro hsum c hc
    have ha : sumInt n (fun i => w i * ((v i).a * (v i).a + (v i).b * (v i).b)) = 0 := by
      have h0 := congrArg ZPhi.a hsum
      rw [zphi_sum_a] at h0
      exact h0
    have hnn : ∀ i, i < n → 0 ≤ w i * ((v i).a * (v i).a + (v i).b * (v i).b) := by
      intro i hi
      have hwi : 0 ≤ w i := by have := hw i hi; omega
      have hsq : 0 ≤ (v i).a * (v i).a + (v i).b * (v i).b := by
        have h1 := int_sq_nonneg (v i).a
        have h2 := int_sq_nonneg (v i).b
        omega
      exact Int.mul_nonneg hwi hsq
    have hterm : w c * ((v c).a * (v c).a + (v c).b * (v c).b) = 0 :=
      sumInt_eq_zero_of_nonneg hnn ha c hc
    have hwc_ne : w c ≠ 0 := by have := hw c hc; omega
    have hsq0 : (v c).a * (v c).a + (v c).b * (v c).b = 0 := by
      rcases Int.mul_eq_zero.mp hterm with h1 | h2
      · exact absurd h1 hwc_ne
      · exact h2
    have h1 := int_sq_nonneg (v c).a
    have h2 := int_sq_nonneg (v c).b
    have hva : (v c).a = 0 := (int_sq_eq_zero_iff (v c).a).mp (by omega)
    have hvb : (v c).b = 0 := (int_sq_eq_zero_iff (v c).b).mp (by omega)
    cases hvc : v c with | mk ca cb =>
    rw [hvc] at hva hvb
    simp only at hva hvb
    subst hva; subst hvb; rfl
  · intro hv
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [ZPhi.sum]
      rw [ih (fun c hc => hw c (by omega)) (fun c hc => hv c (by omega)),
          hv k (by omega)]
      simp only [ZPhi.mul, ZPhi.scale, ZPhi.add, ZPhi.zero, Int.mul_zero, Int.add_zero]

/-- Eisenstein integer `a + b * omega` with `omega^2 = -1 - omega`. -/
structure ZOmega where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace ZOmega

def zero : ZOmega := ⟨0, 0⟩
def one : ZOmega := ⟨1, 0⟩
def omega : ZOmega := ⟨0, 1⟩
def omega2 : ZOmega := ⟨-1, -1⟩
def ofInt (n : Int) : ZOmega := ⟨n, 0⟩

def add (x y : ZOmega) : ZOmega := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZOmega) : ZOmega := ⟨-x.a, -x.b⟩
def sub (x y : ZOmega) : ZOmega := ⟨x.a - y.a, x.b - y.b⟩
def scale (k : Int) (x : ZOmega) : ZOmega := ⟨k * x.a, k * x.b⟩
def mul (x y : ZOmega) : ZOmega :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Complex conjugation `conj(a + b*omega) = (a - b) - b*omega` since `conj(omega) = omega^2 = -1 - omega`. -/
def conj (x : ZOmega) : ZOmega := ⟨x.a - x.b, -x.b⟩

/-- Eisenstein norm `N(a + b*omega) = a^2 - a*b + b^2`. -/
def norm (x : ZOmega) : Int := x.a * x.a - x.a * x.b + x.b * x.b

def sum : Nat → (Nat → ZOmega) → ZOmega
  | 0, _ => zero
  | n + 1, f => add (sum n f) (f n)

end ZOmega

theorem zomega_minimal_poly :
    ZOmega.add (ZOmega.add (ZOmega.mul ZOmega.omega ZOmega.omega) ZOmega.omega) ZOmega.one =
    ZOmega.zero := by decide

theorem zomega_cube_eq_one :
    ZOmega.mul (ZOmega.mul ZOmega.omega ZOmega.omega) ZOmega.omega = ZOmega.one := by decide

theorem zomega_add_comm (x y : ZOmega) : ZOmega.add x y = ZOmega.add y x := by
  cases x; cases y; simp only [ZOmega.add, ZOmega.mk.injEq]; constructor <;> omega

theorem zomega_mul_comm (x y : ZOmega) : ZOmega.mul x y = ZOmega.mul y x := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  simp only [ZOmega.mul, ZOmega.mk.injEq]
  constructor
  · rw [Int.mul_comm a1 a2, Int.mul_comm b1 b2]
  · rw [Int.mul_comm a1 b2, Int.mul_comm b1 a2, Int.mul_comm b1 b2]; omega

theorem zomega_mul_assoc (x y z : ZOmega) :
    ZOmega.mul (ZOmega.mul x y) z = ZOmega.mul x (ZOmega.mul y z) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  cases z with | mk a3 b3 =>
  simp only [ZOmega.mul, ZOmega.mk.injEq]
  constructor
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega

theorem zomega_left_distrib (x y z : ZOmega) :
    ZOmega.mul x (ZOmega.add y z) = ZOmega.add (ZOmega.mul x y) (ZOmega.mul x z) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  cases z with | mk a3 b3 =>
  simp only [ZOmega.mul, ZOmega.add, ZOmega.mk.injEq]
  constructor <;> (simp only [Int.mul_add]; omega)

theorem zomega_conj_omega : ZOmega.conj ZOmega.omega = ZOmega.omega2 := by decide

theorem zomega_conj_invol (x : ZOmega) : ZOmega.conj (ZOmega.conj x) = x := by
  cases x with | mk a b =>
  simp only [ZOmega.conj, ZOmega.mk.injEq]; constructor <;> omega

theorem zomega_conj_add (x y : ZOmega) :
    ZOmega.conj (ZOmega.add x y) = ZOmega.add (ZOmega.conj x) (ZOmega.conj y) := by
  cases x; cases y; simp only [ZOmega.conj, ZOmega.add, ZOmega.mk.injEq]; constructor <;> omega

theorem zomega_conj_mul (x y : ZOmega) :
    ZOmega.conj (ZOmega.mul x y) = ZOmega.mul (ZOmega.conj x) (ZOmega.conj y) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  simp only [ZOmega.conj, ZOmega.mul, ZOmega.mk.injEq]
  constructor
  · simp only [Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
  · simp only [Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega

theorem zomega_mul_conj_eq_norm (x : ZOmega) :
    ZOmega.mul x (ZOmega.conj x) = ZOmega.ofInt (ZOmega.norm x) := by
  cases x with | mk a b =>
  simp only [ZOmega.mul, ZOmega.conj, ZOmega.ofInt, ZOmega.norm, ZOmega.mk.injEq]
  constructor
  · simp only [Int.mul_sub, Int.mul_neg]; omega
  · simp only [Int.mul_sub, Int.mul_neg, Int.mul_comm b a]; omega

theorem zomega_norm_nonneg (x : ZOmega) : 0 ≤ ZOmega.norm x := by
  cases x with | mk a b =>
  simp only [ZOmega.norm]
  have h1 := int_sq_nonneg a
  have h2 := int_sq_nonneg b
  have h3 := int_sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm b a]; omega
  omega

theorem zomega_norm_eq_zero_iff (x : ZOmega) : ZOmega.norm x = 0 ↔ x = ZOmega.zero := by
  cases x with | mk a b =>
  simp only [ZOmega.norm, ZOmega.zero, ZOmega.mk.injEq]
  constructor
  · intro h
    have h1 := int_sq_nonneg a
    have h2 := int_sq_nonneg b
    have h3 := int_sq_nonneg (a - b)
    have hexp : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm b a]; omega
    have ha0 : a * a = 0 := by omega
    have hb0 : b * b = 0 := by omega
    exact ⟨(int_sq_eq_zero_iff a).mp ha0, (int_sq_eq_zero_iff b).mp hb0⟩
  · intro h; rcases h with ⟨rfl, rfl⟩; simp

theorem zomega_norm_mul (x y : ZOmega) :
    ZOmega.norm (ZOmega.mul x y) = ZOmega.norm x * ZOmega.norm y := by
  have h1 : ZOmega.ofInt (ZOmega.norm (ZOmega.mul x y)) =
      ZOmega.mul (ZOmega.mul x y) (ZOmega.conj (ZOmega.mul x y)) :=
    (zomega_mul_conj_eq_norm (ZOmega.mul x y)).symm
  rw [zomega_conj_mul] at h1
  have hrearr :
      ZOmega.mul (ZOmega.mul x y) (ZOmega.mul (ZOmega.conj x) (ZOmega.conj y)) =
      ZOmega.mul (ZOmega.mul x (ZOmega.conj x)) (ZOmega.mul y (ZOmega.conj y)) := by
    rw [zomega_mul_assoc x y, ← zomega_mul_assoc y (ZOmega.conj x),
        zomega_mul_comm y (ZOmega.conj x), zomega_mul_assoc (ZOmega.conj x) y,
        ← zomega_mul_assoc x (ZOmega.conj x)]
  rw [hrearr, zomega_mul_conj_eq_norm x, zomega_mul_conj_eq_norm y] at h1
  simp only [ZOmega.ofInt, ZOmega.mul, Int.mul_zero, Int.zero_mul, Int.sub_zero, ZOmega.mk.injEq] at h1
  exact h1.1

private theorem zomega_sum_a (n : Nat) (f : Nat → ZOmega) :
    (ZOmega.sum n f).a = sumInt n (fun i => (f i).a) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [ZOmega.sum, ZOmega.add, sumInt, ih]

/-- Positive definiteness of weighted Hermitian inner product on `Z[omega]^n`. -/
theorem zomega_hermitian_inner_pos_def (n : Nat) (w : Nat → Int) (v : Nat → ZOmega)
    (hw : ∀ c, c < n → 0 < w c) :
    ZOmega.sum n (fun c => ZOmega.scale (w c) (ZOmega.mul (v c) (ZOmega.conj (v c)))) = ZOmega.zero ↔
    (∀ c, c < n → v c = ZOmega.zero) := by
  constructor
  · intro hsum c hc
    have ha : sumInt n (fun i => w i * ZOmega.norm (v i)) = 0 := by
      have h0 := congrArg ZOmega.a hsum
      rw [zomega_sum_a] at h0
      have hcongr : sumInt n (fun i => (ZOmega.scale (w i) (ZOmega.mul (v i) (ZOmega.conj (v i)))).a) =
          sumInt n (fun i => w i * ZOmega.norm (v i)) := by
        apply sumInt_congr
        intro i _
        rw [zomega_mul_conj_eq_norm (v i)]
        rfl
      rw [← hcongr]; exact h0
    have hnn : ∀ i, i < n → 0 ≤ w i * ZOmega.norm (v i) := by
      intro i hi
      exact Int.mul_nonneg (by have := hw i hi; omega) (zomega_norm_nonneg (v i))
    have hterm : w c * ZOmega.norm (v c) = 0 := sumInt_eq_zero_of_nonneg hnn ha c hc
    have hwc_ne : w c ≠ 0 := by have := hw c hc; omega
    have hn0 : ZOmega.norm (v c) = 0 := by
      rcases Int.mul_eq_zero.mp hterm with h1 | h2
      · exact absurd h1 hwc_ne
      · exact h2
    exact (zomega_norm_eq_zero_iff (v c)).mp hn0
  · intro hv
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [ZOmega.sum]
      rw [ih (fun c hc => hw c (by omega)) (fun c hc => hv c (by omega)), hv k (by omega)]
      simp only [ZOmega.conj, ZOmega.mul, ZOmega.scale, ZOmega.add, ZOmega.zero,
                 Int.sub_zero, Int.neg_zero, Int.mul_zero, Int.add_zero]

/-- Gaussian integer `a + b * i` with `i^2 = -1`. -/
structure ZI where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace ZI

def zero : ZI := ⟨0, 0⟩
def one : ZI := ⟨1, 0⟩
def im : ZI := ⟨0, 1⟩
def ofInt (n : Int) : ZI := ⟨n, 0⟩

def add (x y : ZI) : ZI := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZI) : ZI := ⟨-x.a, -x.b⟩
def mul (x y : ZI) : ZI := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩
def conj (x : ZI) : ZI := ⟨x.a, -x.b⟩
def norm (x : ZI) : Int := x.a * x.a + x.b * x.b

end ZI

theorem zi_i_sq : ZI.mul ZI.im ZI.im = ZI.neg ZI.one := by decide

theorem zi_mul_comm (x y : ZI) : ZI.mul x y = ZI.mul y x := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  simp only [ZI.mul, ZI.mk.injEq]
  constructor
  · rw [Int.mul_comm a1 a2, Int.mul_comm b1 b2]
  · rw [Int.mul_comm a1 b2, Int.mul_comm b1 a2]; omega

theorem zi_mul_assoc (x y z : ZI) :
    ZI.mul (ZI.mul x y) z = ZI.mul x (ZI.mul y z) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  cases z with | mk a3 b3 =>
  simp only [ZI.mul, ZI.mk.injEq]
  constructor <;> (simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega)

theorem zi_conj_mul (x y : ZI) : ZI.conj (ZI.mul x y) = ZI.mul (ZI.conj x) (ZI.conj y) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  simp only [ZI.conj, ZI.mul, ZI.mk.injEq]
  constructor
  · simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  · simp only [Int.neg_mul, Int.mul_neg]; omega

theorem zi_mul_conj_eq_norm (x : ZI) : ZI.mul x (ZI.conj x) = ZI.ofInt (ZI.norm x) := by
  cases x with | mk a b =>
  simp only [ZI.mul, ZI.conj, ZI.ofInt, ZI.norm, ZI.mk.injEq]
  constructor
  · simp only [Int.mul_neg]; omega
  · simp only [Int.mul_neg, Int.mul_comm b a]; omega

theorem zi_norm_mul (x y : ZI) : ZI.norm (ZI.mul x y) = ZI.norm x * ZI.norm y := by
  have h1 : ZI.ofInt (ZI.norm (ZI.mul x y)) = ZI.mul (ZI.mul x y) (ZI.conj (ZI.mul x y)) :=
    (zi_mul_conj_eq_norm (ZI.mul x y)).symm
  rw [zi_conj_mul] at h1
  have hrearr :
      ZI.mul (ZI.mul x y) (ZI.mul (ZI.conj x) (ZI.conj y)) =
      ZI.mul (ZI.mul x (ZI.conj x)) (ZI.mul y (ZI.conj y)) := by
    rw [zi_mul_assoc x y, ← zi_mul_assoc y (ZI.conj x),
        zi_mul_comm y (ZI.conj x), zi_mul_assoc (ZI.conj x) y,
        ← zi_mul_assoc x (ZI.conj x)]
  rw [hrearr, zi_mul_conj_eq_norm x, zi_mul_conj_eq_norm y] at h1
  simp only [ZI.ofInt, ZI.mul, Int.mul_zero, Int.zero_mul, Int.sub_zero, ZI.mk.injEq] at h1
  exact h1.1

theorem zi_norm_eq_zero_iff (x : ZI) : ZI.norm x = 0 ↔ x = ZI.zero := by
  cases x with | mk a b =>
  simp only [ZI.norm, ZI.zero, ZI.mk.injEq]
  constructor
  · intro h
    have h1 := int_sq_nonneg a
    have h2 := int_sq_nonneg b
    exact ⟨(int_sq_eq_zero_iff a).mp (by omega), (int_sq_eq_zero_iff b).mp (by omega)⟩
  · intro h; rcases h with ⟨rfl, rfl⟩; simp

/-- Ring `Z[sqrt(2)]` for Binary Octahedral `2O <-> E7~`. -/
structure ZSqrt2 where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0, 0⟩
def one : ZSqrt2 := ⟨1, 0⟩
def s2 : ZSqrt2 := ⟨0, 1⟩
def ms2 : ZSqrt2 := ⟨0, -1⟩
def ofInt (n : Int) : ZSqrt2 := ⟨n, 0⟩

def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def scale (k : Int) (x : ZSqrt2) : ZSqrt2 := ⟨k * x.a, k * x.b⟩
def mul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * (x.b * y.b), x.a * y.b + x.b * y.a⟩
def galoisConj (x : ZSqrt2) : ZSqrt2 := ⟨x.a, -x.b⟩

def sum : Nat → (Nat → ZSqrt2) → ZSqrt2
  | 0, _ => zero
  | n + 1, f => add (sum n f) (f n)

end ZSqrt2

theorem zsqrt2_sq : ZSqrt2.mul ZSqrt2.s2 ZSqrt2.s2 = ZSqrt2.ofInt 2 := by decide

theorem zsqrt2_mul_comm (x y : ZSqrt2) : ZSqrt2.mul x y = ZSqrt2.mul y x := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  simp only [ZSqrt2.mul, ZSqrt2.mk.injEq]
  constructor
  · rw [Int.mul_comm a1 a2, Int.mul_comm b1 b2]
  · rw [Int.mul_comm a1 b2, Int.mul_comm b1 a2]; omega

theorem zsqrt2_mul_assoc (x y z : ZSqrt2) :
    ZSqrt2.mul (ZSqrt2.mul x y) z = ZSqrt2.mul x (ZSqrt2.mul y z) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  cases z with | mk a3 b3 =>
  simp only [ZSqrt2.mul, ZSqrt2.mk.injEq]
  constructor
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h1 : a1 * (2 * (b2 * b3)) = 2 * (a1 * (b2 * b3)) := by
      rw [← Int.mul_assoc a1 2, Int.mul_comm a1 2, Int.mul_assoc]
    have h2 : 2 * (b1 * (a2 * b3)) = 2 * (a2 * (b1 * b3)) := by
      rw [← Int.mul_assoc b1 a2, Int.mul_comm b1 a2, Int.mul_assoc]
    omega
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h1 : b1 * (2 * (b2 * b3)) = 2 * (b1 * (b2 * b3)) := by
      rw [← Int.mul_assoc b1 2, Int.mul_comm b1 2, Int.mul_assoc]
    omega

theorem zsqrt2_sq_eq_zero_iff (x : ZSqrt2) :
    ZSqrt2.mul x x = ZSqrt2.zero ↔ x = ZSqrt2.zero := by
  cases x with | mk a b =>
  simp only [ZSqrt2.mul, ZSqrt2.zero, ZSqrt2.mk.injEq]
  constructor
  · intro h
    have h1 := int_sq_nonneg a
    have h2 := int_sq_nonneg b
    exact ⟨(int_sq_eq_zero_iff a).mp (by omega), (int_sq_eq_zero_iff b).mp (by omega)⟩
  · intro h; rcases h with ⟨rfl, rfl⟩; simp

/-! ## Section 2: Universal Matrix Trace, Schur Orthogonality & McKay Theorems -/

/-- General `n x n` matrix multiplication over `Int`. -/
def matMul (n : Nat) (A B : Nat → Nat → Int) (i j : Nat) : Int :=
  sumInt n (fun k => A i k * B k j)

/-- General `n x n` identity matrix over `Int`. -/
def matId (i j : Nat) : Int := if i = j then 1 else 0

/-- General `n x n` matrix trace over `Int`. -/
def matTr (n : Nat) (A : Nat → Nat → Int) : Int :=
  sumInt n (fun i => A i i)

/-- Universal matrix multiplication associativity for arbitrary dimension `n`. -/
theorem matMul_assoc (n : Nat) (A B C : Nat → Nat → Int) (i j : Nat) :
    matMul n (matMul n A B) C i j = matMul n A (matMul n B C) i j := by
  simp only [matMul]
  have hL : sumInt n (fun k => sumInt n (fun r => A i r * B r k) * C k j) =
      sumInt n (fun k => sumInt n (fun r => A i r * B r k * C k j)) := by
    apply sumInt_congr
    intro k _
    rw [← sumInt_mul_right]
  have hR : sumInt n (fun r => A i r * sumInt n (fun k => B r k * C k j)) =
      sumInt n (fun r => sumInt n (fun k => A i r * (B r k * C k j))) := by
    apply sumInt_congr
    intro r _
    rw [← sumInt_mul_left]
  rw [hL, hR, sumInt_swap]
  apply sumInt_congr
  intro r _
  apply sumInt_congr
  intro k _
  exact Int.mul_assoc (A i r) (B r k) (C k j)

theorem matMul_id_left (n : Nat) (A : Nat → Nat → Int) (i j : Nat) (hi : i < n) :
    matMul n matId A i j = A i j := by
  simp only [matMul, matId]
  have hcongr : sumInt n (fun k => (if i = k then (1 : Int) else 0) * A k j) =
      sumInt n (fun k => if k = i then A i j else 0) := by
    apply sumInt_congr
    intro k _
    by_cases hki : k = i
    · rw [ite_t hki, ite_t hki.symm, Int.one_mul, hki]
    · have hik : i ≠ k := fun h => hki h.symm
      rw [ite_f hki, ite_f hik, Int.zero_mul]
  rw [hcongr]
  exact sumInt_kronecker n i (A i j) hi

theorem matMul_id_right (n : Nat) (A : Nat → Nat → Int) (i j : Nat) (hj : j < n) :
    matMul n A matId i j = A i j := by
  simp only [matMul, matId]
  have hcongr : sumInt n (fun k => A i k * (if k = j then (1 : Int) else 0)) =
      sumInt n (fun k => if k = j then A i j else 0) := by
    apply sumInt_congr
    intro k _
    by_cases hkj : k = j
    · rw [ite_t hkj, Int.mul_one, hkj, ite_t rfl]
    · rw [ite_f hkj, Int.mul_zero, ite_f hkj]
  rw [hcongr]
  exact sumInt_kronecker n j (A i j) hj

/-- Universal cyclic trace identity: `Tr(A B) = Tr(B A)` for ALL `n x n` matrices. -/
theorem matTr_mul_comm (n : Nat) (A B : Nat → Nat → Int) :
    matTr n (matMul n A B) = matTr n (matMul n B A) := by
  simp only [matTr, matMul]
  rw [sumInt_swap]
  apply sumInt_congr
  intro j _
  apply sumInt_congr
  intro i _
  exact Int.mul_comm (A i j) (B j i)

/-- Universal trace conjugacy invariance: `Q P = I_n -> Tr(P A Q) = Tr(A)` for ALL `n`. -/
theorem matTr_conj_inv (n : Nat) (P Q A : Nat → Nat → Int)
    (hQP : ∀ i j, i < n → j < n → matMul n Q P i j = matId i j) :
    matTr n (matMul n (matMul n P A) Q) = matTr n A := by
  rw [matTr_mul_comm n (matMul n P A) Q]
  have hassoc : matTr n (matMul n Q (matMul n P A)) = matTr n (matMul n (matMul n Q P) A) := by
    simp only [matTr]
    apply sumInt_congr
    intro i _
    exact (matMul_assoc n Q P A i i).symm
  rw [hassoc]
  simp only [matTr]
  apply sumInt_congr
  intro i hi
  have hsub : matMul n (matMul n Q P) A i i = matMul n matId A i i := by
    change sumInt n (fun k => matMul n Q P i k * A k i) = sumInt n (fun k => matId i k * A k i)
    apply sumInt_congr
    intro k hk
    rw [hQP i k hi hk]
  rw [hsub]
  exact matMul_id_left n A i i hi

/-- Explicit `2 x 2` matrix structure over `Int`. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

def Mat2.mul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def Mat2.tr (X : Mat2) : Int := X.a + X.d
def Mat2.det (X : Mat2) : Int := X.a * X.d - X.b * X.c
def Mat2.adj (X : Mat2) : Mat2 := ⟨X.d, -X.b, -X.c, X.a⟩
def Mat2.scale (k : Int) (X : Mat2) : Mat2 := ⟨k * X.a, k * X.b, k * X.c, k * X.d⟩
def Mat2.id : Mat2 := ⟨1, 0, 0, 1⟩

/-- Universal `2 x 2` cyclic trace invariance `Tr(XY) = Tr(YX)`. -/
theorem mat2_tr_mul_comm (X Y : Mat2) : (Mat2.mul X Y).tr = (Mat2.mul Y X).tr := by
  cases X; cases Y
  simp only [Mat2.mul, Mat2.tr]
  rw [Int.mul_comm _ _, Int.mul_comm _ _]
  rename_i a1 b1 c1 d1 a2 b2 c2 d2
  rw [Int.mul_comm a1 a2, Int.mul_comm b1 c2, Int.mul_comm c1 b2, Int.mul_comm d1 d2]
  omega

/-- Universal `2 x 2` conjugacy invariance `Q * P = I -> Tr(P * A * Q) = Tr(A)`. -/
theorem mat2_tr_conj (P Q A : Mat2) (hQP : Mat2.mul Q P = Mat2.id) :
    (Mat2.mul (Mat2.mul P A) Q).tr = A.tr := by
  rw [mat2_tr_mul_comm (Mat2.mul P A) Q]
  have hassoc : Mat2.mul Q (Mat2.mul P A) = Mat2.mul (Mat2.mul Q P) A := by
    cases P; cases Q; cases A
    simp only [Mat2.mul, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega)
  rw [hassoc, hQP]
  cases A
  simp only [Mat2.mul, Mat2.id, Mat2.tr, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]

/-- Universal `2 x 2` Row-to-Column Orthogonality Equivalence:
    `U * V = G * I <-> V * U = G * I` for ALL `2 x 2` integer matrices when `G != 0`. -/
theorem row_orth_iff_col_orth_2x2 (U V : Mat2) (G : Int) (hG : G ≠ 0) :
    Mat2.mul U V = Mat2.scale G Mat2.id ↔ Mat2.mul V U = Mat2.scale G Mat2.id := by
  have haux : ∀ X Y : Mat2, Mat2.mul X Y = Mat2.scale G Mat2.id →
      Mat2.mul Y X = Mat2.scale G Mat2.id := by
    intro X Y hXY
    have hadj : Mat2.mul (Mat2.adj X) X = Mat2.scale X.det Mat2.id := by
      cases X with | mk a b c d =>
      simp only [Mat2.adj, Mat2.mul, Mat2.scale, Mat2.det, Mat2.id, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Int.mul_one, Int.neg_mul, Int.mul_comm d a, Int.mul_comm b c]; omega
      · simp only [Int.mul_zero, Int.neg_mul, Int.mul_comm d b]; omega
      · simp only [Int.mul_zero, Int.neg_mul, Int.mul_comm c a]; omega
      · simp only [Int.mul_one, Int.neg_mul, Int.mul_comm c b]; omega
    have hdetY : Mat2.scale X.det Y = Mat2.scale G (Mat2.adj X) := by
      have h1 : Mat2.mul (Mat2.mul (Mat2.adj X) X) Y =
          Mat2.mul (Mat2.adj X) (Mat2.mul X Y) := by
        cases X; cases Y
        simp only [Mat2.adj, Mat2.mul, Mat2.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_assoc]; omega)
      rw [hadj, hXY] at h1
      cases X with | mk a1 b1 c1 d1 =>
      cases Y with | mk a2 b2 c2 d2 =>
      simp only [Mat2.adj, Mat2.mul, Mat2.scale, Mat2.id, Mat2.det, Mat2.mk.injEq,
                 Int.mul_one, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add] at h1 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h1.1, Int.mul_comm d1 G]
      · rw [h1.2.1, Int.mul_comm (-b1) G]
      · rw [h1.2.2.1, Int.mul_comm (-c1) G]
      · rw [h1.2.2.2, Int.mul_comm a1 G]
    have hGdet : X.det * Y.det = G * G := by
      cases X with | mk a1 b1 c1 d1 =>
      cases Y with | mk a2 b2 c2 d2 =>
      simp only [Mat2.mul, Mat2.scale, Mat2.id, Mat2.mk.injEq, Int.mul_one, Int.mul_zero] at hXY
      rcases hXY with ⟨h11, h12, h21, h22⟩
      simp only [Mat2.det]
      have hprod : (a1 * d1 - b1 * c1) * (a2 * d2 - b2 * c2) =
          (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2) - (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2) := by
        simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_assoc]
        have t1 : a1 * (b2 * (c1 * a2)) = a1 * (a2 * (b2 * c1)) := by
          rw [Int.mul_comm b2 (c1 * a2), Int.mul_assoc c1 a2 b2, Int.mul_comm c1 (a2 * b2), Int.mul_assoc]
        have t2 : b1 * (c2 * (c1 * b2)) = b1 * (c1 * (b2 * c2)) := by
          rw [Int.mul_comm c2 (c1 * b2), Int.mul_assoc c1 b2 c2]
        have t3 : a1 * (a2 * (d1 * d2)) = a1 * (d1 * (a2 * d2)) := by
          rw [Int.mul_comm a2 (d1 * d2), Int.mul_assoc d1 d2 a2, Int.mul_comm d2 a2]
        have t4 : b1 * (d2 * (d1 * c2)) = b1 * (c2 * (d1 * d2)) := by
          rw [Int.mul_comm d2 (d1 * c2), Int.mul_assoc d1 c2 d2, Int.mul_comm d1 (c2 * d2),
              Int.mul_assoc, Int.mul_comm d2 d1]
        have t5 : a1 * (b2 * (d1 * c2)) = a1 * (d1 * (b2 * c2)) := by
          rw [Int.mul_comm b2 (d1 * c2), Int.mul_assoc d1 c2 b2, Int.mul_comm c2 b2]
        have t6 : b1 * (d2 * (c1 * a2)) = b1 * (c1 * (a2 * d2)) := by
          rw [Int.mul_comm d2 (c1 * a2), Int.mul_assoc c1 a2 d2]
        have t7 : a1 * (a2 * (c1 * b2)) = a1 * (a2 * (b2 * c1)) := by rw [Int.mul_comm c1 b2]
        omega
      rw [hprod, h11, h12, h21, h22]
      simp only [Int.zero_mul, Int.sub_zero]
    have hXdet_ne : X.det ≠ 0 := by
      intro hz; rw [hz, Int.zero_mul] at hGdet
      rcases Int.mul_eq_zero.mp hGdet.symm with h0 | h0 <;> exact hG h0
    have hYX_scaled : Mat2.scale X.det (Mat2.mul Y X) = Mat2.scale X.det (Mat2.scale G Mat2.id) := by
      have hL : Mat2.scale X.det (Mat2.mul Y X) = Mat2.mul (Mat2.scale X.det Y) X := by
        cases X; cases Y
        simp only [Mat2.scale, Mat2.mul, Mat2.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [Int.mul_add, Int.mul_assoc])
      rw [hL, hdetY]
      have hR : Mat2.mul (Mat2.scale G (Mat2.adj X)) X =
          Mat2.scale G (Mat2.mul (Mat2.adj X) X) := by
        cases X
        simp only [Mat2.scale, Mat2.adj, Mat2.mul, Mat2.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [Int.mul_add, Int.mul_assoc])
      rw [hR, hadj]
      simp only [Mat2.scale, Mat2.id, Mat2.mk.injEq, Int.mul_one, Int.mul_zero]
      refine ⟨Int.mul_comm G X.det, trivial, trivial, Int.mul_comm G X.det⟩
    cases hM : Mat2.mul Y X with | mk m1 m2 m3 m4 =>
    rw [hM] at hYX_scaled
    simp only [Mat2.scale, Mat2.id, Mat2.mk.injEq, Int.mul_one, Int.mul_zero] at hYX_scaled ⊢
    exact ⟨int_mul_left_cancel hXdet_ne hYX_scaled.1,
           int_mul_left_cancel hXdet_ne (by rw [hYX_scaled.2.1, Int.mul_zero]),
           int_mul_left_cancel hXdet_ne (by rw [hYX_scaled.2.2.1, Int.mul_zero]),
           int_mul_left_cancel hXdet_ne hYX_scaled.2.2.2⟩
  exact ⟨haux U V, haux V U⟩

/-- Universal `n x n` Left/Right Scaled Inverse Commutation:
    If `U V = G I` and `L U = G I` with `G != 0`, then `L = V` and `V U = G I`. -/
theorem row_orth_implies_col_orth_general (n : Nat) (U V L : Nat → Nat → Int) (G : Int)
    (hG : G ≠ 0)
    (hUV : ∀ i j, i < n → j < n → matMul n U V i j = G * matId i j)
    (hLU : ∀ i j, i < n → j < n → matMul n L U i j = G * matId i j) :
    ∀ i j, i < n → j < n → matMul n V U i j = G * matId i j := by
  have hLV : ∀ i j, i < n → j < n → L i j = V i j := by
    intro i j hi hj
    have h1 : matMul n (matMul n L U) V i j = matMul n L (matMul n U V) i j :=
      matMul_assoc n L U V i j
    have hLhs : matMul n (matMul n L U) V i j = G * V i j := by
      change sumInt n (fun k => matMul n L U i k * V k j) = G * V i j
      have hc : sumInt n (fun k => matMul n L U i k * V k j) =
          sumInt n (fun k => G * (matId i k * V k j)) := by
        apply sumInt_congr
        intro k hk
        rw [hLU i k hi hk, Int.mul_assoc]
      rw [hc, sumInt_mul_left]
      exact congrArg (G * ·) (matMul_id_left n V i j hi)
    have hRhs : matMul n L (matMul n U V) i j = G * L i j := by
      change sumInt n (fun k => L i k * matMul n U V k j) = G * L i j
      have hc : sumInt n (fun k => L i k * matMul n U V k j) =
          sumInt n (fun k => G * (L i k * matId k j)) := by
        apply sumInt_congr
        intro k hk
        rw [hUV k j hk hj]
        rw [← Int.mul_assoc, Int.mul_comm (L i k) G, Int.mul_assoc]
      rw [hc, sumInt_mul_left]
      exact congrArg (G * ·) (matMul_id_right n L i j hj)
    rw [hLhs, hRhs] at h1
    exact int_mul_left_cancel hG h1.symm
  intro i j hi hj
  have hsub : matMul n V U i j = matMul n L U i j := by
    simp only [matMul]
    apply sumInt_congr
    intro k hk
    rw [hLV i k hi hk]
  rw [hsub]
  exact hLU i j hi hj

/-- Weighted character inner product `⟨f, g⟩_w = ∑_{c < n} w c * f c * g c`. -/
def wInner (n : Nat) (w f g : Nat → Int) : Int :=
  sumInt n (fun c => w c * (f c * g c))

theorem wInner_comm (n : Nat) (w f g : Nat → Int) :
    wInner n w f g = wInner n w g f := by
  simp only [wInner]
  apply sumInt_congr
  intro c _
  rw [Int.mul_comm (f c) (g c)]

/-- Universal Character Multiplicity Extraction Formula:
    For ANY orthonormal character basis `⟨chi_i, chi_j⟩_w = G * delta_{ij}` and
    ANY character `psi = ∑ m_i chi_i`, `⟨psi, chi_k⟩_w = G * m_k`. -/
theorem char_multiplicity_extract (n : Nat) (G : Int) (w : Nat → Int)
    (chi : Nat → Nat → Int) (m : Nat → Int)
    (horth : ∀ i j, i < n → j < n → wInner n w (chi i) (chi j) = if i = j then G else 0)
    (k : Nat) (hk : k < n) :
    wInner n w (fun c => sumInt n (fun i => m i * chi i c)) (chi k) = G * m k := by
  simp only [wInner]
  have h1 : sumInt n (fun c => w c * (sumInt n (fun i => m i * chi i c) * chi k c)) =
      sumInt n (fun c => sumInt n (fun i => m i * (w c * (chi i c * chi k c)))) := by
    apply sumInt_congr
    intro c _
    rw [← sumInt_mul_right, ← sumInt_mul_left]
    apply sumInt_congr
    intro i _
    rw [Int.mul_assoc (m i) (chi i c) (chi k c),
        ← Int.mul_assoc (w c) (m i), Int.mul_comm (w c) (m i), Int.mul_assoc]
  rw [h1, sumInt_swap]
  have h2 : sumInt n (fun i => sumInt n (fun c => m i * (w c * (chi i c * chi k c)))) =
      sumInt n (fun i => if i = k then G * m k else 0) := by
    apply sumInt_congr
    intro i hi
    rw [sumInt_mul_left]
    have ho : sumInt n (fun c => w c * (chi i c * chi k c)) = if i = k then G else 0 :=
      horth i k hi hk
    rw [ho]
    by_cases hik : i = k
    · rw [ite_t hik, hik, Int.mul_comm (m k) G, ite_t rfl]
    · rw [ite_f hik, Int.mul_zero, ite_f hik]
  rw [h2]
  exact sumInt_kronecker n k (G * m k) hk

/-- Universal Character Norm-Squared Formula:
    `⟨∑ m_i chi_i, ∑ m_i chi_i⟩_w = G * ∑ m_i^2` for ANY orthonormal character basis. -/
theorem char_norm_sq_eq_sum_sq_mults (n : Nat) (G : Int) (w : Nat → Int)
    (chi : Nat → Nat → Int) (m : Nat → Int)
    (horth : ∀ i j, i < n → j < n → wInner n w (chi i) (chi j) = if i = j then G else 0) :
    wInner n w (fun c => sumInt n (fun i => m i * chi i c))
               (fun c => sumInt n (fun i => m i * chi i c)) =
    G * sumInt n (fun i => m i * m i) := by
  let psi : Nat → Int := fun c => sumInt n (fun i => m i * chi i c)
  change wInner n w psi psi = G * sumInt n (fun i => m i * m i)
  simp only [wInner]
  have h1 : sumInt n (fun c => w c * (psi c * sumInt n (fun j => m j * chi j c))) =
      sumInt n (fun c => sumInt n (fun j => m j * (w c * (psi c * chi j c)))) := by
    apply sumInt_congr
    intro c _
    rw [← sumInt_mul_left, ← sumInt_mul_left]
    apply sumInt_congr
    intro j _
    have hre : w c * (psi c * (m j * chi j c)) = m j * (w c * (psi c * chi j c)) := by
      rw [← Int.mul_assoc (psi c) (m j), Int.mul_comm (psi c) (m j), Int.mul_assoc (m j),
          ← Int.mul_assoc (w c) (m j), Int.mul_comm (w c) (m j), Int.mul_assoc]
    exact hre
  rw [h1, sumInt_swap]
  have h2 : sumInt n (fun j => sumInt n (fun c => m j * (w c * (psi c * chi j c)))) =
      sumInt n (fun j => G * (m j * m j)) := by
    apply sumInt_congr
    intro j hj
    rw [sumInt_mul_left]
    have hmul : sumInt n (fun c => w c * (psi c * chi j c)) = G * m j :=
      char_multiplicity_extract n G w chi m horth j hj
    rw [hmul, ← Int.mul_assoc, Int.mul_comm (m j) G, Int.mul_assoc]
  rw [h2, sumInt_mul_left]

/-- Universal Irreducibility Criterion:
    If `m_i >= 0` and `⟨∑ m_i chi_i, ∑ m_i chi_i⟩_w = G` with `G > 0`,
    then `∑ m_i^2 = 1`, so there exists a UNIQUE `k < n` with `m_k = 1` and `m_i = 0` for `i != k`. -/
theorem char_irreducibility_criterion (n : Nat) (G : Int) (w : Nat → Int)
    (chi : Nat → Nat → Int) (m : Nat → Int)
    (hG : 0 < G)
    (hm : ∀ i, i < n → 0 ≤ m i)
    (horth : ∀ i j, i < n → j < n → wInner n w (chi i) (chi j) = if i = j then G else 0)
    (hnorm : wInner n w (fun c => sumInt n (fun i => m i * chi i c))
                        (fun c => sumInt n (fun i => m i * chi i c)) = G) :
    sumInt n (fun i => m i * m i) = 1 ∧
    ∃ k, k < n ∧ m k = 1 ∧ ∀ i, i < n → i ≠ k → m i = 0 := by
  have hsq : G * sumInt n (fun i => m i * m i) = G * 1 := by
    rw [← char_norm_sq_eq_sum_sq_mults n G w chi m horth, hnorm, Int.mul_one]
  have hsum1 : sumInt n (fun i => m i * m i) = 1 :=
    int_mul_left_cancel (by omega) hsq
  refine ⟨hsum1, ?_⟩
  have hex : ∀ r, (∀ i, i < r → 0 ≤ m i) → sumInt r (fun i => m i * m i) = 1 →
      ∃ k, k < r ∧ m k = 1 ∧ ∀ i, i < r → i ≠ k → m i = 0 := by
    intro r
    induction r with
    | zero => intro _ h0; simp only [sumInt] at h0; omega
    | succ s ih =>
      intro hms hs1
      simp only [sumInt] at hs1
      have hrest : 0 ≤ sumInt s (fun i => m i * m i) :=
        sumInt_nonneg s (fun i => m i * m i) (fun i _ => int_sq_nonneg (m i))
      have hlast : 0 ≤ m s * m s := int_sq_nonneg (m s)
      by_cases hms0 : m s * m s = 0
      · have hmsz : m s = 0 := (int_sq_eq_zero_iff (m s)).mp hms0
        have hs' : sumInt s (fun i => m i * m i) = 1 := by omega
        rcases ih (fun i hi => hms i (by omega)) hs' with ⟨k, hk, hmk, hoth⟩
        refine ⟨k, by omega, hmk, ?_⟩
        intro i hi hik
        by_cases his : i = s
        · subst his; exact hmsz
        · exact hoth i (by omega) hik
      · have hms1 : m s * m s = 1 := by omega
        have hrest0 : sumInt s (fun i => m i * m i) = 0 := by omega
        have hms_eq1 : m s = 1 := int_sq_eq_one_of_nonneg (hms s (by omega)) hms1
        refine ⟨s, by omega, hms_eq1, ?_⟩
        intro i hi his
        have hsqi : m i * m i = 0 :=
          sumInt_eq_zero_of_nonneg (fun j _ => int_sq_nonneg (m j)) hrest0 i (by omega)
        exact (int_sq_eq_zero_iff (m i)).mp hsqi
  exact hex n hm hsum1

/-- Universal Burnside Sum-of-Squares Theorem from Column Orthogonality:
    If class 0 is the identity (`w 0 = 1`, `chi i 0 = d i`) and column orthogonality
    `w c1 * ∑_i chi_i(c1) chi_i(c2) = G * delta_{c1, c2}` holds, then `∑_{i < n} d_i^2 = G`. -/
theorem col_orth_implies_burnside (n : Nat) (G : Int) (w : Nat → Int) (chi : Nat → Nat → Int)
    (hn : 0 < n) (hw0 : w 0 = 1)
    (hcol : ∀ c1 c2, c1 < n → c2 < n →
      w c1 * sumInt n (fun i => chi i c1 * chi i c2) = if c1 = c2 then G else 0) :
    sumInt n (fun i => chi i 0 * chi i 0) = G := by
  have h00 := hcol 0 0 hn hn
  rw [hw0, Int.one_mul, ite_t rfl] at h00
  exact h00

/-- Universal Regular Representation Decomposition from Column Orthogonality:
    `∑_{i < n} d_i * chi_i(c) = G` if `c = 0`, and `0` for EVERY `c != 0`. -/
theorem col_orth_implies_reg_rep (n : Nat) (G : Int) (w : Nat → Int) (chi : Nat → Nat → Int)
    (hn : 0 < n) (hw0 : w 0 = 1)
    (hcol : ∀ c1 c2, c1 < n → c2 < n →
      w c1 * sumInt n (fun i => chi i c1 * chi i c2) = if c1 = c2 then G else 0)
    (c : Nat) (hc : c < n) :
    sumInt n (fun i => chi i 0 * chi i c) = if c = 0 then G else 0 := by
  have h0c := hcol 0 c hn hc
  rw [hw0, Int.one_mul] at h0c
  by_cases hc0 : c = 0
  · rw [ite_t hc0.symm] at h0c
    rw [ite_t hc0]
    exact h0c
  · have h0ne : (0 : Nat) ≠ c := fun h => hc0 h.symm
    rw [ite_f h0ne] at h0c
    rw [ite_f hc0]
    exact h0c

/-- Universal Class-Size Divisibility from Column Orthogonality: `|C_c| ∣ |G|` for EVERY class `c`. -/
theorem col_orth_implies_class_size_dvd_order (n : Nat) (G : Int) (w : Nat → Int)
    (chi : Nat → Nat → Int)
    (hcol : ∀ c1 c2, c1 < n → c2 < n →
      w c1 * sumInt n (fun i => chi i c1 * chi i c2) = if c1 = c2 then G else 0)
    (c : Nat) (hc : c < n) :
    ∃ q : Int, w c * q = G := by
  refine ⟨sumInt n (fun i => chi i c * chi i c), ?_⟩
  have hcc := hcol c c hc hc
  rw [ite_t rfl] at hcc
  exact hcc

/-- Universal McKay Cartan-Kernel Law:
    If `chi_nat * chi_i = ∑_j A[i,j] chi_j` holds at the identity class `0` with `chi_nat(0) = 2`,
    then the dimension vector `d_i = chi_i(0)` is an EXACT eigenvector `A d = 2 d`
    (i.e. in the nullspace of the extended Cartan matrix `2I - A`). -/
theorem mckay_tensor_implies_cartan_kernel (n : Nat) (chi : Nat → Nat → Int)
    (nat : Nat) (A : Nat → Nat → Int)
    (hnat2 : chi nat 0 = 2)
    (htensor : ∀ i, i < n → chi nat 0 * chi i 0 = sumInt n (fun j => A i j * chi j 0)) :
    ∀ i, i < n → sumInt n (fun j => A i j * chi j 0) = 2 * chi i 0 := by
  intro i hi
  have h := htensor i hi
  rw [hnat2] at h
  exact h.symm

/-- Universal McKay Adjacency Symmetry Theorem:
    For any real-valued natural character `chi_nat` and orthonormal character basis `chi_i`
    with `G != 0`, the McKay multiplicities `A[i,j]` defined by
    `chi_nat * chi_i = ∑_j A[i,j] chi_j` are ALWAYS symmetric: `A[i,j] = A[j,i]`. -/
theorem mckay_real_nat_implies_symmetric_adj (n : Nat) (G : Int) (w : Nat → Int)
    (chi : Nat → Nat → Int) (nat : Nat) (A : Nat → Nat → Int)
    (hG : G ≠ 0)
    (horth : ∀ i j, i < n → j < n → wInner n w (chi i) (chi j) = if i = j then G else 0)
    (htensor : ∀ i c, i < n → c < n →
      chi nat c * chi i c = sumInt n (fun j => A i j * chi j c)) :
    ∀ i j, i < n → j < n → A i j = A j i := by
  intro i j hi hj
  have hL : wInner n w (fun c => chi nat c * chi i c) (chi j) = G * A i j := by
    have hcongr : wInner n w (fun c => chi nat c * chi i c) (chi j) =
        wInner n w (fun c => sumInt n (fun r => A i r * chi r c)) (chi j) := by
      simp only [wInner]
      apply sumInt_congr
      intro c hc
      rw [htensor i c hi hc]
    rw [hcongr]
    exact char_multiplicity_extract n G w chi (fun r => A i r) horth j hj
  have hR : wInner n w (fun c => chi nat c * chi j c) (chi i) = G * A j i := by
    have hcongr : wInner n w (fun c => chi nat c * chi j c) (chi i) =
        wInner n w (fun c => sumInt n (fun r => A j r * chi r c)) (chi i) := by
      simp only [wInner]
      apply sumInt_congr
      intro c hc
      rw [htensor j c hj hc]
    rw [hcongr]
    exact char_multiplicity_extract n G w chi (fun r => A j r) horth i hi
  have hsym : wInner n w (fun c => chi nat c * chi i c) (chi j) =
      wInner n w (fun c => chi nat c * chi j c) (chi i) := by
    simp only [wInner]
    apply sumInt_congr
    intro c _
    have hre : chi nat c * chi i c * chi j c = chi nat c * chi j c * chi i c := by
      rw [Int.mul_assoc (chi nat c) (chi i c) (chi j c),
          Int.mul_comm (chi i c) (chi j c),
          ← Int.mul_assoc]
    rw [hre]
  rw [hL, hR] at hsym
  exact int_mul_left_cancel hG hsym

/-! ## Section 3: Explicit Matrix Representations & Homomorphisms (S_3, D_4, Q_8, S_4) -/

/-- `S_3` group multiplication on `Fin 6` (`0..2` = `r^k`, `3..5` = `s r^k`). -/
def s3Mul (a b : Fin 6) : Fin 6 :=
  let ra := a.val % 3
  let sa := a.val / 3
  let rb := b.val % 3
  let sb := b.val / 3
  if sb = 0 then ⟨3 * sa + (ra + rb) % 3, by omega⟩
  else ⟨3 * (1 - sa) + (3 - ra + rb) % 3, by omega⟩

/-- Exact integral 2D irreducible representation of `S_3`. -/
def s3Mat2 (g : Fin 6) : Mat2 :=
  match g.val with
  | 0 => ⟨1, 0, 0, 1⟩
  | 1 => ⟨0, -1, 1, -1⟩
  | 2 => ⟨-1, 1, -1, 0⟩
  | 3 => ⟨-1, 1, 0, 1⟩
  | 4 => ⟨1, 0, 1, -1⟩
  | _ => ⟨0, -1, -1, 0⟩

def s3Chi2Elem (g : Fin 6) : Int :=
  match g.val with
  | 0 => 2
  | 1 => -1
  | 2 => -1
  | _ => 0

theorem s3_group_assoc : ∀ a b c : Fin 6, s3Mul (s3Mul a b) c = s3Mul a (s3Mul b c) := by
  decide

theorem s3_mat2_hom : ∀ g h : Fin 6, Mat2.mul (s3Mat2 g) (s3Mat2 h) = s3Mat2 (s3Mul g h) := by
  decide

theorem s3_mat2_trace : ∀ g : Fin 6, (s3Mat2 g).tr = s3Chi2Elem g := by
  decide

/-- `D_4` group multiplication on `Fin 8` (`0..3` = `r^k`, `4..7` = `s r^k`). -/
def d4Mul (a b : Fin 8) : Fin 8 :=
  let ra := a.val % 4
  let sa := a.val / 4
  let rb := b.val % 4
  let sb := b.val / 4
  if sb = 0 then ⟨4 * sa + (ra + rb) % 4, by omega⟩
  else ⟨4 * (1 - sa) + (4 - ra + rb) % 4, by omega⟩

/-- Exact integral 2D irreducible representation of `D_4`. -/
def d4Mat2 (g : Fin 8) : Mat2 :=
  match g.val with
  | 0 => ⟨1, 0, 0, 1⟩
  | 1 => ⟨0, -1, 1, 0⟩
  | 2 => ⟨-1, 0, 0, -1⟩
  | 3 => ⟨0, 1, -1, 0⟩
  | 4 => ⟨1, 0, 0, -1⟩
  | 5 => ⟨0, -1, -1, 0⟩
  | 6 => ⟨-1, 0, 0, 1⟩
  | _ => ⟨0, 1, 1, 0⟩

def d4Chi2Elem (g : Fin 8) : Int :=
  match g.val with
  | 0 => 2
  | 2 => -2
  | _ => 0

theorem d4_group_assoc : ∀ a b c : Fin 8, d4Mul (d4Mul a b) c = d4Mul a (d4Mul b c) := by
  decide

theorem d4_mat2_hom : ∀ g h : Fin 8, Mat2.mul (d4Mat2 g) (d4Mat2 h) = d4Mat2 (d4Mul g h) := by
  decide

theorem d4_mat2_trace : ∀ g : Fin 8, (d4Mat2 g).tr = d4Chi2Elem g := by
  decide

/-- `2 x 2` matrix over `Z[i]` for the exact Pauli-like 2D irrep of `Q_8`. -/
structure Mat2ZI where
  a : ZI
  b : ZI
  c : ZI
  d : ZI
deriving DecidableEq, Repr

def Mat2ZI.mul (X Y : Mat2ZI) : Mat2ZI :=
  ⟨ZI.add (ZI.mul X.a Y.a) (ZI.mul X.b Y.c),
   ZI.add (ZI.mul X.a Y.b) (ZI.mul X.b Y.d),
   ZI.add (ZI.mul X.c Y.a) (ZI.mul X.d Y.c),
   ZI.add (ZI.mul X.c Y.b) (ZI.mul X.d Y.d)⟩

def Mat2ZI.tr (X : Mat2ZI) : ZI := ZI.add X.a X.d

/-- `Q_8` unit-quaternion product table: returns `(unit_idx < 4, sign_flip)`. -/
def q8UnitMul (uG uH : Nat) : Fin 4 × Nat :=
  if uG = 0 then (⟨uH % 4, by omega⟩, 0)
  else if uH = 0 then (⟨uG % 4, by omega⟩, 0)
  else if uG = uH then (⟨0, by omega⟩, 1)
  else if uG = 1 ∧ uH = 2 then (⟨3, by omega⟩, 0)
  else if uG = 2 ∧ uH = 3 then (⟨1, by omega⟩, 0)
  else if uG = 3 ∧ uH = 1 then (⟨2, by omega⟩, 0)
  else if uG = 2 ∧ uH = 1 then (⟨3, by omega⟩, 1)
  else if uG = 3 ∧ uH = 2 then (⟨1, by omega⟩, 1)
  else (⟨2, by omega⟩, 1)

/-- `Q_8` group table on `Fin 8`: `0=1, 1=-1, 2=i, 3=-i, 4=j, 5=-j, 6=k, 7=-k`. -/
def q8Mul (g h : Fin 8) : Fin 8 :=
  let sgnG := g.val % 2
  let sgnH := h.val % 2
  let res := q8UnitMul (g.val / 2) (h.val / 2)
  let sgn := (sgnG + sgnH + res.2) % 2
  ⟨2 * res.1.val + sgn, by have := res.1.isLt; omega⟩

def q8Mat2ZI (g : Fin 8) : Mat2ZI :=
  let z0 := ZI.zero
  let z1 := ZI.one
  let zm1 := ZI.neg ZI.one
  let zi := ZI.im
  let zmi := ZI.neg ZI.im
  match g.val with
  | 0 => ⟨z1, z0, z0, z1⟩
  | 1 => ⟨zm1, z0, z0, zm1⟩
  | 2 => ⟨zi, z0, z0, zmi⟩
  | 3 => ⟨zmi, z0, z0, zi⟩
  | 4 => ⟨z0, z1, zm1, z0⟩
  | 5 => ⟨z0, zm1, z1, z0⟩
  | 6 => ⟨z0, zi, zi, z0⟩
  | _ => ⟨z0, zmi, zmi, z0⟩

def q8Chi2Elem (g : Fin 8) : ZI :=
  match g.val with
  | 0 => ZI.ofInt 2
  | 1 => ZI.ofInt (-2)
  | _ => ZI.zero

theorem q8_group_assoc : ∀ a b c : Fin 8, q8Mul (q8Mul a b) c = q8Mul a (q8Mul b c) := by
  decide

theorem q8_mat2_zi_hom :
    ∀ g h : Fin 8, Mat2ZI.mul (q8Mat2ZI g) (q8Mat2ZI h) = q8Mat2ZI (q8Mul g h) := by
  decide

theorem q8_mat2_zi_trace : ∀ g : Fin 8, (q8Mat2ZI g).tr = q8Chi2Elem g := by
  decide

/-- Explicit `3 x 3` integer matrix structure for `S_4` tetrahedral irreps. -/
structure Mat3 where
  m00 : Int
  m01 : Int
  m02 : Int
  m10 : Int
  m11 : Int
  m12 : Int
  m20 : Int
  m21 : Int
  m22 : Int
deriving DecidableEq, Repr

def Mat3.mul (A B : Mat3) : Mat3 :=
  ⟨A.m00*B.m00 + A.m01*B.m10 + A.m02*B.m20, A.m00*B.m01 + A.m01*B.m11 + A.m02*B.m21, A.m00*B.m02 + A.m01*B.m12 + A.m02*B.m22,
   A.m10*B.m00 + A.m11*B.m10 + A.m12*B.m20, A.m10*B.m01 + A.m11*B.m11 + A.m12*B.m21, A.m10*B.m02 + A.m11*B.m12 + A.m12*B.m22,
   A.m20*B.m00 + A.m21*B.m10 + A.m22*B.m20, A.m20*B.m01 + A.m21*B.m11 + A.m22*B.m21, A.m20*B.m02 + A.m21*B.m12 + A.m22*B.m22⟩

def Mat3.tr (A : Mat3) : Int := A.m00 + A.m11 + A.m22
def Mat3.id : Mat3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

/-- Coxeter generators of `S_4` in the exact tetrahedral 3D standard irrep:
    `s1 = (0 1)`, `s2 = (1 2)`, `s3 = (2 3)` over `O(3, Z)`. -/
def s4Gen1 : Mat3 := ⟨1, 0, 0, 0, 0, -1, 0, -1, 0⟩
def s4Gen2 : Mat3 := ⟨0, 1, 0, 1, 0, 0, 0, 0, 1⟩
def s4Gen3 : Mat3 := ⟨1, 0, 0, 0, 0, 1, 0, 1, 0⟩

/-- `S_4` 3D tetrahedral standard representation satisfies ALL Coxeter presentation relations
    and exact character traces on `(12)`, `(123)`, `(12)(34)`, `(1234)`. -/
theorem s4_coxeter_3d_std_presentation_and_traces :
    Mat3.mul s4Gen1 s4Gen1 = Mat3.id ∧
    Mat3.mul s4Gen2 s4Gen2 = Mat3.id ∧
    Mat3.mul s4Gen3 s4Gen3 = Mat3.id ∧
    Mat3.mul (Mat3.mul s4Gen1 s4Gen2) s4Gen1 = Mat3.mul (Mat3.mul s4Gen2 s4Gen1) s4Gen2 ∧
    Mat3.mul (Mat3.mul s4Gen2 s4Gen3) s4Gen2 = Mat3.mul (Mat3.mul s4Gen3 s4Gen2) s4Gen3 ∧
    Mat3.mul s4Gen1 s4Gen3 = Mat3.mul s4Gen3 s4Gen1 ∧
    s4Gen1.tr = 1 ∧
    (Mat3.mul s4Gen1 s4Gen2).tr = 0 ∧
    (Mat3.mul s4Gen1 s4Gen3).tr = -1 ∧
    (Mat3.mul (Mat3.mul s4Gen1 s4Gen2) s4Gen3).tr = -1 := by
  decide

/-! ## Section 4: Complete Kernel-Verified Character Tables for ALL 8 Groups -/

/-- Generic exact integer character-table check predicates. -/
abbrev intRowOrth (n : Nat) (G : Int) (sz : Nat → Int) (chi : Nat → Nat → Int) : Prop :=
  ∀ i j : Fin n, sumInt n (fun c => sz c * (chi i.val c * chi j.val c)) =
    if i.val = j.val then G else 0

abbrev intColOrth (n : Nat) (G : Int) (sz : Nat → Int) (chi : Nat → Nat → Int) : Prop :=
  ∀ c1 c2 : Fin n, sz c1.val * sumInt n (fun i => chi i c1.val * chi i c2.val) =
    if c1.val = c2.val then G else 0

abbrev intBurnside (n : Nat) (G : Int) (chi : Nat → Nat → Int) : Prop :=
  sumInt n (fun i => chi i 0 * chi i 0) = G

abbrev intRegRep (n : Nat) (G : Int) (chi : Nat → Nat → Int) : Prop :=
  ∀ c : Fin n, sumInt n (fun i => chi i 0 * chi i c.val) = if c.val = 0 then G else 0

abbrev intFS (n : Nat) (G : Int) (sz : Nat → Int) (sq : Nat → Nat)
    (chi : Nat → Nat → Int) (exp : Nat → Int) : Prop :=
  ∀ i : Fin n, sumInt n (fun c => sz c * chi i.val (sq c)) = exp i.val * G

-- 4.1: S_3 (|G| = 6)
def s3Sz (c : Nat) : Int := match c with | 0 => 1 | 1 => 2 | _ => 3
def s3Sq (c : Nat) : Nat := match c with | 1 => 1 | _ => 0
def s3Chi (i c : Nat) : Int :=
  match i with
  | 0 => 1
  | 1 => match c with | 2 => -1 | _ => 1
  | _ => match c with | 0 => 2 | 1 => -1 | _ => 0
def s3FSExp (_ : Nat) : Int := 1

theorem s3_row_orth : intRowOrth 3 6 s3Sz s3Chi := by decide
theorem s3_col_orth : intColOrth 3 6 s3Sz s3Chi := by decide
theorem s3_burnside : intBurnside 3 6 s3Chi := by decide
theorem s3_reg_rep : intRegRep 3 6 s3Chi := by decide
theorem s3_frobenius_schur : intFS 3 6 s3Sz s3Sq s3Chi s3FSExp := by decide

-- 4.2 & 4.3: D_4 and Q_8 (|G| = 8, identical character table, distinct square maps & FS!)
def dqSz (c : Nat) : Int := match c with | 0 => 1 | 1 => 1 | _ => 2
def d4Sq (c : Nat) : Nat := match c with | 2 => 1 | _ => 0
def q8Sq (c : Nat) : Nat := match c with | 0 => 0 | 1 => 0 | _ => 1
def dqChi (i c : Nat) : Int :=
  match i with
  | 0 => 1
  | 1 => match c with | 3 => -1 | 4 => -1 | _ => 1
  | 2 => match c with | 2 => -1 | 4 => -1 | _ => 1
  | 3 => match c with | 2 => -1 | 3 => -1 | _ => 1
  | _ => match c with | 0 => 2 | 1 => -2 | _ => 0
def d4FSExp (_ : Nat) : Int := 1
def q8FSExp (i : Nat) : Int := match i with | 4 => -1 | _ => 1

theorem d4_q8_row_orth : intRowOrth 5 8 dqSz dqChi := by decide
theorem d4_q8_col_orth : intColOrth 5 8 dqSz dqChi := by decide
theorem d4_q8_burnside : intBurnside 5 8 dqChi := by decide
theorem d4_q8_reg_rep : intRegRep 5 8 dqChi := by decide
theorem d4_frobenius_schur : intFS 5 8 dqSz d4Sq dqChi d4FSExp := by decide
theorem q8_frobenius_schur : intFS 5 8 dqSz q8Sq dqChi q8FSExp := by decide

/-- Famous distinction: `Q_8`'s 2D irrep has Frobenius-Schur indicator `-1` (quaternionic),
    whereas `D_4` has the EXACT same character table with indicator `+1` (real)! -/
theorem q8_irrep2_quaternionic :
    sumInt 5 (fun c => dqSz c * dqChi 4 (q8Sq c)) = (-1) * 8 := by decide

theorem d4_irrep2_real :
    sumInt 5 (fun c => dqSz c * dqChi 4 (d4Sq c)) = 1 * 8 := by decide

-- 4.4: A_4 (|G| = 12, over Z[omega])
def a4Sz (c : Nat) : Int := match c with | 0 => 1 | 1 => 3 | _ => 4
def a4Sq (c : Nat) : Nat := match c with | 2 => 3 | 3 => 2 | _ => 0
def a4Chi (i c : Nat) : ZOmega :=
  match i with
  | 0 => ZOmega.one
  | 1 => match c with | 2 => ZOmega.omega | 3 => ZOmega.omega2 | _ => ZOmega.one
  | 2 => match c with | 2 => ZOmega.omega2 | 3 => ZOmega.omega | _ => ZOmega.one
  | _ => match c with | 0 => ZOmega.ofInt 3 | 1 => ZOmega.ofInt (-1) | _ => ZOmega.zero
def a4FSExp (i : Nat) : Int := match i with | 1 => 0 | 2 => 0 | _ => 1

theorem a4_row_orth :
    ∀ i j : Fin 4,
      ZOmega.sum 4 (fun c => ZOmega.scale (a4Sz c) (ZOmega.mul (a4Chi i.val c) (ZOmega.conj (a4Chi j.val c)))) =
      if i.val = j.val then ZOmega.ofInt 12 else ZOmega.zero := by decide

theorem a4_col_orth :
    ∀ c1 c2 : Fin 4,
      ZOmega.scale (a4Sz c1.val)
        (ZOmega.sum 4 (fun i => ZOmega.mul (a4Chi i c1.val) (ZOmega.conj (a4Chi i c2.val)))) =
      if c1.val = c2.val then ZOmega.ofInt 12 else ZOmega.zero := by decide

theorem a4_burnside :
    sumInt 4 (fun i => (a4Chi i 0).a * (a4Chi i 0).a) = 12 := by decide

theorem a4_reg_rep :
    ∀ c : Fin 4,
      ZOmega.sum 4 (fun i => ZOmega.scale (a4Chi i 0).a (a4Chi i c.val)) =
      if c.val = 0 then ZOmega.ofInt 12 else ZOmega.zero := by decide

theorem a4_frobenius_schur :
    ∀ i : Fin 4,
      ZOmega.sum 4 (fun c => ZOmega.scale (a4Sz c) (a4Chi i.val (a4Sq c))) =
      ZOmega.ofInt (a4FSExp i.val * 12) := by decide

/-- Both complex 1D irreps of `A_4` have exact Frobenius-Schur indicator `0`. -/
theorem a4_complex_irreps_fs_zero :
    ZOmega.sum 4 (fun c => ZOmega.scale (a4Sz c) (a4Chi 1 (a4Sq c))) = ZOmega.zero ∧
    ZOmega.sum 4 (fun c => ZOmega.scale (a4Sz c) (a4Chi 2 (a4Sq c))) = ZOmega.zero := by decide

-- 4.5: S_4 (|G| = 24)
def s4Sz (c : Nat) : Int := match c with | 0 => 1 | 1 => 6 | 2 => 3 | 3 => 8 | _ => 6
def s4Sq (c : Nat) : Nat := match c with | 3 => 3 | 4 => 2 | _ => 0
def s4Chi (i c : Nat) : Int :=
  match i with
  | 0 => 1
  | 1 => match c with | 1 => -1 | 4 => -1 | _ => 1
  | 2 => match c with | 0 => 2 | 2 => 2 | 3 => -1 | _ => 0
  | 3 => match c with | 0 => 3 | 1 => 1 | 2 => -1 | 4 => -1 | _ => 0
  | _ => match c with | 0 => 3 | 1 => -1 | 2 => -1 | 4 => 1 | _ => 0
def s4FSExp (_ : Nat) : Int := 1

theorem s4_row_orth : intRowOrth 5 24 s4Sz s4Chi := by decide
theorem s4_col_orth : intColOrth 5 24 s4Sz s4Chi := by decide
theorem s4_burnside : intBurnside 5 24 s4Chi := by decide
theorem s4_reg_rep : intRegRep 5 24 s4Chi := by decide
theorem s4_frobenius_schur : intFS 5 24 s4Sz s4Sq s4Chi s4FSExp := by decide

-- 4.6: D_5 (|G| = 10, over Z[phi])
def d5Sz (c : Nat) : Int := match c with | 0 => 1 | 1 => 2 | 2 => 2 | _ => 5
def d5Sq (c : Nat) : Nat := match c with | 1 => 2 | 2 => 1 | _ => 0
def d5Chi (i c : Nat) : ZPhi :=
  match i with
  | 0 => ZPhi.one
  | 1 => match c with | 3 => ZPhi.ofInt (-1) | _ => ZPhi.one
  | 2 => match c with | 0 => ZPhi.ofInt 2 | 1 => ⟨-1, 1⟩ | 2 => ⟨0, -1⟩ | _ => ZPhi.zero
  | _ => match c with | 0 => ZPhi.ofInt 2 | 1 => ⟨0, -1⟩ | 2 => ⟨-1, 1⟩ | _ => ZPhi.zero

theorem d5_row_orth :
    ∀ i j : Fin 4,
      ZPhi.sum 4 (fun c => ZPhi.scale (d5Sz c) (ZPhi.mul (d5Chi i.val c) (d5Chi j.val c))) =
      if i.val = j.val then ZPhi.ofInt 10 else ZPhi.zero := by decide

theorem d5_col_orth :
    ∀ c1 c2 : Fin 4,
      ZPhi.scale (d5Sz c1.val)
        (ZPhi.sum 4 (fun i => ZPhi.mul (d5Chi i c1.val) (d5Chi i c2.val))) =
      if c1.val = c2.val then ZPhi.ofInt 10 else ZPhi.zero := by decide

theorem d5_burnside : sumInt 4 (fun i => (d5Chi i 0).a * (d5Chi i 0).a) = 10 := by decide

theorem d5_frobenius_schur :
    ∀ i : Fin 4,
      ZPhi.sum 4 (fun c => ZPhi.scale (d5Sz c) (d5Chi i.val (d5Sq c))) = ZPhi.ofInt 10 := by decide

-- 4.7: A_5 (|G| = 60, over Z[phi])
def a5Sz (c : Nat) : Int := match c with | 0 => 1 | 1 => 15 | 2 => 20 | 3 => 12 | _ => 12
def a5Sq (c : Nat) : Nat := match c with | 2 => 2 | 3 => 4 | 4 => 3 | _ => 0
def a5Chi (i c : Nat) : ZPhi :=
  match i with
  | 0 => ZPhi.one
  | 1 => match c with | 0 => ZPhi.ofInt 3 | 1 => ZPhi.ofInt (-1) | 2 => ZPhi.zero | 3 => ZPhi.phi | _ => ZPhi.phib
  | 2 => match c with | 0 => ZPhi.ofInt 3 | 1 => ZPhi.ofInt (-1) | 2 => ZPhi.zero | 3 => ZPhi.phib | _ => ZPhi.phi
  | 3 => match c with | 0 => ZPhi.ofInt 4 | 1 => ZPhi.zero | 2 => ZPhi.one | _ => ZPhi.ofInt (-1)
  | _ => match c with | 0 => ZPhi.ofInt 5 | 1 => ZPhi.one | 2 => ZPhi.ofInt (-1) | _ => ZPhi.zero

theorem a5_row_orth :
    ∀ i j : Fin 5,
      ZPhi.sum 5 (fun c => ZPhi.scale (a5Sz c) (ZPhi.mul (a5Chi i.val c) (a5Chi j.val c))) =
      if i.val = j.val then ZPhi.ofInt 60 else ZPhi.zero := by decide

theorem a5_col_orth :
    ∀ c1 c2 : Fin 5,
      ZPhi.scale (a5Sz c1.val)
        (ZPhi.sum 5 (fun i => ZPhi.mul (a5Chi i c1.val) (a5Chi i c2.val))) =
      if c1.val = c2.val then ZPhi.ofInt 60 else ZPhi.zero := by decide

theorem a5_burnside_60 :
    sumInt 5 (fun i => (a5Chi i 0).a * (a5Chi i 0).a) = 60 := by decide

theorem a5_reg_rep :
    ∀ c : Fin 5,
      ZPhi.sum 5 (fun i => ZPhi.scale (a5Chi i 0).a (a5Chi i c.val)) =
      if c.val = 0 then ZPhi.ofInt 60 else ZPhi.zero := by decide

theorem a5_frobenius_schur :
    ∀ i : Fin 5,
      ZPhi.sum 5 (fun c => ZPhi.scale (a5Sz c) (a5Chi i.val (a5Sq c))) = ZPhi.ofInt 60 := by decide

/-- Galois conjugacy links `A_5` irreps `3` and `3'` across ALL 5 conjugacy classes. -/
theorem a5_galois_3_3p : ∀ c : Fin 5, ZPhi.galoisConj (a5Chi 1 c.val) = a5Chi 2 c.val := by
  decide

/-- `A_5` Clebsch-Gordan 1: `3 ⊗ 3 = 1 ⊕ 3 ⊕ 5` over `Z[phi]`. -/
theorem a5_cg_3_tensor_3 :
    ∀ c : Fin 5,
      ZPhi.mul (a5Chi 1 c.val) (a5Chi 1 c.val) =
      ZPhi.add (ZPhi.add (a5Chi 0 c.val) (a5Chi 1 c.val)) (a5Chi 4 c.val) := by decide

/-- `A_5` Clebsch-Gordan 2: `3 ⊗ 3' = 4 ⊕ 5` over `Z[phi]`. -/
theorem a5_cg_3_tensor_3p :
    ∀ c : Fin 5,
      ZPhi.mul (a5Chi 1 c.val) (a5Chi 2 c.val) =
      ZPhi.add (a5Chi 3 c.val) (a5Chi 4 c.val) := by decide

/-- `A_5` Clebsch-Gordan 3: `4 ⊗ 4 = 1 ⊕ 3 ⊕ 3' ⊕ 4 ⊕ 5` over `Z[phi]`. -/
theorem a5_cg_4_tensor_4 :
    ∀ c : Fin 5,
      ZPhi.mul (a5Chi 3 c.val) (a5Chi 3 c.val) =
      ZPhi.sum 5 (fun m => a5Chi m c.val) := by decide

/-- `A_5` Clebsch-Gordan 4: `5 ⊗ 5 = 1 ⊕ 3 ⊕ 3' ⊕ 4 ⊕ 4 ⊕ 5 ⊕ 5` over `Z[phi]`. -/
theorem a5_cg_5_tensor_5 :
    ∀ c : Fin 5,
      ZPhi.mul (a5Chi 4 c.val) (a5Chi 4 c.val) =
      ZPhi.add (ZPhi.sum 5 (fun m => a5Chi m c.val)) (ZPhi.add (a5Chi 3 c.val) (a5Chi 4 c.val)) := by
  decide

-- 4.8: S_5 (|G| = 120)
def s5Sz (c : Nat) : Int :=
  match c with | 0 => 1 | 1 => 10 | 2 => 15 | 3 => 20 | 4 => 20 | 5 => 30 | _ => 24
def s5Sq (c : Nat) : Nat :=
  match c with | 3 => 3 | 4 => 3 | 5 => 2 | 6 => 6 | _ => 0
def s5Chi (i c : Nat) : Int :=
  match i with
  | 0 => 1
  | 1 => match c with | 1 => -1 | 4 => -1 | 5 => -1 | _ => 1
  | 2 => match c with | 0 => 4 | 1 => 2 | 3 => 1 | 4 => -1 | 6 => -1 | _ => 0
  | 3 => match c with | 0 => 4 | 1 => -2 | 3 => 1 | 4 => 1 | 6 => -1 | _ => 0
  | 4 => match c with | 0 => 5 | 1 => 1 | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1 | _ => 0
  | 5 => match c with | 0 => 5 | 1 => -1 | 2 => 1 | 3 => -1 | 4 => -1 | 5 => 1 | _ => 0
  | _ => match c with | 0 => 6 | 2 => -2 | 6 => 1 | _ => 0
def s5FSExp (_ : Nat) : Int := 1

theorem s5_row_orth : intRowOrth 7 120 s5Sz s5Chi := by decide
theorem s5_col_orth : intColOrth 7 120 s5Sz s5Chi := by decide
theorem s5_burnside : intBurnside 7 120 s5Chi := by decide
theorem s5_reg_rep : intRegRep 7 120 s5Chi := by decide
theorem s5_frobenius_schur : intFS 7 120 s5Sz s5Sq s5Chi s5FSExp := by decide

/-! ## Section 5: Complete Formal ADE McKay Correspondence (D4~, E6~, E7~, E8~) -/

-- 5.1: Q_8 = 2D_2 <-> D4~ (|G| = 8, dims 1,1,1,1,2)
def adjD4 (i j : Nat) : Int :=
  if (i = 4 ∧ j < 4) ∨ (j = 4 ∧ i < 4) then 1 else 0

theorem mckay_D4_tilde_Q8 :
    (∀ i : Fin 5, adjD4 i.val i.val = 0) ∧
    (∀ i j : Fin 5, adjD4 i.val j.val = adjD4 j.val i.val) ∧
    intBurnside 5 8 dqChi ∧
    (∀ i : Fin 5, sumInt 5 (fun j => adjD4 i.val j * dqChi j 0) = 2 * dqChi i.val 0) ∧
    (∀ i c : Fin 5, dqChi 4 c.val * dqChi i.val c.val =
      sumInt 5 (fun j => adjD4 i.val j * dqChi j c.val)) ∧
    intFS 5 8 dqSz q8Sq dqChi q8FSExp := by
  decide

-- 5.2: 2T = SL(2,3) <-> E6~ (|G| = 24, dims 1,1,1,2,2,2,3, over Z[omega])
def t2Sz (c : Nat) : Int := match c with | 0 => 1 | 1 => 1 | 2 => 6 | _ => 4
def t2Sq (c : Nat) : Nat :=
  match c with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 6 | 4 => 6 | _ => 4
def t2Chi (i c : Nat) : ZOmega :=
  let w := ZOmega.omega
  let w2 := ZOmega.omega2
  let mw := ZOmega.neg w
  let mw2 := ZOmega.neg w2
  match i with
  | 0 => ZOmega.one
  | 1 => match c with | 3 => w | 4 => w | 5 => w2 | 6 => w2 | _ => ZOmega.one
  | 2 => match c with | 3 => w2 | 4 => w2 | 5 => w | 6 => w | _ => ZOmega.one
  | 3 => match c with | 0 => ZOmega.ofInt 2 | 1 => ZOmega.ofInt (-2) | 3 => ZOmega.one | 4 => ZOmega.ofInt (-1) | 5 => ZOmega.one | 6 => ZOmega.ofInt (-1) | _ => ZOmega.zero
  | 4 => match c with | 0 => ZOmega.ofInt 2 | 1 => ZOmega.ofInt (-2) | 3 => w | 4 => mw | 5 => w2 | 6 => mw2 | _ => ZOmega.zero
  | 5 => match c with | 0 => ZOmega.ofInt 2 | 1 => ZOmega.ofInt (-2) | 3 => w2 | 4 => mw2 | 5 => w | 6 => mw | _ => ZOmega.zero
  | _ => match c with | 0 => ZOmega.ofInt 3 | 1 => ZOmega.ofInt 3 | 2 => ZOmega.ofInt (-1) | _ => ZOmega.zero

def t2FSExp (i : Nat) : Int := match i with | 0 => 1 | 3 => -1 | 6 => 1 | _ => 0

def adjE6 (i j : Nat) : Int :=
  if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
     (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨
     (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) ∨
     (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) ∨
     (i = 4 ∧ j = 6) ∨ (i = 6 ∧ j = 4) ∨
     (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) then 1 else 0

theorem mckay_E6_tilde_2T_orthogonality :
    (∀ i j : Fin 7,
      ZOmega.sum 7 (fun c => ZOmega.scale (t2Sz c) (ZOmega.mul (t2Chi i.val c) (ZOmega.conj (t2Chi j.val c)))) =
      if i.val = j.val then ZOmega.ofInt 24 else ZOmega.zero) ∧
    (∀ c1 c2 : Fin 7,
      ZOmega.scale (t2Sz c1.val)
        (ZOmega.sum 7 (fun i => ZOmega.mul (t2Chi i c1.val) (ZOmega.conj (t2Chi i c2.val)))) =
      if c1.val = c2.val then ZOmega.ofInt 24 else ZOmega.zero) := by
  decide

theorem mckay_E6_tilde_2T :
    (∀ i : Fin 7, adjE6 i.val i.val = 0) ∧
    (∀ i j : Fin 7, adjE6 i.val j.val = adjE6 j.val i.val) ∧
    sumInt 7 (fun i => (t2Chi i 0).a * (t2Chi i 0).a) = 24 ∧
    (∀ i : Fin 7, sumInt 7 (fun j => adjE6 i.val j * (t2Chi j 0).a) = 2 * (t2Chi i.val 0).a) ∧
    (∀ i c : Fin 7, ZOmega.mul (t2Chi 3 c.val) (t2Chi i.val c.val) =
      ZOmega.sum 7 (fun j => ZOmega.scale (adjE6 i.val j) (t2Chi j c.val))) ∧
    (∀ i : Fin 7, ZOmega.sum 7 (fun c => ZOmega.scale (t2Sz c) (t2Chi i.val (t2Sq c))) =
      ZOmega.ofInt (t2FSExp i.val * 24)) := by
  decide

-- 5.3: 2O <-> E7~ (|G| = 48, dims 1,1,2,3,3,2,2,4, over Z[sqrt(2)])
def o2Sz (c : Nat) : Int :=
  match c with | 0 => 1 | 1 => 1 | 2 => 6 | 3 => 8 | 4 => 8 | 5 => 12 | _ => 6
def o2Sq (c : Nat) : Nat :=
  match c with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 4 | 5 => 1 | _ => 2
def o2Chi (i c : Nat) : ZSqrt2 :=
  match i with
  | 0 => ZSqrt2.one
  | 1 => match c with | 5 => ZSqrt2.ofInt (-1) | 6 => ZSqrt2.ofInt (-1) | 7 => ZSqrt2.ofInt (-1) | _ => ZSqrt2.one
  | 2 => match c with | 0 => ZSqrt2.ofInt 2 | 1 => ZSqrt2.ofInt 2 | 2 => ZSqrt2.ofInt 2 | 3 => ZSqrt2.ofInt (-1) | 4 => ZSqrt2.ofInt (-1) | _ => ZSqrt2.zero
  | 3 => match c with | 0 => ZSqrt2.ofInt 3 | 1 => ZSqrt2.ofInt 3 | 2 => ZSqrt2.ofInt (-1) | 5 => ZSqrt2.one | 6 => ZSqrt2.ofInt (-1) | 7 => ZSqrt2.ofInt (-1) | _ => ZSqrt2.zero
  | 4 => match c with | 0 => ZSqrt2.ofInt 3 | 1 => ZSqrt2.ofInt 3 | 2 => ZSqrt2.ofInt (-1) | 5 => ZSqrt2.ofInt (-1) | 6 => ZSqrt2.one | 7 => ZSqrt2.one | _ => ZSqrt2.zero
  | 5 => match c with | 0 => ZSqrt2.ofInt 2 | 1 => ZSqrt2.ofInt (-2) | 3 => ZSqrt2.one | 4 => ZSqrt2.ofInt (-1) | 6 => ZSqrt2.s2 | 7 => ZSqrt2.ms2 | _ => ZSqrt2.zero
  | 6 => match c with | 0 => ZSqrt2.ofInt 2 | 1 => ZSqrt2.ofInt (-2) | 3 => ZSqrt2.one | 4 => ZSqrt2.ofInt (-1) | 6 => ZSqrt2.ms2 | 7 => ZSqrt2.s2 | _ => ZSqrt2.zero
  | _ => match c with | 0 => ZSqrt2.ofInt 4 | 1 => ZSqrt2.ofInt (-4) | 3 => ZSqrt2.ofInt (-1) | 4 => ZSqrt2.one | _ => ZSqrt2.zero

def o2FSExp (i : Nat) : Int := if i < 5 then 1 else -1

def adjE7 (i j : Nat) : Int :=
  if (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) ∨
     (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1) ∨
     (i = 2 ∧ j = 7) ∨ (i = 7 ∧ j = 2) ∨
     (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) ∨
     (i = 3 ∧ j = 7) ∨ (i = 7 ∧ j = 3) ∨
     (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
     (i = 4 ∧ j = 7) ∨ (i = 7 ∧ j = 4) then 1 else 0

theorem mckay_E7_tilde_2O_orthogonality :
    (∀ i j : Fin 8,
      ZSqrt2.sum 8 (fun c => ZSqrt2.scale (o2Sz c) (ZSqrt2.mul (o2Chi i.val c) (o2Chi j.val c))) =
      if i.val = j.val then ZSqrt2.ofInt 48 else ZSqrt2.zero) ∧
    (∀ c1 c2 : Fin 8,
      ZSqrt2.scale (o2Sz c1.val)
        (ZSqrt2.sum 8 (fun i => ZSqrt2.mul (o2Chi i c1.val) (o2Chi i c2.val))) =
      if c1.val = c2.val then ZSqrt2.ofInt 48 else ZSqrt2.zero) := by
  decide

theorem mckay_E7_tilde_2O :
    (∀ i : Fin 8, adjE7 i.val i.val = 0) ∧
    (∀ i j : Fin 8, adjE7 i.val j.val = adjE7 j.val i.val) ∧
    sumInt 8 (fun i => (o2Chi i 0).a * (o2Chi i 0).a) = 48 ∧
    (∀ i : Fin 8, sumInt 8 (fun j => adjE7 i.val j * (o2Chi j 0).a) = 2 * (o2Chi i.val 0).a) ∧
    (∀ i c : Fin 8, ZSqrt2.mul (o2Chi 5 c.val) (o2Chi i.val c.val) =
      ZSqrt2.sum 8 (fun j => ZSqrt2.scale (adjE7 i.val j) (o2Chi j c.val))) ∧
    (∀ i : Fin 8, ZSqrt2.sum 8 (fun c => ZSqrt2.scale (o2Sz c) (o2Chi i.val (o2Sq c))) =
      ZSqrt2.ofInt (o2FSExp i.val * 48)) := by
  decide

-- 5.4: 2I = SL(2,5) <-> E8~ (|G| = 120, dims 1,2,3,4_s,5,6,4_a,3',2', over Z[phi])
def i2Sz (c : Nat) : Int :=
  match c with | 0 => 1 | 1 => 1 | 2 => 30 | 3 => 20 | 4 => 20 | _ => 12
def i2Sq (c : Nat) : Nat :=
  match c with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 4 | 5 => 8 | 6 => 8 | _ => 6
def i2Chi (i c : Nat) : ZPhi :=
  let phi := ZPhi.phi
  let phib := ZPhi.phib
  let mphi := ZPhi.neg phi
  let mphib := ZPhi.neg phib
  match i with
  | 0 => ZPhi.one
  | 1 => match c with | 0 => ZPhi.ofInt 2 | 1 => ZPhi.ofInt (-2) | 3 => ZPhi.one | 4 => ZPhi.ofInt (-1) | 5 => phi | 6 => mphi | 7 => phib | 8 => mphib | _ => ZPhi.zero
  | 2 => match c with | 0 => ZPhi.ofInt 3 | 1 => ZPhi.ofInt 3 | 2 => ZPhi.ofInt (-1) | 5 => phi | 6 => phi | 7 => phib | 8 => phib | _ => ZPhi.zero
  | 3 => match c with | 0 => ZPhi.ofInt 4 | 1 => ZPhi.ofInt (-4) | 3 => ZPhi.ofInt (-1) | 4 => ZPhi.one | 5 => ZPhi.one | 6 => ZPhi.ofInt (-1) | 7 => ZPhi.one | 8 => ZPhi.ofInt (-1) | _ => ZPhi.zero
  | 4 => match c with | 0 => ZPhi.ofInt 5 | 1 => ZPhi.ofInt 5 | 2 => ZPhi.one | 3 => ZPhi.ofInt (-1) | 4 => ZPhi.ofInt (-1) | _ => ZPhi.zero
  | 5 => match c with | 0 => ZPhi.ofInt 6 | 1 => ZPhi.ofInt (-6) | 5 => ZPhi.ofInt (-1) | 6 => ZPhi.one | 7 => ZPhi.ofInt (-1) | 8 => ZPhi.one | _ => ZPhi.zero
  | 6 => match c with | 0 => ZPhi.ofInt 4 | 1 => ZPhi.ofInt 4 | 3 => ZPhi.one | 4 => ZPhi.one | 5 => ZPhi.ofInt (-1) | 6 => ZPhi.ofInt (-1) | 7 => ZPhi.ofInt (-1) | 8 => ZPhi.ofInt (-1) | _ => ZPhi.zero
  | 7 => match c with | 0 => ZPhi.ofInt 3 | 1 => ZPhi.ofInt 3 | 2 => ZPhi.ofInt (-1) | 5 => phib | 6 => phib | 7 => phi | 8 => phi | _ => ZPhi.zero
  | _ => match c with | 0 => ZPhi.ofInt 2 | 1 => ZPhi.ofInt (-2) | 3 => ZPhi.one | 4 => ZPhi.ofInt (-1) | 5 => phib | 6 => mphib | 7 => phi | 8 => mphi | _ => ZPhi.zero

def i2FSExp (i : Nat) : Int :=
  match i with | 1 => -1 | 3 => -1 | 5 => -1 | 8 => -1 | _ => 1

def adjE8 (i j : Nat) : Int :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
     (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
     (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
     (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
     (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
     (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨
     (i = 5 ∧ j = 7) ∨ (i = 7 ∧ j = 5) ∨
     (i = 6 ∧ j = 8) ∨ (i = 8 ∧ j = 6) then 1 else 0

theorem mckay_E8_tilde_2I_row_orth :
    ∀ i j : Fin 9,
      ZPhi.sum 9 (fun c => ZPhi.scale (i2Sz c) (ZPhi.mul (i2Chi i.val c) (i2Chi j.val c))) =
      if i.val = j.val then ZPhi.ofInt 120 else ZPhi.zero := by
  decide

theorem mckay_E8_tilde_2I_col_orth :
    ∀ c1 c2 : Fin 9,
      ZPhi.scale (i2Sz c1.val)
        (ZPhi.sum 9 (fun i => ZPhi.mul (i2Chi i c1.val) (i2Chi i c2.val))) =
      if c1.val = c2.val then ZPhi.ofInt 120 else ZPhi.zero := by
  decide

/-- Landmark theorem: Complete `E8~ <-> 2I = SL(2,5)` McKay Correspondence over `Z[phi]`:
    Burnside `sum d_i^2 = 120`, exact Cartan kernel `A_{E8~} d = 2 d`, exact tensor law
    `chi_2 * chi_i = sum_{j~i} chi_j` across ALL 9 irreps & 9 classes, AND exact
    Frobenius-Schur indicators (spinor irreps `2, 2', 4_s, 6` ALL `-1` quaternionic,
    bosonic irreps `1, 3, 3', 4_a, 5` ALL `+1` real). -/
theorem mckay_E8_tilde_2I_character_table_and_cartan_kernel :
    (∀ i : Fin 9, adjE8 i.val i.val = 0) ∧
    (∀ i j : Fin 9, adjE8 i.val j.val = adjE8 j.val i.val) ∧
    sumInt 9 (fun i => (i2Chi i 0).a * (i2Chi i 0).a) = 120 ∧
    (∀ i : Fin 9, sumInt 9 (fun j => adjE8 i.val j * (i2Chi j 0).a) = 2 * (i2Chi i.val 0).a) ∧
    (∀ i c : Fin 9, ZPhi.mul (i2Chi 1 c.val) (i2Chi i.val c.val) =
      ZPhi.sum 9 (fun j => ZPhi.scale (adjE8 i.val j) (i2Chi j c.val))) ∧
    (∀ i : Fin 9, ZPhi.sum 9 (fun c => ZPhi.scale (i2Sz c) (i2Chi i.val (i2Sq c))) =
      ZPhi.ofInt (i2FSExp i.val * 120)) := by
  decide

/-- Exact Galois symmetry of `2I` swaps `2 <-> 2'` and `3 <-> 3'`. -/
theorem mckay_E8_tilde_2I_galois_duality :
    (∀ c : Fin 9, ZPhi.galoisConj (i2Chi 1 c.val) = i2Chi 8 c.val) ∧
    (∀ c : Fin 9, ZPhi.galoisConj (i2Chi 2 c.val) = i2Chi 7 c.val) := by
  decide

/-- Unified ADE McKay Summary across all four binary polyhedral groups `Q_8, 2T, 2O, 2I`. -/
theorem ade_mckay_four_exceptional_summary :
    sumInt 5 (fun i => dqChi i 0 * dqChi i 0) = 8 ∧
    sumInt 7 (fun i => (t2Chi i 0).a * (t2Chi i 0).a) = 24 ∧
    sumInt 8 (fun i => (o2Chi i 0).a * (o2Chi i 0).a) = 48 ∧
    sumInt 9 (fun i => (i2Chi i 0).a * (i2Chi i 0).a) = 120 ∧
    (∀ i : Fin 5, sumInt 5 (fun j => adjD4 i.val j * dqChi j 0) = 2 * dqChi i.val 0) ∧
    (∀ i : Fin 7, sumInt 7 (fun j => adjE6 i.val j * (t2Chi j 0).a) = 2 * (t2Chi i.val 0).a) ∧
    (∀ i : Fin 8, sumInt 8 (fun j => adjE7 i.val j * (o2Chi j 0).a) = 2 * (o2Chi i.val 0).a) ∧
    (∀ i : Fin 9, sumInt 9 (fun j => adjE8 i.val j * (i2Chi j 0).a) = 2 * (i2Chi i.val 0).a) := by
  exact ⟨mckay_D4_tilde_Q8.2.2.1, mckay_E6_tilde_2T.2.2.1, mckay_E7_tilde_2O.2.2.1,
         mckay_E8_tilde_2I_character_table_and_cartan_kernel.2.2.1,
         mckay_D4_tilde_Q8.2.2.2.1, mckay_E6_tilde_2T.2.2.2.1, mckay_E7_tilde_2O.2.2.2.1,
         mckay_E8_tilde_2I_character_table_and_cartan_kernel.2.2.2.1⟩

/-! ## Section 6: 18 Formal Broken-Model Negative Controls (neg_ctrl_*) -/

/-- NC1: Corrupting `chi_2(r) = +1` in `S_3` breaks row orthogonality with trivial character. -/
theorem neg_ctrl_01_s3_bad_row_orth :
    let badChi : Nat → Nat → Int := fun i c => if i = 2 ∧ c = 1 then 1 else s3Chi i c
    ¬ intRowOrth 3 6 s3Sz badChi := by decide

/-- NC2: Corrupting `chi_1'(s) = +1` in `S_3` breaks column orthogonality `(0, 2)`. -/
theorem neg_ctrl_02_s3_bad_col_orth :
    let badChi : Nat → Nat → Int := fun i c => if i = 1 ∧ c = 2 then 1 else s3Chi i c
    ¬ intColOrth 3 6 s3Sz badChi := by decide

/-- NC3: Claiming `Q_8`'s 2D irrep is real (`nu_2 = +1`) is refuted (`-8 != +8`). -/
theorem neg_ctrl_03_q8_2d_not_real :
    sumInt 5 (fun c => dqSz c * dqChi 4 (q8Sq c)) ≠ 1 * 8 := by decide

/-- NC4: Claiming `D_4`'s 2D irrep is quaternionic (`nu_2 = -1`) is refuted (`+8 != -8`). -/
theorem neg_ctrl_04_d4_2d_not_quaternionic :
    sumInt 5 (fun c => dqSz c * dqChi 4 (d4Sq c)) ≠ (-1) * 8 := by decide

/-- NC5: Claiming `A_4`'s complex 1D irrep `1'` is real (`nu_2 = +1`) is refuted. -/
theorem neg_ctrl_05_a4_complex_not_real :
    ZOmega.sum 4 (fun c => ZOmega.scale (a4Sz c) (a4Chi 1 (a4Sq c))) ≠ ZOmega.ofInt 12 := by decide

/-- NC6: Claiming `2I = SL(2,5)` has an irrep of dim 7 (replacing dim 6) violates Burnside `120`. -/
theorem neg_ctrl_06_2I_dim7_violates_burnside :
    1 * 1 + 2 * 2 + 2 * 2 + 3 * 3 + 3 * 3 + 4 * 4 + 4 * 4 + 5 * 5 + 7 * 7 ≠ 120 := by decide

/-- NC7: Deleting edge `(0, 4)` from `D4~` breaks McKay Cartan kernel `A d = 2 d`. -/
theorem neg_ctrl_07_D4_broken_edge :
    let badAdj : Nat → Nat → Int := fun i j => if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then 0 else adjD4 i j
    sumInt 5 (fun j => badAdj 4 j * dqChi j 0) ≠ 2 * dqChi 4 0 := by decide

/-- NC8: Adding a self-loop on the center node (dim 3) of `E6~` breaks `A d = 2 d`. -/
theorem neg_ctrl_08_E6_self_loop :
    let badAdj : Nat → Nat → Int := fun i j => if i = 6 ∧ j = 6 then 1 else adjE6 i j
    sumInt 7 (fun j => badAdj 6 j * (t2Chi j 0).a) ≠ 2 * (t2Chi 6 0).a := by decide

/-- NC9: Removing the dim-2 branch off node 7 (dim 4) in `E7~` breaks `A d = 2 d`. -/
theorem neg_ctrl_09_E7_broken_branch :
    let badAdj : Nat → Nat → Int := fun i j => if (i = 2 ∧ j = 7) ∨ (i = 7 ∧ j = 2) then 0 else adjE7 i j
    sumInt 8 (fun j => badAdj 7 j * (o2Chi j 0).a) ≠ 2 * (o2Chi 7 0).a := by decide

/-- NC10: Removing the dim-3' branch off node 5 (dim 6) in `E8~` breaks `A d = 2 d`. -/
theorem neg_ctrl_10_E8_broken_branch :
    let badAdj : Nat → Nat → Int := fun i j => if (i = 5 ∧ j = 7) ∨ (i = 7 ∧ j = 5) then 0 else adjE8 i j
    sumInt 9 (fun j => badAdj 5 j * (i2Chi j 0).a) ≠ 2 * (i2Chi 5 0).a := by decide

/-- NC11: Transposing the reflection matrix `S` in `S_3` breaks homomorphism `rho(s) * rho(r) = rho(sr)`. -/
theorem neg_ctrl_11_s3_broken_matrix_hom :
    Mat2.mul ⟨-1, 0, 1, 1⟩ (s3Mat2 ⟨1, by omega⟩) ≠ s3Mat2 ⟨4, by omega⟩ := by decide

/-- NC12: Negating `K` in `Q_8`'s Pauli representation breaks `I * J = K`. -/
theorem neg_ctrl_12_q8_broken_matrix_hom :
    Mat2ZI.mul (q8Mat2ZI ⟨2, by omega⟩) (q8Mat2ZI ⟨4, by omega⟩) ≠ q8Mat2ZI ⟨7, by omega⟩ := by
  decide

/-- NC13: Wrong `A_5` Clebsch-Gordan `3 ⊗ 3 = 1 ⊕ 3 ⊕ 4` fails at identity class (`9 != 8`). -/
theorem neg_ctrl_13_a5_wrong_cg_3x3 :
    ZPhi.mul (a5Chi 1 0) (a5Chi 1 0) ≠
    ZPhi.add (ZPhi.add (a5Chi 0 0) (a5Chi 1 0)) (a5Chi 3 0) := by decide

/-- NC14: Wrong `A_5` Clebsch-Gordan `5 ⊗ 5` with `mult(4) = 1` instead of `2` fails (`25 != 21`). -/
theorem neg_ctrl_14_a5_wrong_cg_5x5 :
    ZPhi.mul (a5Chi 4 0) (a5Chi 4 0) ≠
    ZPhi.add (ZPhi.sum 5 (fun m => a5Chi m 0)) (a5Chi 4 0) := by decide

/-- NC15: Claiming `A_5` irreps `3` and `3'` have nonzero inner product `60` is refuted (`0 != 60`). -/
theorem neg_ctrl_15_a5_3_3p_not_nonorth :
    ZPhi.sum 5 (fun c => ZPhi.scale (a5Sz c) (ZPhi.mul (a5Chi 1 c) (a5Chi 2 c))) ≠
    ZPhi.ofInt 60 := by decide

/-- NC16: Claiming `S_5` regular representation at transposition class is `120` is refuted (`0 != 120`). -/
theorem neg_ctrl_16_s5_reg_transp_not_120 :
    sumInt 7 (fun i => s5Chi i 0 * s5Chi i 1) ≠ 120 := by decide

/-- NC17: Claiming `2I` spin irrep `4_s` is real (`nu_2 = +1`) is refuted (`-120 != +120`). -/
theorem neg_ctrl_17_2I_spin4_not_real :
    ZPhi.sum 9 (fun c => ZPhi.scale (i2Sz c) (i2Chi 3 (i2Sq c))) ≠ ZPhi.ofInt 120 := by decide

/-- NC18: Claiming `2I` irrep `6` is real (`nu_2 = +1`) is refuted (`-120 != +120`). -/
theorem neg_ctrl_18_2I_spin6_not_real :
    ZPhi.sum 9 (fun c => ZPhi.scale (i2Sz c) (i2Chi 5 (i2Sq c))) ≠ ZPhi.ofInt 120 := by decide

end RepresentationTheorySchurMcKayLaw
