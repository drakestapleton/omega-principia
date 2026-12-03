/-
  StrassenAsymptoticExponentW24.lean
  Standalone Prestige Wave 24 — Zero-Dependency Lean 4.36.0 Core (Zero Mathlib, Zero Classical.choice)

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  License: Apache-2.0 WITH LLVM-exception

  Main Results (over an ARBITRARY Commutative Ring `CRing R`):
  1. Universal Integer-Lifting Metatheorem (`intScheme_lifts_to_any_CRing`):
     Any exact `Int`-coefficient bilinear scheme passing the decidable integer tensor-contraction
     identity lifts constructively to a valid `BilinScheme` over EVERY commutative ring `R`.
  2. Universal Arbitrary-Ring Lifting of Three Classical FMM Schemes (Zero `Classical.choice`):
     - Strassen (1969) `<2, 2, 2> : 7` (`strassen_2x2_cring`)
     - Laderman (1976) `<3, 3, 3> : 23` (`laderman_3x3_cring`)
     - Rectangular `<2, 2, 3> : 11` (`rect_223_cring`)
  3. Constructive Kronecker Product Submultiplicativity (`kron_submult`),
     `S_3` Cyclic Duality (`cyclic_duality`), and
     Strassen's Rectangular-to-Square Symmetrization Theorem (`symmetrization_cube`):
     `<m, n, p> : r -> <m*n*p, m*n*p, m*n*p> : r^3` over EVERY commutative ring `R`.
  4. Universal Power-Tower Constructions (`square_power_tower`, `rect_symmetrized_power_tower`,
     `strassen_power_tower`, `laderman_power_tower`, `sym223_power_tower`):
     Constructive `<2^k, 2^k, 2^k> : 7^k`, `<3^k, 3^k, 3^k> : 23^k`, and `<12^k, 12^k, 12^k> : 1331^k`
     for ALL `k : Nat` over EVERY commutative ring `R`.
  5. Exact Zero-Float 4-Tier Discrete Matrix-Multiplication Exponent Hierarchy (`exponent_hierarchy_strict`):
     - `Strassen < Laderman`: `<256, 256, 256> : 7^8 = 5,764,801` vs `<243, 243, 243> : 23^5 = 6,436,343`
       (`243 < 256` AND `7^8 < 23^5`).
     - `Laderman < Sym(<2,2,3>:11)`: `<3^16, 3^16, 3^16> : 23^16` vs `<12^7, 12^7, 12^7> : 1331^7`
       (`12^7 < 3^16` AND `23^16 < 1331^7`).
     - `Sym(<2,2,3>:11) < Naive Cubic`: `1331^k < (12^k)^3` for all `k >= 1`.
  6. Five Literal Broken-Model Negative Controls (`neg_ctrl_*`):
     - `neg_ctrl_strassen_drop_m7_fails` (over every nontrivial `CRing R`)
     - `neg_ctrl_laderman_drop_m23_fails` (over every nontrivial `CRing R`)
     - `neg_ctrl_laderman_cannot_beat_strassen_256` (zero axioms)
     - `neg_ctrl_sym223_cannot_beat_laderman` (zero axioms)
     - `neg_ctrl_naive_cannot_beat_strassen_all_k` (zero axioms)
-/

namespace StrassenAsymptoticExponentW24

/-! ## Section 1: Minimal Commutative Ring Class, Finite Sums, and `intCast` Homomorphism -/

class CRing (R : Type) where
  zero : R
  one : R
  add : R -> R -> R
  neg : R -> R
  mul : R -> R -> R
  add_assoc : forall a b c : R, add (add a b) c = add a (add b c)
  add_comm : forall a b : R, add a b = add b a
  zero_add : forall a : R, add zero a = a
  add_left_neg : forall a : R, add (neg a) a = zero
  mul_assoc : forall a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : forall a b : R, mul a b = mul b a
  one_mul : forall a : R, mul one a = a
  left_distrib : forall a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section RingBasics

variable {R : Type} [CRing R]

theorem radd_zero (a : R) : CRing.add a CRing.zero = a := by
  rw [CRing.add_comm, CRing.zero_add]

theorem radd_right_neg (a : R) : CRing.add a (CRing.neg a) = CRing.zero := by
  rw [CRing.add_comm, CRing.add_left_neg]

theorem rmul_one (a : R) : CRing.mul a CRing.one = a := by
  rw [CRing.mul_comm, CRing.one_mul]

theorem rright_distrib (a b c : R) :
    CRing.mul (CRing.add a b) c = CRing.add (CRing.mul a c) (CRing.mul b c) := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem radd_left_cancel {a b c : R} (h : CRing.add a b = CRing.add a c) : b = c := by
  have h1 := congrArg (CRing.add (CRing.neg a)) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add, CRing.zero_add] at h1
  exact h1

theorem rmul_zero (a : R) : CRing.mul a CRing.zero = CRing.zero := by
  apply radd_left_cancel (a := CRing.mul a CRing.zero)
  rw [← CRing.left_distrib, CRing.zero_add, radd_zero]

theorem rzero_mul (a : R) : CRing.mul CRing.zero a = CRing.zero := by
  rw [CRing.mul_comm, rmul_zero]

theorem rneg_eq_of_add_eq_zero {a b : R} (h : CRing.add a b = CRing.zero) : CRing.neg a = b := by
  apply radd_left_cancel (a := a)
  rw [radd_right_neg, h]

theorem rneg_zero : CRing.neg (CRing.zero : R) = CRing.zero :=
  rneg_eq_of_add_eq_zero (CRing.zero_add _)

theorem rneg_neg (a : R) : CRing.neg (CRing.neg a) = a :=
  rneg_eq_of_add_eq_zero (CRing.add_left_neg a)

theorem rneg_add (a b : R) :
    CRing.neg (CRing.add a b) = CRing.add (CRing.neg a) (CRing.neg b) := by
  apply rneg_eq_of_add_eq_zero
  rw [CRing.add_assoc, ← CRing.add_assoc b (CRing.neg a), CRing.add_comm b (CRing.neg a),
      CRing.add_assoc (CRing.neg a), radd_right_neg, radd_zero, radd_right_neg]

theorem rmul_neg (a b : R) : CRing.mul a (CRing.neg b) = CRing.neg (CRing.mul a b) := by
  symm; apply rneg_eq_of_add_eq_zero
  rw [← CRing.left_distrib, radd_right_neg, rmul_zero]

theorem rneg_mul (a b : R) : CRing.mul (CRing.neg a) b = CRing.neg (CRing.mul a b) := by
  rw [CRing.mul_comm, rmul_neg, CRing.mul_comm]

/-- Canonical ring homomorphism `Nat -> R`. -/
def natCast : Nat -> R
  | 0 => CRing.zero
  | n + 1 => CRing.add (natCast n) CRing.one

theorem natCast_zero : (natCast 0 : R) = CRing.zero := rfl

theorem natCast_one : (natCast 1 : R) = CRing.one := CRing.zero_add _

theorem natCast_add (a b : Nat) :
    (natCast (a + b) : R) = CRing.add (natCast a) (natCast b) := by
  induction b with
  | zero => rw [Nat.add_zero, natCast_zero, radd_zero]
  | succ b ih =>
    rw [Nat.add_succ]
    change CRing.add (natCast (a + b)) CRing.one = CRing.add (natCast a) (CRing.add (natCast b) CRing.one)
    rw [ih, CRing.add_assoc]

theorem natCast_mul (a b : Nat) :
    (natCast (a * b) : R) = CRing.mul (natCast a) (natCast b) := by
  induction b with
  | zero => rw [Nat.mul_zero, natCast_zero, rmul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, natCast_add, ih]
    change CRing.add (CRing.mul (natCast a) (natCast b)) (natCast a) =
           CRing.mul (natCast a) (CRing.add (natCast b) CRing.one)
    rw [CRing.left_distrib, rmul_one]

/-- Canonical ring homomorphism `Int -> R`. -/
def intCast : Int -> R
  | Int.ofNat n => natCast n
  | Int.negSucc n => CRing.neg (natCast (n + 1))

theorem intCast_ofNat (n : Nat) : (intCast (Int.ofNat n) : R) = natCast n := rfl
theorem intCast_zero : (intCast 0 : R) = CRing.zero := rfl
theorem intCast_one : (intCast 1 : R) = CRing.one := natCast_one
theorem intCast_neg_one : (intCast (-1) : R) = CRing.neg CRing.one := by
  change CRing.neg (natCast 1) = CRing.neg CRing.one
  rw [natCast_one]

theorem intCast_neg (x : Int) : (intCast (-x) : R) = CRing.neg (intCast x) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact rneg_zero.symm
    | succ k => rfl
  | negSucc k =>
    change (natCast (k + 1) : R) = CRing.neg (CRing.neg (natCast (k + 1)))
    exact (rneg_neg _).symm

theorem natCast_sub_add (a b : Nat) (h : b ≤ a) :
    CRing.add (natCast (a - b) : R) (natCast b) = natCast a := by
  rw [← natCast_add, Nat.sub_add_cancel h]

theorem intCast_subNatNat (a b : Nat) :
    (intCast (Int.subNatNat a b) : R) = CRing.add (natCast a) (CRing.neg (natCast b)) := by
  unfold Int.subNatNat
  cases h : b - a with
  | zero =>
    have hle : b ≤ a := Nat.le_of_sub_eq_zero h
    change (natCast (a - b) : R) = CRing.add (natCast a) (CRing.neg (natCast b))
    rw [← natCast_sub_add a b hle, CRing.add_assoc, radd_right_neg, radd_zero]
  | succ k =>
    have hlt : a < b := by omega
    have hbk : b = a + (k + 1) := by omega
    change CRing.neg (natCast (k + 1) : R) = CRing.add (natCast a) (CRing.neg (natCast b))
    rw [hbk, natCast_add a (k + 1), rneg_add (natCast a) (natCast (k + 1)),
        ← CRing.add_assoc, radd_right_neg, CRing.zero_add]

theorem intCast_add (x y : Int) :
    (intCast (x + y) : R) = CRing.add (intCast x) (intCast y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact natCast_add a b
    | negSucc b =>
      change (intCast (Int.subNatNat a (b + 1)) : R) = CRing.add (natCast a) (CRing.neg (natCast (b + 1)))
      exact intCast_subNatNat a (b + 1)
  | negSucc a =>
    cases y with
    | ofNat b =>
      change (intCast (Int.subNatNat b (a + 1)) : R) = CRing.add (CRing.neg (natCast (a + 1))) (natCast b)
      rw [intCast_subNatNat b (a + 1), CRing.add_comm]
    | negSucc b =>
      change CRing.neg (natCast ((a + b + 1) + 1) : R) =
             CRing.add (CRing.neg (natCast (a + 1))) (CRing.neg (natCast (b + 1)))
      have heq : (a + b + 1) + 1 = (a + 1) + (b + 1) := by omega
      rw [heq, natCast_add, rneg_add]

theorem intCast_mul (x y : Int) :
    (intCast (x * y) : R) = CRing.mul (intCast x) (intCast y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact natCast_mul a b
    | negSucc b =>
      change (intCast (Int.negOfNat (a * (b + 1))) : R) = CRing.mul (natCast a) (CRing.neg (natCast (b + 1)))
      rw [rmul_neg, ← natCast_mul]
      cases h : a * (b + 1) with
      | zero => exact rneg_zero.symm
      | succ k => rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      change (intCast (Int.negOfNat ((a + 1) * b)) : R) = CRing.mul (CRing.neg (natCast (a + 1))) (natCast b)
      rw [rneg_mul, ← natCast_mul]
      cases h : (a + 1) * b with
      | zero => exact rneg_zero.symm
      | succ k => rfl
    | negSucc b =>
      change (natCast ((a + 1) * (b + 1)) : R) =
             CRing.mul (CRing.neg (natCast (a + 1))) (CRing.neg (natCast (b + 1)))
      rw [rneg_mul, rmul_neg, rneg_neg, natCast_mul]

/-! ### Finite Sums over `Fin n` in `CRing R` and `Int` -/

def rsum : forall {n : Nat}, (Fin n -> R) -> R
  | 0, _ => CRing.zero
  | _ + 1, f => CRing.add (f ⟨0, Nat.zero_lt_succ _⟩) (rsum (fun i => f i.succ))

def isum : forall {n : Nat}, (Fin n -> Int) -> Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + isum (fun i => f i.succ)

theorem intCast_isum : forall {n : Nat} (f : Fin n -> Int),
    (intCast (isum f) : R) = rsum (fun i => intCast (f i))
  | 0, _ => rfl
  | _ + 1, f => by
    simp only [isum, rsum, intCast_add]
    rw [intCast_isum]

theorem rsum_congr {n : Nat} {f g : Fin n -> R} (h : forall i, f i = g i) :
    rsum f = rsum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rsum, h ⟨0, Nat.zero_lt_succ _⟩]
    congr 1; exact ih (fun i => h i.succ)

theorem rsum_zero : forall (n : Nat), rsum (fun _ : Fin n => (CRing.zero : R)) = CRing.zero
  | 0 => rfl
  | n + 1 => by simp only [rsum, rsum_zero n, CRing.zero_add]

theorem rsum_add : forall {n : Nat} (f g : Fin n -> R),
    rsum (fun i => CRing.add (f i) (g i)) = CRing.add (rsum f) (rsum g)
  | 0, _, _ => (CRing.zero_add _).symm
  | _ + 1, f, g => by
    simp only [rsum, rsum_add]
    rw [CRing.add_assoc, ← CRing.add_assoc (g _), CRing.add_comm (g _),
        CRing.add_assoc (rsum _), ← CRing.add_assoc]

theorem rsum_mul_left : forall {n : Nat} (c : R) (f : Fin n -> R),
    CRing.mul c (rsum f) = rsum (fun i => CRing.mul c (f i))
  | 0, c, _ => rmul_zero c
  | _ + 1, c, f => by
    simp only [rsum, CRing.left_distrib, rsum_mul_left]

theorem rsum_mul_right : forall {n : Nat} (f : Fin n -> R) (c : R),
    CRing.mul (rsum f) c = rsum (fun i => CRing.mul (f i) c)
  | 0, _, c => rzero_mul c
  | _ + 1, f, c => by
    simp only [rsum, rright_distrib, rsum_mul_right]

theorem rsum_comm : forall {m n : Nat} (f : Fin m -> Fin n -> R),
    rsum (fun i => rsum (fun j => f i j)) = rsum (fun j => rsum (fun i => f i j))
  | 0, n, _ => (rsum_zero n).symm
  | _ + 1, _, f => by
    simp only [rsum, rsum_add]
    rw [rsum_comm]

theorem rsum_single : forall {n : Nat} (k : Fin n) (f : Fin n -> R),
    (forall i, i ≠ k -> f i = CRing.zero) -> rsum f = f k
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, k, f, h => by
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      simp only [rsum]
      have hrest : rsum (fun i : Fin n => f i.succ) = CRing.zero := by
        rw [← rsum_zero n]; apply rsum_congr; intro i
        exact h i.succ (fun heq => by have := congrArg Fin.val heq; simp at this)
      rw [hrest, radd_zero]
    | succ kv' =>
      simp only [rsum]
      have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = CRing.zero :=
        h ⟨0, Nat.zero_lt_succ n⟩ (fun heq => by have := congrArg Fin.val heq; simp at this)
      rw [h0, CRing.zero_add]
      exact rsum_single ⟨kv', Nat.lt_of_succ_lt_succ hkv⟩ (fun i => f i.succ)
        (fun i hi => h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

/-- Re-indexing a finite sum along a bijection. -/
theorem rsum_bij {m n : Nat} (f : Fin m -> R) (g : Fin n -> R)
    (e : Fin m -> Fin n) (eInv : Fin n -> Fin m)
    (hleft : forall i, eInv (e i) = i) (hright : forall j, e (eInv j) = j)
    (hval : forall i, f i = g (e i)) :
    rsum f = rsum g := by
  have h1 : rsum f = rsum (fun i => rsum (fun j : Fin n => if e i = j then g j else CRing.zero)) := by
    apply rsum_congr; intro i
    rw [rsum_single (e i)]
    · simp only [ite_true, hval i]
    · intro j hj; have hne : e i ≠ j := fun h => hj h.symm; simp only [hne, ite_false]
  rw [h1, rsum_comm]
  apply rsum_congr; intro j
  rw [rsum_single (eInv j)]
  · simp only [hright j, ite_true]
  · intro i hi
    have hne : e i ≠ j := fun h => hi (by rw [← hleft i, h])
    simp only [hne, ite_false]

theorem div_lt_of_lt_mul_right {k a b : Nat} (h : k < a * b) : k / b < a :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ h)

/-- Product re-indexing: `rsum_{i : Fin a} rsum_{j : Fin b} f i j = rsum_{k : Fin (a * b)} ...`. -/
def pairIdx {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.val * b + j.val, by
    have h1 : i.val * b + b ≤ a * b := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right b i.isLt
    have := j.isLt; omega⟩

theorem pairIdx_div {a b : Nat} (i : Fin a) (j : Fin b) :
    (pairIdx i j).val / b = i.val := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  change (i.val * b + j.val) / b = i.val
  rw [Nat.mul_comm i.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem pairIdx_mod {a b : Nat} (i : Fin a) (j : Fin b) :
    (pairIdx i j).val % b = j.val := by
  change (i.val * b + j.val) % b = j.val
  rw [Nat.mul_comm i.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

theorem rsum_prod {a b : Nat} (f : Fin a -> Fin b -> R) :
    rsum (fun i => rsum (fun j => f i j)) =
    rsum (fun k : Fin (a * b) =>
      if hb : 0 < b then
        f ⟨k.val / b, div_lt_of_lt_mul_right k.isLt⟩ ⟨k.val % b, Nat.mod_lt _ hb⟩
      else CRing.zero) := by
  by_cases hb : 0 < b
  · have h1 : rsum (fun i => rsum (fun j => f i j)) =
              rsum (fun i => rsum (fun j => rsum (fun k : Fin (a * b) =>
                if k = pairIdx i j then f i j else CRing.zero))) := by
      apply rsum_congr; intro i; apply rsum_congr; intro j
      rw [rsum_single (pairIdx i j)]
      · simp only [ite_true]
      · intro k hk; simp only [hk, ite_false]
    rw [h1]
    have h2 : rsum (fun i => rsum (fun j => rsum (fun k : Fin (a * b) =>
                if k = pairIdx i j then f i j else CRing.zero))) =
              rsum (fun k : Fin (a * b) => rsum (fun i => rsum (fun j =>
                if k = pairIdx i j then f i j else CRing.zero))) := by
      conv => lhs; arg 1; ext i; rw [rsum_comm]
      rw [rsum_comm]
    rw [h2]; apply rsum_congr; intro k
    simp only [hb, dite_true]
    let ki : Fin a := ⟨k.val / b, div_lt_of_lt_mul_right k.isLt⟩
    let kj : Fin b := ⟨k.val % b, Nat.mod_lt _ hb⟩
    have hk_eq : k = pairIdx ki kj := by
      ext; change k.val = k.val / b * b + k.val % b
      rw [Nat.mul_comm (k.val / b) b, Nat.div_add_mod]
    rw [rsum_single ki]
    · rw [rsum_single kj]
      · simp only [hk_eq, pairIdx_div, pairIdx_mod, ite_true]
      · intro j hj
        have hne : k ≠ pairIdx ki j := fun h => hj (by
          have hmod := congrArg (fun x : Fin (a * b) => x.val % b) h
          rw [pairIdx_mod] at hmod; exact Fin.ext hmod.symm)
        simp only [hne, ite_false]
    · intro i hi
      conv => rhs; rw [← rsum_zero b]
      apply rsum_congr; intro j
      have hne : k ≠ pairIdx i j := fun h => hi (by
        have hdiv := congrArg (fun x : Fin (a * b) => x.val / b) h
        rw [pairIdx_div] at hdiv; exact Fin.ext hdiv.symm)
      simp only [hne, ite_false]
  · have hb0 : b = 0 := by omega
    subst hb0; simp only [Nat.mul_zero, rsum]
    exact rsum_zero a

def rdot {n : Nat} (u v : Fin n -> R) : R :=
  rsum (fun i => CRing.mul (u i) (v i))

theorem rdot_mul_rdot {a b : Nat} (u1 v1 : Fin a -> R) (u2 v2 : Fin b -> R) :
    CRing.mul (rdot u1 v1) (rdot u2 v2) =
    rsum (fun i : Fin a => rsum (fun j : Fin b =>
      CRing.mul (CRing.mul (u1 i) (u2 j)) (CRing.mul (v1 i) (v2 j)))) := by
  unfold rdot
  rw [rsum_mul_right]
  apply rsum_congr; intro i
  rw [rsum_mul_left]
  apply rsum_congr; intro j
  rw [CRing.mul_assoc, ← CRing.mul_assoc (v1 i), CRing.mul_comm (v1 i) (u2 j),
      CRing.mul_assoc (u2 j), ← CRing.mul_assoc]

/-! ## Section 2: General Matrix Multiplication Bilinear Schemes & Universal Integer-Lifting Metatheorem -/

/-- Exact matrix multiplication `<m, n, p>` over a commutative ring `R`. -/
def matMul (m n p : Nat) (A : Fin (m * n) -> R) (B : Fin (n * p) -> R) (c : Fin (m * p)) : R :=
  if hp : 0 < p then
    let i : Fin m := ⟨c.val / p, div_lt_of_lt_mul_right c.isLt⟩
    let j : Fin p := ⟨c.val % p, Nat.mod_lt _ hp⟩
    rsum (fun k : Fin n => CRing.mul (A (pairIdx i k)) (B (pairIdx k j)))
  else CRing.zero

theorem matMul_at {m n p : Nat} (A : Fin (m * n) -> R) (B : Fin (n * p) -> R)
    (i : Fin m) (j : Fin p) :
    matMul m n p A B (pairIdx i j) =
    rsum (fun k : Fin n => CRing.mul (A (pairIdx i k)) (B (pairIdx k j))) := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  unfold matMul; simp only [hp, dite_true]
  apply rsum_congr; intro k
  have h1 : (⟨(pairIdx i j).val / p, div_lt_of_lt_mul_right (pairIdx i j).isLt⟩ : Fin m) = i :=
    Fin.ext (pairIdx_div i j)
  have h2 : (⟨(pairIdx i j).val % p, Nat.mod_lt _ hp⟩ : Fin p) = j :=
    Fin.ext (pairIdx_mod i j)
  rw [h1, h2]

/-- A rank-`r` bilinear scheme for `<m, n, p>` matrix multiplication over `R`. -/
structure MScheme (R : Type) [CRing R] (m n p r : Nat) where
  u : Fin r -> Fin (m * n) -> R
  v : Fin r -> Fin (n * p) -> R
  w : Fin r -> Fin (m * p) -> R
  valid : forall (A : Fin (m * n) -> R) (B : Fin (n * p) -> R) (c : Fin (m * p)),
    rsum (fun t : Fin r => CRing.mul (CRing.mul (rdot (u t) A) (rdot (v t) B)) (w t c)) =
    matMul m n p A B c

/-- The exact integer Kronecker delta of `<m, n, p>` matrix multiplication:
    `1` iff `x = (i, k)`, `y = (k, j)`, `c = (i, j)` for some `i, k, j`, else `0`. -/
def matMulDelta (m n p : Nat) (x : Fin (m * n)) (y : Fin (n * p)) (c : Fin (m * p)) : Int :=
  if 0 < n ∧ 0 < p then
    if x.val / n = c.val / p ∧ x.val % n = y.val / p ∧ y.val % p = c.val % p then 1 else 0
  else 0

/-- UNIVERSAL INTEGER-LIFTING METATHEOREM:
    Any exact integer triple `(uZ, vZ, wZ)` whose integer tensor contraction equals `matMulDelta m n p`
    lifts constructively to a valid `MScheme R m n p r` over EVERY commutative ring `R`! -/
def intScheme_lifts_to_any_CRing {m n p r : Nat}
    (uZ : Fin r -> Fin (m * n) -> Int)
    (vZ : Fin r -> Fin (n * p) -> Int)
    (wZ : Fin r -> Fin (m * p) -> Int)
    (hZ : forall (x : Fin (m * n)) (y : Fin (n * p)) (c : Fin (m * p)),
      isum (fun t : Fin r => uZ t x * vZ t y * wZ t c) = matMulDelta m n p x y c) :
    MScheme R m n p r where
  u := fun t x => intCast (uZ t x)
  v := fun t y => intCast (vZ t y)
  w := fun t c => intCast (wZ t c)
  valid := fun A B c => by
    -- Expand LHS as triple sum over (t, x, y), then swap sums so t is innermost!
    have hexpand : rsum (fun t : Fin r =>
        CRing.mul (CRing.mul (rdot (fun x => intCast (uZ t x)) A) (rdot (fun y => intCast (vZ t y)) B))
                  (intCast (wZ t c))) =
        rsum (fun x : Fin (m * n) => rsum (fun y : Fin (n * p) =>
          CRing.mul (intCast (isum (fun t : Fin r => uZ t x * vZ t y * wZ t c)))
                    (CRing.mul (A x) (B y)))) := by
      have h1 : rsum (fun t : Fin r =>
          CRing.mul (CRing.mul (rdot (fun x => intCast (uZ t x)) A) (rdot (fun y => intCast (vZ t y)) B))
                    (intCast (wZ t c))) =
          rsum (fun t : Fin r => rsum (fun x : Fin (m * n) => rsum (fun y : Fin (n * p) =>
            CRing.mul (CRing.mul (CRing.mul (intCast (uZ t x)) (intCast (vZ t y))) (intCast (wZ t c)))
                      (CRing.mul (A x) (B y))))) := by
        apply rsum_congr; intro t
        rw [rdot_mul_rdot, rsum_mul_right]
        apply rsum_congr; intro x
        rw [rsum_mul_right]
        apply rsum_congr; intro y
        rw [CRing.mul_assoc, CRing.mul_comm (CRing.mul (A x) (B y)) (intCast (wZ t c)), ← CRing.mul_assoc]
      rw [h1, rsum_comm]
      apply rsum_congr; intro x
      rw [rsum_comm]
      apply rsum_congr; intro y
      rw [intCast_isum, rsum_mul_right]
      apply rsum_congr; intro t
      rw [intCast_mul, intCast_mul]
    rw [hexpand]
    by_cases hp : 0 < p
    · by_cases hn : 0 < n
      · let ci : Fin m := ⟨c.val / p, div_lt_of_lt_mul_right c.isLt⟩
        let cj : Fin p := ⟨c.val % p, Nat.mod_lt _ hp⟩
        have hc_eq : c = pairIdx ci cj := by
          ext; change c.val = c.val / p * p + c.val % p
          rw [Nat.mul_comm (c.val / p) p, Nat.div_add_mod]
        rw [hc_eq, matMul_at]
        have hstep : rsum (fun x : Fin (m * n) => rsum (fun y : Fin (n * p) =>
            CRing.mul (intCast (isum (fun t : Fin r => uZ t x * vZ t y * wZ t (pairIdx ci cj))))
                      (CRing.mul (A x) (B y)))) =
            rsum (fun x : Fin (m * n) => rsum (fun y : Fin (n * p) =>
              rsum (fun k : Fin n =>
                if x = pairIdx ci k ∧ y = pairIdx k cj then CRing.mul (A x) (B y) else CRing.zero))) := by
          apply rsum_congr; intro x; apply rsum_congr; intro y
          rw [hZ x y (pairIdx ci cj)]
          unfold matMulDelta
          have hcond : 0 < n ∧ 0 < p := ⟨hn, hp⟩
          simp only [hcond, and_self, ite_true]
          have hdiv_c : (pairIdx ci cj).val / p = ci.val := pairIdx_div ci cj
          have hmod_c : (pairIdx ci cj).val % p = cj.val := pairIdx_mod ci cj
          rw [hdiv_c, hmod_c]
          by_cases hmatch : x.val / n = ci.val ∧ x.val % n = y.val / p ∧ y.val % p = cj.val
          · simp only [hmatch, and_self, ite_true, intCast_one, CRing.one_mul]
            let k0 : Fin n := ⟨x.val % n, Nat.mod_lt _ hn⟩
            rw [rsum_single k0]
            · have hx : x = pairIdx ci k0 := by
                ext; change x.val = ci.val * n + x.val % n
                rw [← hmatch.1, Nat.mul_comm (x.val / n) n, Nat.div_add_mod]
              have hy : y = pairIdx k0 cj := by
                ext; change y.val = x.val % n * p + cj.val
                rw [hmatch.2.1, ← hmatch.2.2, Nat.mul_comm (y.val / p) p, Nat.div_add_mod]
              simp only [hx, hy, and_self, ite_true]
            · intro k hk
              have hne : ¬ (x = pairIdx ci k ∧ y = pairIdx k cj) := fun h => hk (by
                have hxm := congrArg (fun z : Fin (m * n) => z.val % n) h.1
                rw [pairIdx_mod] at hxm; exact Fin.ext hxm.symm)
              simp only [hne, ite_false]
          · simp only [hmatch, ite_false, intCast_zero, rzero_mul]
            conv => lhs; rw [← rsum_zero n]
            apply rsum_congr; intro k
            have hne : ¬ (x = pairIdx ci k ∧ y = pairIdx k cj) := fun h => hmatch (by
              rw [h.1, h.2, pairIdx_div, pairIdx_mod, pairIdx_div, pairIdx_mod]
              exact ⟨rfl, rfl, rfl⟩)
            simp only [hne, ite_false]
        rw [hstep]
        -- Swap k to outermost!
        have hswap : rsum (fun x : Fin (m * n) => rsum (fun y : Fin (n * p) => rsum (fun k : Fin n =>
              if x = pairIdx ci k ∧ y = pairIdx k cj then CRing.mul (A x) (B y) else CRing.zero))) =
            rsum (fun k : Fin n => rsum (fun x : Fin (m * n) => rsum (fun y : Fin (n * p) =>
              if x = pairIdx ci k ∧ y = pairIdx k cj then CRing.mul (A x) (B y) else CRing.zero))) := by
          conv => lhs; arg 1; ext x; rw [rsum_comm]
          rw [rsum_comm]
        rw [hswap]; apply rsum_congr; intro k
        rw [rsum_single (pairIdx ci k)]
        · rw [rsum_single (pairIdx k cj)]
          · simp only [and_self, ite_true]
          · intro y hy; simp only [true_and, hy, ite_false]
        · intro x hx
          conv => rhs; rw [← rsum_zero (n * p)]
          apply rsum_congr; intro y
          have hne : ¬ (x = pairIdx ci k ∧ y = pairIdx k cj) := fun h => hx h.1
          simp only [hne, ite_false]
      · have hn0 : n = 0 := by omega
        subst hn0; simp only [Nat.mul_zero, rsum, matMul, hp, dite_true]
    · have hp0 : p = 0 := by omega
      subst hp0; simp only [Nat.mul_zero] at c; exact Fin.elim0 c

/-! ## Section 3: Arbitrary-Ring Constructive Lifting of Strassen `<2,2,2>:7`, Laderman `<3,3,3>:23`, and `<2,2,3>:11` -/

/-- Exact integer table for Strassen's (1969) `<2, 2, 2> : 7` algorithm. -/
def strassenU : Fin 7 -> Fin 4 -> Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1 | ⟨1, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => 1
  | ⟨4, _⟩, ⟨0, _⟩ => 1 | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨5, _⟩, ⟨2, _⟩ => 1 | ⟨5, _⟩, ⟨0, _⟩ => -1
  | ⟨6, _⟩, ⟨1, _⟩ => 1 | ⟨6, _⟩, ⟨3, _⟩ => -1
  | _, _ => 0

def strassenV : Fin 7 -> Fin 4 -> Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨3, _⟩ => -1
  | ⟨3, _⟩, ⟨2, _⟩ => 1 | ⟨3, _⟩, ⟨0, _⟩ => -1
  | ⟨4, _⟩, ⟨3, _⟩ => 1
  | ⟨5, _⟩, ⟨0, _⟩ => 1 | ⟨5, _⟩, ⟨1, _⟩ => 1
  | ⟨6, _⟩, ⟨2, _⟩ => 1 | ⟨6, _⟩, ⟨3, _⟩ => 1
  | _, _ => 0

def strassenW : Fin 7 -> Fin 4 -> Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1 | ⟨1, _⟩, ⟨3, _⟩ => -1
  | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨3, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 1 | ⟨3, _⟩, ⟨2, _⟩ => 1
  | ⟨4, _⟩, ⟨0, _⟩ => -1 | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨5, _⟩, ⟨3, _⟩ => 1
  | ⟨6, _⟩, ⟨0, _⟩ => 1
  | _, _ => 0

theorem strassen_Z_valid : forall (x y c : Fin 4),
    isum (fun t : Fin 7 => strassenU t x * strassenV t y * strassenW t c) = matMulDelta 2 2 2 x y c := by
  decide

/-- Strassen's `<2, 2, 2> : 7` algorithm over EVERY commutative ring `R` (zero `Classical.choice`). -/
def strassen_2x2_cring : MScheme R 2 2 2 7 :=
  intScheme_lifts_to_any_CRing strassenU strassenV strassenW strassen_Z_valid

/-- Exact integer table for Laderman's (1976) `<3, 3, 3> : 23` algorithm (indices 0..22, entries 0..8). -/
def ladermanU : Fin 23 -> Fin 9 -> Int
  | ⟨0, _⟩,  ⟨0, _⟩ => 1  | ⟨0, _⟩,  ⟨1, _⟩ => 1  | ⟨0, _⟩,  ⟨2, _⟩ => 1
  | ⟨0, _⟩,  ⟨3, _⟩ => -1 | ⟨0, _⟩,  ⟨4, _⟩ => -1 | ⟨0, _⟩,  ⟨7, _⟩ => -1 | ⟨0, _⟩,  ⟨8, _⟩ => -1
  | ⟨1, _⟩,  ⟨0, _⟩ => 1  | ⟨1, _⟩,  ⟨3, _⟩ => -1
  | ⟨2, _⟩,  ⟨4, _⟩ => 1
  | ⟨3, _⟩,  ⟨0, _⟩ => -1 | ⟨3, _⟩,  ⟨3, _⟩ => 1  | ⟨3, _⟩,  ⟨4, _⟩ => 1
  | ⟨4, _⟩,  ⟨3, _⟩ => 1  | ⟨4, _⟩,  ⟨4, _⟩ => 1
  | ⟨5, _⟩,  ⟨0, _⟩ => 1
  | ⟨6, _⟩,  ⟨0, _⟩ => -1 | ⟨6, _⟩,  ⟨6, _⟩ => 1  | ⟨6, _⟩,  ⟨7, _⟩ => 1
  | ⟨7, _⟩,  ⟨0, _⟩ => -1 | ⟨7, _⟩,  ⟨6, _⟩ => 1
  | ⟨8, _⟩,  ⟨6, _⟩ => 1  | ⟨8, _⟩,  ⟨7, _⟩ => 1
  | ⟨9, _⟩,  ⟨0, _⟩ => 1  | ⟨9, _⟩,  ⟨1, _⟩ => 1  | ⟨9, _⟩,  ⟨2, _⟩ => 1
  | ⟨9, _⟩,  ⟨4, _⟩ => -1 | ⟨9, _⟩,  ⟨5, _⟩ => -1 | ⟨9, _⟩,  ⟨6, _⟩ => -1 | ⟨9, _⟩,  ⟨7, _⟩ => -1
  | ⟨10, _⟩, ⟨7, _⟩ => 1
  | ⟨11, _⟩, ⟨2, _⟩ => -1 | ⟨11, _⟩, ⟨7, _⟩ => 1  | ⟨11, _⟩, ⟨8, _⟩ => 1
  | ⟨12, _⟩, ⟨2, _⟩ => 1  | ⟨12, _⟩, ⟨8, _⟩ => -1
  | ⟨13, _⟩, ⟨2, _⟩ => 1
  | ⟨14, _⟩, ⟨7, _⟩ => 1  | ⟨14, _⟩, ⟨8, _⟩ => 1
  | ⟨15, _⟩, ⟨2, _⟩ => -1 | ⟨15, _⟩, ⟨4, _⟩ => 1  | ⟨15, _⟩, ⟨5, _⟩ => 1
  | ⟨16, _⟩, ⟨2, _⟩ => 1  | ⟨16, _⟩, ⟨5, _⟩ => -1
  | ⟨17, _⟩, ⟨4, _⟩ => 1  | ⟨17, _⟩, ⟨5, _⟩ => 1
  | ⟨18, _⟩, ⟨1, _⟩ => 1
  | ⟨19, _⟩, ⟨5, _⟩ => 1
  | ⟨20, _⟩, ⟨3, _⟩ => 1
  | ⟨21, _⟩, ⟨6, _⟩ => 1
  | ⟨22, _⟩, ⟨8, _⟩ => 1
  | _, _ => 0

def ladermanV : Fin 23 -> Fin 9 -> Int
  | ⟨0, _⟩,  ⟨4, _⟩ => 1
  | ⟨1, _⟩,  ⟨1, _⟩ => -1 | ⟨1, _⟩,  ⟨4, _⟩ => 1
  | ⟨2, _⟩,  ⟨0, _⟩ => -1 | ⟨2, _⟩,  ⟨1, _⟩ => 1  | ⟨2, _⟩,  ⟨3, _⟩ => 1
  | ⟨2, _⟩,  ⟨4, _⟩ => -1 | ⟨2, _⟩,  ⟨5, _⟩ => -1 | ⟨2, _⟩,  ⟨6, _⟩ => -1 | ⟨2, _⟩,  ⟨8, _⟩ => 1
  | ⟨3, _⟩,  ⟨0, _⟩ => 1  | ⟨3, _⟩,  ⟨1, _⟩ => -1 | ⟨3, _⟩,  ⟨4, _⟩ => 1
  | ⟨4, _⟩,  ⟨0, _⟩ => -1 | ⟨4, _⟩,  ⟨1, _⟩ => 1
  | ⟨5, _⟩,  ⟨0, _⟩ => 1
  | ⟨6, _⟩,  ⟨0, _⟩ => 1  | ⟨6, _⟩,  ⟨2, _⟩ => -1 | ⟨6, _⟩,  ⟨5, _⟩ => 1
  | ⟨7, _⟩,  ⟨2, _⟩ => 1  | ⟨7, _⟩,  ⟨5, _⟩ => -1
  | ⟨8, _⟩,  ⟨0, _⟩ => -1 | ⟨8, _⟩,  ⟨2, _⟩ => 1
  | ⟨9, _⟩,  ⟨5, _⟩ => 1
  | ⟨10, _⟩, ⟨0, _⟩ => -1 | ⟨10, _⟩, ⟨2, _⟩ => 1  | ⟨10, _⟩, ⟨3, _⟩ => 1
  | ⟨10, _⟩, ⟨4, _⟩ => -1 | ⟨10, _⟩, ⟨5, _⟩ => -1 | ⟨10, _⟩, ⟨6, _⟩ => -1 | ⟨10, _⟩, ⟨7, _⟩ => 1
  | ⟨11, _⟩, ⟨4, _⟩ => 1  | ⟨11, _⟩, ⟨6, _⟩ => 1  | ⟨11, _⟩, ⟨7, _⟩ => -1
  | ⟨12, _⟩, ⟨4, _⟩ => 1  | ⟨12, _⟩, ⟨7, _⟩ => -1
  | ⟨13, _⟩, ⟨6, _⟩ => 1
  | ⟨14, _⟩, ⟨6, _⟩ => -1 | ⟨14, _⟩, ⟨7, _⟩ => 1
  | ⟨15, _⟩, ⟨5, _⟩ => 1  | ⟨15, _⟩, ⟨6, _⟩ => 1  | ⟨15, _⟩, ⟨8, _⟩ => -1
  | ⟨16, _⟩, ⟨5, _⟩ => 1  | ⟨16, _⟩, ⟨8, _⟩ => -1
  | ⟨17, _⟩, ⟨6, _⟩ => -1 | ⟨17, _⟩, ⟨8, _⟩ => 1
  | ⟨18, _⟩, ⟨3, _⟩ => 1
  | ⟨19, _⟩, ⟨7, _⟩ => 1
  | ⟨20, _⟩, ⟨2, _⟩ => 1
  | ⟨21, _⟩, ⟨1, _⟩ => 1
  | ⟨22, _⟩, ⟨8, _⟩ => 1
  | _, _ => 0

def ladermanW : Fin 23 -> Fin 9 -> Int
  | ⟨0, _⟩,  ⟨1, _⟩ => 1
  | ⟨1, _⟩,  ⟨3, _⟩ => 1 | ⟨1, _⟩,  ⟨4, _⟩ => 1
  | ⟨2, _⟩,  ⟨3, _⟩ => 1
  | ⟨3, _⟩,  ⟨1, _⟩ => 1 | ⟨3, _⟩,  ⟨3, _⟩ => 1 | ⟨3, _⟩,  ⟨4, _⟩ => 1
  | ⟨4, _⟩,  ⟨1, _⟩ => 1 | ⟨4, _⟩,  ⟨4, _⟩ => 1
  | ⟨5, _⟩,  ⟨0, _⟩ => 1 | ⟨5, _⟩,  ⟨1, _⟩ => 1 | ⟨5, _⟩,  ⟨2, _⟩ => 1
  | ⟨5, _⟩,  ⟨3, _⟩ => 1 | ⟨5, _⟩,  ⟨4, _⟩ => 1 | ⟨5, _⟩,  ⟨6, _⟩ => 1 | ⟨5, _⟩,  ⟨8, _⟩ => 1
  | ⟨6, _⟩,  ⟨2, _⟩ => 1 | ⟨6, _⟩,  ⟨6, _⟩ => 1 | ⟨6, _⟩,  ⟨8, _⟩ => 1
  | ⟨7, _⟩,  ⟨6, _⟩ => 1 | ⟨7, _⟩,  ⟨8, _⟩ => 1
  | ⟨8, _⟩,  ⟨2, _⟩ => 1 | ⟨8, _⟩,  ⟨8, _⟩ => 1
  | ⟨9, _⟩,  ⟨2, _⟩ => 1
  | ⟨10, _⟩, ⟨6, _⟩ => 1
  | ⟨11, _⟩, ⟨1, _⟩ => 1 | ⟨11, _⟩, ⟨6, _⟩ => 1 | ⟨11, _⟩, ⟨7, _⟩ => 1
  | ⟨12, _⟩, ⟨6, _⟩ => 1 | ⟨12, _⟩, ⟨7, _⟩ => 1
  | ⟨13, _⟩, ⟨0, _⟩ => 1 | ⟨13, _⟩, ⟨1, _⟩ => 1 | ⟨13, _⟩, ⟨2, _⟩ => 1
  | ⟨13, _⟩, ⟨3, _⟩ => 1 | ⟨13, _⟩, ⟨5, _⟩ => 1 | ⟨13, _⟩, ⟨6, _⟩ => 1 | ⟨13, _⟩, ⟨7, _⟩ => 1
  | ⟨14, _⟩, ⟨1, _⟩ => 1 | ⟨14, _⟩, ⟨7, _⟩ => 1
  | ⟨15, _⟩, ⟨2, _⟩ => 1 | ⟨15, _⟩, ⟨3, _⟩ => 1 | ⟨15, _⟩, ⟨5, _⟩ => 1
  | ⟨16, _⟩, ⟨3, _⟩ => 1 | ⟨16, _⟩, ⟨5, _⟩ => 1
  | ⟨17, _⟩, ⟨2, _⟩ => 1 | ⟨17, _⟩, ⟨5, _⟩ => 1
  | ⟨18, _⟩, ⟨0, _⟩ => 1
  | ⟨19, _⟩, ⟨4, _⟩ => 1
  | ⟨20, _⟩, ⟨5, _⟩ => 1
  | ⟨21, _⟩, ⟨7, _⟩ => 1
  | ⟨22, _⟩, ⟨8, _⟩ => 1
  | _, _ => 0

theorem laderman_Z_valid : forall (x y c : Fin 9),
    isum (fun t : Fin 23 => ladermanU t x * ladermanV t y * ladermanW t c) = matMulDelta 3 3 3 x y c := by
  decide

/-- Laderman's `<3, 3, 3> : 23` algorithm over EVERY commutative ring `R` (zero `Classical.choice`). -/
def laderman_3x3_cring : MScheme R 3 3 3 23 :=
  intScheme_lifts_to_any_CRing ladermanU ladermanV ladermanW laderman_Z_valid

/-- Exact rectangular `<2, 2, 3> : 11` scheme (Strassen `<2,2,2>:7` + `<2,2,1>:4`). -/
def rect223U : Fin 11 -> Fin 4 -> Int
  | ⟨0, _⟩, x => strassenU ⟨0, by omega⟩ x
  | ⟨1, _⟩, x => strassenU ⟨1, by omega⟩ x
  | ⟨2, _⟩, x => strassenU ⟨2, by omega⟩ x
  | ⟨3, _⟩, x => strassenU ⟨3, by omega⟩ x
  | ⟨4, _⟩, x => strassenU ⟨4, by omega⟩ x
  | ⟨5, _⟩, x => strassenU ⟨5, by omega⟩ x
  | ⟨6, _⟩, x => strassenU ⟨6, by omega⟩ x
  | ⟨7, _⟩, ⟨0, _⟩ => 1
  | ⟨8, _⟩, ⟨1, _⟩ => 1
  | ⟨9, _⟩, ⟨2, _⟩ => 1
  | ⟨10, _⟩, ⟨3, _⟩ => 1
  | _, _ => 0

def rect223V : Fin 11 -> Fin 6 -> Int
  | ⟨t, ht⟩, ⟨0, _⟩ => if h : t < 7 then strassenV ⟨t, h⟩ ⟨0, by omega⟩ else if t = 7 ∨ t = 9 then 0 else 0
  | ⟨t, ht⟩, ⟨1, _⟩ => if h : t < 7 then strassenV ⟨t, h⟩ ⟨1, by omega⟩ else 0
  | ⟨t, ht⟩, ⟨2, _⟩ => if t = 7 ∨ t = 9 then 1 else 0
  | ⟨t, ht⟩, ⟨3, _⟩ => if h : t < 7 then strassenV ⟨t, h⟩ ⟨2, by omega⟩ else 0
  | ⟨t, ht⟩, ⟨4, _⟩ => if h : t < 7 then strassenV ⟨t, h⟩ ⟨3, by omega⟩ else 0
  | ⟨t, ht⟩, ⟨5, _⟩ => if t = 8 ∨ t = 10 then 1 else 0

def rect223W : Fin 11 -> Fin 6 -> Int
  | ⟨t, ht⟩, ⟨0, _⟩ => if h : t < 7 then strassenW ⟨t, h⟩ ⟨0, by omega⟩ else 0
  | ⟨t, ht⟩, ⟨1, _⟩ => if h : t < 7 then strassenW ⟨t, h⟩ ⟨1, by omega⟩ else 0
  | ⟨t, ht⟩, ⟨2, _⟩ => if t = 7 ∨ t = 8 then 1 else 0
  | ⟨t, ht⟩, ⟨3, _⟩ => if h : t < 7 then strassenW ⟨t, h⟩ ⟨2, by omega⟩ else 0
  | ⟨t, ht⟩, ⟨4, _⟩ => if h : t < 7 then strassenW ⟨t, h⟩ ⟨3, by omega⟩ else 0
  | ⟨t, ht⟩, ⟨5, _⟩ => if t = 9 ∨ t = 10 then 1 else 0

theorem rect223_Z_valid : forall (x : Fin 4) (y c : Fin 6),
    isum (fun t : Fin 11 => rect223U t x * rect223V t y * rect223W t c) = matMulDelta 2 2 3 x y c := by
  decide

/-- Rectangular `<2, 2, 3> : 11` scheme over EVERY commutative ring `R`. -/
def rect_223_cring : MScheme R 2 2 3 11 :=
  intScheme_lifts_to_any_CRing rect223U rect223V rect223W rect223_Z_valid

/-! ## Section 4: Constructive Kronecker Submultiplicativity, `S_3` Cyclic Duality, & Strassen Symmetrization -/

/-- Exact Kronecker index bijection `(Fin (a1 * b1), Fin (a2 * b2)) -> Fin ((a1 * a2) * (b1 * b2))`. -/
def kronIdx {a1 a2 b1 b2 : Nat} (i1 : Fin a1) (i2 : Fin a2) (j1 : Fin b1) (j2 : Fin b2) :
    Fin ((a1 * a2) * (b1 * b2)) :=
  pairIdx (pairIdx i1 i2) (pairIdx j1 j2)

/-- CONSTRUCTIVE KRONECKER PRODUCT SUBMULTIPLICATIVITY OVER EVERY COMMUTATIVE RING `R`:
    `MScheme R m1 n1 p1 r1` and `MScheme R m2 n2 p2 r2` compose to
    `MScheme R (m1 * m2) (n1 * n2) (p1 * p2) (r1 * r2)`! -/
def kron_submult {m1 n1 p1 r1 m2 n2 p2 r2 : Nat}
    (S1 : MScheme R m1 n1 p1 r1) (S2 : MScheme R m2 n2 p2 r2) :
    MScheme R (m1 * m2) (n1 * n2) (p1 * p2) (r1 * r2) where
  u := fun t x =>
    if h : 0 < r2 ∧ 0 < n1 ∧ 0 < n2 ∧ 0 < m2 then
      let t1 : Fin r1 := ⟨t.val / r2, div_lt_of_lt_mul_right t.isLt⟩
      let t2 : Fin r2 := ⟨t.val % r2, Nat.mod_lt _ h.1⟩
      let i := x.val / (n1 * n2)
      let k := x.val % (n1 * n2)
      let hi : i < m1 * m2 := div_lt_of_lt_mul_right x.isLt
      let hk : k < n1 * n2 := Nat.mod_lt _ (Nat.mul_pos h.2.1 h.2.2.1)
      let i1 : Fin m1 := ⟨i / m2, div_lt_of_lt_mul_right hi⟩
      let i2 : Fin m2 := ⟨i % m2, Nat.mod_lt _ h.2.2.2⟩
      let k1 : Fin n1 := ⟨k / n2, div_lt_of_lt_mul_right hk⟩
      let k2 : Fin n2 := ⟨k % n2, Nat.mod_lt _ h.2.2.1⟩
      CRing.mul (S1.u t1 (pairIdx i1 k1)) (S2.u t2 (pairIdx i2 k2))
    else CRing.zero
  v := fun t y =>
    if h : 0 < r2 ∧ 0 < p1 ∧ 0 < p2 ∧ 0 < n2 then
      let t1 : Fin r1 := ⟨t.val / r2, div_lt_of_lt_mul_right t.isLt⟩
      let t2 : Fin r2 := ⟨t.val % r2, Nat.mod_lt _ h.1⟩
      let k := y.val / (p1 * p2)
      let j := y.val % (p1 * p2)
      let hk : k < n1 * n2 := div_lt_of_lt_mul_right y.isLt
      let hj : j < p1 * p2 := Nat.mod_lt _ (Nat.mul_pos h.2.1 h.2.2.1)
      let k1 : Fin n1 := ⟨k / n2, div_lt_of_lt_mul_right hk⟩
      let k2 : Fin n2 := ⟨k % n2, Nat.mod_lt _ h.2.2.2⟩
      let j1 : Fin p1 := ⟨j / p2, div_lt_of_lt_mul_right hj⟩
      let j2 : Fin p2 := ⟨j % p2, Nat.mod_lt _ h.2.2.1⟩
      CRing.mul (S1.v t1 (pairIdx k1 j1)) (S2.v t2 (pairIdx k2 j2))
    else CRing.zero
  w := fun t c =>
    if h : 0 < r2 ∧ 0 < p1 ∧ 0 < p2 ∧ 0 < m2 then
      let t1 : Fin r1 := ⟨t.val / r2, div_lt_of_lt_mul_right t.isLt⟩
      let t2 : Fin r2 := ⟨t.val % r2, Nat.mod_lt _ h.1⟩
      let i := c.val / (p1 * p2)
      let j := c.val % (p1 * p2)
      let hi : i < m1 * m2 := div_lt_of_lt_mul_right c.isLt
      let hj : j < p1 * p2 := Nat.mod_lt _ (Nat.mul_pos h.2.1 h.2.2.1)
      let i1 : Fin m1 := ⟨i / m2, div_lt_of_lt_mul_right hi⟩
      let i2 : Fin m2 := ⟨i % m2, Nat.mod_lt _ h.2.2.2⟩
      let j1 : Fin p1 := ⟨j / p2, div_lt_of_lt_mul_right hj⟩
      let j2 : Fin p2 := ⟨j % p2, Nat.mod_lt _ h.2.2.1⟩
      CRing.mul (S1.w t1 (pairIdx i1 j1)) (S2.w t2 (pairIdx i2 j2))
    else CRing.zero
  valid := fun A B c => by
    -- If any dimension is 0, both sides vanish cleanly.
    by_cases hdim : 0 < m1 ∧ 0 < m2 ∧ 0 < n1 ∧ 0 < n2 ∧ 0 < p1 ∧ 0 < p2
    · rcases hdim with ⟨hm1, hm2, hn1, hn2, hp1, hp2⟩
      by_cases hr2 : 0 < r2
      · -- Decompose c = kronIdx ci1 ci2 cj1 cj2
        let ci : Fin (m1 * m2) := ⟨c.val / (p1 * p2), div_lt_of_lt_mul_right c.isLt⟩
        let cj : Fin (p1 * p2) := ⟨c.val % (p1 * p2), Nat.mod_lt _ (Nat.mul_pos hp1 hp2)⟩
        let ci1 : Fin m1 := ⟨ci.val / m2, div_lt_of_lt_mul_right ci.isLt⟩
        let ci2 : Fin m2 := ⟨ci.val % m2, Nat.mod_lt _ hm2⟩
        let cj1 : Fin p1 := ⟨cj.val / p2, div_lt_of_lt_mul_right cj.isLt⟩
        let cj2 : Fin p2 := ⟨cj.val % p2, Nat.mod_lt _ hp2⟩
        have hc_eq : c = kronIdx ci1 ci2 cj1 cj2 := by
          ext; change c.val = (ci.val / m2 * m2 + ci.val % m2) * (p1 * p2) + (cj.val / p2 * p2 + cj.val % p2)
          rw [Nat.mul_comm (ci.val / m2) m2, Nat.div_add_mod,
              Nat.mul_comm (cj.val / p2) p2, Nat.div_add_mod]
          change c.val = c.val / (p1 * p2) * (p1 * p2) + c.val % (p1 * p2)
          rw [Nat.mul_comm (c.val / (p1 * p2)) (p1 * p2), Nat.div_add_mod]
        -- Helper: split rdot over (m1*m2)*(n1*n2) into double sum over (m1*n1) and (m2*n2)
        have hdotA : forall (t1 : Fin r1) (t2 : Fin r2),
            rdot (fun x : Fin ((m1 * m2) * (n1 * n2)) =>
              CRing.mul (S1.u t1 (pairIdx ⟨x.val / (n1 * n2) / m2, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right x.isLt)⟩
                                          ⟨x.val % (n1 * n2) / n2, div_lt_of_lt_mul_right (Nat.mod_lt _ (Nat.mul_pos hn1 hn2))⟩))
                        (S2.u t2 (pairIdx ⟨x.val / (n1 * n2) % m2, Nat.mod_lt _ hm2⟩
                                          ⟨x.val % (n1 * n2) % n2, Nat.mod_lt _ hn2⟩))) A =
            rsum (fun x1 : Fin (m1 * n1) =>
              CRing.mul (S1.u t1 x1)
                (rdot (S2.u t2) (fun x2 : Fin (m2 * n2) =>
                  A (kronIdx ⟨x1.val / n1, div_lt_of_lt_mul_right x1.isLt⟩
                             ⟨x2.val / n2, div_lt_of_lt_mul_right x2.isLt⟩
                             ⟨x1.val % n1, Nat.mod_lt _ hn1⟩
                             ⟨x2.val % n2, Nat.mod_lt _ hn2⟩)))) := by
          intro t1 t2
          unfold rdot
          have hbij : forall x : Fin ((m1 * m2) * (n1 * n2)),
              let i := x.val / (n1 * n2)
              let k := x.val % (n1 * n2)
              x = kronIdx ⟨i / m2, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right x.isLt)⟩
                          ⟨i % m2, Nat.mod_lt _ hm2⟩
                          ⟨k / n2, div_lt_of_lt_mul_right (Nat.mod_lt _ (Nat.mul_pos hn1 hn2))⟩
                          ⟨k % n2, Nat.mod_lt _ hn2⟩ := by
            intro x; ext
            change x.val = (x.val / (n1 * n2) / m2 * m2 + x.val / (n1 * n2) % m2) * (n1 * n2) +
                           (x.val % (n1 * n2) / n2 * n2 + x.val % (n1 * n2) % n2)
            rw [Nat.mul_comm (x.val / (n1 * n2) / m2) m2, Nat.div_add_mod,
                Nat.mul_comm (x.val % (n1 * n2) / n2) n2, Nat.div_add_mod,
                Nat.mul_comm (x.val / (n1 * n2)) (n1 * n2), Nat.div_add_mod]
          -- Re-index Fin ((m1*m2)*(n1*n2)) <-> Fin ((m1*n1)*(m2*n2))
          let toPair : Fin ((m1 * m2) * (n1 * n2)) -> Fin ((m1 * n1) * (m2 * n2)) := fun x =>
            pairIdx (pairIdx ⟨x.val / (n1 * n2) / m2, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right x.isLt)⟩
                             ⟨x.val % (n1 * n2) / n2, div_lt_of_lt_mul_right (Nat.mod_lt _ (Nat.mul_pos hn1 hn2))⟩)
                    (pairIdx ⟨x.val / (n1 * n2) % m2, Nat.mod_lt _ hm2⟩
                             ⟨x.val % (n1 * n2) % n2, Nat.mod_lt _ hn2⟩)
          let fromPair : Fin ((m1 * n1) * (m2 * n2)) -> Fin ((m1 * m2) * (n1 * n2)) := fun z =>
            let x1 : Fin (m1 * n1) := ⟨z.val / (m2 * n2), div_lt_of_lt_mul_right z.isLt⟩
            let x2 : Fin (m2 * n2) := ⟨z.val % (m2 * n2), Nat.mod_lt _ (Nat.mul_pos hm2 hn2)⟩
            kronIdx ⟨x1.val / n1, div_lt_of_lt_mul_right x1.isLt⟩ ⟨x2.val / n2, div_lt_of_lt_mul_right x2.isLt⟩
                    ⟨x1.val % n1, Nat.mod_lt _ hn1⟩ ⟨x2.val % n2, Nat.mod_lt _ hn2⟩
          have hL : forall x, fromPair (toPair x) = x := by
            intro x
            dsimp only [fromPair, toPair]
            simp only [pairIdx_div, pairIdx_mod]
            conv => rhs; rw [hbij x]
          have hR : forall z, toPair (fromPair z) = z := by
            intro z
            let x1 : Fin (m1 * n1) := ⟨z.val / (m2 * n2), div_lt_of_lt_mul_right z.isLt⟩
            let x2 : Fin (m2 * n2) := ⟨z.val % (m2 * n2), Nat.mod_lt _ (Nat.mul_pos hm2 hn2)⟩
            have h1 : (fromPair z).val / (n1 * n2) = (pairIdx (⟨x1.val / n1, div_lt_of_lt_mul_right x1.isLt⟩ : Fin m1)
                                                              (⟨x2.val / n2, div_lt_of_lt_mul_right x2.isLt⟩ : Fin m2)).val :=
              pairIdx_div _ _
            have h2 : (fromPair z).val % (n1 * n2) = (pairIdx (⟨x1.val % n1, Nat.mod_lt _ hn1⟩ : Fin n1)
                                                              (⟨x2.val % n2, Nat.mod_lt _ hn2⟩ : Fin n2)).val :=
              pairIdx_mod _ _
            dsimp only [toPair]
            simp only [h1, h2, pairIdx_div, pairIdx_mod]
            ext; change ((x1.val / n1 * n1 + x1.val % n1) * (m2 * n2) + (x2.val / n2 * n2 + x2.val % n2)) = z.val
            rw [Nat.mul_comm (x1.val / n1) n1, Nat.div_add_mod,
                Nat.mul_comm (x2.val / n2) n2, Nat.div_add_mod]
            change z.val / (m2 * n2) * (m2 * n2) + z.val % (m2 * n2) = z.val
            rw [Nat.mul_comm (z.val / (m2 * n2)) (m2 * n2), Nat.div_add_mod]
          rw [rsum_bij _ (fun z : Fin ((m1 * n1) * (m2 * n2)) =>
                let x1 : Fin (m1 * n1) := ⟨z.val / (m2 * n2), div_lt_of_lt_mul_right z.isLt⟩
                let x2 : Fin (m2 * n2) := ⟨z.val % (m2 * n2), Nat.mod_lt _ (Nat.mul_pos hm2 hn2)⟩
                CRing.mul (CRing.mul (S1.u t1 x1) (S2.u t2 x2)) (A (fromPair z)))
              toPair fromPair hL hR (fun x => by
                dsimp only [toPair]; simp only [pairIdx_div, pairIdx_mod]; rw [hL x])]
          have hrhs : rsum (fun x1 : Fin (m1 * n1) =>
                CRing.mul (S1.u t1 x1)
                  (rsum (fun x2 : Fin (m2 * n2) =>
                    CRing.mul (S2.u t2 x2)
                      (A (kronIdx ⟨x1.val / n1, div_lt_of_lt_mul_right x1.isLt⟩ ⟨x2.val / n2, div_lt_of_lt_mul_right x2.isLt⟩
                                  ⟨x1.val % n1, Nat.mod_lt _ hn1⟩ ⟨x2.val % n2, Nat.mod_lt _ hn2⟩))))) =
              rsum (fun x1 : Fin (m1 * n1) => rsum (fun x2 : Fin (m2 * n2) =>
                CRing.mul (CRing.mul (S1.u t1 x1) (S2.u t2 x2))
                  (A (kronIdx ⟨x1.val / n1, div_lt_of_lt_mul_right x1.isLt⟩ ⟨x2.val / n2, div_lt_of_lt_mul_right x2.isLt⟩
                              ⟨x1.val % n1, Nat.mod_lt _ hn1⟩ ⟨x2.val % n2, Nat.mod_lt _ hn2⟩)))) := by
            apply rsum_congr; intro x1; rw [rsum_mul_left]; apply rsum_congr; intro x2; rw [CRing.mul_assoc]
          rw [hrhs, rsum_prod]
          simp only [Nat.mul_pos hm2 hn2, dite_true]
          rfl
        -- Symmetrically for B:
        have hdotB : forall (t1 : Fin r1) (t2 : Fin r2),
            rdot (fun y : Fin ((n1 * n2) * (p1 * p2)) =>
              CRing.mul (S1.v t1 (pairIdx ⟨y.val / (p1 * p2) / n2, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right y.isLt)⟩
                                          ⟨y.val % (p1 * p2) / p2, div_lt_of_lt_mul_right (Nat.mod_lt _ (Nat.mul_pos hp1 hp2))⟩))
                        (S2.v t2 (pairIdx ⟨y.val / (p1 * p2) % n2, Nat.mod_lt _ hn2⟩
                                          ⟨y.val % (p1 * p2) % p2, Nat.mod_lt _ hp2⟩))) B =
            rsum (fun y1 : Fin (n1 * p1) =>
              CRing.mul (S1.v t1 y1)
                (rdot (S2.v t2) (fun y2 : Fin (n2 * p2) =>
                  B (kronIdx ⟨y1.val / p1, div_lt_of_lt_mul_right y1.isLt⟩
                             ⟨y2.val / p2, div_lt_of_lt_mul_right y2.isLt⟩
                             ⟨y1.val % p1, Nat.mod_lt _ hp1⟩
                             ⟨y2.val % p2, Nat.mod_lt _ hp2⟩)))) := by
          intro t1 t2
          unfold rdot
          have hbij : forall y : Fin ((n1 * n2) * (p1 * p2)),
              let k := y.val / (p1 * p2)
              let j := y.val % (p1 * p2)
              y = kronIdx ⟨k / n2, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right y.isLt)⟩
                          ⟨k % n2, Nat.mod_lt _ hn2⟩
                          ⟨j / p2, div_lt_of_lt_mul_right (Nat.mod_lt _ (Nat.mul_pos hp1 hp2))⟩
                          ⟨j % p2, Nat.mod_lt _ hp2⟩ := by
            intro y; ext
            change y.val = (y.val / (p1 * p2) / n2 * n2 + y.val / (p1 * p2) % n2) * (p1 * p2) +
                           (y.val % (p1 * p2) / p2 * p2 + y.val % (p1 * p2) % p2)
            rw [Nat.mul_comm (y.val / (p1 * p2) / n2) n2, Nat.div_add_mod,
                Nat.mul_comm (y.val % (p1 * p2) / p2) p2, Nat.div_add_mod,
                Nat.mul_comm (y.val / (p1 * p2)) (p1 * p2), Nat.div_add_mod]
          let toPair : Fin ((n1 * n2) * (p1 * p2)) -> Fin ((n1 * p1) * (n2 * p2)) := fun y =>
            pairIdx (pairIdx ⟨y.val / (p1 * p2) / n2, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right y.isLt)⟩
                             ⟨y.val % (p1 * p2) / p2, div_lt_of_lt_mul_right (Nat.mod_lt _ (Nat.mul_pos hp1 hp2))⟩)
                    (pairIdx ⟨y.val / (p1 * p2) % n2, Nat.mod_lt _ hn2⟩
                             ⟨y.val % (p1 * p2) % p2, Nat.mod_lt _ hp2⟩)
          let fromPair : Fin ((n1 * p1) * (n2 * p2)) -> Fin ((n1 * n2) * (p1 * p2)) := fun z =>
            let y1 : Fin (n1 * p1) := ⟨z.val / (n2 * p2), div_lt_of_lt_mul_right z.isLt⟩
            let y2 : Fin (n2 * p2) := ⟨z.val % (n2 * p2), Nat.mod_lt _ (Nat.mul_pos hn2 hp2)⟩
            kronIdx ⟨y1.val / p1, div_lt_of_lt_mul_right y1.isLt⟩ ⟨y2.val / p2, div_lt_of_lt_mul_right y2.isLt⟩
                    ⟨y1.val % p1, Nat.mod_lt _ hp1⟩ ⟨y2.val % p2, Nat.mod_lt _ hp2⟩
          have hL : forall y, fromPair (toPair y) = y := by
            intro y
            dsimp only [fromPair, toPair]
            simp only [pairIdx_div, pairIdx_mod]
            conv => rhs; rw [hbij y]
          have hR : forall z, toPair (fromPair z) = z := by
            intro z
            let y1 : Fin (n1 * p1) := ⟨z.val / (n2 * p2), div_lt_of_lt_mul_right z.isLt⟩
            let y2 : Fin (n2 * p2) := ⟨z.val % (n2 * p2), Nat.mod_lt _ (Nat.mul_pos hn2 hp2)⟩
            have h1 : (fromPair z).val / (p1 * p2) = (pairIdx (⟨y1.val / p1, div_lt_of_lt_mul_right y1.isLt⟩ : Fin n1)
                                                              (⟨y2.val / p2, div_lt_of_lt_mul_right y2.isLt⟩ : Fin n2)).val :=
              pairIdx_div _ _
            have h2 : (fromPair z).val % (p1 * p2) = (pairIdx (⟨y1.val % p1, Nat.mod_lt _ hp1⟩ : Fin p1)
                                                              (⟨y2.val % p2, Nat.mod_lt _ hp2⟩ : Fin p2)).val :=
              pairIdx_mod _ _
            dsimp only [toPair]
            simp only [h1, h2, pairIdx_div, pairIdx_mod]
            ext; change ((y1.val / p1 * p1 + y1.val % p1) * (n2 * p2) + (y2.val / p2 * p2 + y2.val % p2)) = z.val
            rw [Nat.mul_comm (y1.val / p1) p1, Nat.div_add_mod,
                Nat.mul_comm (y2.val / p2) p2, Nat.div_add_mod]
            change z.val / (n2 * p2) * (n2 * p2) + z.val % (n2 * p2) = z.val
            rw [Nat.mul_comm (z.val / (n2 * p2)) (n2 * p2), Nat.div_add_mod]
          rw [rsum_bij _ (fun z : Fin ((n1 * p1) * (n2 * p2)) =>
                let y1 : Fin (n1 * p1) := ⟨z.val / (n2 * p2), div_lt_of_lt_mul_right z.isLt⟩
                let y2 : Fin (n2 * p2) := ⟨z.val % (n2 * p2), Nat.mod_lt _ (Nat.mul_pos hn2 hp2)⟩
                CRing.mul (CRing.mul (S1.v t1 y1) (S2.v t2 y2)) (B (fromPair z)))
              toPair fromPair hL hR (fun y => by
                dsimp only [toPair]; simp only [pairIdx_div, pairIdx_mod]; rw [hL y])]
          have hrhs : rsum (fun y1 : Fin (n1 * p1) =>
                CRing.mul (S1.v t1 y1)
                  (rsum (fun y2 : Fin (n2 * p2) =>
                    CRing.mul (S2.v t2 y2)
                      (B (kronIdx ⟨y1.val / p1, div_lt_of_lt_mul_right y1.isLt⟩ ⟨y2.val / p2, div_lt_of_lt_mul_right y2.isLt⟩
                                  ⟨y1.val % p1, Nat.mod_lt _ hp1⟩ ⟨y2.val % p2, Nat.mod_lt _ hp2⟩))))) =
              rsum (fun y1 : Fin (n1 * p1) => rsum (fun y2 : Fin (n2 * p2) =>
                CRing.mul (CRing.mul (S1.v t1 y1) (S2.v t2 y2))
                  (B (kronIdx ⟨y1.val / p1, div_lt_of_lt_mul_right y1.isLt⟩ ⟨y2.val / p2, div_lt_of_lt_mul_right y2.isLt⟩
                              ⟨y1.val % p1, Nat.mod_lt _ hp1⟩ ⟨y2.val % p2, Nat.mod_lt _ hp2⟩)))) := by
            apply rsum_congr; intro y1; rw [rsum_mul_left]; apply rsum_congr; intro y2; rw [CRing.mul_assoc]
          rw [hrhs, rsum_prod]
          simp only [Nat.mul_pos hn2 hp2, dite_true]
          rfl
        -- Now split outer sum over t : Fin (r1 * r2) into (t1, t2) and apply S2.valid then S1.valid!
        have hcondU : 0 < r2 ∧ 0 < n1 ∧ 0 < n2 ∧ 0 < m2 := ⟨hr2, hn1, hn2, hm2⟩
        have hcondV : 0 < r2 ∧ 0 < p1 ∧ 0 < p2 ∧ 0 < n2 := ⟨hr2, hp1, hp2, hn2⟩
        have hcondW : 0 < r2 ∧ 0 < p1 ∧ 0 < p2 ∧ 0 < m2 := ⟨hr2, hp1, hp2, hm2⟩
        have hsplitT : rsum (fun t : Fin (r1 * r2) =>
            CRing.mul (CRing.mul
              (rdot (fun x => if h : 0 < r2 ∧ 0 < n1 ∧ 0 < n2 ∧ 0 < m2 then
                CRing.mul (S1.u ⟨t.val / r2, div_lt_of_lt_mul_right t.isLt⟩
                                (pairIdx ⟨x.val / (n1 * n2) / m2, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right x.isLt)⟩
                                         ⟨x.val % (n1 * n2) / n2, div_lt_of_lt_mul_right (Nat.mod_lt _ (Nat.mul_pos h.2.1 h.2.2.1))⟩))
                          (S2.u ⟨t.val % r2, Nat.mod_lt _ h.1⟩
                                (pairIdx ⟨x.val / (n1 * n2) % m2, Nat.mod_lt _ h.2.2.2⟩
                                         ⟨x.val % (n1 * n2) % n2, Nat.mod_lt _ h.2.2.1⟩))
                else CRing.zero) A)
              (rdot (fun y => if h : 0 < r2 ∧ 0 < p1 ∧ 0 < p2 ∧ 0 < n2 then
                CRing.mul (S1.v ⟨t.val / r2, div_lt_of_lt_mul_right t.isLt⟩
                                (pairIdx ⟨y.val / (p1 * p2) / n2, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right y.isLt)⟩
                                         ⟨y.val % (p1 * p2) / p2, div_lt_of_lt_mul_right (Nat.mod_lt _ (Nat.mul_pos h.2.1 h.2.2.1))⟩))
                          (S2.v ⟨t.val % r2, Nat.mod_lt _ h.1⟩
                                (pairIdx ⟨y.val / (p1 * p2) % n2, Nat.mod_lt _ h.2.2.2⟩
                                         ⟨y.val % (p1 * p2) % p2, Nat.mod_lt _ h.2.2.1⟩))
                else CRing.zero) B))
              (if h : 0 < r2 ∧ 0 < p1 ∧ 0 < p2 ∧ 0 < m2 then
                CRing.mul (S1.w ⟨t.val / r2, div_lt_of_lt_mul_right t.isLt⟩
                                (pairIdx ⟨c.val / (p1 * p2) / m2, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right c.isLt)⟩
                                         ⟨c.val % (p1 * p2) / p2, div_lt_of_lt_mul_right (Nat.mod_lt _ (Nat.mul_pos h.2.1 h.2.2.1))⟩))
                          (S2.w ⟨t.val % r2, Nat.mod_lt _ h.1⟩
                                (pairIdx ⟨c.val / (p1 * p2) % m2, Nat.mod_lt _ h.2.2.2⟩
                                         ⟨c.val % (p1 * p2) % p2, Nat.mod_lt _ h.2.2.1⟩))
                else CRing.zero)) =
            rsum (fun t1 : Fin r1 => rsum (fun t2 : Fin r2 =>
              CRing.mul (CRing.mul
                (rsum (fun x1 : Fin (m1 * n1) => CRing.mul (S1.u t1 x1)
                  (rdot (S2.u t2) (fun x2 : Fin (m2 * n2) =>
                    A (kronIdx ⟨x1.val / n1, div_lt_of_lt_mul_right x1.isLt⟩ ⟨x2.val / n2, div_lt_of_lt_mul_right x2.isLt⟩
                               ⟨x1.val % n1, Nat.mod_lt _ hn1⟩ ⟨x2.val % n2, Nat.mod_lt _ hn2⟩)))))
                (rsum (fun y1 : Fin (n1 * p1) => CRing.mul (S1.v t1 y1)
                  (rdot (S2.v t2) (fun y2 : Fin (n2 * p2) =>
                    B (kronIdx ⟨y1.val / p1, div_lt_of_lt_mul_right y1.isLt⟩ ⟨y2.val / p2, div_lt_of_lt_mul_right y2.isLt⟩
                               ⟨y1.val % p1, Nat.mod_lt _ hp1⟩ ⟨y2.val % p2, Nat.mod_lt _ hp2⟩))))))
                (CRing.mul (S1.w t1 (pairIdx ci1 cj1)) (S2.w t2 (pairIdx ci2 cj2))))) := by
          rw [rsum_prod]; simp only [hr2, hcondU, hcondV, and_self, dite_true]
          apply rsum_congr; intro t
          rw [hdotA, hdotB]
        rw [hsplitT]
        -- For each fixed t1, pull out the sums over x1 and y1, apply S2.valid on t2!
        have hinner : forall t1 : Fin r1,
            rsum (fun t2 : Fin r2 =>
              CRing.mul (CRing.mul
                (rsum (fun x1 : Fin (m1 * n1) => CRing.mul (S1.u t1 x1)
                  (rdot (S2.u t2) (fun x2 : Fin (m2 * n2) =>
                    A (kronIdx ⟨x1.val / n1, div_lt_of_lt_mul_right x1.isLt⟩ ⟨x2.val / n2, div_lt_of_lt_mul_right x2.isLt⟩
                               ⟨x1.val % n1, Nat.mod_lt _ hn1⟩ ⟨x2.val % n2, Nat.mod_lt _ hn2⟩)))))
                (rsum (fun y1 : Fin (n1 * p1) => CRing.mul (S1.v t1 y1)
                  (rdot (S2.v t2) (fun y2 : Fin (n2 * p2) =>
                    B (kronIdx ⟨y1.val / p1, div_lt_of_lt_mul_right y1.isLt⟩ ⟨y2.val / p2, div_lt_of_lt_mul_right y2.isLt⟩
                               ⟨y1.val % p1, Nat.mod_lt _ hp1⟩ ⟨y2.val % p2, Nat.mod_lt _ hp2⟩))))))
                (CRing.mul (S1.w t1 (pairIdx ci1 cj1)) (S2.w t2 (pairIdx ci2 cj2)))) =
            rsum (fun k2 : Fin n2 =>
              CRing.mul (CRing.mul
                (rdot (S1.u t1) (fun x1 : Fin (m1 * n1) =>
                  A (kronIdx ⟨x1.val / n1, div_lt_of_lt_mul_right x1.isLt⟩ ci2
                             ⟨x1.val % n1, Nat.mod_lt _ hn1⟩ k2)))
                (rdot (S1.v t1) (fun y1 : Fin (n1 * p1) =>
                  B (kronIdx ⟨y1.val / p1, div_lt_of_lt_mul_right y1.isLt⟩ k2
                             ⟨y1.val % p1, Nat.mod_lt _ hp1⟩ cj2))))
                (S1.w t1 (pairIdx ci1 cj1))) := by
          intro t1
          let Ablk : Fin (m1 * n1) -> Fin (m2 * n2) -> R := fun x1 x2 =>
            A (kronIdx ⟨x1.val / n1, div_lt_of_lt_mul_right x1.isLt⟩ ⟨x2.val / n2, div_lt_of_lt_mul_right x2.isLt⟩
                       ⟨x1.val % n1, Nat.mod_lt _ hn1⟩ ⟨x2.val % n2, Nat.mod_lt _ hn2⟩)
          let Bblk : Fin (n1 * p1) -> Fin (n2 * p2) -> R := fun y1 y2 =>
            B (kronIdx ⟨y1.val / p1, div_lt_of_lt_mul_right y1.isLt⟩ ⟨y2.val / p2, div_lt_of_lt_mul_right y2.isLt⟩
                       ⟨y1.val % p1, Nat.mod_lt _ hp1⟩ ⟨y2.val % p2, Nat.mod_lt _ hp2⟩)
          -- Expand product of sums over x1, y1, swap t2 innermost, apply S2.valid!
          have h1 : rsum (fun t2 : Fin r2 =>
              CRing.mul (CRing.mul
                (rsum (fun x1 : Fin (m1 * n1) => CRing.mul (S1.u t1 x1) (rdot (S2.u t2) (Ablk x1))))
                (rsum (fun y1 : Fin (n1 * p1) => CRing.mul (S1.v t1 y1) (rdot (S2.v t2) (Bblk y1)))))
                (CRing.mul (S1.w t1 (pairIdx ci1 cj1)) (S2.w t2 (pairIdx ci2 cj2)))) =
              rsum (fun x1 : Fin (m1 * n1) => rsum (fun y1 : Fin (n1 * p1) =>
                CRing.mul (CRing.mul (CRing.mul (S1.u t1 x1) (S1.v t1 y1)) (S1.w t1 (pairIdx ci1 cj1)))
                  (matMul m2 n2 p2 (Ablk x1) (Bblk y1) (pairIdx ci2 cj2)))) := by
            have he1 : rsum (fun t2 : Fin r2 =>
                CRing.mul (CRing.mul
                  (rsum (fun x1 : Fin (m1 * n1) => CRing.mul (S1.u t1 x1) (rdot (S2.u t2) (Ablk x1))))
                  (rsum (fun y1 : Fin (n1 * p1) => CRing.mul (S1.v t1 y1) (rdot (S2.v t2) (Bblk y1)))))
                  (CRing.mul (S1.w t1 (pairIdx ci1 cj1)) (S2.w t2 (pairIdx ci2 cj2)))) =
                rsum (fun t2 : Fin r2 => rsum (fun x1 : Fin (m1 * n1) => rsum (fun y1 : Fin (n1 * p1) =>
                  CRing.mul (CRing.mul (CRing.mul (S1.u t1 x1) (S1.v t1 y1)) (S1.w t1 (pairIdx ci1 cj1)))
                    (CRing.mul (CRing.mul (rdot (S2.u t2) (Ablk x1)) (rdot (S2.v t2) (Bblk y1)))
                               (S2.w t2 (pairIdx ci2 cj2)))))) := by
              apply rsum_congr; intro t2
              rw [rsum_mul_right, rsum_mul_right]
              apply rsum_congr; intro x1
              rw [rsum_mul_left, rsum_mul_right]
              apply rsum_congr; intro y1
              -- Pure AC rearrangement of 6 factors
              let a1 := S1.u t1 x1; let a2 := rdot (S2.u t2) (Ablk x1)
              let b1 := S1.v t1 y1; let b2 := rdot (S2.v t2) (Bblk y1)
              let w1 := S1.w t1 (pairIdx ci1 cj1); let w2 := S2.w t2 (pairIdx ci2 cj2)
              change CRing.mul (CRing.mul (CRing.mul a1 a2) (CRing.mul b1 b2)) (CRing.mul w1 w2) =
                     CRing.mul (CRing.mul (CRing.mul a1 b1) w1) (CRing.mul (CRing.mul a2 b2) w2)
              have hmid : CRing.mul (CRing.mul a1 a2) (CRing.mul b1 b2) =
                          CRing.mul (CRing.mul a1 b1) (CRing.mul a2 b2) := by
                rw [CRing.mul_assoc, ← CRing.mul_assoc a2, CRing.mul_comm a2 b1,
                    CRing.mul_assoc b1, ← CRing.mul_assoc]
              rw [hmid, CRing.mul_assoc, ← CRing.mul_assoc (CRing.mul a2 b2),
                  CRing.mul_comm (CRing.mul a2 b2) w1, CRing.mul_assoc w1, ← CRing.mul_assoc]
            rw [he1, rsum_comm]
            apply rsum_congr; intro x1
            rw [rsum_comm]
            apply rsum_congr; intro y1
            rw [← rsum_mul_left, S2.valid (Ablk x1) (Bblk y1) (pairIdx ci2 cj2)]
          rw [h1]
          -- Expand matMul_at on (ci2, cj2) and pull k2 outermost!
          have h2 : rsum (fun x1 : Fin (m1 * n1) => rsum (fun y1 : Fin (n1 * p1) =>
                CRing.mul (CRing.mul (CRing.mul (S1.u t1 x1) (S1.v t1 y1)) (S1.w t1 (pairIdx ci1 cj1)))
                  (matMul m2 n2 p2 (Ablk x1) (Bblk y1) (pairIdx ci2 cj2)))) =
              rsum (fun k2 : Fin n2 => rsum (fun x1 : Fin (m1 * n1) => rsum (fun y1 : Fin (n1 * p1) =>
                CRing.mul (CRing.mul (CRing.mul (S1.u t1 x1) (S1.v t1 y1)) (S1.w t1 (pairIdx ci1 cj1)))
                  (CRing.mul (Ablk x1 (pairIdx ci2 k2)) (Bblk y1 (pairIdx k2 cj2)))))) := by
            have he2 : rsum (fun x1 : Fin (m1 * n1) => rsum (fun y1 : Fin (n1 * p1) =>
                CRing.mul (CRing.mul (CRing.mul (S1.u t1 x1) (S1.v t1 y1)) (S1.w t1 (pairIdx ci1 cj1)))
                  (matMul m2 n2 p2 (Ablk x1) (Bblk y1) (pairIdx ci2 cj2)))) =
                rsum (fun x1 : Fin (m1 * n1) => rsum (fun y1 : Fin (n1 * p1) => rsum (fun k2 : Fin n2 =>
                  CRing.mul (CRing.mul (CRing.mul (S1.u t1 x1) (S1.v t1 y1)) (S1.w t1 (pairIdx ci1 cj1)))
                    (CRing.mul (Ablk x1 (pairIdx ci2 k2)) (Bblk y1 (pairIdx k2 cj2)))))) := by
              apply rsum_congr; intro x1; apply rsum_congr; intro y1
              rw [matMul_at, rsum_mul_left]
            rw [he2]
            conv => lhs; arg 1; ext x1; rw [rsum_comm]
            rw [rsum_comm]
          rw [h2]; apply rsum_congr; intro k2
          rw [rdot_mul_rdot, rsum_mul_right]
          apply rsum_congr; intro x1
          rw [rsum_mul_right]
          apply rsum_congr; intro y1
          have hA : Ablk x1 (pairIdx ci2 k2) =
                    A (kronIdx ⟨x1.val / n1, div_lt_of_lt_mul_right x1.isLt⟩ ci2
                               ⟨x1.val % n1, Nat.mod_lt _ hn1⟩ k2) := by
            dsimp only [Ablk]; congr 1
            have hd := pairIdx_div ci2 k2; have hm := pairIdx_mod ci2 k2
            congr 1 <;> (ext; simp only [hd, hm])
          have hB : Bblk y1 (pairIdx k2 cj2) =
                    B (kronIdx ⟨y1.val / p1, div_lt_of_lt_mul_right y1.isLt⟩ k2
                               ⟨y1.val % p1, Nat.mod_lt _ hp1⟩ cj2) := by
            dsimp only [Bblk]; congr 1
            have hd := pairIdx_div k2 cj2; have hm := pairIdx_mod k2 cj2
            congr 1 <;> (ext; simp only [hd, hm])
          rw [hA, hB]
          let u1 := S1.u t1 x1; let v1 := S1.v t1 y1; let w1 := S1.w t1 (pairIdx ci1 cj1)
          let av := A (kronIdx ⟨x1.val / n1, div_lt_of_lt_mul_right x1.isLt⟩ ci2 ⟨x1.val % n1, Nat.mod_lt _ hn1⟩ k2)
          let bv := B (kronIdx ⟨y1.val / p1, div_lt_of_lt_mul_right y1.isLt⟩ k2 ⟨y1.val % p1, Nat.mod_lt _ hp1⟩ cj2)
          change CRing.mul (CRing.mul (CRing.mul u1 v1) w1) (CRing.mul av bv) =
                 CRing.mul (CRing.mul (CRing.mul u1 v1) (CRing.mul av bv)) w1
          rw [CRing.mul_assoc (CRing.mul u1 v1) w1, CRing.mul_comm w1 (CRing.mul av bv), ← CRing.mul_assoc]
        rw [rsum_congr hinner, rsum_comm]
        -- Apply S1.valid for each k2, then combine (k1, k2) via rsum_prod!
        have houter : rsum (fun k2 : Fin n2 => rsum (fun t1 : Fin r1 =>
              CRing.mul (CRing.mul
                (rdot (S1.u t1) (fun x1 : Fin (m1 * n1) =>
                  A (kronIdx ⟨x1.val / n1, div_lt_of_lt_mul_right x1.isLt⟩ ci2
                             ⟨x1.val % n1, Nat.mod_lt _ hn1⟩ k2)))
                (rdot (S1.v t1) (fun y1 : Fin (n1 * p1) =>
                  B (kronIdx ⟨y1.val / p1, div_lt_of_lt_mul_right y1.isLt⟩ k2
                             ⟨y1.val % p1, Nat.mod_lt _ hp1⟩ cj2))))
                (S1.w t1 (pairIdx ci1 cj1)))) =
            rsum (fun k1 : Fin n1 => rsum (fun k2 : Fin n2 =>
              CRing.mul (A (kronIdx ci1 ci2 k1 k2)) (B (kronIdx k1 k2 cj1 cj2)))) := by
          have h1 : forall k2 : Fin n2,
              rsum (fun t1 : Fin r1 =>
                CRing.mul (CRing.mul
                  (rdot (S1.u t1) (fun x1 : Fin (m1 * n1) =>
                    A (kronIdx ⟨x1.val / n1, div_lt_of_lt_mul_right x1.isLt⟩ ci2
                               ⟨x1.val % n1, Nat.mod_lt _ hn1⟩ k2)))
                  (rdot (S1.v t1) (fun y1 : Fin (n1 * p1) =>
                    B (kronIdx ⟨y1.val / p1, div_lt_of_lt_mul_right y1.isLt⟩ k2
                               ⟨y1.val % p1, Nat.mod_lt _ hp1⟩ cj2))))
                  (S1.w t1 (pairIdx ci1 cj1))) =
              rsum (fun k1 : Fin n1 =>
                CRing.mul (A (kronIdx ci1 ci2 k1 k2)) (B (kronIdx k1 k2 cj1 cj2))) := by
            intro k2
            rw [S1.valid _ _ (pairIdx ci1 cj1), matMul_at]
            apply rsum_congr; intro k1
            have hd1 := pairIdx_div ci1 k1; have hm1' := pairIdx_mod ci1 k1
            have hd2 := pairIdx_div k1 cj1; have hm2' := pairIdx_mod k1 cj1
            congr 2 <;> (congr 1 <;> (ext; simp only [hd1, hm1', hd2, hm2']))
          rw [rsum_congr h1, rsum_comm]
        have hc_eq' : c = pairIdx (pairIdx ci1 ci2) (pairIdx cj1 cj2) := hc_eq
        rw [houter, hc_eq', matMul_at, rsum_prod]
        simp only [hn2, dite_true]
        apply rsum_congr; intro k
        have hk_eq : k = pairIdx (⟨k.val / n2, div_lt_of_lt_mul_right k.isLt⟩ : Fin n1)
                                 (⟨k.val % n2, Nat.mod_lt _ hn2⟩ : Fin n2) := by
          ext; change k.val = k.val / n2 * n2 + k.val % n2
          rw [Nat.mul_comm (k.val / n2) n2, Nat.div_add_mod]
        unfold kronIdx; rw [← hk_eq]
      · -- r2 = 0: S2 has rank 0 on positive dimensions, so matMul m2 n2 p2 = 0!
        have hr2_0 : r2 = 0 := by omega
        subst hr2_0
        have hz2 : forall (A2 : Fin (m2 * n2) -> R) (B2 : Fin (n2 * p2) -> R) (c2 : Fin (m2 * p2)),
            matMul m2 n2 p2 A2 B2 c2 = CRing.zero := fun A2 B2 c2 => (S2.valid A2 B2 c2).symm
        -- Evaluating at A2 = e_{(0,0)}, B2 = e_{(0,0)} shows 1 = 0 in R!
        let z_m2 : Fin m2 := ⟨0, hm2⟩
        let z_n2 : Fin n2 := ⟨0, hn2⟩
        let z_p2 : Fin p2 := ⟨0, hp2⟩
        have hone_zero : (CRing.one : R) = CRing.zero := by
          have h := hz2 (fun x => if x = pairIdx z_m2 z_n2 then CRing.one else CRing.zero)
                        (fun y => if y = pairIdx z_n2 z_p2 then CRing.one else CRing.zero)
                        (pairIdx z_m2 z_p2)
          rw [matMul_at, rsum_single z_n2] at h
          · simp only [ite_true, CRing.one_mul] at h; exact h
          · intro k hk
            have hne : pairIdx z_m2 k ≠ pairIdx z_m2 z_n2 := fun heq => hk (by
              have := congrArg (fun z : Fin (m2 * n2) => z.val % n2) heq
              rw [pairIdx_mod, pairIdx_mod] at this; exact Fin.ext this)
            simp only [hne, ite_false, rzero_mul]
        have hall_zero : forall x : R, x = CRing.zero := fun x => by
          rw [← CRing.one_mul x, hone_zero, rzero_mul]
        rw [hall_zero (rsum _), hall_zero (matMul _ _ _ _ _ _)]
    · -- Some dimension is 0!
      have hcases : m1 = 0 ∨ m2 = 0 ∨ n1 = 0 ∨ n2 = 0 ∨ p1 = 0 ∨ p2 = 0 := by omega
      rcases hcases with h | h | h | h | h | h
      · subst h; simp only [Nat.zero_mul] at c; exact Fin.elim0 c
      · subst h; simp only [Nat.mul_zero, Nat.zero_mul] at c; exact Fin.elim0 c
      · subst h
        have hz_rsum : forall {a : Nat} (f : Fin a -> R), a = 0 -> rsum f = CRing.zero := fun f ha => by subst ha; rfl
        refine Eq.trans ?_ ?_ (b := CRing.zero)
        · rw [← rsum_zero (r1 * r2)]; apply rsum_congr; intro t
          unfold rdot; rw [hz_rsum _ (by rw [Nat.zero_mul, Nat.mul_zero]), rzero_mul, rzero_mul]
        · unfold matMul
          by_cases hp : 0 < p1 * p2
          · simp only [hp, dite_true]; exact (hz_rsum _ (Nat.zero_mul n2)).symm
          · simp only [hp, dite_false]
      · subst h
        have hz_rsum : forall {a : Nat} (f : Fin a -> R), a = 0 -> rsum f = CRing.zero := fun f ha => by subst ha; rfl
        refine Eq.trans ?_ ?_ (b := CRing.zero)
        · rw [← rsum_zero (r1 * r2)]; apply rsum_congr; intro t
          unfold rdot; rw [hz_rsum _ (by rw [Nat.mul_zero, Nat.mul_zero]), rzero_mul, rzero_mul]
        · unfold matMul
          by_cases hp : 0 < p1 * p2
          · simp only [hp, dite_true]; exact (hz_rsum _ (Nat.mul_zero n1)).symm
          · simp only [hp, dite_false]
      · subst h; simp only [Nat.zero_mul, Nat.mul_zero] at c; exact Fin.elim0 c
      · subst h; simp only [Nat.mul_zero] at c; exact Fin.elim0 c

/-- CONSTRUCTIVE `S_3` CYCLIC DUALITY OVER EVERY COMMUTATIVE RING `R`:
    `MScheme R m n p r -> MScheme R n p m r`!
    Proof: transpose `(u, v, w) -> (v, w^T, u^T)` using the trace symmetry `tr((AB)C^T) = tr((BC^T)A)`. -/
def cyclic_duality {m n p r : Nat} (S : MScheme R m n p r) : MScheme R n p m r where
  u := fun t x => S.v t x
  v := fun t y =>
    if hm : 0 < m then
      S.w t (pairIdx ⟨y.val % m, Nat.mod_lt _ hm⟩ ⟨y.val / m, div_lt_of_lt_mul_right y.isLt⟩)
    else CRing.zero
  w := fun t c =>
    if hm : 0 < m then
      S.u t (pairIdx ⟨c.val % m, Nat.mod_lt _ hm⟩ ⟨c.val / m, div_lt_of_lt_mul_right c.isLt⟩)
    else CRing.zero
  valid := fun A B c => by
    by_cases hdim : 0 < m ∧ 0 < n ∧ 0 < p
    · rcases hdim with ⟨hm, hn, hp⟩
      let ci : Fin n := ⟨c.val / m, div_lt_of_lt_mul_right c.isLt⟩
      let cj : Fin m := ⟨c.val % m, Nat.mod_lt _ hm⟩
      have hc_eq : c = pairIdx ci cj := by
        ext; change c.val = c.val / m * m + c.val % m
        rw [Nat.mul_comm (c.val / m) m, Nat.div_add_mod]
      rw [hc_eq, matMul_at]
      let eA : Fin (m * n) -> R := fun x => if x = pairIdx cj ci then CRing.one else CRing.zero
      have hdot_eA : forall t : Fin r, rdot (S.u t) eA = S.u t (pairIdx cj ci) := by
        intro t; unfold rdot; rw [rsum_single (pairIdx cj ci)]
        · simp only [eA, ite_true, rmul_one]
        · intro x hx; simp only [eA, hx, ite_false, rmul_zero]
      let Bt : Fin (m * p) -> R := fun z =>
        B (pairIdx ⟨z.val % p, Nat.mod_lt _ hp⟩ ⟨z.val / p, div_lt_of_lt_mul_right z.isLt⟩)
      have hdot_B : forall t : Fin r,
          rdot (fun y : Fin (p * m) =>
            if hm' : 0 < m then
              S.w t (pairIdx ⟨y.val % m, Nat.mod_lt _ hm'⟩ ⟨y.val / m, div_lt_of_lt_mul_right y.isLt⟩)
            else CRing.zero) B =
          rdot (S.w t) Bt := by
        intro t; unfold rdot
        let transPM : Fin (p * m) -> Fin (m * p) := fun y =>
          pairIdx ⟨y.val % m, Nat.mod_lt _ hm⟩ ⟨y.val / m, div_lt_of_lt_mul_right y.isLt⟩
        let transMP : Fin (m * p) -> Fin (p * m) := fun z =>
          pairIdx ⟨z.val % p, Nat.mod_lt _ hp⟩ ⟨z.val / p, div_lt_of_lt_mul_right z.isLt⟩
        have hL : forall y, transMP (transPM y) = y := by
          intro y; dsimp only [transMP, transPM]
          simp only [pairIdx_div, pairIdx_mod]
          ext; change y.val / m * m + y.val % m = y.val
          rw [Nat.mul_comm (y.val / m) m, Nat.div_add_mod]
        have hR : forall z, transPM (transMP z) = z := by
          intro z; dsimp only [transMP, transPM]
          simp only [pairIdx_div, pairIdx_mod]
          ext; change z.val / p * p + z.val % p = z.val
          rw [Nat.mul_comm (z.val / p) p, Nat.div_add_mod]
        apply rsum_bij _ _ transPM transMP hL hR
        intro y; simp only [hm, dite_true, Bt, transPM, pairIdx_div, pairIdx_mod]
        have hy : pairIdx (⟨y.val / m, div_lt_of_lt_mul_right y.isLt⟩ : Fin p)
                          (⟨y.val % m, Nat.mod_lt _ hm⟩ : Fin m) = y := by
          ext; change y.val / m * m + y.val % m = y.val
          rw [Nat.mul_comm (y.val / m) m, Nat.div_add_mod]
        rw [hy]
      -- LHS = sum_t (rdot (S.v t) A) * (rdot (S.w t) Bt) * (S.u t (cj, ci))
      --     = rdot Bt (matMul m n p eA A)!
      have hlhs : rsum (fun t : Fin r =>
          CRing.mul (CRing.mul (rdot (S.v t) A)
            (rdot (fun y : Fin (p * m) =>
              if hm' : 0 < m then
                S.w t (pairIdx ⟨y.val % m, Nat.mod_lt _ hm'⟩ ⟨y.val / m, div_lt_of_lt_mul_right y.isLt⟩)
              else CRing.zero) B))
            (if hm' : 0 < m then
              S.u t (pairIdx ⟨(pairIdx ci cj).val % m, Nat.mod_lt _ hm'⟩ ⟨(pairIdx ci cj).val / m, div_lt_of_lt_mul_right (pairIdx ci cj).isLt⟩)
            else CRing.zero)) =
          rdot Bt (matMul m n p eA A) := by
        have h1 : rsum (fun t : Fin r =>
            CRing.mul (CRing.mul (rdot (S.v t) A)
              (rdot (fun y : Fin (p * m) =>
                if hm' : 0 < m then
                  S.w t (pairIdx ⟨y.val % m, Nat.mod_lt _ hm'⟩ ⟨y.val / m, div_lt_of_lt_mul_right y.isLt⟩)
                else CRing.zero) B))
              (if hm' : 0 < m then
                S.u t (pairIdx ⟨(pairIdx ci cj).val % m, Nat.mod_lt _ hm'⟩ ⟨(pairIdx ci cj).val / m, div_lt_of_lt_mul_right (pairIdx ci cj).isLt⟩)
              else CRing.zero)) =
            rsum (fun t : Fin r => rsum (fun z : Fin (m * p) =>
              CRing.mul (Bt z)
                (CRing.mul (CRing.mul (rdot (S.u t) eA) (rdot (S.v t) A)) (S.w t z)))) := by
          apply rsum_congr; intro t
          rw [hdot_B t]
          simp only [hm, dite_true]
          have hpair : pairIdx (⟨(pairIdx ci cj).val % m, Nat.mod_lt _ hm⟩ : Fin m)
                               (⟨(pairIdx ci cj).val / m, div_lt_of_lt_mul_right (pairIdx ci cj).isLt⟩ : Fin n) =
                       pairIdx cj ci := by
            congr 1 <;> (ext; simp only [pairIdx_div, pairIdx_mod])
          rw [hpair, ← hdot_eA t]
          rw [show rdot (S.w t) Bt = rsum (fun z => CRing.mul (S.w t z) (Bt z)) from rfl,
              rsum_mul_left, rsum_mul_right]
          apply rsum_congr; intro z
          let a := rdot (S.u t) eA; let b := rdot (S.v t) A; let w := S.w t z; let bt := Bt z
          change CRing.mul (CRing.mul b (CRing.mul w bt)) a = CRing.mul bt (CRing.mul (CRing.mul a b) w)
          rw [CRing.mul_comm (CRing.mul b (CRing.mul w bt)) a, ← CRing.mul_assoc a b,
              CRing.mul_comm w bt, ← CRing.mul_assoc (CRing.mul a b) bt w,
              CRing.mul_comm (CRing.mul a b) bt, CRing.mul_assoc bt]
        rw [h1, rsum_comm]
        change rsum (fun z : Fin (m * p) => rsum (fun t : Fin r =>
            CRing.mul (Bt z) (CRing.mul (CRing.mul (rdot (S.u t) eA) (rdot (S.v t) A)) (S.w t z)))) =
          rsum (fun z : Fin (m * p) => CRing.mul (Bt z) (matMul m n p eA A z))
        apply rsum_congr; intro z
        rw [← rsum_mul_left, S.valid eA A z]
      rw [hlhs]
      -- Now evaluate rdot Bt (matMul m n p eA A) = sum_k A(ci, k) * B(k, cj)!
      have hdot_prod : rdot Bt (matMul m n p eA A) =
          rsum (fun i : Fin m => rsum (fun k : Fin p =>
            CRing.mul (Bt (pairIdx i k)) (matMul m n p eA A (pairIdx i k)))) := by
        rw [rsum_prod]; simp only [hp, dite_true]; unfold rdot
        apply rsum_congr; intro z
        have hz_eq : z = pairIdx (⟨z.val / p, div_lt_of_lt_mul_right z.isLt⟩ : Fin m)
                                 (⟨z.val % p, Nat.mod_lt _ hp⟩ : Fin p) := by
          ext; change z.val = z.val / p * p + z.val % p
          rw [Nat.mul_comm (z.val / p) p, Nat.div_add_mod]
        conv => lhs; rw [hz_eq]
      rw [hdot_prod, rsum_single cj]
      · apply rsum_congr; intro k
        rw [matMul_at, rsum_single ci]
        · simp only [eA, ite_true, CRing.one_mul, Bt]
          have hkp : pairIdx (⟨(pairIdx cj k).val % p, Nat.mod_lt _ hp⟩ : Fin p)
                             (⟨(pairIdx cj k).val / p, div_lt_of_lt_mul_right (pairIdx cj k).isLt⟩ : Fin m) =
                     pairIdx k cj := by
            congr 1 <;> (ext; simp only [pairIdx_div, pairIdx_mod])
          rw [hkp, CRing.mul_comm]
        · intro l hl
          have hne : pairIdx cj l ≠ pairIdx cj ci := fun h => hl (by
            have := congrArg (fun z : Fin (m * n) => z.val % n) h
            rw [pairIdx_mod, pairIdx_mod] at this; exact Fin.ext this)
          simp only [eA, hne, ite_false, rzero_mul]
      · intro i hi
        conv => rhs; rw [← rsum_zero p]
        apply rsum_congr; intro k
        rw [matMul_at]
        have hz : rsum (fun l : Fin n => CRing.mul (eA (pairIdx i l)) (A (pairIdx l k))) = CRing.zero := by
          conv => rhs; rw [← rsum_zero n]
          apply rsum_congr; intro l
          have hne : pairIdx i l ≠ pairIdx cj ci := fun h => hi (by
            have := congrArg (fun z : Fin (m * n) => z.val / n) h
            rw [pairIdx_div, pairIdx_div] at this; exact Fin.ext this)
          simp only [eA, hne, ite_false, rzero_mul]
        rw [hz, rmul_zero]
    · have hcases : m = 0 ∨ n = 0 ∨ p = 0 := by omega
      rcases hcases with h | h | h
      · subst h; simp only [Nat.mul_zero] at c; exact Fin.elim0 c
      · subst h; simp only [Nat.zero_mul] at c; exact Fin.elim0 c
      · subst h; simp only [Nat.mul_zero, Nat.zero_mul] at A B ⊢
        unfold matMul rdot
        simp only [rsum, rzero_mul, rsum_zero]
        by_cases hm : 0 < m
        · simp only [hm, dite_true]
        · simp only [hm, dite_false]

/-- Cast dimensions of an `MScheme` along propositional equalities (zero axioms). -/
def MScheme.cast {m1 n1 p1 r1 m2 n2 p2 r2 : Nat}
    (hm : m1 = m2) (hn : n1 = n2) (hp : p1 = p2) (hr : r1 = r2)
    (S : MScheme R m1 n1 p1 r1) : MScheme R m2 n2 p2 r2 := by
  subst hm; subst hn; subst hp; subst hr; exact S

/-- STRASSEN'S RECTANGULAR-TO-SQUARE SYMMETRIZATION THEOREM OVER EVERY COMMUTATIVE RING `R`:
    Any rectangular `<m, n, p> : r` scheme yields a SQUARE `<m*n*p, m*n*p, m*n*p> : r^3` scheme! -/
def symmetrization_cube {m n p r : Nat} (S : MScheme R m n p r) :
    MScheme R (m * n * p) (m * n * p) (m * n * p) (r ^ 3) :=
  let S1 := cyclic_duality S               -- <n, p, m> : r
  let S2 := cyclic_duality S1              -- <p, m, n> : r
  let S01 := kron_submult S S1             -- <m*n, n*p, p*m> : r*r
  let S012 := kron_submult S01 S2          -- <(m*n)*p, (n*p)*m, (p*m)*n> : (r*r)*r
  S012.cast
    rfl
    (by rw [Nat.mul_comm (n * p) m, ← Nat.mul_assoc])
    (by rw [Nat.mul_comm p m, Nat.mul_assoc, Nat.mul_comm p n, ← Nat.mul_assoc])
    (by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one])

/-! ## Section 5: Universal Power-Tower Constructions & Exact 4-Tier Exponent Hierarchy -/

/-- Universal square power tower: `<N, N, N> : r` yields `<N^k, N^k, N^k> : r^k` for ALL `k : Nat`! -/
def base_1x1_cring : MScheme R 1 1 1 1 where
  u := fun _ _ => CRing.one
  v := fun _ _ => CRing.one
  w := fun _ _ => CRing.one
  valid := fun A B c => by
    have hc : c = ⟨0, by omega⟩ := Fin.ext (by have := c.isLt; omega)
    subst hc
    simp only [matMul, rsum, rdot, pairIdx, Nat.zero_lt_succ, dite_true,
      Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd,
      CRing.one_mul, rmul_one, radd_zero]

def square_power_tower {N r : Nat} (S : MScheme R N N N r) :
    forall (k : Nat), MScheme R (N ^ k) (N ^ k) (N ^ k) (r ^ k)
  | 0 => base_1x1_cring
  | k + 1 =>
    (kron_submult (square_power_tower S k) S).cast
      (Nat.pow_succ N k).symm (Nat.pow_succ N k).symm (Nat.pow_succ N k).symm (Nat.pow_succ r k).symm

/-- Universal rectangular symmetrized power tower:
    `<m, n, p> : r` yields `<(m*n*p)^k, (m*n*p)^k, (m*n*p)^k> : r^(3*k)` for ALL `k : Nat`! -/
def rect_symmetrized_power_tower {m n p r : Nat} (S : MScheme R m n p r) (k : Nat) :
    MScheme R ((m * n * p) ^ k) ((m * n * p) ^ k) ((m * n * p) ^ k) (r ^ (3 * k)) :=
  (square_power_tower (symmetrization_cube S) k).cast rfl rfl rfl (Nat.pow_mul r 3 k).symm

/-- Strassen's Universal Power Tower: `<2^k, 2^k, 2^k> : 7^k` for ALL `k` over EVERY `CRing R`! -/
def strassen_power_tower (k : Nat) : MScheme R (2 ^ k) (2 ^ k) (2 ^ k) (7 ^ k) :=
  square_power_tower strassen_2x2_cring k

/-- Laderman's Universal Power Tower: `<3^k, 3^k, 3^k> : 23^k` for ALL `k` over EVERY `CRing R`! -/
def laderman_power_tower (k : Nat) : MScheme R (3 ^ k) (3 ^ k) (3 ^ k) (23 ^ k) :=
  square_power_tower laderman_3x3_cring k

/-- Symmetrized `<2,2,3>:11` Power Tower: `<12^k, 12^k, 12^k> : 1331^k` for ALL `k` over EVERY `CRing R`! -/
def sym223_power_tower (k : Nat) : MScheme R (12 ^ k) (12 ^ k) (12 ^ k) (1331 ^ k) :=
  square_power_tower (symmetrization_cube (R := R) rect_223_cring) k

/-- Exact Zero-Float 4-Tier Discrete Asymptotic Matrix-Multiplication Exponent Hierarchy
    (`Strassen < Laderman < Sym(<2,2,3>:11) < Naive Cubic`) over EVERY commutative ring `R`! -/
theorem exponent_hierarchy_strict :
    -- Tier 1 vs Tier 2: Strassen <256,256,256>:7^8 strictly beats Laderman <243,243,243>:23^5
    (Nonempty (MScheme R (2 ^ 8) (2 ^ 8) (2 ^ 8) (7 ^ 8)) ∧
     Nonempty (MScheme R (3 ^ 5) (3 ^ 5) (3 ^ 5) (23 ^ 5)) ∧
     3 ^ 5 < 2 ^ 8 ∧ 7 ^ 8 < 23 ^ 5) ∧
    -- Tier 2 vs Tier 3: Laderman <3^16,3^16,3^16>:23^16 strictly beats Sym(<2,2,3>:11) <12^7,12^7,12^7>:1331^7
    (Nonempty (MScheme R (3 ^ 16) (3 ^ 16) (3 ^ 16) (23 ^ 16)) ∧
     Nonempty (MScheme R (12 ^ 7) (12 ^ 7) (12 ^ 7) (1331 ^ 7)) ∧
     12 ^ 7 < 3 ^ 16 ∧ 23 ^ 16 < 1331 ^ 7) ∧
    -- Tier 3 vs Tier 4: Sym(<2,2,3>:11) strictly beats Naive Cubic for ALL k >= 1
    (forall k : Nat, 1 ≤ k -> 1331 ^ k < (12 ^ k) ^ 3) := by
  refine ⟨⟨⟨strassen_power_tower 8⟩, ⟨laderman_power_tower 5⟩, by decide, by decide⟩,
          ⟨⟨laderman_power_tower 16⟩, ⟨sym223_power_tower 7⟩, by decide, by decide⟩, ?_⟩
  intro k hk
  have h12 : (12 ^ k) ^ 3 = 1728 ^ k := by
    rw [← Nat.pow_mul, Nat.mul_comm k 3, Nat.pow_mul]
  rw [h12]
  cases k with
  | zero => omega
  | succ k' =>
    clear hk h12
    induction k' with
    | zero => decide
    | succ m ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have hpos : 0 < 1728 ^ (m + 1) := Nat.pow_pos (by omega)
      have h1 : 1331 ^ (m + 1) * 1331 < 1728 ^ (m + 1) * 1331 := Nat.mul_lt_mul_of_pos_right ih (by omega)
      have h2 : 1728 ^ (m + 1) * 1331 < 1728 ^ (m + 1) * 1728 := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      exact Nat.lt_trans h1 h2

/-! ## Section 6: Five Literal Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: Dropping term `m7` (`t = 6`) from Strassen's `<2,2,2>:7` breaks the
    `(x=1, y=2, c=0)` integer tensor identity (`0 ≠ 1`), so it cannot represent `matMul 2 2 2`
    over ANY nontrivial commutative ring `R` (`CRing.zero ≠ CRing.one`). -/
theorem neg_ctrl_strassen_drop_m7_fails (h01 : (CRing.zero : R) ≠ CRing.one) :
    ¬ (forall (A B : Fin 4 -> R) (c : Fin 4),
        rsum (fun t : Fin 6 =>
          CRing.mul (CRing.mul (rdot (fun x => intCast (strassenU t.castSucc x)) A)
                               (rdot (fun y => intCast (strassenV t.castSucc y)) B))
                    (intCast (strassenW t.castSucc c))) = matMul 2 2 2 A B c) := by
  intro h
  -- Evaluate at A = E_{01} (index 1), B = E_{10} (index 2), c = (0, 0) (index 0):
  let A0 : Fin 4 -> R := fun x => if x.val = 1 then CRing.one else CRing.zero
  let B0 : Fin 4 -> R := fun y => if y.val = 2 then CRing.one else CRing.zero
  have hval := h A0 B0 ⟨0, by omega⟩
  simp only [matMul, rsum, rdot, pairIdx, strassenU, strassenV, strassenW,
    Fin.castSucc_mk, Fin.succ_mk, Nat.zero_lt_succ, dite_true,
    Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff,
    intCast_zero, intCast_one, intCast_neg_one, A0, B0,
    ite_true, ite_false, rmul_one, rzero_mul, rmul_zero,
    CRing.zero_add, radd_zero] at hval
  exact h01 hval

/-- Negative Control 2: Dropping term `m23` (`t = 22`) from Laderman's `<3,3,3>:23` fails at
    `A = E_{22}, B = E_{22}, c = (2, 2)` in ANY nontrivial commutative ring `R` (`0 ≠ 1`). -/
theorem neg_ctrl_laderman_drop_m23_fails (h01 : (CRing.zero : R) ≠ CRing.one) :
    ¬ (forall (A B : Fin 9 -> R) (c : Fin 9),
        rsum (fun t : Fin 22 =>
          CRing.mul (CRing.mul (rdot (fun x => intCast (ladermanU t.castSucc x)) A)
                               (rdot (fun y => intCast (ladermanV t.castSucc y)) B))
                    (intCast (ladermanW t.castSucc c))) = matMul 3 3 3 A B c) := by
  intro h
  let A0 : Fin 9 -> R := fun x => if x.val = 8 then CRing.one else CRing.zero
  let B0 : Fin 9 -> R := fun y => if y.val = 8 then CRing.one else CRing.zero
  have hval := h A0 B0 ⟨8, by omega⟩
  -- For t in 0..21: ladermanU t 8 * ladermanV t 8 * ladermanW t 8 = 0 for every t < 22!
  have hzero : rsum (fun t : Fin 22 =>
      CRing.mul (CRing.mul (rdot (fun x => intCast (ladermanU t.castSucc x)) A0)
                           (rdot (fun y => intCast (ladermanV t.castSucc y)) B0))
                (intCast (ladermanW t.castSucc ⟨8, by omega⟩))) = CRing.zero := by
    rw [← rsum_zero 22]; apply rsum_congr; intro t
    have hdA : rdot (fun x => intCast (ladermanU t.castSucc x)) A0 = intCast (ladermanU t.castSucc ⟨8, by omega⟩) := by
      unfold rdot; rw [rsum_single ⟨8, by omega⟩]
      · simp only [A0, ite_true, rmul_one]
      · intro x hx; have hne : x.val ≠ 8 := fun heq => hx (Fin.ext heq); simp only [A0, hne, ite_false, rmul_zero]
    have hdB : rdot (fun y => intCast (ladermanV t.castSucc y)) B0 = intCast (ladermanV t.castSucc ⟨8, by omega⟩) := by
      unfold rdot; rw [rsum_single ⟨8, by omega⟩]
      · simp only [B0, ite_true, rmul_one]
      · intro y hy; have hne : y.val ≠ 8 := fun heq => hy (Fin.ext heq); simp only [B0, hne, ite_false, rmul_zero]
    rw [hdA, hdB, ← intCast_mul, ← intCast_mul]
    have hZ0 : forall t' : Fin 22,
        ladermanU t'.castSucc ⟨8, by omega⟩ * ladermanV t'.castSucc ⟨8, by omega⟩ *
        ladermanW t'.castSucc ⟨8, by omega⟩ = 0 := by decide
    rw [hZ0 t, intCast_zero]
  have hrhs : matMul 3 3 3 A0 B0 ⟨8, by omega⟩ = CRing.one := by
    have h8 : (⟨8, by omega⟩ : Fin 9) = pairIdx (a := 3) (b := 3) ⟨2, by omega⟩ ⟨2, by omega⟩ := rfl
    rw [h8, matMul_at, rsum_single ⟨2, by omega⟩]
    · simp only [pairIdx, A0, B0, Nat.reduceMul, Nat.reduceAdd, ite_true, CRing.one_mul]
    · intro k hk
      have hne : (pairIdx (⟨2, by omega⟩ : Fin 3) k).val ≠ 8 := by
        change 2 * 3 + k.val ≠ 8; have : k.val ≠ 2 := fun h => hk (Fin.ext h); omega
      simp only [A0, hne, ite_false, rzero_mul]
  rw [hzero, hrhs] at hval
  exact h01 hval

/-- Negative Control 3: Laderman's `<243,243,243>:23^5` cannot beat Strassen's `<256,256,256>:7^8` (ZERO AXIOMS). -/
theorem neg_ctrl_laderman_cannot_beat_strassen_256 : ¬ (23 ^ 5 ≤ 7 ^ 8) := by decide

/-- Negative Control 4: Symmetrized `<2,2,3>:11` cannot beat Laderman at `<12^7>` vs `<3^16>` (ZERO AXIOMS). -/
theorem neg_ctrl_sym223_cannot_beat_laderman : ¬ (1331 ^ 7 ≤ 23 ^ 16) := by decide

/-- Negative Control 5: Naive cubic `(2^k)^3` can never match or beat Strassen `7^k` for any `k >= 1` (ZERO AXIOMS). -/
theorem neg_ctrl_naive_cannot_beat_strassen_all_k :
    forall k : Nat, 1 ≤ k -> ¬ ((2 ^ k) ^ 3 ≤ 7 ^ k) := by
  intro k hk hle
  have h8 : (2 ^ k) ^ 3 = 8 ^ k := by rw [← Nat.pow_mul, Nat.mul_comm k 3, Nat.pow_mul]
  rw [h8] at hle
  have hlt : 7 ^ k < 8 ^ k := by
    cases k with
    | zero => omega
    | succ m =>
      clear hk hle h8
      induction m with
      | zero => decide
      | succ m ih =>
        rw [Nat.pow_succ, Nat.pow_succ]
        have hpos : 0 < 8 ^ (m + 1) := Nat.pow_pos (by omega)
        exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ih (by omega))
                           (Nat.mul_lt_mul_of_pos_left (by omega) hpos)
  exact Nat.not_le_of_gt hlt hle

end RingBasics

#print axioms intScheme_lifts_to_any_CRing
#print axioms strassen_2x2_cring
#print axioms laderman_3x3_cring
#print axioms rect_223_cring
#print axioms kron_submult
#print axioms cyclic_duality
#print axioms symmetrization_cube
#print axioms square_power_tower
#print axioms rect_symmetrized_power_tower
#print axioms strassen_power_tower
#print axioms laderman_power_tower
#print axioms sym223_power_tower
#print axioms exponent_hierarchy_strict
#print axioms neg_ctrl_strassen_drop_m7_fails
#print axioms neg_ctrl_laderman_drop_m23_fails
#print axioms neg_ctrl_laderman_cannot_beat_strassen_256
#print axioms neg_ctrl_sym223_cannot_beat_laderman
#print axioms neg_ctrl_naive_cannot_beat_strassen_all_k

end StrassenAsymptoticExponentW24

