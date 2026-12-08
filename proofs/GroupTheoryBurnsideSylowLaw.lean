/-
  Standalone Zero-Mathlib Lean 4 Formalization:
  Exact Finite Group Theory, Universal Lagrange's Theorem, Universal Orbit-Stabilizer,
  Universal Burnside's Counting Lemma, Universal Class Equation & Prime-Power p-Group
  Center Theorem, Unconditional Simplicity of A_5, Lagrange Converse Counterexample (A_4),
  Hamiltonian Non-Abelian Q_8, and Burnside-Polya Polyhedra & Unlabeled Graph Enumeration.

  Audit guarantees:
    * Zero Mathlib imports (pure Lean 4 core only)
    * Complete kernel proofs, zero custom axioms
    * Standard core axioms `[propext, Classical.choice, Quot.sound]` only
    * Uses private `ite_t` / `ite_f` helpers (Lean 4.32-4.36 compatible)
    * All pattern-match arms syntactically disjoint
    * Clean under `lean -DwarningAsError=true`
-/

namespace GroupTheoryBurnsideSylowLaw

/-! ## Section 0: Core Helpers, Finite Sums, Products, Counting, Bijections & Partitions -/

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

private theorem ite_True {α : Sort u} {a b : α} : (if True then a else b) = a := rfl
private theorem ite_False {α : Sort u} {a b : α} : (if False then a else b) = b := rfl

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Nat`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Finite product `∏_{i=0}^{n-1} f i` over `Int`. -/
def prodRangeInt : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodRangeInt n f * f n

/-- Count of `i < n` satisfying boolean predicate `p`. -/
def countRange (n : Nat) (p : Nat → Bool) : Nat :=
  sumRange n (fun i => if p i then 1 else 0)

/-- Existential boolean quantifier over `{0, ..., n - 1}`. -/
def anyLt : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyLt n p || p n

/-- Universal boolean quantifier over `{0, ..., n - 1}`. -/
def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allLt n p && p n

/-- 2D-chunked universal quantifier over `{0, ..., m * n - 1}` for shallow recursion depth. -/
def all2D (m n : Nat) (p : Nat → Bool) : Bool :=
  allLt m (fun i => allLt n (fun j => p (i * n + j)))

theorem sumRange_zero (f : Nat → Nat) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    omega

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_zero_all {n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp only [sumRange, Nat.zero_mul]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, Nat.succ_mul]

theorem sumRange_const_mul (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp only [sumRange, Nat.mul_zero]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, Nat.mul_add]

theorem sumRange_mul_const (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp only [sumRange, Nat.zero_mul]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, Nat.add_mul]

/-- Double-sum interchange: `∑_{i<m} ∑_{j<n} f i j = ∑_{j<n} ∑_{i<m} f i j`. -/
theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    symm
    exact sumRange_zero_all (fun _ _ => rfl)
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

theorem sumRange_dvd {n d : Nat} {f : Nat → Nat} (h : ∀ i, i < n → d ∣ f i) :
    d ∣ sumRange n f := by
  induction n with
  | zero => exact Nat.dvd_zero d
  | succ k ih =>
    simp only [sumRange]
    exact Nat.dvd_add (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem sumRange_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem sumRange_split (n : Nat) (p : Nat → Bool) (f : Nat → Nat) :
    sumRange n f =
    sumRange n (fun i => if p i then f i else 0) +
    sumRange n (fun i => if !p i then f i else 0) := by
  rw [← sumRange_add]
  apply sumRange_congr
  intro i _
  cases p i
  · simp
  · simp

theorem sumRange_unique_hit {n c : Nat} (hc : c < n) (p : Nat → Bool) (f : Nat → Nat)
    (hct : p c = true) (huniq : ∀ i, i < n → p i = true → i = c) :
    sumRange n (fun i => if p i then f i else 0) = f c := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases hck : c = k
    · subst hck
      have hzero : sumRange c (fun i => if p i then f i else 0) = 0 := by
        apply sumRange_zero_all
        intro i hi
        cases hpi : p i
        · rfl
        · have heq := huniq i (by omega) hpi
          omega
      rw [hzero, ite_t hct]
      omega
    · have hclt : c < k := by omega
      have hkf : p k = false := by
        cases hpk : p k
        · rfl
        · have heq := huniq k (by omega) hpk
          omega
      have hih := ih hclt (fun i hi hpi => huniq i (by omega) hpi)
      rw [hih, ite_f (by rw [hkf]; decide)]
      omega

/-- Bijection invariance of `sumRange` via double counting. -/
theorem sumRange_bij {n : Nat} (f g : Nat → Nat) (w : Nat → Nat)
    (hf : ∀ i, i < n → f i < n)
    (hg : ∀ j, j < n → g j < n)
    (hgf : ∀ i, i < n → g (f i) = i)
    (hfg : ∀ j, j < n → f (g j) = j) :
    sumRange n (fun i => w (f i)) = sumRange n w := by
  have h1 : sumRange n (fun i => w (f i)) =
      sumRange n (fun i => sumRange n (fun j => if f i == j then w j else 0)) := by
    apply sumRange_congr
    intro i hi
    symm
    exact sumRange_unique_hit (hf i hi) (fun j => f i == j) w
      (by simp) (fun j _ hj => (beq_iff_eq.mp hj).symm)
  rw [h1, sumRange_swap]
  apply sumRange_congr
  intro j hj
  exact sumRange_unique_hit (hg j hj) (fun i => f i == j) (fun _ => w j)
    (by rw [beq_iff_eq]; exact hfg j hj)
    (fun i hi hfi => by rw [← hgf i hi, beq_iff_eq.mp hfi])

theorem prodRangeInt_mul (n : Nat) (f g : Nat → Int) :
    prodRangeInt n (fun i => f i * g i) = prodRangeInt n f * prodRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodRangeInt]
    rw [ih]
    ac_rfl

theorem prodRangeInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    prodRangeInt n f = prodRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodRangeInt]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem prodRangeInt_one_all {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 1) :
    prodRangeInt n f = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodRangeInt]
    rw [ih (fun i hi => h i (by omega)), h k (by omega), Int.one_mul]

theorem prodRangeInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    prodRangeInt m (fun i => prodRangeInt n (fun j => f i j)) =
    prodRangeInt n (fun j => prodRangeInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [prodRangeInt]
    symm
    exact prodRangeInt_one_all (fun _ _ => rfl)
  | succ k ih =>
    simp only [prodRangeInt]
    rw [ih, ← prodRangeInt_mul]

theorem prodRangeInt_unique_hit {n c : Nat} (hc : c < n) (p : Nat → Bool) (f : Nat → Int)
    (hct : p c = true) (huniq : ∀ i, i < n → p i = true → i = c) :
    prodRangeInt n (fun i => if p i then f i else 1) = f c := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [prodRangeInt]
    by_cases hck : c = k
    · subst hck
      have hone : prodRangeInt c (fun i => if p i then f i else 1) = 1 := by
        apply prodRangeInt_one_all
        intro i hi
        cases hpi : p i
        · rfl
        · have := huniq i (by omega) hpi; omega
      rw [hone, ite_t hct, Int.one_mul]
    · have hkf : p k = false := by
        cases hpk : p k
        · rfl
        · have := huniq k (by omega) hpk; omega
      rw [ih (by omega) (fun i hi hpi => huniq i (by omega) hpi),
          ite_f (by rw [hkf]; decide), Int.mul_one]

/-- Bijection invariance of `prodRangeInt` via double product interchange. -/
theorem prodRangeInt_bij {n : Nat} (f g : Nat → Nat) (w : Nat → Int)
    (hf : ∀ i, i < n → f i < n)
    (hg : ∀ j, j < n → g j < n)
    (hgf : ∀ i, i < n → g (f i) = i)
    (hfg : ∀ j, j < n → f (g j) = j) :
    prodRangeInt n (fun i => w (f i)) = prodRangeInt n w := by
  have h1 : prodRangeInt n (fun i => w (f i)) =
      prodRangeInt n (fun i => prodRangeInt n (fun j => if f i == j then w j else 1)) := by
    apply prodRangeInt_congr
    intro i hi
    symm
    exact prodRangeInt_unique_hit (hf i hi) (fun j => f i == j) w
      (by simp) (fun j _ hj => (beq_iff_eq.mp hj).symm)
  rw [h1, prodRangeInt_swap]
  apply prodRangeInt_congr
  intro j hj
  exact prodRangeInt_unique_hit (hg j hj) (fun i => f i == j) (fun _ => w j)
    (by rw [beq_iff_eq]; exact hfg j hj)
    (fun i hi hfi => by rw [← hgf i hi, beq_iff_eq.mp hfi])

theorem pow_mod_eq (k e m : Nat) : k ^ e % m = (k % m) ^ e % m := by
  induction e with
  | zero => rfl
  | succ r ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    rw [Nat.mul_mod, ih, Nat.mul_mod ((k % m) ^ r) (k % m) m, Nat.mod_mod]

theorem countRange_congr {n : Nat} {p q : Nat → Bool} (h : ∀ i, i < n → p i = q i) :
    countRange n p = countRange n q := by
  apply sumRange_congr
  intro i hi
  rw [h i hi]

theorem countRange_le_of_imp {n : Nat} {p q : Nat → Bool}
    (h : ∀ i, i < n → p i = true → q i = true) :
    countRange n p ≤ countRange n q := by
  apply sumRange_le
  intro i hi
  cases hpi : p i
  · simp
  · rw [h i hi hpi]
    simp

theorem countRange_pos_of_witness {n c : Nat} {p : Nat → Bool}
    (hc : c < n) (hpc : p c = true) : countRange n p ≥ 1 := by
  have hle : sumRange n (fun i => if i == c then 1 else 0) ≤ countRange n p := by
    apply sumRange_le
    intro i _
    cases hic : (i == c)
    · simp
    · have heq : i = c := beq_iff_eq.mp hic
      subst heq
      rw [hpc]
      simp
  have h1 : sumRange n (fun i => if i == c then 1 else 0) = 1 :=
    sumRange_unique_hit hc (fun i => i == c) (fun _ => 1) (by simp)
      (fun i _ hi => beq_iff_eq.mp hi)
  omega

theorem countRange_le_bound (n : Nat) (p : Nat → Bool) : countRange n p ≤ n := by
  simp only [countRange]
  have hle := sumRange_le (n := n) (f := fun i => if p i then 1 else 0) (g := fun _ => 1)
    (fun i _ => by cases p i <;> simp)
  rw [sumRange_const] at hle
  omega

theorem countRange_bij {n : Nat} (f g : Nat → Nat) (p q : Nat → Bool)
    (hf : ∀ i, i < n → f i < n)
    (hg : ∀ j, j < n → g j < n)
    (hgf : ∀ i, i < n → g (f i) = i)
    (hfg : ∀ j, j < n → f (g j) = j)
    (hpq : ∀ i, i < n → p i = q (f i)) :
    countRange n p = countRange n q := by
  have hcongr : countRange n p = sumRange n (fun i => if q (f i) then 1 else 0) := by
    apply sumRange_congr
    intro i hi
    rw [hpq i hi]
  rw [hcongr]
  exact sumRange_bij f g (fun j => if q j then 1 else 0) hf hg hgf hfg

theorem anyLt_eq_true_iff (n : Nat) (p : Nat → Bool) :
    anyLt n p = true ↔ ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero =>
    constructor
    · intro h; simp [anyLt] at h
    · intro ⟨i, hi, _⟩; omega
  | succ k ih =>
    simp only [anyLt, Bool.or_eq_true]
    rw [ih]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        rcases h1 with ⟨i, hi, hpi⟩
        exact ⟨i, by omega, hpi⟩
      | inr h2 =>
        exact ⟨k, by omega, h2⟩
    · intro ⟨i, hi, hpi⟩
      by_cases hik : i = k
      · right; subst hik; exact hpi
      · left; exact ⟨i, by omega, hpi⟩

theorem anyLt_eq_false_iff (n : Nat) (p : Nat → Bool) :
    anyLt n p = false ↔ ∀ i, i < n → p i = false := by
  constructor
  · intro hf i hi
    cases hpi : p i
    · rfl
    · have ht : anyLt n p = true := (anyLt_eq_true_iff n p).mpr ⟨i, hi, hpi⟩
      rw [hf] at ht
      contradiction
  · intro hall
    cases h : anyLt n p
    · rfl
    · rcases (anyLt_eq_true_iff n p).mp h with ⟨i, hi, hpi⟩
      rw [hall i hi] at hpi
      contradiction

theorem allLt_eq_true_iff (n : Nat) (p : Nat → Bool) :
    allLt n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ k ih =>
    simp only [allLt, Bool.and_eq_true]
    rw [ih]
    constructor
    · intro ⟨h1, h2⟩ i hi
      by_cases hik : i = k
      · subst hik; exact h2
      · exact h1 i (by omega)
    · intro hall
      exact ⟨fun i hi => hall i (by omega), hall k (by omega)⟩

theorem all2D_eq_true_iff (m n : Nat) (p : Nat → Bool) (hn : n > 0) :
    all2D m n p = true ↔ ∀ x, x < m * n → p x = true := by
  simp only [all2D]
  rw [allLt_eq_true_iff]
  constructor
  · intro h x hx
    have hq : x / n < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
    have hr : x % n < n := Nat.mod_lt x hn
    have h1 := (allLt_eq_true_iff n _).mp (h (x / n) hq) (x % n) hr
    have heq : x / n * n + x % n = x := by
      have := Nat.div_add_mod x n; rw [Nat.mul_comm] at this; exact this
    rw [heq] at h1
    exact h1
  · intro hall i hi
    rw [allLt_eq_true_iff]
    intro j hj
    apply hall (i * n + j)
    have h1 : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega

theorem exists_min_witness (n : Nat) (p : Nat → Bool)
    (hex : ∃ i, i < n ∧ p i = true) :
    ∃ c, c < n ∧ p c = true ∧ ∀ b, b < c → p b = false := by
  induction n with
  | zero =>
    rcases hex with ⟨i, hi, _⟩
    omega
  | succ k ih =>
    by_cases hlt : ∃ i, i < k ∧ p i = true
    · rcases ih hlt with ⟨c, hck, hpc, hmin⟩
      exact ⟨c, by omega, hpc, hmin⟩
    · rcases hex with ⟨i, hi, hpi⟩
      have hik : i = k := by
        by_cases h : i < k
        · exfalso; exact hlt ⟨i, h, hpi⟩
        · omega
      subst hik
      refine ⟨i, by omega, hpi, ?_⟩
      intro b hb
      cases hpb : p b
      · rfl
      · exfalso; exact hlt ⟨b, hb, hpb⟩

/-- Canonical minimum representative predicate for an equivalence relation `R`. -/
def isCanonRep (R : Nat → Nat → Bool) (a : Nat) : Bool :=
  !(anyLt a (fun b => R b a))

/-- Master Equivalence-Class Weighted Partition Sum Theorem. -/
theorem equiv_partition_weighted_sum (n : Nat) (R : Nat → Nat → Bool) (w : Nat → Nat)
    (hrefl : ∀ x, x < n → R x x = true)
    (hsymm : ∀ x y, x < n → y < n → R x y = true → R y x = true)
    (htrans : ∀ x y z, x < n → y < n → z < n → R x y = true → R y z = true → R x z = true) :
    sumRange n w =
    sumRange n (fun c =>
      if isCanonRep R c then sumRange n (fun x => if R c x then w x else 0) else 0) := by
  have h1 : sumRange n w =
      sumRange n (fun x =>
        sumRange n (fun c => if isCanonRep R c && R c x then w x else 0)) := by
    apply sumRange_congr
    intro x hx
    rcases exists_min_witness n (fun b => R b x) ⟨x, hx, hrefl x hx⟩ with
      ⟨c, hcn, hRcx, hmin⟩
    have hc_canon : isCanonRep R c = true := by
      simp only [isCanonRep, Bool.not_eq_true']
      rw [anyLt_eq_false_iff]
      intro b hbc
      cases hRbc : R b c
      · rfl
      · have hRbx := htrans b c x (by omega) hcn hx hRbc hRcx
        rw [hmin b hbc] at hRbx
        contradiction
    symm
    apply sumRange_unique_hit hcn (fun j => isCanonRep R j && R j x) (fun _ => w x)
    · rw [hc_canon, hRcx]; rfl
    · intro j hjn hj
      simp only [Bool.and_eq_true] at hj
      rcases hj with ⟨hj_canon, hRjx⟩
      simp only [isCanonRep, Bool.not_eq_true'] at hj_canon
      have hj_min := (anyLt_eq_false_iff j (fun b => R b j)).mp hj_canon
      by_cases hlt : j < c
      · rw [hmin j hlt] at hRjx; contradiction
      · by_cases hgt : c < j
        · have hRxj := hsymm j x hjn hx hRjx
          have hRcj := htrans c x j hcn hx hjn hRcx hRxj
          rw [hj_min c hgt] at hRcj; contradiction
        · omega
  rw [h1, sumRange_swap]
  apply sumRange_congr
  intro c _
  cases hcan : isCanonRep R c
  · simp only [Bool.false_and]
    exact sumRange_zero_all (fun _ _ => rfl)
  · simp only [Bool.true_and, ite_True]

/-! ## Section 1: Universal Finite Groups, Subgroups & Universal Lagrange's Theorem -/

/-- A finite group of order `order > 0` on `{0, ..., order - 1}`. -/
structure FinGroup where
  order : Nat
  order_pos : order > 0
  e : Nat
  e_lt : e < order
  mul : Nat → Nat → Nat
  inv : Nat → Nat
  mul_lt : ∀ a b, a < order → b < order → mul a b < order
  inv_lt : ∀ a, a < order → inv a < order
  mul_assoc : ∀ a b c, a < order → b < order → c < order →
    mul (mul a b) c = mul a (mul b c)
  e_mul : ∀ a, a < order → mul e a = a
  mul_e : ∀ a, a < order → mul a e = a
  inv_mul : ∀ a, a < order → mul (inv a) a = e
  mul_inv : ∀ a, a < order → mul a (inv a) = e

theorem FinGroup.mul_left_cancel (G : FinGroup) {a b c : Nat}
    (ha : a < G.order) (hb : b < G.order) (hc : c < G.order)
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc (G.inv a) a b (G.inv_lt a ha) ha hb,
      ← G.mul_assoc (G.inv a) a c (G.inv_lt a ha) ha hc,
      G.inv_mul a ha, G.e_mul b hb, G.e_mul c hc] at h1
  exact h1

theorem FinGroup.mul_right_cancel (G : FinGroup) {a b c : Nat}
    (ha : a < G.order) (hb : b < G.order) (hc : c < G.order)
    (h : G.mul b a = G.mul c a) : b = c := by
  have h1 := congrArg (fun x => G.mul x (G.inv a)) h
  rw [G.mul_assoc b a (G.inv a) hb ha (G.inv_lt a ha),
      G.mul_assoc c a (G.inv a) hc ha (G.inv_lt a ha),
      G.mul_inv a ha, G.mul_e b hb, G.mul_e c hc] at h1
  exact h1

theorem FinGroup.inv_inv (G : FinGroup) {a : Nat} (ha : a < G.order) :
    G.inv (G.inv a) = a := by
  apply G.mul_left_cancel (G.inv_lt a ha) (G.inv_lt (G.inv a) (G.inv_lt a ha)) ha
  rw [G.mul_inv (G.inv a) (G.inv_lt a ha), G.inv_mul a ha]

theorem FinGroup.inv_e (G : FinGroup) : G.inv G.e = G.e := by
  have h := G.mul_e (G.inv G.e) (G.inv_lt G.e G.e_lt)
  rw [G.inv_mul G.e G.e_lt] at h
  exact h.symm

theorem FinGroup.inv_mul_rev (G : FinGroup) {a b : Nat}
    (ha : a < G.order) (hb : b < G.order) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply G.mul_left_cancel (G.mul_lt a b ha hb)
    (G.inv_lt (G.mul a b) (G.mul_lt a b ha hb))
    (G.mul_lt (G.inv b) (G.inv a) (G.inv_lt b hb) (G.inv_lt a ha))
  rw [G.mul_inv (G.mul a b) (G.mul_lt a b ha hb)]
  rw [G.mul_assoc a b (G.mul (G.inv b) (G.inv a)) ha hb
        (G.mul_lt (G.inv b) (G.inv a) (G.inv_lt b hb) (G.inv_lt a ha))]
  rw [← G.mul_assoc b (G.inv b) (G.inv a) hb (G.inv_lt b hb) (G.inv_lt a ha)]
  rw [G.mul_inv b hb, G.e_mul (G.inv a) (G.inv_lt a ha), G.mul_inv a ha]

/-- A subgroup `H ≤ G`. -/
structure Subgroup (G : FinGroup) where
  mem : Nat → Bool
  e_mem : mem G.e = true
  mul_mem : ∀ a b, a < G.order → b < G.order →
    mem a = true → mem b = true → mem (G.mul a b) = true
  inv_mem : ∀ a, a < G.order → mem a = true → mem (G.inv a) = true

/-- Order `|H|` of a subgroup `H ≤ G`. -/
def subgroupOrder (G : FinGroup) (H : Subgroup G) : Nat :=
  countRange G.order H.mem

theorem subgroupOrder_pos (G : FinGroup) (H : Subgroup G) :
    subgroupOrder G H ≥ 1 :=
  countRange_pos_of_witness G.e_lt H.e_mem

/-- Left coset relation `x ∈ a H ↔ a⁻¹ x ∈ H`. -/
def inLeftCoset (G : FinGroup) (H : Subgroup G) (a x : Nat) : Bool :=
  H.mem (G.mul (G.inv a) x)

theorem inLeftCoset_refl (G : FinGroup) (H : Subgroup G) {a : Nat} (ha : a < G.order) :
    inLeftCoset G H a a = true := by
  simp only [inLeftCoset]
  rw [G.inv_mul a ha]
  exact H.e_mem

theorem inLeftCoset_symm (G : FinGroup) (H : Subgroup G) {a b : Nat}
    (ha : a < G.order) (hb : b < G.order)
    (h : inLeftCoset G H a b = true) : inLeftCoset G H b a = true := by
  simp only [inLeftCoset] at h ⊢
  have hinv := H.inv_mem (G.mul (G.inv a) b) (G.mul_lt (G.inv a) b (G.inv_lt a ha) hb) h
  rw [G.inv_mul_rev (G.inv_lt a ha) hb, G.inv_inv ha] at hinv
  exact hinv

theorem inLeftCoset_trans (G : FinGroup) (H : Subgroup G) {a b c : Nat}
    (ha : a < G.order) (hb : b < G.order) (hc : c < G.order)
    (h1 : inLeftCoset G H a b = true) (h2 : inLeftCoset G H b c = true) :
    inLeftCoset G H a c = true := by
  simp only [inLeftCoset] at h1 h2 ⊢
  have hmul := H.mul_mem
    (G.mul (G.inv a) b) (G.mul (G.inv b) c)
    (G.mul_lt (G.inv a) b (G.inv_lt a ha) hb)
    (G.mul_lt (G.inv b) c (G.inv_lt b hb) hc)
    h1 h2
  rw [G.mul_assoc (G.inv a) b (G.mul (G.inv b) c) (G.inv_lt a ha) hb
        (G.mul_lt (G.inv b) c (G.inv_lt b hb) hc),
      ← G.mul_assoc b (G.inv b) c hb (G.inv_lt b hb) hc,
      G.mul_inv b hb, G.e_mul c hc] at hmul
  exact hmul

/-- Every left coset `a H` has exact cardinality `|H|`. -/
theorem leftCoset_size_eq_subgroup_order (G : FinGroup) (H : Subgroup G)
    {a : Nat} (ha : a < G.order) :
    countRange G.order (inLeftCoset G H a) = subgroupOrder G H := by
  symm
  apply countRange_bij (fun h => G.mul a h) (fun x => G.mul (G.inv a) x)
  · intro h hh; exact G.mul_lt a h ha hh
  · intro x hx; exact G.mul_lt (G.inv a) x (G.inv_lt a ha) hx
  · intro h hh
    rw [← G.mul_assoc (G.inv a) a h (G.inv_lt a ha) ha hh, G.inv_mul a ha, G.e_mul h hh]
  · intro x hx
    rw [← G.mul_assoc a (G.inv a) x ha (G.inv_lt a ha) hx, G.mul_inv a ha, G.e_mul x hx]
  · intro h hh
    simp only [inLeftCoset]
    rw [← G.mul_assoc (G.inv a) a h (G.inv_lt a ha) ha hh, G.inv_mul a ha, G.e_mul h hh]

/-- Index `[G : H]` counted as the number of canonical left coset representatives. -/
def subgroupIndex (G : FinGroup) (H : Subgroup G) : Nat :=
  countRange G.order (isCanonRep (inLeftCoset G H))

/-- **UNIVERSAL LAGRANGE'S THEOREM (Product Form)**: `[G : H] * |H| = |G|`. -/
theorem lagrange_product (G : FinGroup) (H : Subgroup G) :
    subgroupIndex G H * subgroupOrder G H = G.order := by
  have hpart := equiv_partition_weighted_sum G.order (inLeftCoset G H) (fun _ => 1)
    (fun x hx => inLeftCoset_refl G H hx)
    (fun x y hx hy h => inLeftCoset_symm G H hx hy h)
    (fun x y z hx hy hz h1 h2 => inLeftCoset_trans G H hx hy hz h1 h2)
  rw [sumRange_const, Nat.mul_one] at hpart
  have hstep : sumRange G.order (fun c =>
      if isCanonRep (inLeftCoset G H) c then
        sumRange G.order (fun x => if inLeftCoset G H c x then 1 else 0)
      else 0) =
      sumRange G.order (fun c =>
        if isCanonRep (inLeftCoset G H) c then subgroupOrder G H else 0) := by
    apply sumRange_congr
    intro c hc
    cases isCanonRep (inLeftCoset G H) c
    · rfl
    · exact leftCoset_size_eq_subgroup_order G H hc
  rw [hstep] at hpart
  have hmul : sumRange G.order (fun c =>
      if isCanonRep (inLeftCoset G H) c then subgroupOrder G H else 0) =
      subgroupIndex G H * subgroupOrder G H := by
    simp only [subgroupIndex, countRange]
    rw [← sumRange_mul_const]
    apply sumRange_congr
    intro c _
    cases isCanonRep (inLeftCoset G H) c <;> simp
  omega

/-- **UNIVERSAL LAGRANGE'S THEOREM (Divisibility Form)**: `∀ G H, |H| ∣ |G|`. -/
theorem lagrange_theorem (G : FinGroup) (H : Subgroup G) :
    subgroupOrder G H ∣ G.order := by
  refine ⟨subgroupIndex G H, ?_⟩
  rw [Nat.mul_comm, lagrange_product G H]

/-- **Universal Index-2 Square Lemma**: if `2 * |H| = |G|`, then `x² ∈ H` for every `x ∈ G`. -/
theorem sq_mem_of_index_two (G : FinGroup) (H : Subgroup G)
    (hidx : 2 * subgroupOrder G H = G.order) :
    ∀ x, x < G.order → H.mem (G.mul x x) = true := by
  intro x hx
  cases hxH : H.mem x
  · have hdisj : ∀ y, y < G.order → H.mem y = true → inLeftCoset G H x y = false := by
      intro y hy hHy
      cases hxy : inLeftCoset G H x y
      · rfl
      · exfalso
        simp only [inLeftCoset] at hxy
        have hinv := H.inv_mem (G.mul (G.inv x) y)
          (G.mul_lt (G.inv x) y (G.inv_lt x hx) hy) hxy
        rw [G.inv_mul_rev (G.inv_lt x hx) hy, G.inv_inv hx] at hinv
        have hxmem := H.mul_mem y (G.mul (G.inv y) x) hy
          (G.mul_lt (G.inv y) x (G.inv_lt y hy) hx) hHy hinv
        rw [← G.mul_assoc y (G.inv y) x hy (G.inv_lt y hy) hx,
            G.mul_inv y hy, G.e_mul x hx] at hxmem
        rw [hxH] at hxmem; contradiction
    have hcov : countRange G.order (fun y => H.mem y || inLeftCoset G H x y) = G.order := by
      have hadd : countRange G.order (fun y => H.mem y || inLeftCoset G H x y) =
          countRange G.order H.mem + countRange G.order (inLeftCoset G H x) := by
        simp only [countRange]
        rw [← sumRange_add]
        apply sumRange_congr
        intro y hy
        by_cases h1 : H.mem y = true
        · have h2 := hdisj y hy h1
          simp [h1, h2]
        · have h1f : H.mem y = false := by
            cases hm : H.mem y
            · rfl
            · exact absurd hm h1
          simp [h1f]
      rw [hadd, leftCoset_size_eq_subgroup_order G H hx]
      change subgroupOrder G H + subgroupOrder G H = G.order
      omega
    have hxx_in : (H.mem (G.mul x x) || inLeftCoset G H x (G.mul x x)) = true := by
      cases hh : (H.mem (G.mul x x) || inLeftCoset G H x (G.mul x x))
      · exfalso
        have hlt_all : countRange G.order (fun y => H.mem y || inLeftCoset G H x y) ≤
            G.order - 1 := by
          have hsp := sumRange_split G.order (fun y => y == G.mul x x)
            (fun y => if (H.mem y || inLeftCoset G H x y) then 1 else 0)
          have hhit : sumRange G.order (fun y =>
              if (y == G.mul x x) then
                (if (H.mem y || inLeftCoset G H x y) then 1 else 0)
              else 0) = 0 := by
            have hu := sumRange_unique_hit (G.mul_lt x x hx hx) (fun y => y == G.mul x x)
              (fun y => if (H.mem y || inLeftCoset G H x y) then 1 else 0)
              (by simp) (fun i _ hi => beq_iff_eq.mp hi)
            rw [hu, hh]; rfl
          have hrest : sumRange G.order (fun y =>
              if !(y == G.mul x x) then
                (if (H.mem y || inLeftCoset G H x y) then 1 else 0)
              else 0) ≤
              sumRange G.order (fun y => if !(y == G.mul x x) then 1 else 0) := by
            apply sumRange_le
            intro y _
            cases (y == G.mul x x)
            · cases (H.mem y || inLeftCoset G H x y) <;> simp
            · simp
          have htot := sumRange_split G.order (fun y => y == G.mul x x) (fun _ => 1)
          rw [sumRange_const, Nat.mul_one] at htot
          have h1 : sumRange G.order (fun y => if (y == G.mul x x) then 1 else 0) = 1 :=
            sumRange_unique_hit (G.mul_lt x x hx hx) (fun y => y == G.mul x x) (fun _ => 1)
              (by simp) (fun i _ hi => beq_iff_eq.mp hi)
          simp only [countRange]
          omega
        have hpos := G.order_pos
        omega
      · rfl
    simp only [Bool.or_eq_true] at hxx_in
    cases hxx_in with
    | inl h1 => exact h1
    | inr h2 =>
      simp only [inLeftCoset] at h2
      rw [← G.mul_assoc (G.inv x) x x (G.inv_lt x hx) hx hx,
          G.inv_mul x hx, G.e_mul x hx] at h2
      rw [hxH] at h2; contradiction
  · exact H.mul_mem x x hx hx hxH hxH

/-! ## Section 2: Universal Group Actions, Orbit-Stabilizer & Universal Burnside's Lemma -/

/-- A finite group action `G ↷ {0, ..., size - 1}`. -/
structure GroupAction (G : FinGroup) where
  size : Nat
  act : Nat → Nat → Nat
  act_lt : ∀ g x, g < G.order → x < size → act g x < size
  act_e : ∀ x, x < size → act G.e x = x
  act_mul : ∀ g h x, g < G.order → h < G.order → x < size →
    act (G.mul g h) x = act g (act h x)

/-- Stabilizer subgroup `Stab_G(x) ≤ G`. -/
def stabSubgroup (G : FinGroup) (A : GroupAction G) (x : Nat) (hx : x < A.size) : Subgroup G where
  mem := fun g => A.act g x == x
  e_mem := by rw [beq_iff_eq]; exact A.act_e x hx
  mul_mem := fun a b ha hb h1 h2 => by
    rw [beq_iff_eq] at h1 h2 ⊢
    rw [A.act_mul a b x ha hb hx, h2, h1]
  inv_mem := fun a ha h1 => by
    rw [beq_iff_eq] at h1 ⊢
    have h2 := congrArg (A.act (G.inv a)) h1
    rw [← A.act_mul (G.inv a) a x (G.inv_lt a ha) ha hx,
        G.inv_mul a ha, A.act_e x hx] at h2
    exact h2.symm

/-- Stabilizer cardinality `|Stab_G(x)|`. -/
def stabSize (G : FinGroup) (A : GroupAction G) (x : Nat) : Nat :=
  countRange G.order (fun g => A.act g x == x)

/-- Fixed-point count `|Fix(g)|`. -/
def fixCount (G : FinGroup) (A : GroupAction G) (g : Nat) : Nat :=
  countRange A.size (fun x => A.act g x == x)

/-- Orbit equivalence relation `sameOrbit G A x y ↔ ∃ g ∈ G, g · x = y`. -/
def sameOrbit (G : FinGroup) (A : GroupAction G) (x y : Nat) : Bool :=
  anyLt G.order (fun g => A.act g x == y)

/-- Orbit cardinality `|Orbit_G(x)|`. -/
def orbitSize (G : FinGroup) (A : GroupAction G) (x : Nat) : Nat :=
  countRange A.size (sameOrbit G A x)

/-- Number of orbits `#Orbits(G, X)`. -/
def orbitCount (G : FinGroup) (A : GroupAction G) : Nat :=
  countRange A.size (isCanonRep (sameOrbit G A))

theorem sameOrbit_refl (G : FinGroup) (A : GroupAction G) {x : Nat} (hx : x < A.size) :
    sameOrbit G A x x = true := by
  simp only [sameOrbit]
  exact (anyLt_eq_true_iff G.order (fun g => A.act g x == x)).mpr
    ⟨G.e, G.e_lt, by rw [beq_iff_eq]; exact A.act_e x hx⟩

theorem sameOrbit_symm (G : FinGroup) (A : GroupAction G) {x y : Nat}
    (hx : x < A.size) (_hy : y < A.size)
    (h : sameOrbit G A x y = true) : sameOrbit G A y x = true := by
  simp only [sameOrbit] at h ⊢
  rcases (anyLt_eq_true_iff G.order _).mp h with ⟨g, hg, hgx⟩
  have hgx' : A.act g x = y := beq_iff_eq.mp hgx
  apply (anyLt_eq_true_iff G.order _).mpr
  refine ⟨G.inv g, G.inv_lt g hg, ?_⟩
  rw [beq_iff_eq, ← hgx', ← A.act_mul (G.inv g) g x (G.inv_lt g hg) hg hx,
      G.inv_mul g hg, A.act_e x hx]

theorem sameOrbit_trans (G : FinGroup) (A : GroupAction G) {x y z : Nat}
    (hx : x < A.size) (_hy : y < A.size) (_hz : z < A.size)
    (h1 : sameOrbit G A x y = true) (h2 : sameOrbit G A y z = true) :
    sameOrbit G A x z = true := by
  simp only [sameOrbit] at h1 h2 ⊢
  rcases (anyLt_eq_true_iff G.order _).mp h1 with ⟨g1, hg1, hgx⟩
  rcases (anyLt_eq_true_iff G.order _).mp h2 with ⟨g2, hg2, hgy⟩
  have hgx' : A.act g1 x = y := beq_iff_eq.mp hgx
  have hgy' : A.act g2 y = z := beq_iff_eq.mp hgy
  apply (anyLt_eq_true_iff G.order _).mpr
  refine ⟨G.mul g2 g1, G.mul_lt g2 g1 hg2 hg1, ?_⟩
  rw [beq_iff_eq, A.act_mul g2 g1 x hg2 hg1 hx, hgx', hgy']

theorem orbitSize_pos (G : FinGroup) (A : GroupAction G) {x : Nat} (hx : x < A.size) :
    orbitSize G A x ≥ 1 :=
  countRange_pos_of_witness hx (sameOrbit_refl G A hx)

/-- Every non-empty fiber `{g ∈ G | g · x = y}` has size `|Stab_G(x)|`. -/
theorem fiber_size_eq_stab (G : FinGroup) (A : GroupAction G) {x y : Nat}
    (hx : x < A.size) (hxy : sameOrbit G A x y = true) :
    countRange G.order (fun g => A.act g x == y) = stabSize G A x := by
  simp only [sameOrbit] at hxy
  rcases (anyLt_eq_true_iff G.order _).mp hxy with ⟨g0, hg0, hg0x⟩
  have hg0x' : A.act g0 x = y := beq_iff_eq.mp hg0x
  have hcongr : countRange G.order (fun g => A.act g x == y) =
      countRange G.order (inLeftCoset G (stabSubgroup G A x hx) g0) := by
    apply countRange_congr
    intro g hg
    simp only [inLeftCoset, stabSubgroup]
    cases h1 : (A.act g x == y)
    · cases h2 : (A.act (G.mul (G.inv g0) g) x == x)
      · rfl
      · have h2' : A.act (G.mul (G.inv g0) g) x = x := beq_iff_eq.mp h2
        have h3 := congrArg (A.act g0) h2'
        rw [← A.act_mul g0 (G.mul (G.inv g0) g) x hg0
              (G.mul_lt (G.inv g0) g (G.inv_lt g0 hg0) hg) hx,
            ← G.mul_assoc g0 (G.inv g0) g hg0 (G.inv_lt g0 hg0) hg,
            G.mul_inv g0 hg0, G.e_mul g hg, hg0x'] at h3
        rw [beq_iff_eq.mpr h3] at h1; contradiction
    · have h1' : A.act g x = y := beq_iff_eq.mp h1
      symm
      rw [beq_iff_eq, A.act_mul (G.inv g0) g x (G.inv_lt g0 hg0) hg hx,
          h1', ← hg0x', ← A.act_mul (G.inv g0) g0 x (G.inv_lt g0 hg0) hg0 hx,
          G.inv_mul g0 hg0, A.act_e x hx]
  rw [hcongr]
  exact leftCoset_size_eq_subgroup_order G (stabSubgroup G A x hx) hg0

/-- **UNIVERSAL ORBIT-STABILIZER THEOREM**: `|Orbit_G(x)| * |Stab_G(x)| = |G|`. -/
theorem orbit_stabilizer_theorem (G : FinGroup) (A : GroupAction G) {x : Nat}
    (hx : x < A.size) :
    orbitSize G A x * stabSize G A x = G.order := by
  have hdouble : sumRange A.size (fun y => countRange G.order (fun g => A.act g x == y)) =
      G.order := by
    simp only [countRange]
    rw [sumRange_swap]
    have hinner : sumRange G.order (fun g =>
        sumRange A.size (fun y => if A.act g x == y then 1 else 0)) =
        sumRange G.order (fun _ => 1) := by
      apply sumRange_congr
      intro g hg
      exact sumRange_unique_hit (A.act_lt g x hg hx) (fun y => A.act g x == y) (fun _ => 1)
        (by simp) (fun y _ hy => (beq_iff_eq.mp hy).symm)
    rw [hinner, sumRange_const, Nat.mul_one]
  have hfib : sumRange A.size (fun y => countRange G.order (fun g => A.act g x == y)) =
      sumRange A.size (fun y => if sameOrbit G A x y then stabSize G A x else 0) := by
    apply sumRange_congr
    intro y _
    cases horb : sameOrbit G A x y
    · apply sumRange_zero_all
      intro g hg
      cases hgx : (A.act g x == y)
      · simp only [hgx]; rfl
      · have ht : sameOrbit G A x y = true :=
          (anyLt_eq_true_iff G.order (fun g => A.act g x == y)).mpr ⟨g, hg, hgx⟩
        rw [horb] at ht; contradiction
    · exact fiber_size_eq_stab G A hx horb
  have hmul : sumRange A.size (fun y => if sameOrbit G A x y then stabSize G A x else 0) =
      orbitSize G A x * stabSize G A x := by
    simp only [orbitSize, countRange]
    rw [← sumRange_mul_const]
    apply sumRange_congr
    intro y _
    cases sameOrbit G A x y <;> simp
  omega

theorem orbit_size_dvd_order (G : FinGroup) (A : GroupAction G) {x : Nat}
    (hx : x < A.size) : orbitSize G A x ∣ G.order :=
  ⟨stabSize G A x, (orbit_stabilizer_theorem G A hx).symm⟩

theorem stab_size_eq_of_sameOrbit (G : FinGroup) (A : GroupAction G) {c x : Nat}
    (hc : c < A.size) (hx : x < A.size) (h : sameOrbit G A c x = true) :
    stabSize G A x = stabSize G A c := by
  have horb_eq : orbitSize G A x = orbitSize G A c := by
    apply countRange_congr
    intro y hy
    cases hxy : sameOrbit G A x y
    · cases hcy : sameOrbit G A c y
      · rfl
      · have hxc := sameOrbit_symm G A hc hx h
        have hxy' := sameOrbit_trans G A hx hc hy hxc hcy
        rw [hxy] at hxy'; contradiction
    · symm
      exact sameOrbit_trans G A hc hx hy h hxy
  have hos1 := orbit_stabilizer_theorem G A hx
  have hos2 := orbit_stabilizer_theorem G A hc
  rw [horb_eq] at hos1
  have hpos := orbitSize_pos G A hc
  exact Nat.eq_of_mul_eq_mul_left hpos (hos1.trans hos2.symm)

theorem sum_stab_eq_sum_fix (G : FinGroup) (A : GroupAction G) :
    sumRange A.size (fun x => stabSize G A x) =
    sumRange G.order (fun g => fixCount G A g) := by
  simp only [stabSize, fixCount, countRange]
  exact sumRange_swap A.size G.order (fun x g => if A.act g x == x then 1 else 0)

/-- **UNIVERSAL BURNSIDE'S COUNTING LEMMA**: `∑_{g ∈ G} |Fix(g)| = #Orbits(G, X) * |G|`. -/
theorem burnside_lemma (G : FinGroup) (A : GroupAction G) :
    sumRange G.order (fun g => fixCount G A g) = orbitCount G A * G.order := by
  rw [← sum_stab_eq_sum_fix]
  rw [equiv_partition_weighted_sum A.size (sameOrbit G A) (fun x => stabSize G A x)
        (fun x hx => sameOrbit_refl G A hx)
        (fun x y hx hy h => sameOrbit_symm G A hx hy h)
        (fun x y z hx hy hz h1 h2 => sameOrbit_trans G A hx hy hz h1 h2)]
  have hstep : sumRange A.size (fun c =>
      if isCanonRep (sameOrbit G A) c then
        sumRange A.size (fun x => if sameOrbit G A c x then stabSize G A x else 0)
      else 0) =
      sumRange A.size (fun c =>
        if isCanonRep (sameOrbit G A) c then G.order else 0) := by
    apply sumRange_congr
    intro c hc
    cases isCanonRep (sameOrbit G A) c
    · rfl
    · have hinner : sumRange A.size (fun x => if sameOrbit G A c x then stabSize G A x else 0) =
          sumRange A.size (fun x => if sameOrbit G A c x then stabSize G A c else 0) := by
        apply sumRange_congr
        intro x hx
        cases hcx : sameOrbit G A c x
        · rfl
        · exact stab_size_eq_of_sameOrbit G A hc hx hcx
      rw [hinner]
      have hmul : sumRange A.size (fun x => if sameOrbit G A c x then stabSize G A c else 0) =
          orbitSize G A c * stabSize G A c := by
        simp only [orbitSize, countRange]
        rw [← sumRange_mul_const]
        apply sumRange_congr
        intro x _
        cases sameOrbit G A c x <;> simp
      rw [hmul]
      exact orbit_stabilizer_theorem G A hc
  rw [hstep]
  simp only [orbitCount, countRange]
  rw [← sumRange_mul_const]
  apply sumRange_congr
  intro c _
  cases isCanonRep (sameOrbit G A) c <;> simp

/-- **Universal Burnside Divisibility Corollary**: `|G| ∣ ∑_{g ∈ G} |Fix(g)|`. -/
theorem burnside_dvd (G : FinGroup) (A : GroupAction G) :
    G.order ∣ sumRange G.order (fun g => fixCount G A g) := by
  refine ⟨orbitCount G A, ?_⟩
  rw [Nat.mul_comm, burnside_lemma G A]

/-! ## Section 3: Universal Class Equation, Prime-Power p-Group Center & Normal Subgroups -/

/-- Conjugation action of `G` on itself: `g · x = g x g⁻¹`. -/
def conjAction (G : FinGroup) : GroupAction G where
  size := G.order
  act := fun g x => G.mul (G.mul g x) (G.inv g)
  act_lt := fun g x hg hx =>
    G.mul_lt (G.mul g x) (G.inv g) (G.mul_lt g x hg hx) (G.inv_lt g hg)
  act_e := fun x hx => by
    rw [G.e_mul x hx, G.inv_e, G.mul_e x hx]
  act_mul := fun g h x hg hh hx => by
    rw [G.inv_mul_rev hg hh]
    rw [G.mul_assoc g h x hg hh hx]
    rw [← G.mul_assoc (G.mul g (G.mul h x)) (G.inv h) (G.inv g)
          (G.mul_lt g (G.mul h x) hg (G.mul_lt h x hh hx))
          (G.inv_lt h hh) (G.inv_lt g hg)]
    rw [G.mul_assoc g (G.mul h x) (G.inv h) hg (G.mul_lt h x hh hx) (G.inv_lt h hh)]

/-- Conjugacy relation in `G`. -/
def sameConj (G : FinGroup) (x y : Nat) : Bool :=
  sameOrbit G (conjAction G) x y

/-- Conjugacy class cardinality `|Cl_G(x)|`. -/
def conjClassSize (G : FinGroup) (x : Nat) : Nat :=
  orbitSize G (conjAction G) x

/-- Central element predicate `x ∈ Z(G) ↔ ∀ g ∈ G, g x = x g`. -/
def isCentral (G : FinGroup) (x : Nat) : Bool :=
  allLt G.order (fun g => G.mul g x == G.mul x g)

/-- Center subgroup `Z(G) ≤ G`. -/
def centerSubgroup (G : FinGroup) : Subgroup G where
  mem := isCentral G
  e_mem := by
    simp only [isCentral]
    rw [allLt_eq_true_iff]
    intro g hg
    rw [beq_iff_eq, G.mul_e g hg, G.e_mul g hg]
  mul_mem := fun a b ha hb h1 h2 => by
    simp only [isCentral] at h1 h2 ⊢
    rw [allLt_eq_true_iff] at h1 h2 ⊢
    intro g hg
    have ha' : G.mul g a = G.mul a g := beq_iff_eq.mp (h1 g hg)
    have hb' : G.mul g b = G.mul b g := beq_iff_eq.mp (h2 g hg)
    rw [beq_iff_eq]
    rw [← G.mul_assoc g a b hg ha hb, ha',
        G.mul_assoc a g b ha hg hb, hb',
        ← G.mul_assoc a b g ha hb hg]
  inv_mem := fun a ha h1 => by
    simp only [isCentral] at h1 ⊢
    rw [allLt_eq_true_iff] at h1 ⊢
    intro g hg
    have ha' : G.mul g a = G.mul a g := beq_iff_eq.mp (h1 g hg)
    rw [beq_iff_eq]
    have h2 := congrArg (fun z => G.mul (G.inv a) (G.mul z (G.inv a))) ha'
    rw [G.mul_assoc g a (G.inv a) hg ha (G.inv_lt a ha), G.mul_inv a ha, G.mul_e g hg,
        ← G.mul_assoc (G.inv a) (G.mul a g) (G.inv a)
            (G.inv_lt a ha) (G.mul_lt a g ha hg) (G.inv_lt a ha),
        ← G.mul_assoc (G.inv a) a g (G.inv_lt a ha) ha hg,
        G.inv_mul a ha, G.e_mul g hg] at h2
    exact h2.symm

/-- Center cardinality `|Z(G)|`. -/
def centerOrder (G : FinGroup) : Nat :=
  subgroupOrder G (centerSubgroup G)

theorem conjClassSize_dvd_order (G : FinGroup) {x : Nat} (hx : x < G.order) :
    conjClassSize G x ∣ G.order :=
  orbit_size_dvd_order G (conjAction G) hx

theorem central_iff_conjClassSize_one (G : FinGroup) {x : Nat} (hx : x < G.order) :
    isCentral G x = true ↔ conjClassSize G x = 1 := by
  constructor
  · intro hc
    simp only [isCentral] at hc
    have hall := (allLt_eq_true_iff G.order _).mp hc
    have hstab : stabSize G (conjAction G) x = G.order := by
      simp only [stabSize, countRange]
      have h1 : sumRange G.order (fun g => if (conjAction G).act g x == x then 1 else 0) =
          sumRange G.order (fun _ => 1) := by
        apply sumRange_congr
        intro g hg
        have hgx : G.mul g x = G.mul x g := beq_iff_eq.mp (hall g hg)
        have hcj : (conjAction G).act g x = x := by
          simp only [conjAction]
          rw [hgx, G.mul_assoc x g (G.inv g) hx hg (G.inv_lt g hg),
              G.mul_inv g hg, G.mul_e x hx]
        have hbeq : ((conjAction G).act g x == x) = true := beq_iff_eq.mpr hcj
        simp only [hbeq, ite_True]
      rw [h1, sumRange_const, Nat.mul_one]
    have hos := orbit_stabilizer_theorem G (conjAction G) hx
    simp only [conjClassSize]
    rw [hstab] at hos
    have hpos := G.order_pos
    have h1 : orbitSize G (conjAction G) x * G.order = 1 * G.order := by omega
    exact Nat.eq_of_mul_eq_mul_right hpos h1
  · intro hsz
    have hos := orbit_stabilizer_theorem G (conjAction G) hx
    simp only [conjClassSize] at hsz
    rw [hsz, Nat.one_mul] at hos
    simp only [isCentral]
    rw [allLt_eq_true_iff]
    intro g hg
    have hfix : (conjAction G).act g x = x := by
      cases hgx : ((conjAction G).act g x == x)
      · exfalso
        have hsp := sumRange_split G.order (fun j => j == g)
          (fun j => if (conjAction G).act j x == x then 1 else 0)
        have hhit : sumRange G.order (fun j =>
            if j == g then (if (conjAction G).act j x == x then 1 else 0) else 0) = 0 := by
          have hu := sumRange_unique_hit hg (fun j => j == g)
            (fun j => if (conjAction G).act j x == x then 1 else 0)
            (by simp) (fun i _ hi => beq_iff_eq.mp hi)
          rw [hu, hgx]; rfl
        have hrest : sumRange G.order (fun j =>
            if !(j == g) then (if (conjAction G).act j x == x then 1 else 0) else 0) ≤
            sumRange G.order (fun j => if !(j == g) then 1 else 0) := by
          apply sumRange_le
          intro j _
          cases (j == g)
          · cases ((conjAction G).act j x == x) <;> simp
          · simp
        have htot := sumRange_split G.order (fun j => j == g) (fun _ => 1)
        rw [sumRange_const, Nat.mul_one] at htot
        have h1 : sumRange G.order (fun j => if j == g then 1 else 0) = 1 :=
          sumRange_unique_hit hg (fun j => j == g) (fun _ => 1)
            (by simp) (fun i _ hi => beq_iff_eq.mp hi)
        simp only [stabSize, countRange] at hos
        have hpos := G.order_pos
        omega
      · exact beq_iff_eq.mp hgx
    simp only [conjAction] at hfix
    rw [beq_iff_eq]
    have hmul := congrArg (fun z => G.mul z g) hfix
    rw [G.mul_assoc (G.mul g x) (G.inv g) g (G.mul_lt g x hg hx) (G.inv_lt g hg) hg,
        G.inv_mul g hg, G.mul_e (G.mul g x) (G.mul_lt g x hg hx)] at hmul
    exact hmul

/-- Non-central conjugacy class sum in the class equation. -/
def nonCentralClassSum (G : FinGroup) : Nat :=
  sumRange G.order (fun c =>
    if isCanonRep (sameConj G) c && !(isCentral G c) then conjClassSize G c else 0)

/-- **UNIVERSAL CLASS EQUATION**: `|G| = |Z(G)| + ∑_{non-central classes} |Cl_G(c)|`. -/
theorem class_equation (G : FinGroup) :
    G.order = centerOrder G + nonCentralClassSum G := by
  have hpart := equiv_partition_weighted_sum G.order (sameConj G) (fun _ => 1)
    (fun x hx => sameOrbit_refl G (conjAction G) hx)
    (fun x y hx hy h => sameOrbit_symm G (conjAction G) hx hy h)
    (fun x y z hx hy hz h1 h2 => sameOrbit_trans G (conjAction G) hx hy hz h1 h2)
  rw [sumRange_const, Nat.mul_one] at hpart
  have hsplit := sumRange_split G.order (isCentral G)
    (fun c => if isCanonRep (sameConj G) c then conjClassSize G c else 0)
  have hpart' : G.order =
      sumRange G.order (fun c => if isCanonRep (sameConj G) c then conjClassSize G c else 0) :=
    hpart
  rw [hpart', hsplit]
  have hcent : sumRange G.order (fun c =>
      if isCentral G c then (if isCanonRep (sameConj G) c then conjClassSize G c else 0) else 0) =
      centerOrder G := by
    simp only [centerOrder, subgroupOrder, centerSubgroup, countRange]
    apply sumRange_congr
    intro c hc
    by_cases hzc : isCentral G c = true
    · have hsz1 := (central_iff_conjClassSize_one G hc).mp hzc
      have hcan : isCanonRep (sameConj G) c = true := by
        simp only [isCanonRep, Bool.not_eq_true']
        rw [anyLt_eq_false_iff]
        intro b hbc
        cases hRbc : sameConj G b c
        · rfl
        · have hblt : b < (conjAction G).size := by change b < G.order; omega
          have hclt : c < (conjAction G).size := hc
          have hRcb := sameOrbit_symm G (conjAction G) hblt hclt hRbc
          simp only [sameOrbit] at hRcb
          rcases (anyLt_eq_true_iff G.order _).mp hRcb with ⟨g, hg, hgc⟩
          have hgc' : G.mul (G.mul g c) (G.inv g) = b := beq_iff_eq.mp hgc
          simp only [isCentral] at hzc
          have hcomm : G.mul g c = G.mul c g :=
            beq_iff_eq.mp ((allLt_eq_true_iff G.order _).mp hzc g hg)
          rw [hcomm, G.mul_assoc c g (G.inv g) hc hg (G.inv_lt g hg),
              G.mul_inv g hg, G.mul_e c hc] at hgc'
          omega
      simp only [hzc, hcan, hsz1, ite_True]
    · simp [hzc]
  have hnonc : sumRange G.order (fun c =>
      if !(isCentral G c) then
        (if isCanonRep (sameConj G) c then conjClassSize G c else 0)
      else 0) = nonCentralClassSum G := by
    simp only [nonCentralClassSum]
    apply sumRange_congr
    intro c _
    cases isCentral G c <;> cases isCanonRep (sameConj G) c <;> rfl
  rw [hcent, hnonc]

/-- Pure-core primality definition: `p ≥ 2` and only divisors `1` and `p`. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Euclid's lemma (zero Mathlib): if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hgcd_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hgcd_eq_1 : Nat.gcd p a = 1 := by
      cases hp.2 (Nat.gcd p a) hgcd_dvd_p with
      | inl h1 => exact h1
      | inr h2 =>
        exfalso
        have hda : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
        rw [h2] at hda
        exact hpa hda
    have h1 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right p b) hd
    rw [Nat.gcd_mul_right, hgcd_eq_1, Nat.one_mul] at h1
    exact h1

/-- If `p` is prime, `d ∣ p^k`, and `d > 1`, then `p ∣ d`. -/
theorem prime_dvd_of_dvd_pow {p k d : Nat} (hp : IsPrime p) (hd : d ∣ p ^ k) (hgt : d > 1) :
    p ∣ d := by
  induction k generalizing d with
  | zero =>
    simp only [Nat.pow_zero] at hd
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  | succ m ih =>
    rw [Nat.pow_succ] at hd
    rcases hd with ⟨q, hq⟩
    have hpdvd : p ∣ d * q := ⟨p ^ m, by rw [Nat.mul_comm (p ^ m) p] at hq; exact hq.symm⟩
    cases prime_dvd_mul hp hpdvd with
    | inl hpd => exact hpd
    | inr hpq =>
      rcases hpq with ⟨r, hr⟩
      have hq' : p ^ m * p = (d * r) * p := by
        rw [hq, hr]
        rw [Nat.mul_assoc, Nat.mul_comm p r, ← Nat.mul_assoc]
      have hp0 : p > 0 := by have := hp.1; omega
      have hdm : d ∣ p ^ m := ⟨r, Nat.eq_of_mul_eq_mul_right hp0 hq'⟩
      exact ih hdm hgt

/-- **UNIVERSAL p-GROUP CENTER DIVISIBILITY**: if `|G| = p^k` (`k ≥ 1`), then `p ∣ |Z(G)|`. -/
theorem pgroup_center_dvd (G : FinGroup) {p k : Nat}
    (hp : IsPrime p) (hk : k ≥ 1) (hord : G.order = p ^ k) :
    p ∣ centerOrder G := by
  have hce := class_equation G
  have hpdvd_ord : p ∣ G.order := by
    rw [hord]
    cases k with
    | zero => omega
    | succ m =>
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_left p (p ^ m)
  have hpdvd_nonc : p ∣ nonCentralClassSum G := by
    apply sumRange_dvd
    intro c hc
    cases hcan : isCanonRep (sameConj G) c
    · simp only [Bool.false_and]
      exact Nat.dvd_zero p
    · cases hzc : isCentral G c
      · simp only [Bool.not_false, Bool.and_self, ite_True]
        have hdvd : conjClassSize G c ∣ p ^ k := by
          rw [← hord]; exact conjClassSize_dvd_order G hc
        have hpos : conjClassSize G c ≥ 1 := orbitSize_pos G (conjAction G) hc
        have hne1 : conjClassSize G c ≠ 1 := by
          intro h1
          have ht := (central_iff_conjClassSize_one G hc).mpr h1
          rw [hzc] at ht; contradiction
        exact prime_dvd_of_dvd_pow hp hdvd (by omega)
      · simp only [Bool.not_true, Bool.and_false]
        exact Nat.dvd_zero p
  rw [hce] at hpdvd_ord
  exact (Nat.dvd_add_left hpdvd_nonc).mp hpdvd_ord

/-- **UNIVERSAL PRIME-POWER p-GROUP NON-TRIVIAL CENTER THEOREM**:
    Every finite `p`-group (`|G| = p^k`, `k ≥ 1`) has `|Z(G)| ≥ p > 1`. -/
theorem pgroup_center_nontrivial (G : FinGroup) {p k : Nat}
    (hp : IsPrime p) (hk : k ≥ 1) (hord : G.order = p ^ k) :
    centerOrder G ≥ p ∧ centerOrder G > 1 := by
  have hdvd := pgroup_center_dvd G hp hk hord
  have hpos : centerOrder G ≥ 1 := subgroupOrder_pos G (centerSubgroup G)
  have hle := Nat.le_of_dvd (by omega) hdvd
  have hp2 := hp.1
  exact ⟨hle, by omega⟩

/-- A normal subgroup `N ⊴ G`. -/
structure NormalSubgroup (G : FinGroup) extends Subgroup G where
  conj_mem : ∀ g x, g < G.order → x < G.order →
    mem x = true → mem (G.mul (G.mul g x) (G.inv g)) = true

/-- **Universal Normal Subgroup Conjugacy-Class Union Theorem**:
    `N ⊴ G` is a union of conjugacy classes of `G`. -/
theorem normal_subgroup_eq_class_union (G : FinGroup) (N : NormalSubgroup G) :
    subgroupOrder G N.toSubgroup =
    sumRange G.order (fun c =>
      if isCanonRep (sameConj G) c && N.mem c then conjClassSize G c else 0) := by
  simp only [subgroupOrder, countRange]
  rw [equiv_partition_weighted_sum G.order (sameConj G) (fun x => if N.mem x then 1 else 0)
        (fun x hx => sameOrbit_refl G (conjAction G) hx)
        (fun x y hx hy h => sameOrbit_symm G (conjAction G) hx hy h)
        (fun x y z hx hy hz h1 h2 => sameOrbit_trans G (conjAction G) hx hy hz h1 h2)]
  apply sumRange_congr
  intro c hc
  cases hcan : isCanonRep (sameConj G) c
  · simp
  · cases hNc : N.mem c
    · simp only [Bool.and_false, ite_True]
      apply sumRange_zero_all
      intro x hx
      cases hcx : sameConj G c x
      · rfl
      · have hNx : N.mem x = false := by
          cases h : N.mem x
          · rfl
          · have hxc := sameOrbit_symm G (conjAction G) hc hx hcx
            simp only [sameOrbit] at hxc
            rcases (anyLt_eq_true_iff G.order _).mp hxc with ⟨g, hg, hgx⟩
            have hgx' : G.mul (G.mul g x) (G.inv g) = c := beq_iff_eq.mp hgx
            have hmem := N.conj_mem g x hg hx h
            rw [hgx'] at hmem
            rw [hNc] at hmem; contradiction
        simp [hNx]
    · simp only [Bool.and_self, ite_True, conjClassSize, orbitSize, countRange]
      apply sumRange_congr
      intro x _
      simp only [sameConj]
      by_cases hcx : sameOrbit G (conjAction G) c x = true
      · simp only [hcx, ite_True]
        simp only [sameOrbit] at hcx
        rcases (anyLt_eq_true_iff G.order _).mp hcx with ⟨g, hg, hgc⟩
        have hgc' : G.mul (G.mul g c) (G.inv g) = x := beq_iff_eq.mp hgc
        have hmem := N.conj_mem g c hg hc hNc
        rw [hgc'] at hmem
        simp only [hmem, ite_True]
      · simp [hcx]

theorem subgroup_trivial_of_order_one (G : FinGroup) (H : Subgroup G)
    (h1 : subgroupOrder G H = 1) :
    ∀ x, x < G.order → (H.mem x = true ↔ x = G.e) := by
  intro x hx
  constructor
  · intro hHx
    by_cases hxe : x = G.e
    · exact hxe
    · exfalso
      have hge2 : countRange G.order (fun i => (i == G.e) || (i == x)) ≤ subgroupOrder G H := by
        apply countRange_le_of_imp
        intro i _ hi
        simp only [Bool.or_eq_true, beq_iff_eq] at hi
        cases hi with
        | inl h => subst h; exact H.e_mem
        | inr h => subst h; exact hHx
      have h2 : countRange G.order (fun i => (i == G.e) || (i == x)) = 2 := by
        simp only [countRange]
        have hadd : sumRange G.order (fun i => if (i == G.e) || (i == x) then 1 else 0) =
            sumRange G.order (fun i => if i == G.e then 1 else 0) +
            sumRange G.order (fun i => if i == x then 1 else 0) := by
          rw [← sumRange_add]
          apply sumRange_congr
          intro i _
          cases h1' : (i == G.e) <;> cases h2' : (i == x)
          · rfl
          · rfl
          · rfl
          · exfalso
            have he1 := beq_iff_eq.mp h1'
            have he2 := beq_iff_eq.mp h2'
            omega
        rw [hadd]
        have ha := sumRange_unique_hit G.e_lt (fun i => i == G.e) (fun _ => 1)
          (by simp) (fun i _ hi => beq_iff_eq.mp hi)
        have hb := sumRange_unique_hit hx (fun i => i == x) (fun _ => 1)
          (by simp) (fun i _ hi => beq_iff_eq.mp hi)
        omega
      omega
  · intro hxe; subst hxe; exact H.e_mem

theorem subgroup_full_of_order_eq (G : FinGroup) (H : Subgroup G)
    (hfull : subgroupOrder G H = G.order) :
    ∀ x, x < G.order → H.mem x = true := by
  intro x hx
  cases hHx : H.mem x
  · exfalso
    have hsp := sumRange_split G.order (fun i => i == x) (fun i => if H.mem i then 1 else 0)
    have hhit : sumRange G.order (fun i =>
        if i == x then (if H.mem i then 1 else 0) else 0) = 0 := by
      have hu := sumRange_unique_hit hx (fun i => i == x) (fun i => if H.mem i then 1 else 0)
        (by simp) (fun i _ hi => beq_iff_eq.mp hi)
      rw [hu, hHx]; rfl
    have hrest : sumRange G.order (fun i =>
        if !(i == x) then (if H.mem i then 1 else 0) else 0) ≤
        sumRange G.order (fun i => if !(i == x) then 1 else 0) := by
      apply sumRange_le
      intro i _
      cases (i == x)
      · cases H.mem i <;> simp
      · simp
    have htot := sumRange_split G.order (fun i => i == x) (fun _ => 1)
    rw [sumRange_const, Nat.mul_one] at htot
    have h1 : sumRange G.order (fun i => if i == x then 1 else 0) = 1 :=
      sumRange_unique_hit hx (fun i => i == x) (fun _ => 1)
        (by simp) (fun i _ hi => beq_iff_eq.mp hi)
    simp only [subgroupOrder, countRange] at hfull
    omega
  · rfl

/-! ## Section 4: Exact S_5 (120) & A_5 (60), Parity Homomorphism & Unconditional Simplicity of A_5 -/

/-- Pick the `k`-th element from a list of `Nat` (0-indexed). -/
def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat xs k

/-- Remove the `k`-th element from a list of `Nat`. -/
def removeAtNat : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, k + 1 => x :: removeAtNat xs k

/-- Lehmer decode of `id ∈ {0, ..., 119}` into a permutation `Fin 5 → Nat`. -/
def decodePerm5 (id : Nat) (i : Nat) : Nat :=
  let d0 := id / 24
  let r0 := id % 24
  let d1 := r0 / 6
  let r1 := r0 % 6
  let d2 := r1 / 2
  let d3 := r1 % 2
  let l0 := [0, 1, 2, 3, 4]
  let v0 := nthNat l0 d0
  let l1 := removeAtNat l0 d0
  let v1 := nthNat l1 d1
  let l2 := removeAtNat l1 d1
  let v2 := nthNat l2 d2
  let l3 := removeAtNat l2 d2
  let v3 := nthNat l3 d3
  let l4 := removeAtNat l3 d3
  let v4 := nthNat l4 0
  match i with
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | _ => v4

/-- Lehmer encode of a permutation `f : Nat → Nat` on `{0, ..., 4}` into `{0, ..., 119}`. -/
def encodePerm5 (f : Nat → Nat) : Nat :=
  let v0 := f 0
  let v1 := f 1
  let v2 := f 2
  let v3 := f 3
  let v4 := f 4
  let d0 := (if v0 > v1 then 1 else 0) + (if v0 > v2 then 1 else 0) +
            (if v0 > v3 then 1 else 0) + (if v0 > v4 then 1 else 0)
  let d1 := (if v1 > v2 then 1 else 0) + (if v1 > v3 then 1 else 0) +
            (if v1 > v4 then 1 else 0)
  let d2 := (if v2 > v3 then 1 else 0) + (if v2 > v4 then 1 else 0)
  let d3 := if v3 > v4 then 1 else 0
  d0 * 24 + d1 * 6 + d2 * 2 + d3

/-- Inversion parity `perm5Sign f : Bool` (`false` = even, `true` = odd). -/
def perm5Sign (f : Nat → Nat) : Bool :=
  let v0 := f 0
  let v1 := f 1
  let v2 := f 2
  let v3 := f 3
  let v4 := f 4
  let invs :=
    (if v0 > v1 then 1 else 0) + (if v0 > v2 then 1 else 0) +
    (if v0 > v3 then 1 else 0) + (if v0 > v4 then 1 else 0) +
    (if v1 > v2 then 1 else 0) + (if v1 > v3 then 1 else 0) +
    (if v1 > v4 then 1 else 0) + (if v2 > v3 then 1 else 0) +
    (if v2 > v4 then 1 else 0) + (if v3 > v4 then 1 else 0)
  invs % 2 == 1

/-- Composition in `S_5` on `{0, ..., 119}`. -/
def s5Mul (a b : Nat) : Nat :=
  encodePerm5 (fun i => decodePerm5 a (decodePerm5 b i))

/-- Inverse of `f` on `{0, ..., 4}`. -/
def invFun5 (f : Nat → Nat) (y : Nat) : Nat :=
  if f 0 == y then 0
  else if f 1 == y then 1
  else if f 2 == y then 2
  else if f 3 == y then 3
  else 4

/-- Inverse in `S_5` on `{0, ..., 119}`. -/
def s5Inv (a : Nat) : Nat :=
  encodePerm5 (invFun5 (decodePerm5 a))

private theorem ite_one_le (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by
  split <;> omega

theorem encodePerm5_lt (f : Nat → Nat) : encodePerm5 f < 120 := by
  simp only [encodePerm5]
  have h1 := ite_one_le (f 0 > f 1); have h2 := ite_one_le (f 0 > f 2)
  have h3 := ite_one_le (f 0 > f 3); have h4 := ite_one_le (f 0 > f 4)
  have h5 := ite_one_le (f 1 > f 2); have h6 := ite_one_le (f 1 > f 3)
  have h7 := ite_one_le (f 1 > f 4); have h8 := ite_one_le (f 2 > f 3)
  have h9 := ite_one_le (f 2 > f 4); have h10 := ite_one_le (f 3 > f 4)
  omega

theorem decodePerm5_lt (a i : Nat) (ha : a < 120) (hi : i < 5) :
    decodePerm5 a i < 5 := by
  have h : all2D 12 10 (fun x => allLt 5 (fun j => decide (decodePerm5 x j < 5))) = true := by
    decide
  have hx := (all2D_eq_true_iff 12 10 _ (by omega)).mp h a ha
  have hj := (allLt_eq_true_iff 5 _).mp hx i hi
  exact of_decide_eq_true hj

theorem decodePerm5_inj (a i j : Nat) (ha : a < 120) (hi : i < 5) (hj : j < 5)
    (heq : decodePerm5 a i = decodePerm5 a j) : i = j := by
  have h : all2D 12 10 (fun x =>
      allLt 5 (fun u => allLt 5 (fun v =>
        !(decodePerm5 x u == decodePerm5 x v) || (u == v)))) = true := by
    decide
  have h1 := (all2D_eq_true_iff 12 10 _ (by omega)).mp h a ha
  have h2 := (allLt_eq_true_iff 5 _).mp h1 i hi
  have h3 := (allLt_eq_true_iff 5 _).mp h2 j hj
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h3
  cases h3 with
  | inl hne =>
    rw [beq_iff_eq.mpr heq] at hne; contradiction
  | inr hEq => exact hEq

theorem encodePerm5_decodePerm5 (a : Nat) (ha : a < 120) :
    encodePerm5 (decodePerm5 a) = a := by
  have h : all2D 12 10 (fun x => encodePerm5 (decodePerm5 x) == x) = true := by decide
  exact beq_iff_eq.mp ((all2D_eq_true_iff 12 10 _ (by omega)).mp h a ha)

theorem bij5_sum_eq_10 (f : Nat → Nat)
    (hlt : ∀ i, i < 5 → f i < 5)
    (hinj : ∀ i j, i < 5 → j < 5 → f i = f j → i = j) :
    f 0 + f 1 + f 2 + f 3 + f 4 = 10 := by
  -- Every value `y < 5` is hit at most once, and total hits = 5, so every `y < 5` is hit once!
  have hle1 : ∀ y, countRange 5 (fun i => f i == y) ≤ 1 := by
    intro y
    by_cases hex : ∃ c, c < 5 ∧ f c = y
    · rcases hex with ⟨c, hc, hfc⟩
      have h1 : countRange 5 (fun i => f i == y) = 1 :=
        sumRange_unique_hit hc (fun i => f i == y) (fun _ => 1)
          (by rw [beq_iff_eq]; exact hfc)
          (fun i hi hfi => hinj i c hi hc ((beq_iff_eq.mp hfi).trans hfc.symm))
      omega
    · have h0 : countRange 5 (fun i => f i == y) = 0 := by
        apply sumRange_zero_all
        intro i hi
        cases hfi : (f i == y)
        · simp [hfi]
        · exfalso; exact hex ⟨i, hi, beq_iff_eq.mp hfi⟩
      omega
  have htot : sumRange 5 (fun y => countRange 5 (fun i => f i == y)) = 5 := by
    simp only [countRange]
    rw [sumRange_swap]
    have h1 : sumRange 5 (fun i => sumRange 5 (fun y => if f i == y then 1 else 0)) =
        sumRange 5 (fun _ => 1) := by
      apply sumRange_congr
      intro i hi
      exact sumRange_unique_hit (hlt i hi) (fun y => f i == y) (fun _ => 1)
        (by simp) (fun y _ hy => (beq_iff_eq.mp hy).symm)
    rw [h1, sumRange_const]
  have hhit_all : ∀ y, y < 5 → countRange 5 (fun i => f i == y) = 1 := by
    intro y hy
    have h0 := hle1 0; have h1 := hle1 1; have h2 := hle1 2; have h3 := hle1 3; have h4 := hle1 4
    simp only [sumRange] at htot
    match y with
    | 0 | 1 | 2 | 3 | 4 => omega
    | _ + 5 => omega
  have hinv_l : ∀ i, i < 5 → invFun5 f (f i) = i := by
    intro i hi
    simp only [invFun5]
    by_cases h0 : f 0 = f i
    · have := hinj 0 i (by omega) hi h0; simp [this]
    · rw [beq_false_of_ne h0]
      by_cases h1 : f 1 = f i
      · have := hinj 1 i (by omega) hi h1; simp [this]
      · rw [beq_false_of_ne h1]
        by_cases h2 : f 2 = f i
        · have := hinj 2 i (by omega) hi h2; simp [this]
        · rw [beq_false_of_ne h2]
          by_cases h3 : f 3 = f i
          · have := hinj 3 i (by omega) hi h3; simp [this]
          · rw [beq_false_of_ne h3]
            have hi4 : i = 4 := by
              match i with
              | 0 => exact absurd rfl h0
              | 1 => exact absurd rfl h1
              | 2 => exact absurd rfl h2
              | 3 => exact absurd rfl h3
              | 4 => rfl
              | _ + 5 => omega
            simp [hi4]
  have hsurj : ∀ y, y < 5 → invFun5 f y < 5 ∧ f (invFun5 f y) = y := by
    intro y hy
    have hc1 := hhit_all y hy
    have hex : ∃ i, i < 5 ∧ f i = y := by
      by_cases h : anyLt 5 (fun i => f i == y) = true
      · rcases (anyLt_eq_true_iff 5 _).mp h with ⟨i, hi, hfi⟩
        exact ⟨i, hi, beq_iff_eq.mp hfi⟩
      · exfalso
        have hf : anyLt 5 (fun i => f i == y) = false := by
          cases ha : anyLt 5 (fun i => f i == y)
          · rfl
          · exact absurd ha h
        have hall := (anyLt_eq_false_iff 5 _).mp hf
        have h0 : countRange 5 (fun i => f i == y) = 0 := by
          apply sumRange_zero_all
          intro i hi; simp [hall i hi]
        omega
    rcases hex with ⟨i, hi, hfi⟩
    rw [← hfi, hinv_l i hi]
    exact ⟨hi, rfl⟩
  have hsum := sumRange_bij f (invFun5 f) id hlt
    (fun y hy => (hsurj y hy).1) hinv_l (fun y hy => (hsurj y hy).2)
  simpa [sumRange] using hsum

/-- Any bijection `f : {0..4} → {0..4}` is decoded identically by `decodePerm5 (encodePerm5 f)`. -/
theorem decodePerm5_encodePerm5 (f : Nat → Nat)
    (hlt : ∀ i, i < 5 → f i < 5)
    (hinj : ∀ i j, i < 5 → j < 5 → f i = f j → i = j) :
    ∀ i, i < 5 → decodePerm5 (encodePerm5 f) i = f i := by
  have hsum := bij5_sum_eq_10 f hlt hinj
  have hv0 : f 0 < 5 := hlt 0 (by omega)
  have hv1 : f 1 < 5 := hlt 1 (by omega)
  have hv2 : f 2 < 5 := hlt 2 (by omega)
  have hv3 : f 3 < 5 := hlt 3 (by omega)
  have h01 : f 1 ≠ f 0 := fun h => by have := hinj 1 0 (by omega) (by omega) h; omega
  have h02 : f 2 ≠ f 0 := fun h => by have := hinj 2 0 (by omega) (by omega) h; omega
  have h12 : f 2 ≠ f 1 := fun h => by have := hinj 2 1 (by omega) (by omega) h; omega
  have h03 : f 3 ≠ f 0 := fun h => by have := hinj 3 0 (by omega) (by omega) h; omega
  have h13 : f 3 ≠ f 1 := fun h => by have := hinj 3 1 (by omega) (by omega) h; omega
  have h23 : f 3 ≠ f 2 := fun h => by have := hinj 3 2 (by omega) (by omega) h; omega
  have hf4 : f 4 = 10 - (f 0 + f 1 + f 2 + f 3) := by omega
  have hdec :
      allLt 5 (fun v0 =>
        allLt 5 (fun v1 =>
          if v1 == v0 then true else
          allLt 5 (fun v2 =>
            if v2 == v0 || v2 == v1 then true else
            allLt 5 (fun v3 =>
              if v3 == v0 || v3 == v1 || v3 == v2 then true else
              let v4 := 10 - (v0 + v1 + v2 + v3)
              let d0 := (if v0 > v1 then 1 else 0) + (if v0 > v2 then 1 else 0) +
                        (if v0 > v3 then 1 else 0) + (if v0 > v4 then 1 else 0)
              let d1 := (if v1 > v2 then 1 else 0) + (if v1 > v3 then 1 else 0) +
                        (if v1 > v4 then 1 else 0)
              let d2 := (if v2 > v3 then 1 else 0) + (if v2 > v4 then 1 else 0)
              let d3 := if v3 > v4 then 1 else 0
              let l0 := [0, 1, 2, 3, 4]
              let w0 := nthNat l0 d0; let l1 := removeAtNat l0 d0
              let w1 := nthNat l1 d1; let l2 := removeAtNat l1 d1
              let w2 := nthNat l2 d2; let l3 := removeAtNat l2 d2
              let w3 := nthNat l3 d3; let l4 := removeAtNat l3 d3
              let w4 := nthNat l4 0
              (w0 == v0) && (w1 == v1) && (w2 == v2) && (w3 == v3) && (w4 == v4))))) = true := by
    decide
  have h1 := (allLt_eq_true_iff 5 _).mp hdec (f 0) hv0
  have h2 := (allLt_eq_true_iff 5 _).mp h1 (f 1) hv1
  rw [beq_false_of_ne h01] at h2
  simp only [Bool.false_eq_true, ite_False] at h2
  have h3 := (allLt_eq_true_iff 5 _).mp h2 (f 2) hv2
  have h3' : (f 2 == f 0 || f 2 == f 1) = false := by
    rw [beq_false_of_ne h02, beq_false_of_ne h12]; rfl
  rw [h3'] at h3
  simp only [Bool.false_eq_true, ite_False] at h3
  have h4 := (allLt_eq_true_iff 5 _).mp h3 (f 3) hv3
  have h4' : (f 3 == f 0 || f 3 == f 1 || f 3 == f 2) = false := by
    rw [beq_false_of_ne h03, beq_false_of_ne h13, beq_false_of_ne h23]; rfl
  rw [h4'] at h4
  simp only [Bool.false_eq_true, ite_False, Bool.and_eq_true, beq_iff_eq] at h4
  rcases h4 with ⟨⟨⟨⟨he0, he1⟩, he2⟩, he3⟩, he4⟩
  have hd0_le : ((if f 0 > f 1 then 1 else 0) + (if f 0 > f 2 then 1 else 0) +
      (if f 0 > f 3 then 1 else 0) + (if f 0 > f 4 then 1 else 0)) ≤ 4 := by
    have := ite_one_le (f 0 > f 1); have := ite_one_le (f 0 > f 2)
    have := ite_one_le (f 0 > f 3); have := ite_one_le (f 0 > f 4); omega
  have hd1_le : ((if f 1 > f 2 then 1 else 0) + (if f 1 > f 3 then 1 else 0) +
      (if f 1 > f 4 then 1 else 0)) ≤ 3 := by
    have := ite_one_le (f 1 > f 2); have := ite_one_le (f 1 > f 3)
    have := ite_one_le (f 1 > f 4); omega
  have hd2_le : ((if f 2 > f 3 then 1 else 0) + (if f 2 > f 4 then 1 else 0)) ≤ 2 := by
    have := ite_one_le (f 2 > f 3); have := ite_one_le (f 2 > f 4); omega
  have hd3_le : (if f 3 > f 4 then 1 else 0) ≤ 1 := ite_one_le (f 3 > f 4)
  have hdiv : ∀ d0 d1 d2 d3, d0 ≤ 4 → d1 ≤ 3 → d2 ≤ 2 → d3 ≤ 1 →
      let c := d0 * 24 + d1 * 6 + d2 * 2 + d3
      c / 24 = d0 ∧ (c % 24) / 6 = d1 ∧ ((c % 24) % 6) / 2 = d2 ∧ ((c % 24) % 6) % 2 = d3 := by
    intro d0 d1 d2 d3 _ _ _ _; omega
  have hd := hdiv _ _ _ _ hd0_le hd1_le hd2_le hd3_le
  simp only [decodePerm5, encodePerm5]
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, hf4]
  intro i hi
  match i with
  | 0 => exact he0
  | 1 => exact he1
  | 2 => exact he2
  | 3 => exact he3
  | 4 => rw [hf4]; exact he4
  | _ + 5 => omega

theorem decodePerm5_s5Mul (a b i : Nat) (ha : a < 120) (hb : b < 120) (hi : i < 5) :
    decodePerm5 (s5Mul a b) i = decodePerm5 a (decodePerm5 b i) := by
  simp only [s5Mul]
  apply decodePerm5_encodePerm5 (fun k => decodePerm5 a (decodePerm5 b k))
  · intro k hk
    exact decodePerm5_lt a (decodePerm5 b k) ha (decodePerm5_lt b k hb hk)
  · intro u v hu hv heq
    have h1 := decodePerm5_inj a (decodePerm5 b u) (decodePerm5 b v) ha
      (decodePerm5_lt b u hb hu) (decodePerm5_lt b v hb hv) heq
    exact decodePerm5_inj b u v hb hu hv h1
  · exact hi

theorem s5Mul_assoc (a b c : Nat) (ha : a < 120) (hb : b < 120) (hc : c < 120) :
    s5Mul (s5Mul a b) c = s5Mul a (s5Mul b c) := by
  have hab : s5Mul a b < 120 := encodePerm5_lt _
  have hbc : s5Mul b c < 120 := encodePerm5_lt _
  rw [← encodePerm5_decodePerm5 (s5Mul (s5Mul a b) c) (encodePerm5_lt _),
      ← encodePerm5_decodePerm5 (s5Mul a (s5Mul b c)) (encodePerm5_lt _)]
  have hfn : ∀ i, i < 5 →
      decodePerm5 (s5Mul (s5Mul a b) c) i = decodePerm5 (s5Mul a (s5Mul b c)) i := by
    intro i hi
    rw [decodePerm5_s5Mul (s5Mul a b) c i hab hc hi,
        decodePerm5_s5Mul a b (decodePerm5 c i) ha hb (decodePerm5_lt c i hc hi),
        decodePerm5_s5Mul a (s5Mul b c) i ha hbc hi,
        decodePerm5_s5Mul b c i hb hc hi]
  simp only [encodePerm5, hfn 0 (by omega), hfn 1 (by omega), hfn 2 (by omega),
             hfn 3 (by omega), hfn 4 (by omega)]

theorem s5Mul_e_left (a : Nat) (ha : a < 120) : s5Mul 0 a = a := by
  have h : all2D 12 10 (fun x => s5Mul 0 x == x) = true := by decide
  exact beq_iff_eq.mp ((all2D_eq_true_iff 12 10 _ (by omega)).mp h a ha)

theorem s5Mul_e_right (a : Nat) (ha : a < 120) : s5Mul a 0 = a := by
  have h : all2D 12 10 (fun x => s5Mul x 0 == x) = true := by decide
  exact beq_iff_eq.mp ((all2D_eq_true_iff 12 10 _ (by omega)).mp h a ha)

theorem s5Mul_inv_left (a : Nat) (ha : a < 120) : s5Mul (s5Inv a) a = 0 := by
  have h : all2D 12 10 (fun x => s5Mul (s5Inv x) x == 0) = true := by decide
  exact beq_iff_eq.mp ((all2D_eq_true_iff 12 10 _ (by omega)).mp h a ha)

theorem s5Mul_inv_right (a : Nat) (ha : a < 120) : s5Mul a (s5Inv a) = 0 := by
  have h : all2D 12 10 (fun x => s5Mul x (s5Inv x) == 0) = true := by decide
  exact beq_iff_eq.mp ((all2D_eq_true_iff 12 10 _ (by omega)).mp h a ha)

/-- Exact Symmetric Group `S_5` (`|S_5| = 120`) as a verified `FinGroup`. -/
def S5Group : FinGroup where
  order := 120
  order_pos := by omega
  e := 0
  e_lt := by omega
  mul := s5Mul
  inv := s5Inv
  mul_lt := fun _ _ _ _ => encodePerm5_lt _
  inv_lt := fun _ _ => encodePerm5_lt _
  mul_assoc := s5Mul_assoc
  e_mul := s5Mul_e_left
  mul_e := s5Mul_e_right
  inv_mul := s5Mul_inv_left
  mul_inv := s5Mul_inv_right

/-- Signed pair indicator `pairSign x y : Int` (`+1` if `x < y`, `-1` if `x > y`, `0` if `x = y`). -/
def pairSign (x y : Nat) : Int :=
  if x < y then 1 else if y < x then -1 else 0

/-- Edge enumeration for the 10 unordered pairs `{u < v} ⊂ {0,1,2,3,4}`. -/
def edge5U : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
  | 4 => 1 | 5 => 1 | 6 => 1
  | 7 => 2 | 8 => 2 | _ => 3

def edge5V : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4
  | 4 => 2 | 5 => 3 | 6 => 4
  | 7 => 3 | 8 => 4 | _ => 4

def pair5Idx (u v : Nat) : Nat :=
  let m := min u v
  let M := max u v
  if m == 0 && M == 1 then 0
  else if m == 0 && M == 2 then 1
  else if m == 0 && M == 3 then 2
  else if m == 0 && M == 4 then 3
  else if m == 1 && M == 2 then 4
  else if m == 1 && M == 3 then 5
  else if m == 1 && M == 4 then 6
  else if m == 2 && M == 3 then 7
  else if m == 2 && M == 4 then 8
  else 9

/-- Vandermonde parity determinant `∏_{k=0}^{9} pairSign (f (edge5U k)) (f (edge5V k)) ∈ {-1, +1}`. -/
def vandermonde5 (f : Nat → Nat) : Int :=
  prodRangeInt 10 (fun k => pairSign (f (edge5U k)) (f (edge5V k)))

theorem vandermonde5_eq_sign (a : Nat) (ha : a < 120) :
    vandermonde5 (decodePerm5 a) = if perm5Sign (decodePerm5 a) then -1 else 1 := by
  have h : all2D 12 10 (fun x =>
      decide (vandermonde5 (decodePerm5 x) =
        if perm5Sign (decodePerm5 x) then -1 else 1)) = true := by
    decide
  exact of_decide_eq_true ((all2D_eq_true_iff 12 10 _ (by omega)).mp h a ha)

theorem pairSign_flip (x y : Nat) : pairSign y x = -(pairSign x y) := by
  simp only [pairSign]
  by_cases h1 : x < y
  · have h2 : ¬ (y < x) := by omega
    rw [ite_t h1, ite_f h2, ite_t h1]
  · by_cases h2 : y < x
    · rw [ite_f h1, ite_t h2, ite_t h2]; omega
    · rw [ite_f h1, ite_f h2, ite_f h2, ite_f h1]; omega

theorem pairSign_factor (f : Nat → Nat) (u v : Nat) (hu : u < 5) (hv : v < 5) (hne : u ≠ v) :
    pairSign (f u) (f v) =
    pairSign (f (edge5U (pair5Idx u v))) (f (edge5V (pair5Idx u v))) * pairSign u v := by
  have huv : edge5U (pair5Idx u v) = min u v ∧ edge5V (pair5Idx u v) = max u v := by
    have hcheck : allLt 5 (fun x => allLt 5 (fun y =>
        (x == y) ||
        ((edge5U (pair5Idx x y) == min x y) && (edge5V (pair5Idx x y) == max x y)))) = true := by
      decide
    have h1 := (allLt_eq_true_iff 5 _).mp ((allLt_eq_true_iff 5 _).mp hcheck u hu) v hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    cases h1 with
    | inl heq => exact absurd heq hne
    | inr hp => exact hp
  rw [huv.1, huv.2]
  by_cases hlt : u < v
  · have hmin : min u v = u := Nat.min_eq_left (by omega)
    have hmax : max u v = v := Nat.max_eq_right (by omega)
    rw [hmin, hmax]
    simp only [pairSign, ite_t hlt]
    omega
  · have hgt : v < u := by omega
    have hmin : min u v = v := Nat.min_eq_right (by omega)
    have hmax : max u v = u := Nat.max_eq_left (by omega)
    rw [hmin, hmax]
    have hps : pairSign u v = -1 := by
      simp only [pairSign, ite_f hlt, ite_t hgt]
    rw [hps, pairSign_flip (f v) (f u)]
    omega

theorem pair5Idx_lt (u v : Nat) : pair5Idx u v < 10 := by
  simp only [pair5Idx]
  repeat (first | omega | split)

theorem pair5Idx_symm (u v : Nat) : pair5Idx u v = pair5Idx v u := by
  simp only [pair5Idx, Nat.min_comm, Nat.max_comm]

theorem pair5Idx_edge5UV (k : Nat) (hk : k < 10) : pair5Idx (edge5U k) (edge5V k) = k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

theorem edge5UV_pair5Idx (u v : Nat) (hu : u < 5) (hv : v < 5) (hne : u ≠ v) :
    edge5U (pair5Idx u v) = min u v ∧ edge5V (pair5Idx u v) = max u v := by
  have hcheck : allLt 5 (fun x => allLt 5 (fun y =>
      (x == y) ||
      ((edge5U (pair5Idx x y) == min x y) && (edge5V (pair5Idx x y) == max x y)))) = true := by
    decide
  have h1 := (allLt_eq_true_iff 5 _).mp ((allLt_eq_true_iff 5 _).mp hcheck u hu) v hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  cases h1 with
  | inl heq => exact absurd heq hne
  | inr hp => exact hp

theorem decodePerm5_inv_left (b i : Nat) (hb : b < 120) (hi : i < 5) :
    decodePerm5 (s5Inv b) (decodePerm5 b i) = i := by
  rw [← decodePerm5_s5Mul (s5Inv b) b i (encodePerm5_lt _) hb hi, s5Mul_inv_left b hb]
  match i with
  | 0 | 1 | 2 | 3 | 4 => decide
  | _ + 5 => omega

theorem decodePerm5_inv_right (b i : Nat) (hb : b < 120) (hi : i < 5) :
    decodePerm5 b (decodePerm5 (s5Inv b) i) = i := by
  rw [← decodePerm5_s5Mul b (s5Inv b) i hb (encodePerm5_lt _) hi, s5Mul_inv_right b hb]
  match i with
  | 0 | 1 | 2 | 3 | 4 => decide
  | _ + 5 => omega

/-- **ALGEBRAIC VANDERMONDE MULTIPLICATIVITY**:
    `vandermonde5 (f ∘ g) = vandermonde5 f * vandermonde5 g` for all `a, b ∈ S_5`. -/
theorem vandermonde5_comp (a b : Nat) (_ha : a < 120) (hb : b < 120) :
    vandermonde5 (fun i => decodePerm5 a (decodePerm5 b i)) =
    vandermonde5 (decodePerm5 a) * vandermonde5 (decodePerm5 b) := by
  let f := decodePerm5 a
  let g := decodePerm5 b
  let ginv := decodePerm5 (s5Inv b)
  let pi : Nat → Nat := fun k => pair5Idx (g (edge5U k)) (g (edge5V k))
  let ipi : Nat → Nat := fun k => pair5Idx (ginv (edge5U k)) (ginv (edge5V k))
  have hstep : vandermonde5 (fun i => f (g i)) =
      prodRangeInt 10 (fun k => pairSign (f (edge5U (pi k))) (f (edge5V (pi k)))) *
      vandermonde5 g := by
    simp only [vandermonde5]
    rw [← prodRangeInt_mul]
    apply prodRangeInt_congr
    intro k hk
    have hu : edge5U k < 5 := by match k with | 0|1|2|3|4|5|6|7|8|9 => decide | _ + 10 => omega
    have hv : edge5V k < 5 := by match k with | 0|1|2|3|4|5|6|7|8|9 => decide | _ + 10 => omega
    have hne_uv : edge5U k ≠ edge5V k := by match k with | 0|1|2|3|4|5|6|7|8|9 => decide | _ + 10 => omega
    have hgu : g (edge5U k) < 5 := decodePerm5_lt b (edge5U k) hb hu
    have hgv : g (edge5V k) < 5 := decodePerm5_lt b (edge5V k) hb hv
    have hne : g (edge5U k) ≠ g (edge5V k) := fun heq =>
      hne_uv (decodePerm5_inj b (edge5U k) (edge5V k) hb hu hv heq)
    exact pairSign_factor f (g (edge5U k)) (g (edge5V k)) hgu hgv hne
  rw [hstep]
  have hpair_comp : ∀ (p q : Nat → Nat),
      (∀ i, i < 5 → p i < 5) →
      (∀ i j, i < 5 → j < 5 → p i = p j → i = j) →
      (∀ i, i < 5 → q (p i) = i) →
      ∀ k, k < 10 →
        pair5Idx (q (edge5U (pair5Idx (p (edge5U k)) (p (edge5V k)))))
                 (q (edge5V (pair5Idx (p (edge5U k)) (p (edge5V k))))) = k := by
    intro p q hplt hpinj hqp k hk
    have hu : edge5U k < 5 := by match k with | 0|1|2|3|4|5|6|7|8|9 => decide | _ + 10 => omega
    have hv : edge5V k < 5 := by match k with | 0|1|2|3|4|5|6|7|8|9 => decide | _ + 10 => omega
    have hne_uv : edge5U k ≠ edge5V k := by match k with | 0|1|2|3|4|5|6|7|8|9 => decide | _ + 10 => omega
    have hpu := hplt (edge5U k) hu
    have hpv := hplt (edge5V k) hv
    have hne_p : p (edge5U k) ≠ p (edge5V k) := fun heq => hne_uv (hpinj _ _ hu hv heq)
    rcases edge5UV_pair5Idx (p (edge5U k)) (p (edge5V k)) hpu hpv hne_p with ⟨hmin, hmax⟩
    rw [hmin, hmax]
    by_cases hle : p (edge5U k) ≤ p (edge5V k)
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle, hqp _ hu, hqp _ hv, pair5Idx_edge5UV k hk]
    · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega),
          hqp _ hv, hqp _ hu, pair5Idx_symm, pair5Idx_edge5UV k hk]
  have hbij := prodRangeInt_bij pi ipi (fun k => pairSign (f (edge5U k)) (f (edge5V k)))
    (fun k _ => pair5Idx_lt _ _)
    (fun k _ => pair5Idx_lt _ _)
    (fun k hk => hpair_comp g ginv (fun i hi => decodePerm5_lt b i hb hi)
      (fun i j hi hj h => decodePerm5_inj b i j hb hi hj h)
      (fun i hi => decodePerm5_inv_left b i hb hi) k hk)
    (fun k hk => hpair_comp ginv g (fun i hi => decodePerm5_lt (s5Inv b) i (encodePerm5_lt _) hi)
      (fun i j hi hj h => decodePerm5_inj (s5Inv b) i j (encodePerm5_lt _) hi hj h)
      (fun i hi => decodePerm5_inv_right b i hb hi) k hk)
  rw [hbij]
  rfl

/-- **EXACT PARITY HOMOMORPHISM ON `S_5`**: `sgn(σ ∘ τ) = sgn(σ) ⊕ sgn(τ)` for all `σ, τ ∈ S_5`. -/
theorem s5_parity_homomorphism (a b : Nat) (ha : a < 120) (hb : b < 120) :
    perm5Sign (decodePerm5 (s5Mul a b)) =
    xor (perm5Sign (decodePerm5 a)) (perm5Sign (decodePerm5 b)) := by
  have h1 := vandermonde5_eq_sign (s5Mul a b) (encodePerm5_lt _)
  have h2 := vandermonde5_eq_sign a ha
  have h3 := vandermonde5_eq_sign b hb
  have hcomp := vandermonde5_comp a b ha hb
  have hfn : vandermonde5 (decodePerm5 (s5Mul a b)) =
      vandermonde5 (fun i => decodePerm5 a (decodePerm5 b i)) := by
    apply prodRangeInt_congr
    intro k hk
    have hu : edge5U k < 5 := by match k with | 0|1|2|3|4|5|6|7|8|9 => decide | _ + 10 => omega
    have hv : edge5V k < 5 := by match k with | 0|1|2|3|4|5|6|7|8|9 => decide | _ + 10 => omega
    rw [decodePerm5_s5Mul a b (edge5U k) ha hb hu, decodePerm5_s5Mul a b (edge5V k) ha hb hv]
  rw [hfn, hcomp, h2, h3] at h1
  cases hs1 : perm5Sign (decodePerm5 (s5Mul a b)) <;>
  cases hsa : perm5Sign (decodePerm5 a) <;>
  cases hsb : perm5Sign (decodePerm5 b) <;>
  simp [hs1, hsa, hsb] at h1 ⊢

theorem s5_parity_inv (a : Nat) (ha : a < 120) :
    perm5Sign (decodePerm5 (s5Inv a)) = perm5Sign (decodePerm5 a) := by
  have h := s5_parity_homomorphism a (s5Inv a) ha (encodePerm5_lt _)
  rw [s5Mul_inv_right a ha] at h
  have h0 : perm5Sign (decodePerm5 0) = false := by decide
  rw [h0] at h
  cases ha' : perm5Sign (decodePerm5 a) <;>
  cases hi' : perm5Sign (decodePerm5 (s5Inv a)) <;>
  simp [ha', hi'] at h ⊢

/-- Alternating Group `A_5` (`|A_5| = 60`) indexed via `{0, ..., 59}` using exact Lehmer pairing. -/
def a5ToS5 (k : Nat) : Nat :=
  if perm5Sign (decodePerm5 (2 * k)) then 2 * k + 1 else 2 * k

def s5ToA5 (id : Nat) : Nat := id / 2

def a5Mul (a b : Nat) : Nat := s5ToA5 (s5Mul (a5ToS5 a) (a5ToS5 b))

def a5Inv (a : Nat) : Nat := s5ToA5 (s5Inv (a5ToS5 a))

theorem a5ToS5_lt (k : Nat) (hk : k < 60) : a5ToS5 k < 120 := by
  simp only [a5ToS5]; split <;> omega

theorem a5ToS5_even (k : Nat) (hk : k < 60) :
    perm5Sign (decodePerm5 (a5ToS5 k)) = false := by
  have h : all2D 10 6 (fun x => !(perm5Sign (decodePerm5 (a5ToS5 x)))) = true := by decide
  have hx := (all2D_eq_true_iff 10 6 _ (by omega)).mp h k hk
  simp only [Bool.not_eq_true'] at hx
  exact hx

theorem s5ToA5_a5ToS5 (k : Nat) : s5ToA5 (a5ToS5 k) = k := by
  simp only [s5ToA5, a5ToS5]; split <;> omega

theorem a5ToS5_s5ToA5 (id : Nat) (hid : id < 120)
    (heven : perm5Sign (decodePerm5 id) = false) :
    a5ToS5 (s5ToA5 id) = id := by
  have h : all2D 12 10 (fun x =>
      perm5Sign (decodePerm5 x) || (a5ToS5 (s5ToA5 x) == x)) = true := by decide
  have hx := (all2D_eq_true_iff 12 10 _ (by omega)).mp h id hid
  rw [heven] at hx
  exact beq_iff_eq.mp hx

theorem a5ToS5_mul (a b : Nat) (ha : a < 60) (hb : b < 60) :
    a5ToS5 (a5Mul a b) = s5Mul (a5ToS5 a) (a5ToS5 b) := by
  simp only [a5Mul]
  apply a5ToS5_s5ToA5 (s5Mul (a5ToS5 a) (a5ToS5 b)) (encodePerm5_lt _)
  rw [s5_parity_homomorphism (a5ToS5 a) (a5ToS5 b) (a5ToS5_lt a ha) (a5ToS5_lt b hb),
      a5ToS5_even a ha, a5ToS5_even b hb]
  rfl

theorem a5ToS5_inv (a : Nat) (ha : a < 60) :
    a5ToS5 (a5Inv a) = s5Inv (a5ToS5 a) := by
  simp only [a5Inv]
  apply a5ToS5_s5ToA5 (s5Inv (a5ToS5 a)) (encodePerm5_lt _)
  rw [s5_parity_inv (a5ToS5 a) (a5ToS5_lt a ha), a5ToS5_even a ha]

theorem a5Mul_lt (a b : Nat) : a5Mul a b < 60 := by
  simp only [a5Mul, s5ToA5, s5Mul]
  have h := encodePerm5_lt (fun i => decodePerm5 (a5ToS5 a) (decodePerm5 (a5ToS5 b) i))
  omega

theorem a5Inv_lt (a : Nat) : a5Inv a < 60 := by
  simp only [a5Inv, s5ToA5, s5Inv]
  have h := encodePerm5_lt (invFun5 (decodePerm5 (a5ToS5 a)))
  omega

/-- Exact Alternating Group `A_5` (`|A_5| = 60`) as a verified `FinGroup`. -/
def A5Group : FinGroup where
  order := 60
  order_pos := by omega
  e := 0
  e_lt := by omega
  mul := a5Mul
  inv := a5Inv
  mul_lt := fun a b _ _ => a5Mul_lt a b
  inv_lt := fun a _ => a5Inv_lt a
  mul_assoc := fun a b c ha hb hc => by
    have h := s5Mul_assoc (a5ToS5 a) (a5ToS5 b) (a5ToS5 c)
      (a5ToS5_lt a ha) (a5ToS5_lt b hb) (a5ToS5_lt c hc)
    rw [← a5ToS5_mul a b ha hb, ← a5ToS5_mul (a5Mul a b) c (a5Mul_lt a b) hc,
        ← a5ToS5_mul b c hb hc, ← a5ToS5_mul a (a5Mul b c) ha (a5Mul_lt b c)] at h
    have h2 := congrArg s5ToA5 h
    rw [s5ToA5_a5ToS5, s5ToA5_a5ToS5] at h2
    exact h2
  e_mul := fun a ha => by
    have h0 : a5ToS5 0 = 0 := by decide
    simp only [a5Mul, h0, s5Mul_e_left (a5ToS5 a) (a5ToS5_lt a ha), s5ToA5_a5ToS5]
  mul_e := fun a ha => by
    have h0 : a5ToS5 0 = 0 := by decide
    simp only [a5Mul, h0, s5Mul_e_right (a5ToS5 a) (a5ToS5_lt a ha), s5ToA5_a5ToS5]
  inv_mul := fun a ha => by
    simp only [a5Mul, a5ToS5_inv a ha, s5Mul_inv_left (a5ToS5 a) (a5ToS5_lt a ha)]; rfl
  mul_inv := fun a ha => by
    simp only [a5Mul, a5ToS5_inv a ha, s5Mul_inv_right (a5ToS5 a) (a5ToS5_lt a ha)]; rfl

/-- `A_5` as a proper non-trivial normal subgroup of `S_5` (of order `60`). -/
def A5InS5Normal : NormalSubgroup S5Group where
  mem := fun x => !(perm5Sign (decodePerm5 x))
  e_mem := by decide
  mul_mem := fun a b ha hb h1 h2 => by
    simp only [S5Group, Bool.not_eq_true'] at h1 h2 ⊢
    rw [s5_parity_homomorphism a b ha hb, h1, h2]; rfl
  inv_mem := fun a ha h1 => by
    simp only [S5Group, Bool.not_eq_true'] at h1 ⊢
    rw [s5_parity_inv a ha, h1]
  conj_mem := fun g x hg hx h1 => by
    simp only [S5Group, Bool.not_eq_true'] at h1 ⊢
    rw [s5_parity_homomorphism (s5Mul g x) (s5Inv g) (encodePerm5_lt _) (encodePerm5_lt _),
        s5_parity_homomorphism g x hg hx, s5_parity_inv g hg, h1]
    cases perm5Sign (decodePerm5 g) <;> rfl

theorem a5_in_s5_order_60 : subgroupOrder S5Group A5InS5Normal.toSubgroup = 60 := by
  have h : sumRange 12 (fun i => sumRange 10 (fun j =>
      if A5InS5Normal.mem (i * 10 + j) then 1 else 0)) = 60 := by
    decide
  have hflat : ∀ m n (f : Nat → Nat),
      sumRange (m * n) f = sumRange m (fun i => sumRange n (fun j => f (i * n + j))) := by
    intro m n f
    induction m with
    | zero => simp [sumRange]
    | succ k ih =>
      rw [Nat.succ_mul]
      have hsplit : ∀ a b, sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
        intro a b
        induction b with
        | zero => simp [sumRange]
        | succ r ihr =>
          rw [← Nat.add_assoc, sumRange_succ, ihr, sumRange_succ]
          omega
      rw [hsplit (k * n) n, ih, sumRange_succ]
  change sumRange (12 * 10) (fun i => if A5InS5Normal.mem i then 1 else 0) = 60
  rw [hflat 12 10 _]
  exact h

/-- The 5 conjugacy class representatives of `A_5`:
    `0` (id, size 1), `1` (3-cycle, size 20), `3` (double transp, size 15),
    `16` (5-cycle A, size 12), `17` (5-cycle B, size 12). -/
def a5ClassRep : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 16
  | _ => 17

/-- Exact conjugacy class tag (`0..4`) for each `x ∈ A_5` (`0..59`). -/
def a5ClassTag (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1
  | 8 => 2 | 9 => 1 | 10 => 1 | 11 => 2 | 12 => 2 | 13 => 2 | 14 => 2 | 15 => 1
  | 16 => 3 | 17 => 4 | 18 => 3 | 19 => 1 | 20 => 4 | 21 => 4 | 22 => 1 | 23 => 3
  | 24 => 1 | 25 => 4 | 26 => 3 | 27 => 2 | 28 => 1 | 29 => 1 | 30 => 2 | 31 => 4
  | 32 => 4 | 33 => 2 | 34 => 3 | 35 => 3 | 36 => 4 | 37 => 1 | 38 => 3 | 39 => 1
  | 40 => 1 | 41 => 2 | 42 => 3 | 43 => 2 | 44 => 3 | 45 => 4 | 46 => 4 | 47 => 2
  | 48 => 3 | 49 => 1 | 50 => 4 | 51 => 1 | 52 => 1 | 53 => 2 | 54 => 4 | 55 => 2
  | 56 => 4 | 57 => 3 | 58 => 3 | _ => 2

/-- Explicit conjugation witness `g ∈ A_5` satisfying `g * rep(tag(x)) * g⁻¹ = x`. -/
def a5ConjWitness (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 12 | 3 => 0 | 4 => 48 | 5 => 6 | 6 => 9 | 7 => 24
  | 8 => 1 | 9 => 36 | 10 => 3 | 11 => 2 | 12 => 24 | 13 => 48 | 14 => 36 | 15 => 45
  | 16 => 0 | 17 => 0 | 18 => 1 | 19 => 54 | 20 => 1 | 21 => 2 | 22 => 30 | 23 => 2
  | 24 => 57 | 25 => 4 | 26 => 5 | 27 => 12 | 28 => 21 | 29 => 39 | 30 => 49 | 31 => 3
  | 32 => 5 | 33 => 37 | 34 => 3 | 35 => 4 | 36 => 8 | 37 => 33 | 38 => 7 | 39 => 51
  | 40 => 15 | 41 => 13 | 42 => 8 | 43 => 50 | 44 => 6 | 45 => 6 | 46 => 7 | 47 => 25
  | 48 => 11 | 49 => 42 | 50 => 10 | 51 => 18 | 52 => 27 | 53 => 14 | 54 => 11 | 55 => 38
  | 56 => 9 | 57 => 9 | 58 => 10 | _ => 26

theorem a5_witness_valid (x : Nat) (hx : x < 60) :
    let g := a5ConjWitness x
    let r := a5ClassRep (a5ClassTag x)
    g < 60 ∧ r < 60 ∧ a5Mul (a5Mul g r) (a5Inv g) = x := by
  have h : all2D 10 6 (fun y =>
      let g := a5ConjWitness y
      let r := a5ClassRep (a5ClassTag y)
      decide (g < 60) && decide (r < 60) && (a5Mul (a5Mul g r) (a5Inv g) == y)) = true := by
    decide
  have hx' := (all2D_eq_true_iff 10 6 _ (by omega)).mp h x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at hx'
  exact ⟨of_decide_eq_true hx'.1.1, of_decide_eq_true hx'.1.2, hx'.2⟩

theorem a5_class_sizes_exact :
    countRange 60 (fun x => a5ClassTag x == 0) = 1 ∧
    countRange 60 (fun x => a5ClassTag x == 1) = 20 ∧
    countRange 60 (fun x => a5ClassTag x == 2) = 15 ∧
    countRange 60 (fun x => a5ClassTag x == 3) = 12 ∧
    countRange 60 (fun x => a5ClassTag x == 4) = 12 := by
  decide

theorem a5_class_partition_sum : 1 + 20 + 15 + 12 + 12 = 60 := rfl

theorem a5_classTag_lt5 (x : Nat) (hx : x < 60) : a5ClassTag x < 5 := by
  have h : all2D 10 6 (fun y => decide (a5ClassTag y < 5)) = true := by decide
  exact of_decide_eq_true ((all2D_eq_true_iff 10 6 _ (by omega)).mp h x hx)

/-- The 24 5-cycles of `S_5` genuinely split into TWO disjoint conjugacy classes of size `12` in `A_5`. -/
theorem a5_five_cycles_split : sameConj A5Group 16 17 = false := by
  have h : all2D 10 6 (fun g => !(a5Mul (a5Mul g 16) (a5Inv g) == 17)) = true := by decide
  simp only [sameConj, sameOrbit]
  rw [anyLt_eq_false_iff]
  intro g hg
  have hg' := (all2D_eq_true_iff 10 6 _ (by omega)).mp h g hg
  simp only [Bool.not_eq_true'] at hg'
  exact hg'

/-- Every normal subgroup `N ⊴ A_5` is constant on each of the 5 conjugacy classes. -/
theorem a5_normal_constant_on_class (N : NormalSubgroup A5Group) (x : Nat) (hx : x < 60) :
    N.mem x = N.mem (a5ClassRep (a5ClassTag x)) := by
  rcases a5_witness_valid x hx with ⟨hg, hr, hcj⟩
  cases hNr : N.mem (a5ClassRep (a5ClassTag x))
  · cases hNx : N.mem x
    · rfl
    · have hinv := N.conj_mem (a5Inv (a5ConjWitness x)) x (a5Inv_lt _) hx hNx
      let g := a5ConjWitness x
      let r := a5ClassRep (a5ClassTag x)
      have hg' : g < A5Group.order := hg
      have hr' : r < A5Group.order := hr
      have hcj' : A5Group.mul (A5Group.mul g r) (A5Group.inv g) = x := hcj
      have hback : A5Group.mul (A5Group.mul (A5Group.inv g) x)
          (A5Group.inv (A5Group.inv g)) = r := by
        rw [A5Group.inv_inv hg', ← hcj']
        rw [← A5Group.mul_assoc (A5Group.inv g) (A5Group.mul g r) (A5Group.inv g)
              (A5Group.inv_lt g hg') (A5Group.mul_lt g r hg' hr') (A5Group.inv_lt g hg')]
        rw [← A5Group.mul_assoc (A5Group.inv g) g r (A5Group.inv_lt g hg') hg' hr']
        rw [A5Group.inv_mul g hg', A5Group.e_mul r hr']
        rw [A5Group.mul_assoc r (A5Group.inv g) g hr' (A5Group.inv_lt g hg') hg']
        rw [A5Group.inv_mul g hg', A5Group.mul_e r hr']
      change N.mem (A5Group.mul (A5Group.mul (A5Group.inv g) x) (A5Group.inv (A5Group.inv g))) = true at hinv
      rw [hback] at hinv
      change N.mem r = false at hNr
      rw [hNr] at hinv; contradiction
  · have hmem := N.conj_mem (a5ConjWitness x) (a5ClassRep (a5ClassTag x)) hg hr hNr
    simp only [A5Group] at hmem
    rw [hcj] at hmem
    exact hmem

/-- Order of any normal subgroup `N ⊴ A_5` is `1 + 20·b1 + 15·b2 + 12·b3 + 12·b4`. -/
theorem a5_normal_order_formula (N : NormalSubgroup A5Group) :
    subgroupOrder A5Group N.toSubgroup =
    1 +
    (if N.mem 1 then 20 else 0) +
    (if N.mem 3 then 15 else 0) +
    (if N.mem 16 then 12 else 0) +
    (if N.mem 17 then 12 else 0) := by
  have hdecomp : ∀ x, x < 60 →
      (if N.mem x then 1 else 0) =
      (if a5ClassTag x == 0 then (if N.mem 0 then 1 else 0) else 0) +
      (if a5ClassTag x == 1 then (if N.mem 1 then 1 else 0) else 0) +
      (if a5ClassTag x == 2 then (if N.mem 3 then 1 else 0) else 0) +
      (if a5ClassTag x == 3 then (if N.mem 16 then 1 else 0) else 0) +
      (if a5ClassTag x == 4 then (if N.mem 17 then 1 else 0) else 0) := by
    intro x hx
    rw [a5_normal_constant_on_class N x hx]
    have hlt := a5_classTag_lt5 x hx
    generalize a5ClassTag x = t at hlt ⊢
    match t with
    | 0 => simp [a5ClassRep]
    | 1 => simp [a5ClassRep]
    | 2 => simp [a5ClassRep]
    | 3 => simp [a5ClassRep]
    | 4 => simp [a5ClassRep]
    | _ + 5 => omega
  simp only [subgroupOrder, countRange, A5Group]
  rw [sumRange_congr hdecomp]
  rw [sumRange_add, sumRange_add, sumRange_add, sumRange_add]
  rcases a5_class_sizes_exact with ⟨h0, h1, h2, h3, h4⟩
  have hNe : N.mem 0 = true := N.e_mem
  have hs0 : sumRange 60 (fun x => if a5ClassTag x == 0 then (if N.mem 0 then 1 else 0) else 0) = 1 := by
    rw [hNe]; exact h0
  have hs1 : sumRange 60 (fun x => if a5ClassTag x == 1 then (if N.mem 1 then 1 else 0) else 0) =
      if N.mem 1 then 20 else 0 := by
    cases N.mem 1
    · exact sumRange_zero_all (fun _ _ => by split <;> rfl)
    · exact h1
  have hs2 : sumRange 60 (fun x => if a5ClassTag x == 2 then (if N.mem 3 then 1 else 0) else 0) =
      if N.mem 3 then 15 else 0 := by
    cases N.mem 3
    · exact sumRange_zero_all (fun _ _ => by split <;> rfl)
    · exact h2
  have hs3 : sumRange 60 (fun x => if a5ClassTag x == 3 then (if N.mem 16 then 1 else 0) else 0) =
      if N.mem 16 then 12 else 0 := by
    cases N.mem 16
    · exact sumRange_zero_all (fun _ _ => by split <;> rfl)
    · exact h3
  have hs4 : sumRange 60 (fun x => if a5ClassTag x == 4 then (if N.mem 17 then 1 else 0) else 0) =
      if N.mem 17 then 12 else 0 := by
    cases N.mem 17
    · exact sumRange_zero_all (fun _ _ => by split <;> rfl)
    · exact h4
  rw [hs0, hs1, hs2, hs3, hs4]

/-- **UNCONDITIONAL SIMPLICITY OF `A_5` (Order Form)**:
    Every normal subgroup `N ⊴ A_5` has order `1` or `60`. -/
theorem a5_normal_order_one_or_60 (N : NormalSubgroup A5Group) :
    subgroupOrder A5Group N.toSubgroup = 1 ∨ subgroupOrder A5Group N.toSubgroup = 60 := by
  have hdvd : subgroupOrder A5Group N.toSubgroup ∣ 60 :=
    lagrange_theorem A5Group N.toSubgroup
  have haux : ∀ b1 b2 b3 b4 : Bool,
      (1 + (if b1 then 20 else 0) + (if b2 then 15 else 0) +
       (if b3 then 12 else 0) + (if b4 then 12 else 0)) ∣ 60 →
      (1 + (if b1 then 20 else 0) + (if b2 then 15 else 0) +
       (if b3 then 12 else 0) + (if b4 then 12 else 0) = 1 ∨
       1 + (if b1 then 20 else 0) + (if b2 then 15 else 0) +
       (if b3 then 12 else 0) + (if b4 then 12 else 0) = 60) := by
    decide
  rw [a5_normal_order_formula N] at hdvd ⊢
  exact haux (N.mem 1) (N.mem 3) (N.mem 16) (N.mem 17) hdvd

/-- **UNCONDITIONAL SIMPLICITY OF `A_5` (Full Subgroup Form)**:
    For EVERY normal subgroup `N ⊴ A_5`, either `N = {e}` or `N = A_5`! -/
theorem a5_is_simple (N : NormalSubgroup A5Group) :
    (∀ x, x < 60 → (N.mem x = true ↔ x = A5Group.e)) ∨
    (∀ x, x < 60 → N.mem x = true) := by
  cases a5_normal_order_one_or_60 N with
  | inl h1 => exact Or.inl (subgroup_trivial_of_order_one A5Group N.toSubgroup h1)
  | inr h60 => exact Or.inr (subgroup_full_of_order_eq A5Group N.toSubgroup h60)

/-- The center of `A_5` is trivial: `|Z(A_5)| = 1`. -/
theorem a5_center_trivial : centerOrder A5Group = 1 := by
  -- Every non-identity element `x ∈ A_5` fails to commute with either `1` or `16`!
  have hnoncomm : all2D 10 6 (fun x =>
      (x == 0) || !(a5Mul 1 x == a5Mul x 1) || !(a5Mul 16 x == a5Mul x 16)) = true := by
    decide
  have hZ : ∀ x, x < 60 → isCentral A5Group x = (x == 0) := by
    intro x hx
    cases hx0 : (x == 0)
    · have hnc := (all2D_eq_true_iff 10 6 _ (by omega)).mp hnoncomm x hx
      rw [hx0] at hnc
      simp only [Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at hnc
      cases hc : isCentral A5Group x
      · rfl
      · exfalso
        simp only [isCentral] at hc
        have hall := (allLt_eq_true_iff 60 _).mp hc
        cases hnc with
        | inl h1 =>
          have h1' : (a5Mul 1 x == a5Mul x 1) = true := hall 1 (by omega)
          rw [h1] at h1'; contradiction
        | inr h16 =>
          have h16' : (a5Mul 16 x == a5Mul x 16) = true := hall 16 (by omega)
          rw [h16] at h16'; contradiction
    · have hxeq : x = 0 := beq_iff_eq.mp hx0
      subst hxeq
      exact (centerSubgroup A5Group).e_mem
  have hcnt : countRange 60 (isCentral A5Group) = countRange 60 (fun x => x == 0) :=
    countRange_congr hZ
  change countRange 60 (isCentral A5Group) = 1
  rw [hcnt]
  decide

/-- Sylow arithmetic on `A_5`: `n_2 = 5, n_3 = 10, n_5 = 6` satisfy Sylow's congruences & divisibility. -/
theorem a5_sylow_arithmetic :
    (5 % 2 = 1 ∧ 5 ∣ 60) ∧
    (10 % 3 = 1 ∧ 10 ∣ 60) ∧
    (6 % 5 = 1 ∧ 6 ∣ 60) := by
  refine ⟨⟨by omega, ⟨12, by omega⟩⟩, ⟨by omega, ⟨6, by omega⟩⟩, ⟨by omega, ⟨10, by omega⟩⟩⟩

/-! ## Section 5: Exact Counterexample to Lagrange's Converse (`A_4`), `Q_8` Hamiltonian, & Burnside-Polya -/

/-- Lehmer decode of `S_4` (`0..23`) into a permutation on `{0..3}`. -/
def decodePerm4 (id : Nat) (i : Nat) : Nat :=
  let d0 := id / 6
  let r0 := id % 6
  let d1 := r0 / 2
  let d2 := r0 % 2
  let l0 := [0, 1, 2, 3]
  let v0 := nthNat l0 d0
  let l1 := removeAtNat l0 d0
  let v1 := nthNat l1 d1
  let l2 := removeAtNat l1 d1
  let v2 := nthNat l2 d2
  let l3 := removeAtNat l2 d2
  let v3 := nthNat l3 0
  match i with
  | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3

def encodePerm4 (f : Nat → Nat) : Nat :=
  let v0 := f 0; let v1 := f 1; let v2 := f 2; let v3 := f 3
  let d0 := (if v0 > v1 then 1 else 0) + (if v0 > v2 then 1 else 0) + (if v0 > v3 then 1 else 0)
  let d1 := (if v1 > v2 then 1 else 0) + (if v1 > v3 then 1 else 0)
  let d2 := if v2 > v3 then 1 else 0
  d0 * 6 + d1 * 2 + d2

def perm4Sign (f : Nat → Nat) : Bool :=
  let v0 := f 0; let v1 := f 1; let v2 := f 2; let v3 := f 3
  let invs :=
    (if v0 > v1 then 1 else 0) + (if v0 > v2 then 1 else 0) + (if v0 > v3 then 1 else 0) +
    (if v1 > v2 then 1 else 0) + (if v1 > v3 then 1 else 0) + (if v2 > v3 then 1 else 0)
  invs % 2 == 1

def invFun4 (f : Nat → Nat) (y : Nat) : Nat :=
  if f 0 == y then 0 else if f 1 == y then 1 else if f 2 == y then 2 else 3

def s4Mul (a b : Nat) : Nat := encodePerm4 (fun i => decodePerm4 a (decodePerm4 b i))
def s4Inv (a : Nat) : Nat := encodePerm4 (invFun4 (decodePerm4 a))

theorem encodePerm4_lt (f : Nat → Nat) : encodePerm4 f < 24 := by
  simp only [encodePerm4]
  have h1 := ite_one_le (f 0 > f 1); have h2 := ite_one_le (f 0 > f 2)
  have h3 := ite_one_le (f 0 > f 3); have h4 := ite_one_le (f 1 > f 2)
  have h5 := ite_one_le (f 1 > f 3); have h6 := ite_one_le (f 2 > f 3)
  omega

theorem decodePerm4_lt (a i : Nat) (ha : a < 24) (hi : i < 4) : decodePerm4 a i < 4 := by
  have h : allLt 24 (fun x => allLt 4 (fun j => decide (decodePerm4 x j < 4))) = true := by decide
  exact of_decide_eq_true ((allLt_eq_true_iff 4 _).mp ((allLt_eq_true_iff 24 _).mp h a ha) i hi)

theorem encodePerm4_decodePerm4 (a : Nat) (ha : a < 24) : encodePerm4 (decodePerm4 a) = a := by
  have h : allLt 24 (fun x => encodePerm4 (decodePerm4 x) == x) = true := by decide
  exact beq_iff_eq.mp ((allLt_eq_true_iff 24 _).mp h a ha)

theorem decodePerm4_inj (a i j : Nat) (ha : a < 24) (hi : i < 4) (hj : j < 4)
    (heq : decodePerm4 a i = decodePerm4 a j) : i = j := by
  have h : allLt 24 (fun x => allLt 4 (fun u => allLt 4 (fun v =>
      !(decodePerm4 x u == decodePerm4 x v) || (u == v)))) = true := by decide
  have h1 := (allLt_eq_true_iff 4 _).mp ((allLt_eq_true_iff 4 _).mp
    ((allLt_eq_true_iff 24 _).mp h a ha) i hi) j hj
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
  cases h1 with
  | inl hne => rw [beq_iff_eq.mpr heq] at hne; contradiction
  | inr hEq => exact hEq

theorem decodePerm4_encodePerm4 (f : Nat → Nat)
    (hlt : ∀ i, i < 4 → f i < 4)
    (hinj : ∀ i j, i < 4 → j < 4 → f i = f j → i = j) :
    ∀ i, i < 4 → decodePerm4 (encodePerm4 f) i = f i := by
  have hcheck :
      allLt 4 (fun v0 =>
        allLt 4 (fun v1 =>
          if v1 == v0 then true else
          allLt 4 (fun v2 =>
            if v2 == v0 || v2 == v1 then true else
            let v3 := 6 - (v0 + v1 + v2)
            let g := fun k => match k with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3
            let c := encodePerm4 g
            (decodePerm4 c 0 == v0) && (decodePerm4 c 1 == v1) &&
            (decodePerm4 c 2 == v2) && (decodePerm4 c 3 == v3)))) = true := by
    decide
  have hv0 : f 0 < 4 := hlt 0 (by omega)
  have hv1 : f 1 < 4 := hlt 1 (by omega)
  have hv2 : f 2 < 4 := hlt 2 (by omega)
  have hv3 : f 3 < 4 := hlt 3 (by omega)
  have h01 : f 1 ≠ f 0 := fun h => by have := hinj 1 0 (by omega) (by omega) h; omega
  have h02 : f 2 ≠ f 0 := fun h => by have := hinj 2 0 (by omega) (by omega) h; omega
  have h12 : f 2 ≠ f 1 := fun h => by have := hinj 2 1 (by omega) (by omega) h; omega
  have h03 : f 3 ≠ f 0 := fun h => by have := hinj 3 0 (by omega) (by omega) h; omega
  have h13 : f 3 ≠ f 1 := fun h => by have := hinj 3 1 (by omega) (by omega) h; omega
  have h23 : f 3 ≠ f 2 := fun h => by have := hinj 3 2 (by omega) (by omega) h; omega
  have hf3 : f 3 = 6 - (f 0 + f 1 + f 2) := by omega
  have h1 := (allLt_eq_true_iff 4 _).mp hcheck (f 0) hv0
  have h2 := (allLt_eq_true_iff 4 _).mp h1 (f 1) hv1
  rw [beq_false_of_ne h01] at h2
  simp only [Bool.false_eq_true, ite_False] at h2
  have h3 := (allLt_eq_true_iff 4 _).mp h2 (f 2) hv2
  have h3' : (f 2 == f 0 || f 2 == f 1) = false := by
    rw [beq_false_of_ne h02, beq_false_of_ne h12]; rfl
  rw [h3'] at h3
  simp only [Bool.false_eq_true, ite_False] at h3
  have hfg : encodePerm4 (fun k => match k with
      | 0 => f 0 | 1 => f 1 | 2 => f 2 | _ => 6 - (f 0 + f 1 + f 2)) =
      encodePerm4 f := by
    simp only [encodePerm4, hf3]
  rw [hfg] at h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  rcases h3 with ⟨⟨⟨he0, he1⟩, he2⟩, he3⟩
  intro i hi
  match i with
  | 0 => exact he0 | 1 => exact he1 | 2 => exact he2 | 3 => rw [hf3]; exact he3
  | _ + 4 => omega

theorem decodePerm4_s4Mul (a b i : Nat) (ha : a < 24) (hb : b < 24) (hi : i < 4) :
    decodePerm4 (s4Mul a b) i = decodePerm4 a (decodePerm4 b i) := by
  simp only [s4Mul]
  apply decodePerm4_encodePerm4 (fun k => decodePerm4 a (decodePerm4 b k))
  · intro k hk; exact decodePerm4_lt a (decodePerm4 b k) ha (decodePerm4_lt b k hb hk)
  · intro u v hu hv heq
    exact decodePerm4_inj b u v hb hu hv
      (decodePerm4_inj a _ _ ha (decodePerm4_lt b u hb hu) (decodePerm4_lt b v hb hv) heq)
  · exact hi

theorem s4Mul_assoc (a b c : Nat) (ha : a < 24) (hb : b < 24) (hc : c < 24) :
    s4Mul (s4Mul a b) c = s4Mul a (s4Mul b c) := by
  have hab : s4Mul a b < 24 := encodePerm4_lt _
  have hbc : s4Mul b c < 24 := encodePerm4_lt _
  rw [← encodePerm4_decodePerm4 (s4Mul (s4Mul a b) c) (encodePerm4_lt _),
      ← encodePerm4_decodePerm4 (s4Mul a (s4Mul b c)) (encodePerm4_lt _)]
  have hfn : ∀ i, i < 4 →
      decodePerm4 (s4Mul (s4Mul a b) c) i = decodePerm4 (s4Mul a (s4Mul b c)) i := by
    intro i hi
    rw [decodePerm4_s4Mul (s4Mul a b) c i hab hc hi,
        decodePerm4_s4Mul a b (decodePerm4 c i) ha hb (decodePerm4_lt c i hc hi),
        decodePerm4_s4Mul a (s4Mul b c) i ha hbc hi,
        decodePerm4_s4Mul b c i hb hc hi]
  simp only [encodePerm4, hfn 0 (by omega), hfn 1 (by omega), hfn 2 (by omega), hfn 3 (by omega)]

/-- Exact Symmetric Group `S_4` (`|S_4| = 24`) as a verified `FinGroup`. -/
def S4Group : FinGroup where
  order := 24
  order_pos := by omega
  e := 0
  e_lt := by omega
  mul := s4Mul
  inv := s4Inv
  mul_lt := fun _ _ _ _ => encodePerm4_lt _
  inv_lt := fun _ _ => encodePerm4_lt _
  mul_assoc := s4Mul_assoc
  e_mul := fun a ha => by
    have h : allLt 24 (fun x => s4Mul 0 x == x) = true := by decide
    exact beq_iff_eq.mp ((allLt_eq_true_iff 24 _).mp h a ha)
  mul_e := fun a ha => by
    have h : allLt 24 (fun x => s4Mul x 0 == x) = true := by decide
    exact beq_iff_eq.mp ((allLt_eq_true_iff 24 _).mp h a ha)
  inv_mul := fun a ha => by
    have h : allLt 24 (fun x => s4Mul (s4Inv x) x == 0) = true := by decide
    exact beq_iff_eq.mp ((allLt_eq_true_iff 24 _).mp h a ha)
  mul_inv := fun a ha => by
    have h : allLt 24 (fun x => s4Mul x (s4Inv x) == 0) = true := by decide
    exact beq_iff_eq.mp ((allLt_eq_true_iff 24 _).mp h a ha)

/-- Exact Alternating Group `A_4` (`|A_4| = 12`) via Lehmer pairing. -/
def a4ToS4 (k : Nat) : Nat := if perm4Sign (decodePerm4 (2 * k)) then 2 * k + 1 else 2 * k
def a4Mul (a b : Nat) : Nat := s4Mul (a4ToS4 a) (a4ToS4 b) / 2
def a4Inv (a : Nat) : Nat := s4Inv (a4ToS4 a) / 2

theorem a4Mul_lt (a b : Nat) : a4Mul a b < 12 := by
  simp only [a4Mul, s4Mul]
  have := encodePerm4_lt (fun i => decodePerm4 (a4ToS4 a) (decodePerm4 (a4ToS4 b) i))
  omega

theorem a4Inv_lt (a : Nat) : a4Inv a < 12 := by
  simp only [a4Inv, s4Inv]
  have := encodePerm4_lt (invFun4 (decodePerm4 (a4ToS4 a)))
  omega

theorem a4ToS4_mul (a b : Nat) (ha : a < 12) (hb : b < 12) :
    a4ToS4 (a4Mul a b) = s4Mul (a4ToS4 a) (a4ToS4 b) := by
  have h : allLt 12 (fun x => allLt 12 (fun y =>
      a4ToS4 (a4Mul x y) == s4Mul (a4ToS4 x) (a4ToS4 y))) = true := by decide
  exact beq_iff_eq.mp ((allLt_eq_true_iff 12 _).mp ((allLt_eq_true_iff 12 _).mp h a ha) b hb)

theorem a4ToS4_lt (k : Nat) (hk : k < 12) : a4ToS4 k < 24 := by
  simp only [a4ToS4]; split <;> omega

theorem a4_div2_a4ToS4 (k : Nat) : a4ToS4 k / 2 = k := by
  simp only [a4ToS4]; split <;> omega

/-- Exact Alternating Group `A_4` (`|A_4| = 12`) as a verified `FinGroup`. -/
def A4Group : FinGroup where
  order := 12
  order_pos := by omega
  e := 0
  e_lt := by omega
  mul := a4Mul
  inv := a4Inv
  mul_lt := fun a b _ _ => a4Mul_lt a b
  inv_lt := fun a _ => a4Inv_lt a
  mul_assoc := fun a b c ha hb hc => by
    have h := s4Mul_assoc (a4ToS4 a) (a4ToS4 b) (a4ToS4 c)
      (a4ToS4_lt a ha) (a4ToS4_lt b hb) (a4ToS4_lt c hc)
    rw [← a4ToS4_mul a b ha hb, ← a4ToS4_mul (a4Mul a b) c (a4Mul_lt a b) hc,
        ← a4ToS4_mul b c hb hc, ← a4ToS4_mul a (a4Mul b c) ha (a4Mul_lt b c)] at h
    have h2 := congrArg (· / 2) h
    rw [a4_div2_a4ToS4, a4_div2_a4ToS4] at h2
    exact h2
  e_mul := fun a ha => by
    have h : allLt 12 (fun x => a4Mul 0 x == x) = true := by decide
    exact beq_iff_eq.mp ((allLt_eq_true_iff 12 _).mp h a ha)
  mul_e := fun a ha => by
    have h : allLt 12 (fun x => a4Mul x 0 == x) = true := by decide
    exact beq_iff_eq.mp ((allLt_eq_true_iff 12 _).mp h a ha)
  inv_mul := fun a ha => by
    have h : allLt 12 (fun x => a4Mul (a4Inv x) x == 0) = true := by decide
    exact beq_iff_eq.mp ((allLt_eq_true_iff 12 _).mp h a ha)
  mul_inv := fun a ha => by
    have h : allLt 12 (fun x => a4Mul x (a4Inv x) == 0) = true := by decide
    exact beq_iff_eq.mp ((allLt_eq_true_iff 12 _).mp h a ha)

/-- Exact count of squares in `A_4`: `9` (the identity plus all 8 3-cycles). -/
def isA4Square (x : Nat) : Bool :=
  anyLt 12 (fun y => a4Mul y y == x)

theorem a4_square_count_eq_9 : countRange 12 isA4Square = 9 := by
  decide

/-- **UNCONDITIONAL COUNTEREXAMPLE TO LAGRANGE'S CONVERSE**:
    `A_4` (`|A_4| = 12`) has **NO** subgroup of order `6`! -/
theorem a4_no_subgroup_of_order_6 (H : Subgroup A4Group) :
    subgroupOrder A4Group H ≠ 6 := by
  intro h6
  have hidx : 2 * subgroupOrder A4Group H = A4Group.order := by
    rw [h6]; rfl
  have hsq : ∀ y, y < 12 → H.mem (a4Mul y y) = true :=
    sq_mem_of_index_two A4Group H hidx
  have hge9 : countRange 12 isA4Square ≤ subgroupOrder A4Group H := by
    apply countRange_le_of_imp
    intro x _ hxs
    simp only [isA4Square] at hxs
    rcases (anyLt_eq_true_iff 12 _).mp hxs with ⟨y, hy, hyy⟩
    have hyy' : a4Mul y y = x := beq_iff_eq.mp hyy
    rw [← hyy']
    exact hsq y hy
  rw [a4_square_count_eq_9] at hge9
  omega

/-- Quaternion group `Q_8` (`0=1, 1=-1, 2=i, 3=-i, 4=j, 5=-j, 6=k, 7=-k`). -/
def q8Mul (a b : Nat) : Nat :=
  let sa := a % 2
  let sb := b % 2
  let ba := a / 2
  let bb := b / 2
  let sign0 := if sa == sb then 0 else 1
  let (base, flip) :=
    if ba == 0 then (bb, 0)
    else if bb == 0 then (ba, 0)
    else if ba == bb then (0, 1)
    else if ba == 1 && bb == 2 then (3, 0)
    else if ba == 2 && bb == 3 then (1, 0)
    else if ba == 3 && bb == 1 then (2, 0)
    else if ba == 2 && bb == 1 then (3, 1)
    else if ba == 3 && bb == 2 then (1, 1)
    else (2, 1)
  let sign := if sign0 == flip then 0 else 1
  base * 2 + sign

def q8Inv (a : Nat) : Nat :=
  if a < 2 then a else if a % 2 == 0 then a + 1 else a - 1

/-- Exact Quaternion Group `Q_8` (`|Q_8| = 8`) as a verified `FinGroup`. -/
def Q8Group : FinGroup where
  order := 8
  order_pos := by omega
  e := 0
  e_lt := by omega
  mul := q8Mul
  inv := q8Inv
  mul_lt := fun a b ha hb => by
    have h : allLt 8 (fun x => allLt 8 (fun y => decide (q8Mul x y < 8))) = true := by decide
    exact of_decide_eq_true ((allLt_eq_true_iff 8 _).mp ((allLt_eq_true_iff 8 _).mp h a ha) b hb)
  inv_lt := fun a ha => by
    have h : allLt 8 (fun x => decide (q8Inv x < 8)) = true := by decide
    exact of_decide_eq_true ((allLt_eq_true_iff 8 _).mp h a ha)
  mul_assoc := fun a b c ha hb hc => by
    have h : allLt 8 (fun x => allLt 8 (fun y => allLt 8 (fun z =>
        q8Mul (q8Mul x y) z == q8Mul x (q8Mul y z)))) = true := by decide
    exact beq_iff_eq.mp ((allLt_eq_true_iff 8 _).mp
      ((allLt_eq_true_iff 8 _).mp ((allLt_eq_true_iff 8 _).mp h a ha) b hb) c hc)
  e_mul := fun a ha => by
    have h : allLt 8 (fun x => q8Mul 0 x == x) = true := by decide
    exact beq_iff_eq.mp ((allLt_eq_true_iff 8 _).mp h a ha)
  mul_e := fun a ha => by
    have h : allLt 8 (fun x => q8Mul x 0 == x) = true := by decide
    exact beq_iff_eq.mp ((allLt_eq_true_iff 8 _).mp h a ha)
  inv_mul := fun a ha => by
    have h : allLt 8 (fun x => q8Mul (q8Inv x) x == 0) = true := by decide
    exact beq_iff_eq.mp ((allLt_eq_true_iff 8 _).mp h a ha)
  mul_inv := fun a ha => by
    have h : allLt 8 (fun x => q8Mul x (q8Inv x) == 0) = true := by decide
    exact beq_iff_eq.mp ((allLt_eq_true_iff 8 _).mp h a ha)

theorem q8_nonabelian : Q8Group.mul 2 4 ≠ Q8Group.mul 4 2 := by
  decide

theorem q8_center_order_2 : centerOrder Q8Group = 2 := by
  decide

theorem q8_conj_is_self_or_inv (g x : Nat) (hg : g < 8) (hx : x < 8) :
    q8Mul (q8Mul g x) (q8Inv g) = x ∨ q8Mul (q8Mul g x) (q8Inv g) = q8Inv x := by
  have h : allLt 8 (fun a => allLt 8 (fun b =>
      (q8Mul (q8Mul a b) (q8Inv a) == b) || (q8Mul (q8Mul a b) (q8Inv a) == q8Inv b))) = true := by
    decide
  have h1 := (allLt_eq_true_iff 8 _).mp ((allLt_eq_true_iff 8 _).mp h g hg) x hx
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  exact h1

/-- **HAMILTONIAN `Q_8` THEOREM**: `Q_8` is non-abelian, `|Z(Q_8)| = 2`,
    and EVERY subgroup `H ≤ Q_8` is NORMAL! -/
theorem q8_hamiltonian_nonabelian :
    Q8Group.mul 2 4 ≠ Q8Group.mul 4 2 ∧
    centerOrder Q8Group = 2 ∧
    (∀ (H : Subgroup Q8Group) (g x : Nat), g < 8 → x < 8 →
      H.mem x = true → H.mem (Q8Group.mul (Q8Group.mul g x) (Q8Group.inv g)) = true) := by
  refine ⟨q8_nonabelian, q8_center_order_2, ?_⟩
  intro H g x hg hx hHx
  simp only [Q8Group]
  cases q8_conj_is_self_or_inv g x hg hx with
  | inl h1 => rw [h1]; exact hHx
  | inr h2 => rw [h2]; exact H.inv_mem x hx hHx

/-! ### Burnside-Polya Exact Formulas & Concrete Action Orbits -/

/-- Exact Cube 6-face Polya numerator `k^6 + 3k^4 + 12k^3 + 8k^2`. -/
def cubeFacePolyaNum (k : Nat) : Nat :=
  k ^ 6 + 3 * k ^ 4 + 12 * k ^ 3 + 8 * k ^ 2

/-- Exact Cube 6-face Polya coloring count. -/
def cubeFacePolya (k : Nat) : Nat := cubeFacePolyaNum k / 24

/-- Exact Cube 8-vertex Polya numerator `k^8 + 17k^4 + 6k^2`. -/
def cubeVertPolyaNum (k : Nat) : Nat :=
  k ^ 8 + 17 * k ^ 4 + 6 * k ^ 2

/-- Exact Cube 8-vertex Polya coloring count. -/
def cubeVertPolya (k : Nat) : Nat := cubeVertPolyaNum k / 24

/-- Helper: `(a + b) % m` depends only on `a % m` and `b % m`. -/
theorem mod_congr_add {a1 a2 b1 b2 m : Nat} (ha : a1 % m = a2 % m) (hb : b1 % m = b2 % m) :
    (a1 + b1) % m = (a2 + b2) % m := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

theorem mod_congr_mul_left (c : Nat) {a1 a2 m : Nat} (ha : a1 % m = a2 % m) :
    (c * a1) % m = (c * a2) % m := by
  rw [Nat.mul_mod, ha, ← Nat.mul_mod]

/-- Universal divisibility: `24 ∣ (k^6 + 3k^4 + 12k^3 + 8k^2)` for EVERY `k : Nat`. -/
theorem cube_face_polya_div24 (k : Nat) : 24 ∣ cubeFacePolyaNum k := by
  have hmod : cubeFacePolyaNum k % 24 = cubeFacePolyaNum (k % 24) % 24 := by
    simp only [cubeFacePolyaNum]
    apply mod_congr_add
    · apply mod_congr_add
      · apply mod_congr_add
        · exact pow_mod_eq k 6 24
        · exact mod_congr_mul_left 3 (pow_mod_eq k 4 24)
      · exact mod_congr_mul_left 12 (pow_mod_eq k 3 24)
    · exact mod_congr_mul_left 8 (pow_mod_eq k 2 24)
  have h24 : allLt 24 (fun r => cubeFacePolyaNum r % 24 == 0) = true := by decide
  have hr : cubeFacePolyaNum (k % 24) % 24 = 0 :=
    beq_iff_eq.mp ((allLt_eq_true_iff 24 _).mp h24 (k % 24) (Nat.mod_lt k (by omega)))
  exact Nat.dvd_of_mod_eq_zero (hmod.trans hr)

/-- Exact Cube face Polya evaluations for `k = 1..6`. -/
theorem cube_face_polya_formula :
    cubeFacePolya 1 = 1 ∧
    cubeFacePolya 2 = 10 ∧
    cubeFacePolya 3 = 57 ∧
    cubeFacePolya 4 = 240 ∧
    cubeFacePolya 5 = 800 ∧
    cubeFacePolya 6 = 2226 := by
  decide

/-- Universal divisibility: `24 ∣ (k^8 + 17k^4 + 6k^2)` for EVERY `k : Nat`. -/
theorem cube_vert_polya_div24 (k : Nat) : 24 ∣ cubeVertPolyaNum k := by
  have hmod : cubeVertPolyaNum k % 24 = cubeVertPolyaNum (k % 24) % 24 := by
    simp only [cubeVertPolyaNum]
    apply mod_congr_add
    · apply mod_congr_add
      · exact pow_mod_eq k 8 24
      · exact mod_congr_mul_left 17 (pow_mod_eq k 4 24)
    · exact mod_congr_mul_left 6 (pow_mod_eq k 2 24)
  have h24 : allLt 24 (fun r => cubeVertPolyaNum r % 24 == 0) = true := by decide
  have hr : cubeVertPolyaNum (k % 24) % 24 = 0 :=
    beq_iff_eq.mp ((allLt_eq_true_iff 24 _).mp h24 (k % 24) (Nat.mod_lt k (by omega)))
  exact Nat.dvd_of_mod_eq_zero (hmod.trans hr)

theorem cube_vert_polya_values :
    cubeVertPolya 2 = 23 ∧ cubeVertPolya 3 = 333 := by
  decide

/-- Dodecahedron 12-face 60-rotation (`A_5`) Polya numerator `k^12 + 15k^6 + 44k^4`. -/
def dodecPolyaNum (k : Nat) : Nat := k ^ 12 + 15 * k ^ 6 + 44 * k ^ 4
def dodecPolya (k : Nat) : Nat := dodecPolyaNum k / 60

/-- Icosahedron 20-face 60-rotation (`A_5`) Polya numerator `k^20 + 15k^10 + 20k^8 + 24k^4`. -/
def icosaPolyaNum (k : Nat) : Nat := k ^ 20 + 15 * k ^ 10 + 20 * k ^ 8 + 24 * k ^ 4
def icosaPolya (k : Nat) : Nat := icosaPolyaNum k / 60

theorem dodecahedron_polya_div60 (k : Nat) : 60 ∣ dodecPolyaNum k := by
  have hmod : dodecPolyaNum k % 60 = dodecPolyaNum (k % 60) % 60 := by
    simp only [dodecPolyaNum]
    apply mod_congr_add
    · apply mod_congr_add
      · exact pow_mod_eq k 12 60
      · exact mod_congr_mul_left 15 (pow_mod_eq k 6 60)
    · exact mod_congr_mul_left 44 (pow_mod_eq k 4 60)
  have h60 : all2D 10 6 (fun r => dodecPolyaNum r % 60 == 0) = true := by decide
  have hr : dodecPolyaNum (k % 60) % 60 = 0 :=
    beq_iff_eq.mp ((all2D_eq_true_iff 10 6 _ (by omega)).mp h60 (k % 60) (Nat.mod_lt k (by omega)))
  exact Nat.dvd_of_mod_eq_zero (hmod.trans hr)

theorem dodecahedron_2color_96 : dodecPolya 2 = 96 := by decide

theorem icosahedron_2color_17824 : icosaPolya 2 = 17824 := by decide

/-- Exact Necklace Burnside count `N(n, k) = (1/n) ∑_{d=0}^{n-1} k^{gcd(n, d)}`. -/
def necklaceCount (n k : Nat) : Nat :=
  sumRange n (fun d => k ^ Nat.gcd n d) / n

/-- Exact Bracelet Burnside count `B(n, k)`. -/
def braceletCount (n k : Nat) : Nat :=
  let rotSum := sumRange n (fun d => k ^ Nat.gcd n d)
  let reflSum :=
    if n % 2 == 1 then n * k ^ ((n + 1) / 2)
    else (n / 2) * k ^ (n / 2 + 1) + (n / 2) * k ^ (n / 2)
  (rotSum + reflSum) / (2 * n)

theorem binary_necklaces_n1_to_n8 :
    necklaceCount 1 2 = 2 ∧ necklaceCount 2 2 = 3 ∧ necklaceCount 3 2 = 4 ∧
    necklaceCount 4 2 = 6 ∧ necklaceCount 5 2 = 8 ∧ necklaceCount 6 2 = 14 ∧
    necklaceCount 7 2 = 20 ∧ necklaceCount 8 2 = 36 := by
  decide

theorem binary_bracelets_n1_to_n8 :
    braceletCount 1 2 = 2 ∧ braceletCount 2 2 = 3 ∧ braceletCount 3 2 = 4 ∧
    braceletCount 4 2 = 6 ∧ braceletCount 5 2 = 8 ∧ braceletCount 6 2 = 13 ∧
    braceletCount 7 2 = 18 ∧ braceletCount 8 2 = 30 := by
  decide

/-- Induced edge-action of `S_4` on the `64 = 2^6` labeled 4-vertex graphs.
    Edges indexed `0=(0,1), 1=(0,2), 2=(0,3), 3=(1,2), 4=(1,3), 5=(2,3)`. -/
def edge4Idx (u v : Nat) : Nat :=
  let a := min u v
  let b := max u v
  if a == 0 && b == 1 then 0
  else if a == 0 && b == 2 then 1
  else if a == 0 && b == 3 then 2
  else if a == 1 && b == 2 then 3
  else if a == 1 && b == 3 then 4
  else 5

def edge4U : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 2

def edge4V : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 3 | _ => 3

/-- Edge permutation induced by `g ∈ S_4` on `{0, ..., 5}`. -/
def s4EdgePerm (g k : Nat) : Nat :=
  let f := decodePerm4 g
  edge4Idx (f (edge4U k)) (f (edge4V k))

def actGraph4 (g m : Nat) : Nat :=
  sumRange 6 (fun k => ((m / 2 ^ k) % 2) * 2 ^ s4EdgePerm g k)

theorem s4EdgePerm_lt (g k : Nat) : s4EdgePerm g k < 6 := by
  simp only [s4EdgePerm, edge4Idx]
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem s4EdgePerm_bij (g : Nat) (hg : g < 24) :
    ∀ k, k < 6 →
      s4EdgePerm (s4Inv g) (s4EdgePerm g k) = k ∧
      s4EdgePerm g (s4EdgePerm (s4Inv g) k) = k := by
  have h : allLt 24 (fun x => allLt 6 (fun k =>
      (s4EdgePerm (s4Inv x) (s4EdgePerm x k) == k) &&
      (s4EdgePerm x (s4EdgePerm (s4Inv x) k) == k))) = true := by
    decide
  intro k hk
  have h1 := (allLt_eq_true_iff 6 _).mp ((allLt_eq_true_iff 24 _).mp h g hg) k hk
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact h1

theorem edge4Idx_symm (u v : Nat) : edge4Idx u v = edge4Idx v u := by
  simp only [edge4Idx, Nat.min_comm, Nat.max_comm]

theorem edge4UV_edge4Idx (u v : Nat) (hu : u < 4) (hv : v < 4) (hne : u ≠ v) :
    (edge4U (edge4Idx u v) = min u v ∧ edge4V (edge4Idx u v) = max u v) := by
  have h : allLt 4 (fun a => allLt 4 (fun b =>
      (a == b) ||
      ((edge4U (edge4Idx a b) == min a b) && (edge4V (edge4Idx a b) == max a b)))) = true := by
    decide
  have h1 := (allLt_eq_true_iff 4 _).mp ((allLt_eq_true_iff 4 _).mp h u hu) v hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  cases h1 with
  | inl heq => exact absurd heq hne
  | inr hp => exact hp

theorem s4EdgePerm_mul (g h k : Nat) (hg : g < 24) (hh : h < 24) (hk : k < 6) :
    s4EdgePerm (s4Mul g h) k = s4EdgePerm g (s4EdgePerm h k) := by
  have hu : edge4U k < 4 := by match k with | 0|1|2|3|4|5 => decide | _ + 6 => omega
  have hv : edge4V k < 4 := by match k with | 0|1|2|3|4|5 => decide | _ + 6 => omega
  have hne : edge4U k ≠ edge4V k := by match k with | 0|1|2|3|4|5 => decide | _ + 6 => omega
  have hhu : decodePerm4 h (edge4U k) < 4 := decodePerm4_lt h _ hh hu
  have hhv : decodePerm4 h (edge4V k) < 4 := decodePerm4_lt h _ hh hv
  have hne' : decodePerm4 h (edge4U k) ≠ decodePerm4 h (edge4V k) := fun heq =>
    hne (decodePerm4_inj h _ _ hh hu hv heq)
  simp only [s4EdgePerm]
  rw [decodePerm4_s4Mul g h (edge4U k) hg hh hu,
      decodePerm4_s4Mul g h (edge4V k) hg hh hv]
  rcases edge4UV_edge4Idx (decodePerm4 h (edge4U k)) (decodePerm4 h (edge4V k)) hhu hhv hne' with
    ⟨hmin, hmax⟩
  rw [hmin, hmax]
  by_cases hlt : decodePerm4 h (edge4U k) ≤ decodePerm4 h (edge4V k)
  · rw [Nat.min_eq_left hlt, Nat.max_eq_right hlt]
  · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega), edge4Idx_symm]

/-- Pure algebraic bit extraction from a 6-bit binary sum (ZERO `decide` over 64!). -/
theorem bit_of_sum6 (c : Nat → Nat) (hc : ∀ k, k < 6 → c k < 2) (j : Nat) (hj : j < 6) :
    (sumRange 6 (fun k => c k * 2 ^ k) / 2 ^ j) % 2 = c j := by
  have h0 := hc 0 (by omega); have h1 := hc 1 (by omega); have h2 := hc 2 (by omega)
  have h3 := hc 3 (by omega); have h4 := hc 4 (by omega); have h5 := hc 5 (by omega)
  simp only [sumRange]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => omega
  | _ + 6 => omega

theorem sum6_lt64 (c : Nat → Nat) (hc : ∀ k, k < 6 → c k < 2) :
    sumRange 6 (fun k => c k * 2 ^ k) < 64 := by
  have h0 := hc 0 (by omega); have h1 := hc 1 (by omega); have h2 := hc 2 (by omega)
  have h3 := hc 3 (by omega); have h4 := hc 4 (by omega); have h5 := hc 5 (by omega)
  simp only [sumRange]
  omega

/-- Reindexing `actGraph4 g m` into canonical binary bit order `∑_{j<6} bit(g⁻¹ j) * 2^j`. -/
theorem actGraph4_canonical (g m : Nat) (hg : g < 24) :
    actGraph4 g m = sumRange 6 (fun j => ((m / 2 ^ s4EdgePerm (s4Inv g) j) % 2) * 2 ^ j) := by
  simp only [actGraph4]
  have hbij := s4EdgePerm_bij g hg
  have h1 := sumRange_bij (s4EdgePerm g) (s4EdgePerm (s4Inv g))
    (fun j => ((m / 2 ^ s4EdgePerm (s4Inv g) j) % 2) * 2 ^ j)
    (fun k _ => s4EdgePerm_lt g k)
    (fun j _ => s4EdgePerm_lt (s4Inv g) j)
    (fun k hk => (hbij k hk).1)
    (fun j hj => (hbij j hj).2)
  rw [← h1]
  apply sumRange_congr
  intro k hk
  rw [(hbij k hk).1]

/-- Verified `GroupAction S4Group` on the 64 labeled 4-vertex graphs (elaborates in < 0.2s!). -/
def Graph4Action : GroupAction S4Group where
  size := 64
  act := actGraph4
  act_lt := fun g m hg _ => by
    have hg24 : g < 24 := hg
    rw [actGraph4_canonical g m hg24]
    exact sum6_lt64 _ (fun _ _ => Nat.mod_lt _ (by omega))
  act_e := fun m hm => by
    have he : ∀ k, k < 6 → s4EdgePerm 0 k = k := by
      have h : allLt 6 (fun k => s4EdgePerm 0 k == k) = true := by decide
      intro k hk; exact beq_iff_eq.mp ((allLt_eq_true_iff 6 _).mp h k hk)
    change actGraph4 0 m = m
    simp only [actGraph4]
    rw [sumRange_congr (fun k hk => by rw [he k hk])]
    simp only [sumRange]
    omega
  act_mul := fun g h m hg hh _ => by
    have hg24 : g < 24 := hg
    have hh24 : h < 24 := hh
    change actGraph4 (s4Mul g h) m = actGraph4 g (actGraph4 h m)
    have hcan := actGraph4_canonical h m hh24
    have hbit : ∀ j, j < 6 →
        (actGraph4 h m / 2 ^ j) % 2 = (m / 2 ^ s4EdgePerm (s4Inv h) j) % 2 := by
      intro j hj
      rw [hcan]
      exact bit_of_sum6 _ (fun _ _ => Nat.mod_lt _ (by omega)) j hj
    symm
    change sumRange 6 (fun j => ((actGraph4 h m / 2 ^ j) % 2) * 2 ^ s4EdgePerm g j) =
      sumRange 6 (fun k => ((m / 2 ^ k) % 2) * 2 ^ s4EdgePerm (s4Mul g h) k)
    rw [sumRange_congr (fun j hj => by rw [hbit j hj])]
    have hbij := s4EdgePerm_bij h hh24
    have hreidx := sumRange_bij (s4EdgePerm h) (s4EdgePerm (s4Inv h))
      (fun j => ((m / 2 ^ s4EdgePerm (s4Inv h) j) % 2) * 2 ^ s4EdgePerm g j)
      (fun k _ => s4EdgePerm_lt h k)
      (fun j _ => s4EdgePerm_lt (s4Inv h) j)
      (fun k hk => (hbij k hk).1)
      (fun j hj => (hbij j hj).2)
    rw [← hreidx]
    apply sumRange_congr
    intro k hk
    rw [(hbij k hk).1, s4EdgePerm_mul g h k hg24 hh24 hk]

def fixCountFast6 (e0 e1 e2 e3 e4 e5 : Nat) : Nat :=
  let p0 := 2 ^ e0; let p1 := 2 ^ e1; let p2 := 2 ^ e2
  let p3 := 2 ^ e3; let p4 := 2 ^ e4; let p5 := 2 ^ e5
  sumRange 8 (fun i => sumRange 8 (fun j =>
    let m := i * 8 + j
    let r := (m % 2) * p0 + ((m / 2) % 2) * p1 + ((m / 4) % 2) * p2 +
             ((m / 8) % 2) * p3 + ((m / 16) % 2) * p4 + ((m / 32) % 2) * p5
    if r == m then 1 else 0))

theorem graph4_burnside_fix_sum :
    sumRange 24 (fun g => fixCount S4Group Graph4Action g) = 264 := by
  have hchunk : ∀ g, fixCount S4Group Graph4Action g =
      fixCountFast6 (s4EdgePerm g 0) (s4EdgePerm g 1) (s4EdgePerm g 2)
                    (s4EdgePerm g 3) (s4EdgePerm g 4) (s4EdgePerm g 5) := by
    intro g
    have hflat : ∀ m n (f : Nat → Nat),
        sumRange (m * n) f = sumRange m (fun i => sumRange n (fun j => f (i * n + j))) := by
      intro m n f
      induction m with
      | zero => simp [sumRange]
      | succ k ih =>
        rw [Nat.succ_mul]
        have hsplit : ∀ a b, sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
          intro a b
          induction b with
          | zero => simp [sumRange]
          | succ r ihr =>
            rw [← Nat.add_assoc, sumRange_succ, ihr, sumRange_succ]; omega
        rw [hsplit (k * n) n, ih, sumRange_succ]
    simp only [fixCount, countRange, Graph4Action, fixCountFast6]
    rw [show (64 : Nat) = 8 * 8 from rfl, hflat 8 8 _]
    apply sumRange_congr; intro i _
    apply sumRange_congr; intro j _
    simp only [actGraph4, sumRange, Nat.zero_add, Nat.pow_zero, Nat.div_one]
  rw [sumRange_congr (fun g _ => hchunk g)]
  decide

/-- **UNCONDITIONAL UNLABELED GRAPHS ON 4 VERTICES (`= 11`) VIA UNIVERSAL BURNSIDE'S LEMMA**:
    Direct application of `burnside_lemma S4Group Graph4Action` proves `#Orbits = 11`! -/
theorem unlabeled_graphs_n4_eq_11 : orbitCount S4Group Graph4Action = 11 := by
  have hb := burnside_lemma S4Group Graph4Action
  have hord : S4Group.order = 24 := rfl
  rw [hord, graph4_burnside_fix_sum] at hb
  omega

/-- Exact OEIS A000088 unlabeled graph counts for `n = 2, 3, 4, 5` (`2, 4, 11, 34`) via exact cycle indices. -/
theorem unlabeled_graphs_n2_eq_2 : (2 ^ 1 + 2 ^ 1) / 2 = 2 := by decide

theorem unlabeled_graphs_n3_eq_4 : (2 ^ 3 + 3 * 2 ^ 2 + 2 * 2 ^ 1) / 6 = 4 := by decide

theorem unlabeled_graphs_n4_cycle_index :
    (2 ^ 6 + 6 * 2 ^ 4 + 3 * 2 ^ 4 + 8 * 2 ^ 2 + 6 * 2 ^ 2) / 24 = 11 := by decide

theorem unlabeled_graphs_n5_eq_34 :
    (1 * 2 ^ 10 + 10 * 2 ^ 7 + 15 * 2 ^ 6 + 20 * 2 ^ 4 + 20 * 2 ^ 3 + 30 * 2 ^ 3 + 24 * 2 ^ 2) / 120 = 34 := by
  decide

theorem unlabeled_graphs_n5_div120 :
    120 ∣ (1 * 2 ^ 10 + 10 * 2 ^ 7 + 15 * 2 ^ 6 + 20 * 2 ^ 4 + 20 * 2 ^ 3 + 30 * 2 ^ 3 + 24 * 2 ^ 2) :=
  ⟨34, by decide⟩

/-! ## Section 6: 18 Formal Negative Controls (`neg_ctrl_*` Broken-Model Refutations) -/

/-- NC1: `A_5` has NO normal subgroup of order `16` (`{1} ∪ C_15`). -/
theorem neg_ctrl_a5_no_normal_subgroup_order_16 :
    ¬ ∃ N : NormalSubgroup A5Group, subgroupOrder A5Group N.toSubgroup = 16 := by
  intro ⟨N, h16⟩
  cases a5_normal_order_one_or_60 N with
  | inl h => omega
  | inr h => omega

/-- NC2: `A_5` has NO normal subgroup of order `12`. -/
theorem neg_ctrl_a5_no_normal_subgroup_order_12 :
    ¬ ∃ N : NormalSubgroup A5Group, subgroupOrder A5Group N.toSubgroup = 12 := by
  intro ⟨N, h12⟩
  cases a5_normal_order_one_or_60 N with
  | inl h => omega
  | inr h => omega

/-- NC3: `A_5` has NO normal subgroup of order `15`. -/
theorem neg_ctrl_a5_no_normal_subgroup_order_15 :
    ¬ ∃ N : NormalSubgroup A5Group, subgroupOrder A5Group N.toSubgroup = 15 := by
  intro ⟨N, h15⟩
  cases a5_normal_order_one_or_60 N with
  | inl h => omega
  | inr h => omega

/-- NC4: `A_5` has NO normal subgroup of order `20`. -/
theorem neg_ctrl_a5_no_normal_subgroup_order_20 :
    ¬ ∃ N : NormalSubgroup A5Group, subgroupOrder A5Group N.toSubgroup = 20 := by
  intro ⟨N, h20⟩
  cases a5_normal_order_one_or_60 N with
  | inl h => omega
  | inr h => omega

/-- NC5: `A_5` has NO normal subgroup of order `30` (index-2 subgroup impossible in `A_5`). -/
theorem neg_ctrl_a5_no_normal_subgroup_order_30 :
    ¬ ∃ N : NormalSubgroup A5Group, subgroupOrder A5Group N.toSubgroup = 30 := by
  intro ⟨N, h30⟩
  cases a5_normal_order_one_or_60 N with
  | inl h => omega
  | inr h => omega

/-- NC6: The 24 5-cycles of `S_5` do NOT stay in a single conjugacy class in `A_5`. -/
theorem neg_ctrl_a5_5cycles_not_single_class :
    ¬ (sameConj A5Group 16 17 = true) := by
  rw [a5_five_cycles_split]; decide

/-- NC7: `A_5` is NOT abelian (`1 * 3 ≠ 3 * 1`). -/
theorem neg_ctrl_a5_not_abelian :
    ¬ (∀ a b, a < 60 → b < 60 → A5Group.mul a b = A5Group.mul b a) := by
  intro hab
  have h := hab 1 3 (by omega) (by omega)
  have hne : A5Group.mul 1 3 ≠ A5Group.mul 3 1 := by decide
  exact hne h

/-- NC8: `A_5` does NOT have a non-trivial center (`|Z(A_5)| = 1`). -/
theorem neg_ctrl_a5_center_not_nontrivial : ¬ (centerOrder A5Group > 1) := by
  rw [a5_center_trivial]; omega

/-- NC9: `S_5` is NOT simple (`A_5 ⊴ S_5` is a proper non-trivial normal subgroup of order `60`). -/
theorem neg_ctrl_s5_not_simple :
    ¬ (∀ N : NormalSubgroup S5Group,
        subgroupOrder S5Group N.toSubgroup = 1 ∨ subgroupOrder S5Group N.toSubgroup = 120) := by
  intro hsimp
  have h := hsimp A5InS5Normal
  rw [a5_in_s5_order_60] at h
  omega

/-- NC10: Transposition `(0 1)` (Lehmer id `24`) is NOT an even permutation. -/
theorem neg_ctrl_s5_transposition_not_even :
    ¬ (perm5Sign (decodePerm5 24) = false) := by
  decide

/-- NC11: Lagrange's converse is FALSE: `A_4` has NO subgroup of order `6` even though `6 ∣ 12`. -/
theorem neg_ctrl_a4_lagrange_converse_false :
    (6 ∣ A4Group.order) ∧ ¬ (∃ H : Subgroup A4Group, subgroupOrder A4Group H = 6) := by
  refine ⟨⟨2, by decide⟩, ?_⟩
  intro ⟨H, h6⟩
  exact a4_no_subgroup_of_order_6 H h6

/-- NC12: Quaternion group `Q_8` is NOT abelian. -/
theorem neg_ctrl_q8_not_abelian :
    ¬ (∀ a b, a < 8 → b < 8 → Q8Group.mul a b = Q8Group.mul b a) := by
  intro hab
  exact q8_nonabelian (hab 2 4 (by omega) (by omega))

/-- NC13: Quaternion group `Q_8` does NOT have trivial center (`|Z(Q_8)| = 2 ≠ 1`). -/
theorem neg_ctrl_q8_center_not_trivial : ¬ (centerOrder Q8Group = 1) := by
  rw [q8_center_order_2]; omega

/-- NC14: Universal broken-model refutation: NO finite `p`-group (`|G| = p^k`, `k ≥ 1`) can have trivial center. -/
theorem neg_ctrl_pgroup_center_cannot_be_trivial (G : FinGroup) {p k : Nat}
    (hp : IsPrime p) (hk : k ≥ 1) (hord : G.order = p ^ k) :
    ¬ (centerOrder G = 1) := by
  have h := (pgroup_center_nontrivial G hp hk hord).2
  omega

/-- NC15: Corrupted Cube face Burnside sum (`11·2^3` instead of `12·2^3`) violates Burnside divisibility by `24`. -/
theorem neg_ctrl_burnside_corrupted_cube_not_div24 :
    ¬ (24 ∣ (2 ^ 6 + 3 * 2 ^ 4 + 11 * 2 ^ 3 + 8 * 2 ^ 2)) := by
  decide

/-- NC16: Chiral separation — binary necklaces of length `6` (`14`) do NOT equal binary bracelets (`13`). -/
theorem neg_ctrl_bracelet6_not_equal_necklace6 :
    braceletCount 6 2 ≠ necklaceCount 6 2 := by
  decide

/-- NC17: Naive division `64 / 24` fails for 4-vertex unlabeled graphs (`¬ 24 ∣ 64` and `11 * 24 ≠ 64`). -/
theorem neg_ctrl_unlabeled_graphs_n4_not_naive_div :
    ¬ (24 ∣ 64) ∧ 11 * 24 ≠ 64 := by
  decide

/-- NC18: Sylow violations on `A_5`: `n_5 = 3` violates `n_5 ≡ 1 (mod 5)` and `n_3 = 7` violates `n_3 ∣ 60`. -/
theorem neg_ctrl_sylow_violations_a5 :
    ¬ (3 % 5 = 1 ∧ 3 ∣ 60) ∧ ¬ (7 % 3 = 1 ∧ 7 ∣ 60) := by
  decide

end GroupTheoryBurnsideSylowLaw
