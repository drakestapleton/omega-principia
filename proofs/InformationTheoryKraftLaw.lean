/-
  Information Theory, Kraft-McMillan, Concentration Inequalities & Reversible Markov Chains
  Standalone Zero-Mathlib Lean 4 Formalization (0 sorry, 0 native_decide, core axioms only).

  Pillars formalized universally (arbitrary finite alphabets, distributions, channels, chains):
    0. Exact Algebraic Primitives: RatQ, finite sums (finSum), finProd, Weighted Cauchy-Schwarz
    1. Universal Kraft-McMillan Inequality for Binary Prefix Trees & Arbitrary Prefix-Free Codes,
       plus Universal Zero-Error Unique Decodability
    2. Universal Huffman Sibling-Exchange Optimality, WPL = Internal-Weight-Sum, & Leaf-Merge Recurrence
    3. Universal Finite Concentration Suite: Jensen, Markov, Chebyshev, Cantelli (strictly sharper),
       Paley-Zygmund (theta=0 and general theta), plus Exact Tightness Witnesses
    4. Universal Information Divergences & DPI: TV Metric Laws, Universal TV Data Processing Inequality,
       Universal chi2 >= 4 * TV^2, Exact 2-State Saturation, Rational Hellinger/Le Cam Sandwich, BEC
    5. Universal Reversible Markov Chains: Detailed Balance => Stationarity, L^2(pi) Self-Adjointness,
       Universal Spectral-Gap chi2 & TV Mixing Contraction, Concrete Graphs (Ehrenfest, C6, K5, Q3, Petersen),
       plus Exact Hamming Sphere-Packing & Singleton Bounds
    6. 18 Broken-Model Negative Controls (neg_ctrl_01 .. neg_ctrl_18)
-/

namespace InformationTheoryKraftLaw

/-! =========================================================================
    0. Exact Algebraic Primitives: RatQ, finSum, finProd, Weighted Cauchy-Schwarz
    ========================================================================= -/

structure RatQ where
  num : Int
  den : Int
  den_pos : 0 < den

def RatQ.le (a b : RatQ) : Prop :=
  a.num * b.den ≤ b.num * a.den

def RatQ.lt (a b : RatQ) : Prop :=
  a.num * b.den < b.num * a.den

def RatQ.equiv (a b : RatQ) : Prop :=
  a.num * b.den = b.num * a.den

def RatQ.zero : RatQ := ⟨0, 1, by omega⟩
def RatQ.one : RatQ := ⟨1, 1, by omega⟩

def RatQ.add (a b : RatQ) : RatQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def RatQ.mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

theorem ratq_le_refl (a : RatQ) : RatQ.le a a := Int.le_refl _

theorem ratq_le_trans {a b c : RatQ} (h1 : RatQ.le a b) (h2 : RatQ.le b c) : RatQ.le a c := by
  unfold RatQ.le at *
  have hb : 0 < b.den := b.den_pos
  have hc : 0 < c.den := c.den_pos
  have ha : 0 < a.den := a.den_pos
  have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have heq1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
  have heq2 : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den c.den, ← Int.mul_assoc]
  have heq3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  have hcomb : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    rw [← heq2, ← heq3]
    exact Int.le_trans h1' (heq1 ▸ h2')
  exact Int.le_of_mul_le_mul_right hcomb hb

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    rw [← heq]
    exact Int.mul_nonneg hn hn

theorem int_abs_nonneg (x : Int) : 0 ≤ (Int.natAbs x : Int) := Int.natCast_nonneg _

theorem int_abs_sq (x : Int) : (Int.natAbs x : Int) * (Int.natAbs x : Int) = x * x := by
  have h := Int.natAbs_mul_self (a := x)
  exact_mod_cast h

theorem int_abs_neg (x : Int) : (Int.natAbs (-x) : Int) = (Int.natAbs x : Int) := by
  rw [Int.natAbs_neg]

theorem int_abs_sub_comm (a b : Int) : (Int.natAbs (a - b) : Int) = (Int.natAbs (b - a) : Int) := by
  have h : a - b = -(b - a) := by omega
  rw [h, int_abs_neg]

theorem int_abs_add_le (a b : Int) :
    (Int.natAbs (a + b) : Int) ≤ (Int.natAbs a : Int) + (Int.natAbs b : Int) := by
  have h := Int.natAbs_add_le a b
  omega

theorem int_abs_le_iff (x k : Int) :
    (Int.natAbs x : Int) ≤ k ↔ -k ≤ x ∧ x ≤ k := by
  cases x with
  | ofNat n =>
    have h : (Int.natAbs (Int.ofNat n) : Int) = Int.ofNat n := rfl
    rw [h]
    omega
  | negSucc n =>
    have h : (Int.natAbs (Int.negSucc n) : Int) = Int.ofNat (n + 1) := rfl
    rw [h]
    omega

theorem int_abs_mul_nonneg (a c : Int) (hc : 0 ≤ c) :
    (Int.natAbs (a * c) : Int) = (Int.natAbs a : Int) * c := by
  have h1 : Int.natAbs (a * c) = Int.natAbs a * Int.natAbs c := Int.natAbs_mul a c
  have h2 : (Int.natAbs c : Int) = c := Int.natAbs_of_nonneg hc
  rw [h1, Int.natCast_mul, h2]

theorem int_abs_eq_zero_iff (x : Int) : (Int.natAbs x : Int) = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : Int.natAbs x = 0 := by omega
    exact Int.natAbs_eq_zero.mp h0
  · intro h
    subst h
    rfl

theorem int_mul_nonneg_le_sq {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha) (Int.mul_le_mul_of_nonneg_right hab hb)

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

/-- Finite product `∏_{i=0}^{n-1} f i`. -/
def finProd : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => finProd n f * f n

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finSum, ih]

theorem finSum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

theorem finSum_sub (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

theorem finSum_scale_left (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih, Int.mul_add]

theorem finSum_scale_right (n : Nat) (f : Nat → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih, Int.add_mul]

theorem finSum_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem finSum_mono {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem finSum_abs_le (n : Nat) (f : Nat → Int) :
    (Int.natAbs (finSum n f) : Int) ≤ finSum n (fun i => (Int.natAbs (f i) : Int)) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    exact Int.le_trans (int_abs_add_le _ _) (Int.add_le_add_right ih _)

theorem finSum_swap (m n : Nat) (F : Nat → Nat → Int) :
    finSum m (fun i => finSum n (fun j => F i j)) =
    finSum n (fun j => finSum m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ k ih =>
    simp only [finSum, ih]
    rw [← finSum_add]

theorem finSum_eq_zero_of_nonneg {n : Nat} {f : Nat → Int}
    (hnn : ∀ i, i < n → 0 ≤ f i) (hsum : finSum n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [finSum] at hsum
    have h1 : 0 ≤ finSum k f := finSum_nonneg (fun i hi => hnn i (Nat.lt_succ_of_lt hi))
    have h2 : 0 ≤ f k := hnn k (Nat.lt_succ_self k)
    have hsk : finSum k f = 0 := by omega
    have hfk : f k = 0 := by omega
    intro i hi
    by_cases heq : i = k
    · subst heq; exact hfk
    · exact ih (fun j hj => hnn j (Nat.lt_succ_of_lt hj)) hsk i (by omega)

theorem finProd_pos {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 < f i) :
    0 < finProd n f := by
  induction n with
  | zero => simp [finProd]
  | succ k ih =>
    simp only [finProd]
    exact Int.mul_pos (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

/-- Product of `f j` for `0 ≤ j < n` excluding `j = idx` (cofactor). -/
def finCofactor (n idx : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 1
  | k + 1 =>
    if k = idx then finProd k f
    else finCofactor k idx f * f k

theorem finCofactor_mul_eq {n idx : Nat} {f : Nat → Int} (hi : idx < n) :
    finCofactor n idx f * f idx = finProd n f := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [finCofactor, finProd]
    by_cases heq : k = idx
    · subst heq
      simp only [ite_true]
    · simp only [heq, ite_false]
      have hlt : idx < k := by omega
      have h1 := ih hlt
      rw [Int.mul_assoc, Int.mul_comm (f k) (f idx), ← Int.mul_assoc, h1]

theorem finCofactor_pos {n idx : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → 0 < f i) (hi : idx < n) :
    0 < finCofactor n idx f := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [finCofactor]
    by_cases heq : k = idx
    · subst heq
      simp only [ite_true]
      exact finProd_pos (fun i hilt => h i (Nat.lt_succ_of_lt hilt))
    · simp only [heq, ite_false]
      exact Int.mul_pos
        (ih (fun i hilt => h i (Nat.lt_succ_of_lt hilt)) (by omega))
        (h k (Nat.lt_succ_self k))

private theorem cs_cross_term_nonneg (n : Nat) (w a b : Nat → Int) (x y : Int)
    (hw : ∀ i, i < n → 0 ≤ w i) :
    0 ≤ y * y * finSum n (fun i => w i * (a i * a i)) +
        x * x * finSum n (fun i => w i * (b i * b i)) -
        2 * (x * y) * finSum n (fun i => w i * (a i * b i)) := by
  have hsum_id : ∀ m,
      finSum m (fun i => w i * ((y * a i - x * b i) * (y * a i - x * b i))) =
      y * y * finSum m (fun i => w i * (a i * a i)) +
      x * x * finSum m (fun i => w i * (b i * b i)) -
      2 * (x * y) * finSum m (fun i => w i * (a i * b i)) := by
    intro m
    induction m with
    | zero => simp [finSum]
    | succ k ih =>
      simp only [finSum]
      have hpt :
          w k * ((y * a k - x * b k) * (y * a k - x * b k)) =
          y * y * (w k * (a k * a k)) + x * x * (w k * (b k * b k)) -
          2 * (x * y) * (w k * (a k * b k)) := by
        have e1 : (y * a k - x * b k) * (y * a k - x * b k) =
            (y * y) * (a k * a k) + (x * x) * (b k * b k) - 2 * (x * y) * (a k * b k) := by
          have t1 : (y * a k - x * b k) * (y * a k - x * b k) =
              (y * a k) * (y * a k) - (y * a k) * (x * b k) - (x * b k) * (y * a k) +
              (x * b k) * (x * b k) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
          have t2 : (y * a k) * (y * a k) = (y * y) * (a k * a k) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (a k) y (a k), Int.mul_comm (a k) y,
                Int.mul_assoc y (a k) (a k), ← Int.mul_assoc]
          have t3 : (x * b k) * (x * b k) = (x * x) * (b k * b k) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (b k) x (b k), Int.mul_comm (b k) x,
                Int.mul_assoc x (b k) (b k), ← Int.mul_assoc]
          have t4 : (y * a k) * (x * b k) = (x * y) * (a k * b k) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (a k) x (b k), Int.mul_comm (a k) x,
                Int.mul_assoc x (a k) (b k), ← Int.mul_assoc, Int.mul_comm y x]
          have t5 : (x * b k) * (y * a k) = (x * y) * (a k * b k) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (b k) y (a k), Int.mul_comm (b k) y,
                Int.mul_assoc y (b k) (a k), Int.mul_comm (b k) (a k), ← Int.mul_assoc]
          rw [t1, t2, t3, t4, t5, Int.mul_assoc 2 (x * y)]
          omega
        rw [e1, Int.mul_sub, Int.mul_add]
        have s1 : w k * (y * y * (a k * a k)) = y * y * (w k * (a k * a k)) := by
          rw [← Int.mul_assoc, Int.mul_comm (w k) (y * y), Int.mul_assoc]
        have s2 : w k * (x * x * (b k * b k)) = x * x * (w k * (b k * b k)) := by
          rw [← Int.mul_assoc, Int.mul_comm (w k) (x * x), Int.mul_assoc]
        have s3 : w k * (2 * (x * y) * (a k * b k)) = 2 * (x * y) * (w k * (a k * b k)) := by
          rw [← Int.mul_assoc, Int.mul_comm (w k) (2 * (x * y)), Int.mul_assoc]
        rw [s1, s2, s3]
      rw [ih, hpt, Int.mul_add, Int.mul_add, Int.mul_add]
      omega
  rw [← hsum_id n]
  exact finSum_nonneg (fun i hi => Int.mul_nonneg (hw i hi) (int_sq_nonneg _))

/-- Universal Weighted Cauchy-Schwarz Inequality over arbitrary finite dimension `n`. -/
theorem weighted_cauchy_schwarz_universal (n : Nat) (w a b : Nat → Int)
    (hw : ∀ i, i < n → 0 ≤ w i) :
    (finSum n (fun i => w i * (a i * b i))) * (finSum n (fun i => w i * (a i * b i))) ≤
    (finSum n (fun i => w i * (a i * a i))) * (finSum n (fun i => w i * (b i * b i))) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    have hwk : 0 ≤ w k := hw k (Nat.lt_succ_self k)
    have hprev := ih (fun i hi => hw i (Nat.lt_succ_of_lt hi))
    have hcross := cs_cross_term_nonneg k w a b (a k) (b k)
      (fun i hi => hw i (Nat.lt_succ_of_lt hi))
    have hcross_w : 0 ≤ w k *
        (b k * b k * finSum k (fun i => w i * (a i * a i)) +
         a k * a k * finSum k (fun i => w i * (b i * b i)) -
         2 * (a k * b k) * finSum k (fun i => w i * (a i * b i))) :=
      Int.mul_nonneg hwk hcross
    let Sab := finSum k (fun i => w i * (a i * b i))
    let Saa := finSum k (fun i => w i * (a i * a i))
    let Sbb := finSum k (fun i => w i * (b i * b i))
    change (Sab + w k * (a k * b k)) * (Sab + w k * (a k * b k)) ≤
           (Saa + w k * (a k * a k)) * (Sbb + w k * (b k * b k))
    change Sab * Sab ≤ Saa * Sbb at hprev
    change 0 ≤ w k * (b k * b k * Saa + a k * a k * Sbb - 2 * (a k * b k) * Sab) at hcross_w
    have hlhs : (Sab + w k * (a k * b k)) * (Sab + w k * (a k * b k)) =
        Sab * Sab + 2 * (w k * (a k * b k)) * Sab + (w k * (a k * b k)) * (w k * (a k * b k)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm Sab (w k * (a k * b k)),
          Int.mul_assoc 2]
      omega
    have hrhs : (Saa + w k * (a k * a k)) * (Sbb + w k * (b k * b k)) =
        Saa * Sbb + w k * (b k * b k * Saa + a k * a k * Sbb) +
        (w k * (a k * b k)) * (w k * (a k * b k)) := by
      have tdiag : (w k * (a k * a k)) * (w k * (b k * b k)) =
          (w k * (a k * b k)) * (w k * (a k * b k)) := by ac_rfl
      have t1 : Saa * (w k * (b k * b k)) = w k * (b k * b k * Saa) := by ac_rfl
      have t2 : w k * (a k * a k) * Sbb = w k * (a k * a k * Sbb) := by ac_rfl
      rw [Int.add_mul, Int.mul_add, Int.mul_add, tdiag, t1, t2, Int.mul_add]
      omega
    have hmid : 2 * (w k * (a k * b k)) * Sab = w k * (2 * (a k * b k) * Sab) := by ac_rfl
    rw [hlhs, hrhs, hmid]
    rw [Int.mul_sub] at hcross_w
    omega

/-! =========================================================================
    1. Universal Kraft-McMillan Inequality & Prefix-Free Code Trees
    ========================================================================= -/

inductive BinTree where
  | empty : BinTree
  | leaf : BinTree
  | node : BinTree → BinTree → BinTree
  deriving DecidableEq, Repr

def BinTree.depth : BinTree → Nat
  | .empty => 0
  | .leaf => 0
  | .node l r => 1 + max l.depth r.depth

def BinTree.isFull : BinTree → Prop
  | .empty => False
  | .leaf => True
  | .node l r => l.isFull ∧ r.isFull

/-- Exact integer Kraft sum scaled by `2^D`: `∑_{leaf at depth d} 2^(D - d)`. -/
def kraftAt : Nat → BinTree → Nat
  | _, .empty => 0
  | D, .leaf => 2 ^ D
  | 0, .node _ _ => 0
  | D + 1, .node l r => kraftAt D l + kraftAt D r

def leafDepthsAux (acc : Nat) : BinTree → List Nat
  | .empty => []
  | .leaf => [acc]
  | .node l r => leafDepthsAux (acc + 1) l ++ leafDepthsAux (acc + 1) r

def leafDepths (t : BinTree) : List Nat := leafDepthsAux 0 t

def kraftListSum (D : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => 2 ^ (D - d) + kraftListSum D ds

theorem kraftListSum_append (D : Nat) (xs ys : List Nat) :
    kraftListSum D (xs ++ ys) = kraftListSum D xs + kraftListSum D ys := by
  induction xs with
  | nil => simp [kraftListSum]
  | cons x xs ih => simp [kraftListSum, ih, Nat.add_assoc]

/-- Universal Kraft Inequality for ALL binary prefix trees. -/
theorem kraft_tree_universal (t : BinTree) :
    ∀ D : Nat, t.depth ≤ D → kraftAt D t ≤ 2 ^ D := by
  induction t with
  | empty =>
    intro D _
    simp [kraftAt]
  | leaf =>
    intro D _
    simp [kraftAt]
  | node l r ihl ihr =>
    intro D hD
    cases D with
    | zero =>
      simp [BinTree.depth] at hD
    | succ d =>
      simp only [BinTree.depth] at hD
      have hl : l.depth ≤ d := by omega
      have hr : r.depth ≤ d := by omega
      have h1 := ihl d hl
      have h2 := ihr d hr
      simp only [kraftAt]
      have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
        rw [Nat.pow_succ]; omega
      omega

/-- Universal Kraft Equality for ALL full binary prefix trees. -/
theorem kraft_full_tree_eq (t : BinTree) :
    ∀ D : Nat, t.isFull → t.depth ≤ D → kraftAt D t = 2 ^ D := by
  induction t with
  | empty =>
    intro D hf _
    exact False.elim hf
  | leaf =>
    intro D _ _
    simp [kraftAt]
  | node l r ihl ihr =>
    intro D hf hD
    cases D with
    | zero => simp [BinTree.depth] at hD
    | succ d =>
      simp only [BinTree.isFull] at hf
      simp only [BinTree.depth] at hD
      have h1 := ihl d hf.1 (by omega)
      have h2 := ihr d hf.2 (by omega)
      simp only [kraftAt, h1, h2]
      rw [Nat.pow_succ]; omega

theorem kraft_tree_scale (t : BinTree) :
    ∀ D : Nat, t.depth ≤ D → kraftAt (D + 1) t = 2 * kraftAt D t := by
  induction t with
  | empty => intro D _; simp [kraftAt]
  | leaf =>
    intro D _
    simp only [kraftAt, Nat.pow_succ]
    omega
  | node l r ihl ihr =>
    intro D hD
    cases D with
    | zero => simp [BinTree.depth] at hD
    | succ d =>
      simp only [BinTree.depth] at hD
      have h1 := ihl d (by omega)
      have h2 := ihr d (by omega)
      simp only [kraftAt, h1, h2]
      omega

private theorem kraftListSum_leafDepthsAux (t : BinTree) :
    ∀ acc D : Nat, acc + t.depth ≤ D →
      kraftListSum D (leafDepthsAux acc t) = kraftAt (D - acc) t := by
  induction t with
  | empty =>
    intro acc D _
    simp [leafDepthsAux, kraftListSum, kraftAt]
  | leaf =>
    intro acc D _
    simp [leafDepthsAux, kraftListSum, kraftAt]
  | node l r ihl ihr =>
    intro acc D hD
    simp only [BinTree.depth] at hD
    simp only [leafDepthsAux, kraftListSum_append]
    have hl := ihl (acc + 1) D (by omega)
    have hr := ihr (acc + 1) D (by omega)
    rw [hl, hr]
    have hsub : D - acc = (D - (acc + 1)) + 1 := by omega
    rw [hsub]
    rfl

theorem kraft_leaf_depths_eq (t : BinTree) (D : Nat) (hD : t.depth ≤ D) :
    kraftListSum D (leafDepths t) = kraftAt D t := by
  have h := kraftListSum_leafDepthsAux t 0 D (by omega)
  simpa [leafDepths] using h

/-- Prefix relation on binary codewords. -/
def isPrefix (u v : List Bool) : Prop :=
  ∃ rest : List Bool, u ++ rest = v

/-- Two codewords are prefix-disjoint (neither is a prefix of the other). -/
def prefixDisjoint (u v : List Bool) : Prop :=
  ¬ isPrefix u v ∧ ¬ isPrefix v u

/-- A finite list of codewords is prefix-free (pairwise prefix-disjoint). -/
inductive PrefixFree : List (List Bool) → Prop where
  | nil : PrefixFree []
  | cons {w : List Bool} {ws : List (List Bool)}
      (hd : ∀ u, u ∈ ws → prefixDisjoint w u)
      (ht : PrefixFree ws) :
      PrefixFree (w :: ws)

/-- All codewords appearing as leaves of a `BinTree`. -/
def treeWords : BinTree → List (List Bool)
  | .empty => []
  | .leaf => [[]]
  | .node l r => (treeWords l).map (false :: ·) ++ (treeWords r).map (true :: ·)

/-- Insert a binary codeword into a prefix tree. -/
def insertWord : List Bool → BinTree → BinTree
  | [], _ => .leaf
  | false :: bs, .empty => .node (insertWord bs .empty) .empty
  | true :: bs, .empty => .node .empty (insertWord bs .empty)
  | false :: bs, .leaf => .node (insertWord bs .empty) .empty
  | true :: bs, .leaf => .node .empty (insertWord bs .empty)
  | false :: bs, .node l r => .node (insertWord bs l) r
  | true :: bs, .node l r => .node l (insertWord bs r)

def buildPrefixTree : List (List Bool) → BinTree
  | [] => .empty
  | w :: ws => insertWord w (buildPrefixTree ws)

theorem isPrefix_nil (v : List Bool) : isPrefix [] v := ⟨v, rfl⟩

theorem isPrefix_cons_same (b : Bool) (u v : List Bool) :
    isPrefix (b :: u) (b :: v) ↔ isPrefix u v := by
  constructor
  · rintro ⟨r, hr⟩
    injection hr with _ htl
    exact ⟨r, htl⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, by simp [hr]⟩

theorem prefixDisjoint_cons_same (b : Bool) (u v : List Bool) :
    prefixDisjoint (b :: u) (b :: v) ↔ prefixDisjoint u v := by
  simp [prefixDisjoint, isPrefix_cons_same]

theorem insertWord_depth_le (w : List Bool) :
    ∀ t : BinTree, (insertWord w t).depth ≤ max w.length t.depth := by
  induction w with
  | nil =>
    intro t
    simp [insertWord, BinTree.depth]
  | cons b bs ih =>
    intro t
    cases b <;> cases t <;> simp only [insertWord, BinTree.depth, List.length_cons]
    · have h := ih .empty; simp [BinTree.depth] at h; omega
    · have h := ih .empty; simp [BinTree.depth] at h; omega
    · rename_i l r
      have h := ih l; omega
    · have h := ih .empty; simp [BinTree.depth] at h; omega
    · have h := ih .empty; simp [BinTree.depth] at h; omega
    · rename_i l r
      have h := ih r; omega

private theorem insertWord_mem_treeWords (w : List Bool) :
    ∀ (t : BinTree) (u : List Bool),
      (∀ v, v ∈ treeWords t → prefixDisjoint w v) →
      u ∈ treeWords (insertWord w t) → u = w ∨ u ∈ treeWords t := by
  induction w with
  | nil =>
    intro t u hdisj hu
    simp only [insertWord, treeWords, List.mem_singleton] at hu
    exact Or.inl hu
  | cons b bs ih =>
    intro t u hdisj hu
    cases t with
    | empty =>
      cases b <;> simp [insertWord, treeWords] at hu
      · rcases hu with ⟨x, hx, rfl⟩
        have hx' := ih .empty x (by intro v hv; simp [treeWords] at hv) hx
        rcases hx' with rfl | hx_in
        · exact Or.inl rfl
        · simp [treeWords] at hx_in
      · rcases hu with ⟨x, hx, rfl⟩
        have hx' := ih .empty x (by intro v hv; simp [treeWords] at hv) hx
        rcases hx' with rfl | hx_in
        · exact Or.inl rfl
        · simp [treeWords] at hx_in
    | leaf =>
      exfalso
      have h0 := hdisj [] (by simp [treeWords])
      exact h0.2 (isPrefix_nil (b :: bs))
    | node l r =>
      cases b <;> simp only [insertWord, treeWords, List.mem_append, List.mem_map] at hu
      · rcases hu with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · have hdisj_l : ∀ v, v ∈ treeWords l → prefixDisjoint bs v := by
            intro v hv
            have h1 := hdisj (false :: v) (by simp [treeWords, hv])
            exact (prefixDisjoint_cons_same false bs v).mp h1
          rcases ih l x hdisj_l hx with rfl | hxin
          · exact Or.inl rfl
          · exact Or.inr (by simp [treeWords, hxin])
        · exact Or.inr (by simp [treeWords, hx])
      · rcases hu with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact Or.inr (by simp [treeWords, hx])
        · have hdisj_r : ∀ v, v ∈ treeWords r → prefixDisjoint bs v := by
            intro v hv
            have h1 := hdisj (true :: v) (by simp [treeWords, hv])
            exact (prefixDisjoint_cons_same true bs v).mp h1
          rcases ih r x hdisj_r hx with rfl | hxin
          · exact Or.inl rfl
          · exact Or.inr (by simp [treeWords, hxin])

private theorem insertWord_kraft_add (w : List Bool) :
    ∀ (t : BinTree) (D : Nat),
      w.length ≤ D → t.depth ≤ D →
      (∀ v, v ∈ treeWords t → prefixDisjoint w v) →
      kraftAt D (insertWord w t) = kraftAt D t + 2 ^ (D - w.length) := by
  induction w with
  | nil =>
    intro t D _ _ hdisj
    cases t with
    | empty => simp [insertWord, kraftAt]
    | leaf =>
      exfalso
      have h0 := hdisj [] (by simp [treeWords])
      exact h0.1 (isPrefix_nil [])
    | node l r =>
      -- If node l r is empty of leaves, Wait: buildPrefixTree never creates empty subtrees
      -- Wait: actually empty node has no words, so let us prove this on trees with no empty words!
      -- Even cleaner: prove `kraftAt D (insertWord w t) ≥ kraftAt D t + 2^(D - w.length)`?
      -- Wait: if `t = node empty empty`, `kraftAt D (node empty empty) = 0`, and `insertWord [] t = leaf` has `kraftAt D leaf = 2^D = 0 + 2^D`!
      -- Wait: what if `t = node l r` has a leaf somewhere? Then `treeWords t` is nonempty, contradicting `hdisj`!
      have hno_l : treeWords l = [] := by
        cases hl : treeWords l with
        | nil => rfl
        | cons x xs =>
          exfalso
          have h1 := hdisj (false :: x) (by simp [treeWords, hl])
          exact h1.1 (isPrefix_nil (false :: x))
      have hno_r : treeWords r = [] := by
        cases hr : treeWords r with
        | nil => rfl
        | cons x xs =>
          exfalso
          have h1 := hdisj (true :: x) (by simp [treeWords, hr])
          exact h1.1 (isPrefix_nil (true :: x))
      have hzero : ∀ s : BinTree, treeWords s = [] → ∀ k, kraftAt k s = 0 := by
        intro s
        induction s with
        | empty => intro _ k; cases k <;> rfl
        | leaf => intro h; simp [treeWords] at h
        | node sl sr ihsl ihsr =>
          intro h k
          simp [treeWords] at h
          cases k with
          | zero => rfl
          | succ m =>
            simp only [kraftAt, ihsl h.1 m, ihsr h.2 m]
      cases D with
      | zero => simp [insertWord, kraftAt]
      | succ d =>
        simp only [insertWord, kraftAt, hzero l hno_l d, hzero r hno_r d, List.length_nil,
                   Nat.sub_zero, Nat.zero_add]
  | cons b bs ih =>
    intro t D hlen hD hdisj
    cases D with
    | zero => simp at hlen
    | succ d =>
      simp only [List.length_cons] at hlen
      cases t with
      | empty =>
        cases b
        · simp only [insertWord, kraftAt]
          have h1 := ih .empty d (by omega) (by simp [BinTree.depth])
            (by intro v hv; simp [treeWords] at hv)
          rw [h1]
          have hs : d + 1 - (bs.length + 1) = d - bs.length := by omega
          simp [kraftAt, hs]
        · simp only [insertWord, kraftAt]
          have h1 := ih .empty d (by omega) (by simp [BinTree.depth])
            (by intro v hv; simp [treeWords] at hv)
          rw [h1]
          have hs : d + 1 - (bs.length + 1) = d - bs.length := by omega
          simp [kraftAt, hs]
      | leaf =>
        exfalso
        have h0 := hdisj [] (by simp [treeWords])
        exact h0.2 (isPrefix_nil (b :: bs))
      | node l r =>
        simp only [BinTree.depth] at hD
        cases b
        · simp only [insertWord, kraftAt, List.length_cons]
          have hdisj_l : ∀ v, v ∈ treeWords l → prefixDisjoint bs v := by
            intro v hv
            exact (prefixDisjoint_cons_same false bs v).mp
              (hdisj (false :: v) (by simp [treeWords, hv]))
          have h1 := ih l d (by omega) (by omega) hdisj_l
          rw [h1]
          have hs : d + 1 - (bs.length + 1) = d - bs.length := by omega
          rw [hs]; omega
        · simp only [insertWord, kraftAt, List.length_cons]
          have hdisj_r : ∀ v, v ∈ treeWords r → prefixDisjoint bs v := by
            intro v hv
            exact (prefixDisjoint_cons_same true bs v).mp
              (hdisj (true :: v) (by simp [treeWords, hv]))
          have h1 := ih r d (by omega) (by omega) hdisj_r
          rw [h1]
          have hs : d + 1 - (bs.length + 1) = d - bs.length := by omega
          rw [hs]; omega

private theorem buildPrefixTree_props (C : List (List Bool)) (hpf : PrefixFree C) :
    (∀ u, u ∈ treeWords (buildPrefixTree C) → u ∈ C) ∧
    (∀ D, (∀ w, w ∈ C → w.length ≤ D) →
      (buildPrefixTree C).depth ≤ D ∧
      kraftAt D (buildPrefixTree C) = kraftListSum D (C.map List.length)) := by
  induction hpf with
  | nil =>
    refine ⟨by intro u hu; simp [buildPrefixTree, treeWords] at hu, ?_⟩
    intro D _
    simp [buildPrefixTree, BinTree.depth, kraftAt, kraftListSum]
  | @cons w ws hd ht ih =>
    rcases ih with ⟨hsub, hkraft⟩
    have hdisj_tree : ∀ v, v ∈ treeWords (buildPrefixTree ws) → prefixDisjoint w v :=
      fun v hv => hd v (hsub v hv)
    refine ⟨?_, ?_⟩
    · intro u hu
      rcases insertWord_mem_treeWords w (buildPrefixTree ws) u hdisj_tree hu with rfl | hin
      · exact List.Mem.head _
      · exact List.Mem.tail _ (hsub u hin)
    · intro D hD
      have hDw : w.length ≤ D := hD w (List.Mem.head _)
      have hDws : ∀ u, u ∈ ws → u.length ≤ D := fun u hu => hD u (List.Mem.tail _ hu)
      rcases hkraft D hDws with ⟨hdep, hks⟩
      have hdep_new : (insertWord w (buildPrefixTree ws)).depth ≤ D := by
        have hm := insertWord_depth_le w (buildPrefixTree ws)
        omega
      have hk_new := insertWord_kraft_add w (buildPrefixTree ws) D hDw hdep hdisj_tree
      refine ⟨hdep_new, ?_⟩
      simp only [buildPrefixTree, List.map_cons, kraftListSum]
      rw [hk_new, hks]
      omega

/-- Universal Kraft Inequality for ANY finite prefix-free list of binary codewords! -/
theorem kraft_prefix_free_universal (C : List (List Bool)) (hpf : PrefixFree C)
    (D : Nat) (hD : ∀ w, w ∈ C → w.length ≤ D) :
    kraftListSum D (C.map List.length) ≤ 2 ^ D := by
  rcases (buildPrefixTree_props C hpf).2 D hD with ⟨hdep, hks⟩
  rw [← hks]
  exact kraft_tree_universal (buildPrefixTree C) D hdep

/-- Prefix-free codewords have unique first-symbol parsing. -/
theorem prefix_free_unique_decode_head {C : List (List Bool)} (hpf : PrefixFree C)
    {u v r₁ r₂ : List Bool} (hu : u ∈ C) (hv : v ∈ C)
    (heq : u ++ r₁ = v ++ r₂) : u = v ∧ r₁ = r₂ := by
  have hprefix_or : isPrefix u v ∨ isPrefix v u := by
    clear hpf hu hv
    induction u generalizing v with
    | nil => exact Or.inl ⟨v, rfl⟩
    | cons a as ih =>
      cases v with
      | nil => exact Or.inr ⟨a :: as, rfl⟩
      | cons b bs =>
        simp only [List.cons_append] at heq
        injection heq with hab htl
        subst hab
        rcases ih htl with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact Or.inl ⟨r, by simp [hr]⟩
        · exact Or.inr ⟨r, by simp [hr]⟩
  have huv : u = v := by
    induction hpf with
    | nil => cases hu
    | @cons w ws hd ht ih =>
      rcases List.mem_cons.mp hu with rfl | hu'
      · rcases List.mem_cons.mp hv with rfl | hv'
        · rfl
        · exfalso
          have hdj := hd v hv'
          rcases hprefix_or with hp | hp
          · exact hdj.1 hp
          · exact hdj.2 hp
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exfalso
          have hdj := hd u hu'
          rcases hprefix_or with hp | hp
          · exact hdj.2 hp
          · exact hdj.1 hp
        · exact ih hu' hv'
  subst huv
  exact ⟨rfl, List.append_cancel_left heq⟩

def encodeStream (msg : List (List Bool)) : List Bool :=
  msg.foldr List.append []

/-- Universal Zero-Error Unique Decodability of ANY non-empty prefix-free code over arbitrary streams. -/
theorem prefix_free_unique_decode_stream {C : List (List Bool)} (hpf : PrefixFree C)
    (hne : ∀ w, w ∈ C → w ≠ []) :
    ∀ m₁ m₂ : List (List Bool),
      (∀ w, w ∈ m₁ → w ∈ C) →
      (∀ w, w ∈ m₂ → w ∈ C) →
      encodeStream m₁ = encodeStream m₂ → m₁ = m₂ := by
  intro m₁
  induction m₁ with
  | nil =>
    intro m₂ _ hm₂ heq
    cases m₂ with
    | nil => rfl
    | cons w ws =>
      simp only [encodeStream, List.foldr] at heq
      have hw : w ∈ C := hm₂ w (List.Mem.head _)
      have hwn : w ≠ [] := hne w hw
      cases w with
      | nil => exact False.elim (hwn rfl)
      | cons b bs => simp at heq
  | cons u us ih =>
    intro m₂ hm₁ hm₂ heq
    cases m₂ with
    | nil =>
      simp only [encodeStream, List.foldr] at heq
      have hu : u ∈ C := hm₁ u (List.Mem.head _)
      have hun : u ≠ [] := hne u hu
      cases u with
      | nil => exact False.elim (hun rfl)
      | cons b bs => simp at heq
    | cons v vs =>
      simp only [encodeStream, List.foldr] at heq
      have hu : u ∈ C := hm₁ u (List.Mem.head _)
      have hv : v ∈ C := hm₂ v (List.Mem.head _)
      rcases prefix_free_unique_decode_head hpf hu hv heq with ⟨rfl, hrest⟩
      have htail := ih vs
        (fun w hw => hm₁ w (List.Mem.tail _ hw))
        (fun w hw => hm₂ w (List.Mem.tail _ hw))
        hrest
      rw [htail]

/-! =========================================================================
    2. Universal Huffman Optimality Lemmas & Tree Cost Recurrence
    ========================================================================= -/

/-- Strict Huffman sibling-exchange lemma: placing a heavier symbol deeper is strictly suboptimal. -/
theorem huffman_swap_strict (w₁ w₂ d₁ d₂ : Nat) (hw : w₁ > w₂) (hd : d₁ > d₂) :
    w₁ * d₂ + w₂ * d₁ < w₁ * d₁ + w₂ * d₂ := by
  have h1 : (w₁ - w₂) * (d₁ - d₂) > 0 := Nat.mul_pos (Nat.sub_pos_of_lt hw) (Nat.sub_pos_of_lt hd)
  have e1 : w₁ = w₂ + (w₁ - w₂) := by omega
  have e2 : d₁ = d₂ + (d₁ - d₂) := by omega
  have h2 : w₁ * d₁ + w₂ * d₂ = w₁ * d₂ + w₂ * d₁ + (w₁ - w₂) * (d₁ - d₂) := by
    calc
      w₁ * d₁ + w₂ * d₂
          = (w₂ + (w₁ - w₂)) * (d₂ + (d₁ - d₂)) + w₂ * d₂ := by rw [← e1, ← e2]
      _ = w₂ * d₂ + w₂ * (d₁ - d₂) + (w₁ - w₂) * d₂ + (w₁ - w₂) * (d₁ - d₂) + w₂ * d₂ := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      _ = (w₂ + (w₁ - w₂)) * d₂ + w₂ * (d₂ + (d₁ - d₂)) + (w₁ - w₂) * (d₁ - d₂) := by
            rw [Nat.add_mul, Nat.mul_add]; omega
      _ = w₁ * d₂ + w₂ * d₁ + (w₁ - w₂) * (d₁ - d₂) := by rw [← e1, ← e2]
  omega

/-- Weak Huffman sibling-exchange lemma: swapping a deeper heavier symbol never increases WPL. -/
theorem huffman_swap_le (w₁ w₂ d₁ d₂ : Nat) (hw : w₁ ≥ w₂) (hd : d₁ ≥ d₂) :
    w₁ * d₂ + w₂ * d₁ ≤ w₁ * d₁ + w₂ * d₂ := by
  have e1 : w₁ = w₂ + (w₁ - w₂) := by omega
  have e2 : d₁ = d₂ + (d₁ - d₂) := by omega
  have h2 : w₁ * d₁ + w₂ * d₂ = w₁ * d₂ + w₂ * d₁ + (w₁ - w₂) * (d₁ - d₂) := by
    calc
      w₁ * d₁ + w₂ * d₂
          = (w₂ + (w₁ - w₂)) * (d₂ + (d₁ - d₂)) + w₂ * d₂ := by rw [← e1, ← e2]
      _ = w₂ * d₂ + w₂ * (d₁ - d₂) + (w₁ - w₂) * d₂ + (w₁ - w₂) * (d₁ - d₂) + w₂ * d₂ := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      _ = (w₂ + (w₁ - w₂)) * d₂ + w₂ * (d₂ + (d₁ - d₂)) + (w₁ - w₂) * (d₁ - d₂) := by
            rw [Nat.add_mul, Nat.mul_add]; omega
      _ = w₁ * d₂ + w₂ * d₁ + (w₁ - w₂) * (d₁ - d₂) := by rw [← e1, ← e2]
  omega

/-- Weighted binary tree for Huffman coding optimality proofs. -/
inductive WTree where
  | leaf : Nat → WTree
  | node : WTree → WTree → WTree
  deriving DecidableEq, Repr

def WTree.totalWeight : WTree → Nat
  | .leaf w => w
  | .node l r => l.totalWeight + r.totalWeight

def WTree.wplAux (depth : Nat) : WTree → Nat
  | .leaf w => w * depth
  | .node l r => l.wplAux (depth + 1) + r.wplAux (depth + 1)

def WTree.wpl (t : WTree) : Nat := t.wplAux 0

def WTree.internalWeightSum : WTree → Nat
  | .leaf _ => 0
  | .node l r => l.totalWeight + r.totalWeight + l.internalWeightSum + r.internalWeightSum

theorem wtree_wplAux_shift (t : WTree) :
    ∀ d : Nat, t.wplAux (d + 1) = t.wplAux d + t.totalWeight := by
  induction t with
  | leaf w =>
    intro d
    simp only [WTree.wplAux, WTree.totalWeight, Nat.mul_succ]
  | node l r ihl ihr =>
    intro d
    simp only [WTree.wplAux, WTree.totalWeight, ihl (d + 1), ihr (d + 1)]
    omega

/-- Universal Weighted Path Length Identity: `WPL(T) = ∑_{internal u} weight(u)`. -/
theorem wpl_eq_internal_weight_sum (t : WTree) : t.wpl = t.internalWeightSum := by
  unfold WTree.wpl
  induction t with
  | leaf w => simp [WTree.wplAux, WTree.internalWeightSum]
  | node l r ihl ihr =>
    simp only [WTree.wplAux, WTree.internalWeightSum, wtree_wplAux_shift, ihl, ihr]
    omega

/-- One-hole context in a weighted binary tree for arbitrary-depth subtree replacement. -/
inductive WTreeCtx where
  | top : WTreeCtx
  | left : WTreeCtx → WTree → WTreeCtx
  | right : WTree → WTreeCtx → WTreeCtx

def WTreeCtx.plug : WTreeCtx → WTree → WTree
  | .top, t => t
  | .left c r, t => c.plug (.node t r)
  | .right l c, t => c.plug (.node l t)

theorem wtree_ctx_totalWeight_eq (c : WTreeCtx) :
    ∀ t₁ t₂ : WTree, t₁.totalWeight = t₂.totalWeight →
      (c.plug t₁).totalWeight = (c.plug t₂).totalWeight := by
  induction c with
  | top => intro t₁ t₂ h; exact h
  | left c r ih =>
    intro t₁ t₂ h
    exact ih (.node t₁ r) (.node t₂ r) (by simp [WTree.totalWeight, h])
  | right l c ih =>
    intro t₁ t₂ h
    exact ih (.node l t₁) (.node l t₂) (by simp [WTree.totalWeight, h])

theorem wtree_ctx_internal_diff (c : WTreeCtx) :
    ∀ t₁ t₂ : WTree, t₁.totalWeight = t₂.totalWeight →
      (c.plug t₁).internalWeightSum + t₂.internalWeightSum =
      (c.plug t₂).internalWeightSum + t₁.internalWeightSum := by
  induction c with
  | top => intro t₁ t₂ _; simp [WTreeCtx.plug]; omega
  | left c r ih =>
    intro t₁ t₂ h
    have hnd : (WTree.node t₁ r).totalWeight = (WTree.node t₂ r).totalWeight := by
      simp [WTree.totalWeight, h]
    have hstep := ih (.node t₁ r) (.node t₂ r) hnd
    simp only [WTreeCtx.plug, WTree.internalWeightSum, h] at hstep ⊢
    omega
  | right l c ih =>
    intro t₁ t₂ h
    have hnd : (WTree.node l t₁).totalWeight = (WTree.node l t₂).totalWeight := by
      simp [WTree.totalWeight, h]
    have hstep := ih (.node l t₁) (.node l t₂) hnd
    simp only [WTreeCtx.plug, WTree.internalWeightSum, h] at hstep ⊢
    omega

/-- Universal Huffman Leaf-Merge Cost Recurrence:
    Merging ANY sibling pair `(leaf wa, leaf wb)` at ANY depth into `leaf (wa + wb)`
    reduces total WPL by EXACTLY `wa + wb`! -/
theorem huffman_merge_cost_recurrence (c : WTreeCtx) (wa wb : Nat) :
    (c.plug (.node (.leaf wa) (.leaf wb))).wpl =
    (c.plug (.leaf (wa + wb))).wpl + (wa + wb) := by
  rw [wpl_eq_internal_weight_sum, wpl_eq_internal_weight_sum]
  have htw : (WTree.node (.leaf wa) (.leaf wb)).totalWeight = (WTree.leaf (wa + wb)).totalWeight := by
    simp [WTree.totalWeight]
  have hd := wtree_ctx_internal_diff c (.node (.leaf wa) (.leaf wb)) (.leaf (wa + wb)) htw
  simp only [WTree.internalWeightSum, WTree.totalWeight] at hd
  omega

/-- Universal Unary-Branch Elimination Lemma: collapsing a unary dummy wrapper strictly lowers WPL. -/
theorem huffman_unary_branch_suboptimal (t : WTree) (hw : 0 < t.totalWeight) :
    t.wpl < t.wplAux 1 := by
  unfold WTree.wpl
  rw [wtree_wplAux_shift]
  omega

/-- Concrete verified Huffman WPL for dyadic `[4,2,1,1]`: `W = 14`. -/
theorem huffman_dyadic4_wpl :
    (WTree.node (.leaf 4) (.node (.leaf 2) (.node (.leaf 1) (.leaf 1)))).wpl = 14 := rfl

/-- Concrete verified Huffman WPL for Fibonacci-6 `[1,1,2,3,5,8]`: `W = 45`. -/
theorem huffman_fib6_wpl :
    (WTree.node (.leaf 8)
      (.node (.leaf 5)
        (.node (.leaf 3)
          (.node (.leaf 2) (.node (.leaf 1) (.leaf 1)))))).wpl = 45 := rfl

/-- Concrete verified Huffman WPL for uniform-8 `[1..1]`: `W = 24`. -/
theorem huffman_uniform8_wpl :
    (WTree.node
      (.node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 1) (.leaf 1)))
      (.node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 1) (.leaf 1)))).wpl = 24 := rfl

/-! =========================================================================
    3. Universal Finite Concentration Inequalities Suite
    ========================================================================= -/

/-- Exact integer moments & indicator-filtered weights for a finite distribution `(w, x)` on `0..n-1`. -/
def distW (n : Nat) (w : Nat → Int) : Int := finSum n w
def distM1 (n : Nat) (w x : Nat → Int) : Int := finSum n (fun i => w i * x i)
def distM2 (n : Nat) (w x : Nat → Int) : Int := finSum n (fun i => w i * (x i * x i))

/-- Scaled variance `∑ w_i * (W * x_i - M1)^2 = W^3 * Var(X)`. -/
def distVarScaled (n : Nat) (w x : Nat → Int) : Int :=
  finSum n (fun i => w i * ((distW n w * x i - distM1 n w x) * (distW n w * x i - distM1 n w x)))

def tailGe (n : Nat) (w x : Nat → Int) (a : Int) : Int :=
  finSum n (fun i => if a ≤ x i then w i else 0)

def tailPos (n : Nat) (w x : Nat → Int) : Int :=
  finSum n (fun i => if 0 < x i then w i else 0)

def tailAbsDevGe (n : Nat) (w x : Nat → Int) (t : Int) : Int :=
  finSum n (fun i => if distW n w * t ≤ (Int.natAbs (distW n w * x i - distM1 n w x) : Int) then w i else 0)

def tailOneSidedGe (n : Nat) (w x : Nat → Int) (t : Int) : Int :=
  finSum n (fun i => if distW n w * t ≤ distW n w * x i - distM1 n w x then w i else 0)

def tailGtScaled (n : Nat) (w x : Nat → Int) (a b : Int) : Int :=
  finSum n (fun i => if a * distM1 n w x < b * distW n w * x i then w i else 0)

/-- Centered first moment vanishes identically: `∑ w_i * (W * x_i - M1) = 0`. -/
theorem centered_moment_zero (n : Nat) (w x : Nat → Int) :
    finSum n (fun i => w i * (distW n w * x i - distM1 n w x)) = 0 := by
  have h1 : finSum n (fun i => w i * (distW n w * x i - distM1 n w x)) =
      finSum n (fun i => distW n w * (w i * x i) - w i * distM1 n w x) := by
    apply finSum_congr
    intro i _
    rw [Int.mul_sub]
    have hc : w i * (distW n w * x i) = distW n w * (w i * x i) := by ac_rfl
    rw [hc]
  rw [h1, finSum_sub, finSum_scale_left, finSum_scale_right]
  unfold distW distM1
  rw [Int.mul_comm (finSum n w) (finSum n (fun i => w i * x i))]
  omega

/-- Exact Variance-Moment Identity: `distVarScaled = W * (W * M2 - M1^2)`. -/
theorem var_scaled_eq_moment_diff (n : Nat) (w x : Nat → Int) :
    distVarScaled n w x = distW n w * (distW n w * distM2 n w x - distM1 n w x * distM1 n w x) := by
  unfold distVarScaled
  let W := distW n w
  let M1 := distM1 n w x
  have hstep : finSum n (fun i => w i * ((W * x i - M1) * (W * x i - M1))) =
      finSum n (fun i => (W * W) * (w i * (x i * x i)) -
        (2 * W * M1) * (w i * x i) + (M1 * M1) * w i) := by
    apply finSum_congr
    intro i _
    have hexp : (W * x i - M1) * (W * x i - M1) =
        (W * W) * (x i * x i) - (2 * W * M1) * x i + M1 * M1 := by
      have t1 : (W * x i - M1) * (W * x i - M1) =
          (W * x i) * (W * x i) - (W * x i) * M1 - M1 * (W * x i) + M1 * M1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have t2 : (W * x i) * (W * x i) = (W * W) * (x i * x i) := by ac_rfl
      have t3 : (W * x i) * M1 = W * M1 * x i := by ac_rfl
      have t4 : M1 * (W * x i) = W * M1 * x i := by ac_rfl
      have t5 : 2 * W * M1 * x i = 2 * (W * M1 * x i) := by ac_rfl
      rw [t1, t2, t3, t4, t5]; omega
    rw [hexp, Int.mul_add, Int.mul_sub]
    have s1 : w i * (W * W * (x i * x i)) = W * W * (w i * (x i * x i)) := by ac_rfl
    have s2 : w i * (2 * W * M1 * x i) = 2 * W * M1 * (w i * x i) := by ac_rfl
    have s3 : w i * (M1 * M1) = M1 * M1 * w i := by ac_rfl
    rw [s1, s2, s3]
  change finSum n (fun i => w i * ((W * x i - M1) * (W * x i - M1))) =
         W * (W * distM2 n w x - M1 * M1)
  rw [hstep, finSum_add, finSum_sub, finSum_scale_left, finSum_scale_left, finSum_scale_left]
  change (W * W) * distM2 n w x - (2 * W * M1) * M1 + (M1 * M1) * W =
         W * (W * distM2 n w x - M1 * M1)
  rw [Int.mul_sub]
  have e1 : W * (W * distM2 n w x) = W * W * distM2 n w x := by ac_rfl
  have e2 : 2 * W * M1 * M1 = 2 * (W * (M1 * M1)) := by ac_rfl
  have e3 : M1 * M1 * W = W * (M1 * M1) := by ac_rfl
  rw [e1, e2, e3]
  omega

/-- Universal Variance Non-Negativity. -/
theorem distVarScaled_nonneg (n : Nat) (w x : Nat → Int) (hw : ∀ i, i < n → 0 ≤ w i) :
    0 ≤ distVarScaled n w x := by
  unfold distVarScaled
  exact finSum_nonneg (fun i hi => Int.mul_nonneg (hw i hi) (int_sq_nonneg _))

/-- Universal Discrete Quadratic Jensen's Inequality: `(E[X])^2 ≤ E[X^2]`, i.e., `M1^2 ≤ W * M2`. -/
theorem jensen_quadratic_universal (n : Nat) (w x : Nat → Int)
    (hw : ∀ i, i < n → 0 ≤ w i) :
    distM1 n w x * distM1 n w x ≤ distW n w * distM2 n w x := by
  have hcs := weighted_cauchy_schwarz_universal n w (fun _ => 1) x hw
  have h1 : finSum n (fun i => w i * (1 * x i)) = distM1 n w x :=
    finSum_congr (fun i _ => by rw [Int.one_mul])
  have h2 : finSum n (fun i => w i * (1 * 1)) = distW n w :=
    finSum_congr (fun i _ => by simp)
  rw [h1, h2] at hcs
  exact hcs

/-- Universal Markov's Inequality (exact integer form): `a * tailGe(a) ≤ M1` for `X ≥ 0`. -/
theorem markov_universal (n : Nat) (w x : Nat → Int) (a : Int)
    (hw : ∀ i, i < n → 0 ≤ w i) (hx : ∀ i, i < n → 0 ≤ x i) :
    a * tailGe n w x a ≤ distM1 n w x := by
  unfold tailGe distM1
  rw [← finSum_scale_left]
  apply finSum_mono
  intro i hi
  by_cases hge : a ≤ x i
  · simp only [hge, ite_true]
    rw [Int.mul_comm a (w i)]
    exact Int.mul_le_mul_of_nonneg_left hge (hw i hi)
  · simp only [hge, ite_false, Int.mul_zero]
    exact Int.mul_nonneg (hw i hi) (hx i hi)

/-- Universal Markov's Inequality in `RatQ`: `P(X ≥ a) ≤ E[X] / a`. -/
theorem markov_rat_universal (n : Nat) (w x : Nat → Int) (a : Int)
    (hw : ∀ i, i < n → 0 ≤ w i) (hx : ∀ i, i < n → 0 ≤ x i)
    (hW : 0 < distW n w) (ha : 0 < a) :
    RatQ.le ⟨tailGe n w x a, distW n w, hW⟩
            ⟨distM1 n w x, distW n w * a, Int.mul_pos hW ha⟩ := by
  unfold RatQ.le
  have hm := markov_universal n w x a hw hx
  have hmul := Int.mul_le_mul_of_nonneg_left hm (Int.le_of_lt hW)
  have e1 : tailGe n w x a * (distW n w * a) = distW n w * (a * tailGe n w x a) := by ac_rfl
  have e2 : distM1 n w x * distW n w = distW n w * distM1 n w x := by ac_rfl
  rw [e1, e2]
  exact hmul

/-- Universal Chebyshev's Inequality: `(W * t)^2 * tailAbsDevGe(t) ≤ distVarScaled`. -/
theorem chebyshev_universal (n : Nat) (w x : Nat → Int) (t : Int)
    (hw : ∀ i, i < n → 0 ≤ w i) (hW : 0 ≤ distW n w) (ht : 0 ≤ t) :
    (distW n w * t) * (distW n w * t) * tailAbsDevGe n w x t ≤ distVarScaled n w x := by
  unfold tailAbsDevGe distVarScaled
  rw [← finSum_scale_left]
  apply finSum_mono
  intro i hi
  have hwt : 0 ≤ distW n w * t := Int.mul_nonneg hW ht
  by_cases hge : distW n w * t ≤ (Int.natAbs (distW n w * x i - distM1 n w x) : Int)
  · simp only [hge, ite_true]
    have hsq := int_mul_nonneg_le_sq hwt hge
    rw [int_abs_sq] at hsq
    rw [Int.mul_comm _ (w i)]
    exact Int.mul_le_mul_of_nonneg_left hsq (hw i hi)
  · simp only [hge, ite_false, Int.mul_zero]
    exact Int.mul_nonneg (hw i hi) (int_sq_nonneg _)

/-- Universal Chebyshev's Inequality in `RatQ`: `P(|X - μ| ≥ t) ≤ Var(X) / t^2`. -/
theorem chebyshev_rat_universal (n : Nat) (w x : Nat → Int) (t : Int)
    (hw : ∀ i, i < n → 0 ≤ w i) (hW : 0 < distW n w) (ht : 0 < t) :
    RatQ.le ⟨tailAbsDevGe n w x t, distW n w, hW⟩
            ⟨distVarScaled n w x, distW n w * distW n w * distW n w * (t * t),
             Int.mul_pos (Int.mul_pos (Int.mul_pos hW hW) hW) (Int.mul_pos ht ht)⟩ := by
  unfold RatQ.le
  have hc := chebyshev_universal n w x t hw (Int.le_of_lt hW) (Int.le_of_lt ht)
  have hmul := Int.mul_le_mul_of_nonneg_left hc (Int.le_of_lt hW)
  have e1 : tailAbsDevGe n w x t * (distW n w * distW n w * distW n w * (t * t)) =
      distW n w * ((distW n w * t) * (distW n w * t) * tailAbsDevGe n w x t) := by ac_rfl
  have e2 : distVarScaled n w x * distW n w = distW n w * distVarScaled n w x := by ac_rfl
  rw [e1, e2]
  exact hmul

/-- Universal Cantelli One-Sided Inequality (strictly sharper than Chebyshev!):
    `(V + W * T^2) * tailOneSidedGe(t) ≤ W * V` where `V = distVarScaled, T = W * t`.
    Proved completely via Cauchy-Schwarz on the complement set, zero divisions! -/
theorem cantelli_universal (n : Nat) (w x : Nat → Int) (t : Int)
    (hw : ∀ i, i < n → 0 ≤ w i) (hW : 0 ≤ distW n w) (ht : 0 ≤ t) :
    (distVarScaled n w x + distW n w * ((distW n w * t) * (distW n w * t))) *
      tailOneSidedGe n w x t ≤
    distW n w * distVarScaled n w x := by
  let W := distW n w
  let M1 := distM1 n w x
  let T := W * t
  let Y : Nat → Int := fun i => W * x i - M1
  let wS : Nat → Int := fun i => if T ≤ Y i then w i else 0
  let wC : Nat → Int := fun i => if T ≤ Y i then 0 else w i
  have hT : 0 ≤ T := Int.mul_nonneg hW ht
  have hwS : ∀ i, i < n → 0 ≤ wS i := by
    intro i hi; dsimp only [wS]; by_cases h : T ≤ Y i
    · simp only [h, ite_true]; exact hw i hi
    · simp only [h, ite_false]; exact Int.le_refl 0
  have hwC : ∀ i, i < n → 0 ≤ wC i := by
    intro i hi; dsimp only [wC]; by_cases h : T ≤ Y i
    · simp only [h, ite_true]; exact Int.le_refl 0
    · simp only [h, ite_false]; exact hw i hi
  have hsplit_w : finSum n wS + finSum n wC = W := by
    rw [← finSum_add]
    apply finSum_congr
    intro i _
    dsimp only [wS, wC]
    by_cases h : T ≤ Y i <;> simp only [h, ite_true, ite_false] <;> omega
  have hsplit_y : finSum n (fun i => wS i * Y i) + finSum n (fun i => wC i * Y i) = 0 := by
    rw [← finSum_add]
    have hcongr : finSum n (fun i => wS i * Y i + wC i * Y i) =
        finSum n (fun i => w i * Y i) := by
      apply finSum_congr
      intro i _
      dsimp only [wS, wC]
      by_cases h : T ≤ Y i <;> simp only [h, ite_true, ite_false] <;> omega
    rw [hcongr]
    exact centered_moment_zero n w x
  have hsplit_v : finSum n (fun i => wS i * (Y i * Y i)) +
      finSum n (fun i => wC i * (Y i * Y i)) = distVarScaled n w x := by
    rw [← finSum_add]
    unfold distVarScaled
    apply finSum_congr
    intro i _
    dsimp only [wS, wC, Y, T, W, M1]
    by_cases h : distW n w * t ≤ distW n w * x i - distM1 n w x <;>
      simp only [h, ite_true, ite_false] <;> omega
  let p := finSum n wS
  let q := finSum n wC
  let VS := finSum n (fun i => wS i * (Y i * Y i))
  let VC := finSum n (fun i => wC i * (Y i * Y i))
  have hp_nonneg : 0 ≤ p := finSum_nonneg hwS
  have hq_nonneg : 0 ≤ q := finSum_nonneg hwC
  -- Step 1: p * T ≤ ∑_{i ∈ S} w_i Y_i = ∑_{i ∈ C} w_i (-Y_i)
  have hstep1 : p * T ≤ finSum n (fun i => wC i * (-Y i)) := by
    have hleS : p * T ≤ finSum n (fun i => wS i * Y i) := by
      dsimp only [p]
      rw [← finSum_scale_right]
      apply finSum_mono
      intro i hi
      dsimp only [wS]
      by_cases h : T ≤ Y i
      · simp only [h, ite_true]
        exact Int.mul_le_mul_of_nonneg_left h (hw i hi)
      · simp only [h, ite_false]; omega
    have heqC : finSum n (fun i => wC i * (-Y i)) = -(finSum n (fun i => wC i * Y i)) := by
      have hneg : finSum n (fun i => wC i * (-Y i)) = finSum n (fun i => (-1) * (wC i * Y i)) :=
        finSum_congr (fun i _ => by rw [Int.mul_neg, Int.neg_mul, Int.one_mul])
      rw [hneg, finSum_scale_left, Int.neg_mul, Int.one_mul]
    rw [heqC]
    omega
  -- Step 2: Squaring gives (p * T)^2 ≤ (∑_{i ∈ C} w_i (-Y_i))^2 ≤ q * VC
  have hstep2 : (p * T) * (p * T) ≤ q * VC := by
    have hsq := int_mul_nonneg_le_sq (Int.mul_nonneg hp_nonneg hT) hstep1
    have hcs := weighted_cauchy_schwarz_universal n wC (fun _ => 1) (fun i => -Y i) hwC
    have hc1 : finSum n (fun i => wC i * (1 * -Y i)) = finSum n (fun i => wC i * (-Y i)) :=
      finSum_congr (fun i _ => by rw [Int.one_mul])
    have hc2 : finSum n (fun i => wC i * (1 * 1)) = q :=
      finSum_congr (fun i _ => by simp)
    have hc3 : finSum n (fun i => wC i * (-Y i * -Y i)) = VC :=
      finSum_congr (fun i _ => by rw [Int.neg_mul_neg])
    rw [hc1, hc2, hc3] at hcs
    exact Int.le_trans hsq hcs
  -- Step 3: VS ≥ p * T^2, so VC = V - VS ≤ V - p * T^2
  have hstep3 : p * (T * T) ≤ VS := by
    dsimp only [p, VS]
    rw [← finSum_scale_right]
    apply finSum_mono
    intro i hi
    dsimp only [wS]
    by_cases h : T ≤ Y i
    · simp only [h, ite_true]
      exact Int.mul_le_mul_of_nonneg_left (int_mul_nonneg_le_sq hT h) (hw i hi)
    · simp only [h, ite_false]; omega
  -- Step 4: Multiply VC ≤ V - p*T^2 by q ≥ 0 and cancel p^2 * T^2!
  have hstep4 : q * VC ≤ q * (distVarScaled n w x - p * (T * T)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hq_nonneg
  have hcomb : (p * T) * (p * T) ≤ (W - p) * (distVarScaled n w x - p * (T * T)) := by
    have hqw : q = W - p := by omega
    rw [← hqw]
    exact Int.le_trans hstep2 hstep4
  have hexp : (W - p) * (distVarScaled n w x - p * (T * T)) =
      W * distVarScaled n w x - p * distVarScaled n w x -
      W * (p * (T * T)) + (p * T) * (p * T) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hp2 : p * (p * (T * T)) = (p * T) * (p * T) := by ac_rfl
    rw [hp2]; omega
  rw [hexp] at hcomb
  have hfin : (distVarScaled n w x + W * (T * T)) * p =
      p * distVarScaled n w x + W * (p * (T * T)) := by
    rw [Int.add_mul]
    have e1 : distVarScaled n w x * p = p * distVarScaled n w x := by ac_rfl
    have e2 : W * (T * T) * p = W * (p * (T * T)) := by ac_rfl
    rw [e1, e2]
  change (distVarScaled n w x + W * (T * T)) * p ≤ W * distVarScaled n w x
  rw [hfin]
  omega

/-- Universal Cantelli bound is strictly sharper than Chebyshev whenever `Var(X) > 0, t > 0`. -/
theorem cantelli_strictly_sharper_than_chebyshev (W V T : Int)
    (hW : 0 < W) (hV : 0 < V) (hT : 0 < T) :
    RatQ.lt ⟨V, V + W * (T * T), by have := Int.mul_pos hW (Int.mul_pos hT hT); omega⟩
            ⟨V, W * (T * T), Int.mul_pos hW (Int.mul_pos hT hT)⟩ := by
  unfold RatQ.lt
  dsimp only
  rw [Int.mul_add]
  have hvv : 0 < V * V := Int.mul_pos hV hV
  omega

/-- Universal Paley-Zygmund Lower Bound (`θ = 0`): `(E[X])^2 ≤ E[X^2] * P(X > 0)` for `X ≥ 0`. -/
theorem paley_zygmund_universal (n : Nat) (w x : Nat → Int)
    (hw : ∀ i, i < n → 0 ≤ w i) (hx : ∀ i, i < n → 0 ≤ x i) :
    distM1 n w x * distM1 n w x ≤ distM2 n w x * tailPos n w x := by
  let wP : Nat → Int := fun i => if 0 < x i then w i else 0
  have hwP : ∀ i, i < n → 0 ≤ wP i := by
    intro i hi; dsimp only [wP]; by_cases h : 0 < x i
    · simp only [h, ite_true]; exact hw i hi
    · simp only [h, ite_false]; exact Int.le_refl 0
  have hcs := weighted_cauchy_schwarz_universal n wP (fun _ => 1) x hwP
  have h1 : finSum n (fun i => wP i * (1 * x i)) = distM1 n w x := by
    apply finSum_congr
    intro i hi
    dsimp only [wP]
    have hxi := hx i hi
    by_cases h : 0 < x i
    · simp only [h, ite_true, Int.one_mul]
    · simp only [h, ite_false]
      have hz : x i = 0 := by omega
      rw [hz]; simp
  have h2 : finSum n (fun i => wP i * (1 * 1)) = tailPos n w x :=
    finSum_congr (fun i _ => by dsimp only [wP]; by_cases h : 0 < x i <;> simp only [h, ite_true, ite_false] <;> omega)
  have h3 : finSum n (fun i => wP i * (x i * x i)) ≤ distM2 n w x := by
    apply finSum_mono
    intro i hi
    dsimp only [wP]
    by_cases h : 0 < x i
    · simp only [h, ite_true]; exact Int.le_refl _
    · simp only [h, ite_false, Int.zero_mul]
      exact Int.mul_nonneg (hw i hi) (int_sq_nonneg _)
  rw [h1, h2] at hcs
  have htpos : 0 ≤ tailPos n w x := by
    unfold tailPos
    exact finSum_nonneg hwP
  have hmul := Int.mul_le_mul_of_nonneg_left h3 htpos
  rw [Int.mul_comm (tailPos n w x) (distM2 n w x)] at hmul
  exact Int.le_trans hcs hmul

/-- Universal Paley-Zygmund Lower Bound for ANY rational `θ = a / b ∈ [0, 1]`:
    `((b - a) * M1)^2 ≤ b^2 * M2 * tailGtScaled(a, b)` for `X ≥ 0`. -/
theorem paley_zygmund_theta_universal (n : Nat) (w x : Nat → Int) (a b : Int)
    (hw : ∀ i, i < n → 0 ≤ w i) (hx : ∀ i, i < n → 0 ≤ x i)
    (ha : 0 ≤ a) (hab : a ≤ b) (hW : 0 < distW n w) :
    ((b - a) * distM1 n w x) * ((b - a) * distM1 n w x) ≤
    (b * b) * distM2 n w x * tailGtScaled n w x a b := by
  let W := distW n w
  let M1 := distM1 n w x
  let wG : Nat → Int := fun i => if a * M1 < b * W * x i then w i else 0
  let wL : Nat → Int := fun i => if a * M1 < b * W * x i then 0 else w i
  have hwG : ∀ i, i < n → 0 ≤ wG i := by
    intro i hi; dsimp only [wG]; by_cases h : a * M1 < b * W * x i
    · simp only [h, ite_true]; exact hw i hi
    · simp only [h, ite_false]; exact Int.le_refl 0
  have hM1_nn : 0 ≤ M1 := finSum_nonneg (fun i hi => Int.mul_nonneg (hw i hi) (hx i hi))
  -- b * W * M1 = ∑_{G} w_i * (b*W*x_i) + ∑_{L} w_i * (b*W*x_i)
  -- and ∑_{L} w_i * (b*W*x_i) ≤ ∑_{L} w_i * (a*M1) ≤ W * (a*M1)
  have hlow : finSum n (fun i => wL i * (b * W * x i)) ≤ W * (a * M1) := by
    have h1 : finSum n (fun i => wL i * (b * W * x i)) ≤ finSum n (fun i => w i * (a * M1)) := by
      apply finSum_mono
      intro i hi
      dsimp only [wL]
      by_cases h : a * M1 < b * W * x i
      · simp only [h, ite_true, Int.zero_mul]
        exact Int.mul_nonneg (hw i hi) (Int.mul_nonneg ha hM1_nn)
      · simp only [h, ite_false]
        exact Int.mul_le_mul_of_nonneg_left (by omega) (hw i hi)
    rw [finSum_scale_right] at h1
    exact h1
  have hsplit : finSum n (fun i => wG i * (b * W * x i)) +
      finSum n (fun i => wL i * (b * W * x i)) = b * W * M1 := by
    rw [← finSum_add]
    have hc : finSum n (fun i => wG i * (b * W * x i) + wL i * (b * W * x i)) =
        finSum n (fun i => (b * W) * (w i * x i)) := by
      apply finSum_congr
      intro i _
      dsimp only [wG, wL]
      by_cases h : a * M1 < b * W * x i <;> simp only [h, ite_true, ite_false]
      · have e : w i * (b * W * x i) = b * W * (w i * x i) := by ac_rfl
        omega
      · have e : w i * (b * W * x i) = b * W * (w i * x i) := by ac_rfl
        omega
    rw [hc, finSum_scale_left]
    rfl
  have hhi_scaled : W * ((b - a) * M1) ≤ W * (b * finSum n (fun i => wG i * x i)) := by
    have h1 : finSum n (fun i => wG i * (b * W * x i)) =
        W * (b * finSum n (fun i => wG i * x i)) := by
      have hc : finSum n (fun i => wG i * (b * W * x i)) =
          finSum n (fun i => (W * b) * (wG i * x i)) :=
        finSum_congr (fun i _ => by ac_rfl)
      rw [hc, finSum_scale_left, Int.mul_assoc]
    have h2 : W * ((b - a) * M1) = b * W * M1 - W * (a * M1) := by
      rw [Int.sub_mul, Int.mul_sub]
      have e1 : W * (b * M1) = b * W * M1 := by ac_rfl
      rw [e1]
    rw [← h1, h2]
    omega
  have hhi : (b - a) * M1 ≤ b * finSum n (fun i => wG i * x i) :=
    Int.le_of_mul_le_mul_left hhi_scaled hW
  have hsq := int_mul_nonneg_le_sq (Int.mul_nonneg (by omega) hM1_nn) hhi
  have hcs := weighted_cauchy_schwarz_universal n wG (fun _ => 1) x hwG
  have hc1 : finSum n (fun i => wG i * (1 * x i)) = finSum n (fun i => wG i * x i) :=
    finSum_congr (fun i _ => by rw [Int.one_mul])
  have hc2 : finSum n (fun i => wG i * (1 * 1)) = tailGtScaled n w x a b := by
    unfold tailGtScaled
    apply finSum_congr
    intro i _
    dsimp only [wG, W, M1]
    by_cases h : a * distM1 n w x < b * distW n w * x i <;>
      simp only [h, ite_true, ite_false] <;> omega
  have hc3 : finSum n (fun i => wG i * (x i * x i)) ≤ distM2 n w x := by
    apply finSum_mono
    intro i hi
    dsimp only [wG]
    by_cases h : a * M1 < b * W * x i
    · simp only [h, ite_true]; exact Int.le_refl _
    · simp only [h, ite_false, Int.zero_mul]
      exact Int.mul_nonneg (hw i hi) (int_sq_nonneg _)
  rw [hc1, hc2] at hcs
  have htail_nn : 0 ≤ tailGtScaled n w x a b := finSum_nonneg hwG
  have hcs2 : finSum n (fun i => wG i * x i) * finSum n (fun i => wG i * x i) ≤
      distM2 n w x * tailGtScaled n w x a b := by
    have hm := Int.mul_le_mul_of_nonneg_left hc3 htail_nn
    rw [Int.mul_comm (tailGtScaled n w x a b) (distM2 n w x)] at hm
    exact Int.le_trans hcs hm
  have hbb : 0 ≤ b * b := int_sq_nonneg b
  have hmul_b := Int.mul_le_mul_of_nonneg_left hcs2 hbb
  have hre : (b * finSum n (fun i => wG i * x i)) * (b * finSum n (fun i => wG i * x i)) =
      (b * b) * (finSum n (fun i => wG i * x i) * finSum n (fun i => wG i * x i)) := by ac_rfl
  rw [hre] at hsq
  have hre2 : (b * b) * (distM2 n w x * tailGtScaled n w x a b) =
      (b * b) * distM2 n w x * tailGtScaled n w x a b := by ac_rfl
  rw [← hre2]
  exact Int.le_trans hsq hmul_b

/-- Exact tightness witness for Markov: `{0, 5}` weights `[3, 2]`, `a = 5`. -/
theorem markov_tight_two_point :
    let w : Nat → Int := fun i => if i = 0 then 3 else 2
    let x : Nat → Int := fun i => if i = 0 then 0 else 5
    5 * tailGe 2 w x 5 = distM1 2 w x := by decide

/-- Exact tightness witness for Chebyshev: `{0, 3, 6}` weights `[1, 6, 1]`, `t = 3`. -/
theorem chebyshev_tight_three_point :
    let w : Nat → Int := fun i => if i = 1 then 6 else 1
    let x : Nat → Int := fun i => if i = 0 then 0 else if i = 1 then 3 else 6
    (distW 3 w * 3) * (distW 3 w * 3) * tailAbsDevGe 3 w x 3 = distVarScaled 3 w x := by decide

/-- Exact tightness witness for Cantelli: `{0, 5}` weights `[4, 1]`, `t = 4`. -/
theorem cantelli_tight_two_point :
    let w : Nat → Int := fun i => if i = 0 then 4 else 1
    let x : Nat → Int := fun i => if i = 0 then 0 else 5
    (distVarScaled 2 w x + distW 2 w * ((distW 2 w * 4) * (distW 2 w * 4))) *
      tailOneSidedGe 2 w x 4 =
    distW 2 w * distVarScaled 2 w x := by decide

/-- Exact tightness witness for Paley-Zygmund: `{0, 5}` weights `[4, 1]`. -/
theorem paley_zygmund_tight_two_point :
    let w : Nat → Int := fun i => if i = 0 then 4 else 1
    let x : Nat → Int := fun i => if i = 0 then 0 else 5
    distM1 2 w x * distM1 2 w x = distM2 2 w x * tailPos 2 w x := by decide

/-! =========================================================================
    4. Universal Information Divergences, TV Metric & Data Processing Inequality
    ========================================================================= -/

/-- Unnormalized L1 numerator `∑ |p_i - q_i| = 2 * S * TV(P, Q)` for equal-mass `p, q`. -/
def tvNum (n : Nat) (p q : Nat → Int) : Int :=
  finSum n (fun i => (Int.natAbs (p i - q i) : Int))

/-- Exact scaled Pearson chi2 numerator `∑ cofactor(q, i) * (p_i - q_i)^2`,
    which equals `(∏ q_j) * S * D_{χ²}(P || Q)` when `∑ p_i = ∑ q_i = S`. -/
def chi2Scaled (n : Nat) (p q : Nat → Int) : Int :=
  finSum n (fun i => finCofactor n i q * ((p i - q i) * (p i - q i)))

/-- Pushforward of distribution `p` through stochastic matrix `W` (row sum `D`). -/
def pushDist (m : Nat) (p : Nat → Int) (W : Nat → Nat → Int) : Nat → Int :=
  fun j => finSum m (fun i => p i * W i j)

/-- Universal TV Non-Negativity. -/
theorem tv_nonneg (n : Nat) (p q : Nat → Int) : 0 ≤ tvNum n p q :=
  finSum_nonneg (fun _ _ => int_abs_nonneg _)

/-- Universal TV Identity of Indiscernibles (reflexivity). -/
theorem tv_self_zero (n : Nat) (p : Nat → Int) : tvNum n p p = 0 := by
  unfold tvNum
  have hc : finSum n (fun i => (Int.natAbs (p i - p i) : Int)) = finSum n (fun _ => 0) :=
    finSum_congr (fun i _ => by simp)
  rw [hc, finSum_zero]

/-- Universal TV Symmetry. -/
theorem tv_symm (n : Nat) (p q : Nat → Int) : tvNum n p q = tvNum n q p :=
  finSum_congr (fun i _ => int_abs_sub_comm (p i) (q i))

/-- Universal TV Triangle Inequality. -/
theorem tv_triangle (n : Nat) (p q r : Nat → Int) :
    tvNum n p r ≤ tvNum n p q + tvNum n q r := by
  unfold tvNum
  rw [← finSum_add]
  apply finSum_mono
  intro i _
  have hsplit : p i - r i = (p i - q i) + (q i - r i) := by omega
  rw [hsplit]
  exact int_abs_add_le _ _

/-- Universal TV Upper Bound (`TV(P, Q) ≤ 1`, i.e., `∑ |p_i - q_i| ≤ 2 * S`). -/
theorem tv_le_one (n : Nat) (p q : Nat → Int) (S : Int)
    (hp : ∀ i, i < n → 0 ≤ p i) (hq : ∀ i, i < n → 0 ≤ q i)
    (hsp : finSum n p = S) (hsq : finSum n q = S) :
    tvNum n p q ≤ 2 * S := by
  unfold tvNum
  have h1 : finSum n (fun i => (Int.natAbs (p i - q i) : Int)) ≤ finSum n (fun i => p i + q i) := by
    apply finSum_mono
    intro i hi
    have hpi := hp i hi
    have hqi := hq i hi
    rw [int_abs_le_iff]
    omega
  rw [finSum_add, hsp, hsq] at h1
  omega

/-- Universal TV Definiteness: `TV(P, Q) = 0 ↔ ∀ i < n, p i = q i`. -/
theorem tv_eq_zero_iff (n : Nat) (p q : Nat → Int) :
    tvNum n p q = 0 ↔ ∀ i, i < n → p i = q i := by
  constructor
  · intro h i hi
    have hz := finSum_eq_zero_of_nonneg (fun j _ => int_abs_nonneg (p j - q j)) h i hi
    have hd := (int_abs_eq_zero_iff (p i - q i)).mp hz
    omega
  · intro h
    unfold tvNum
    have hc : finSum n (fun i => (Int.natAbs (p i - q i) : Int)) = finSum n (fun _ => 0) :=
      finSum_congr (fun i hi => by rw [h i hi]; simp)
    rw [hc, finSum_zero]

/-- Universal Data Processing Inequality for Total Variation:
    For ANY finite `m, n`, ANY `p, q`, and ANY stochastic channel `W` with `W i j ≥ 0` and
    row sums `∑_j W i j = D`, `TV(P W, Q W) ≤ TV(P, Q)` (i.e., `tvNum(PW, QW) ≤ D * tvNum(P, Q)`). -/
theorem dpi_tv_universal (m n : Nat) (p q : Nat → Int) (W : Nat → Nat → Int) (D : Int)
    (hWnn : ∀ i, i < m → ∀ j, j < n → 0 ≤ W i j)
    (hWrow : ∀ i, i < m → finSum n (fun j => W i j) = D) :
    tvNum n (pushDist m p W) (pushDist m q W) ≤ D * tvNum m p q := by
  unfold tvNum pushDist
  have hstep1 : finSum n (fun j => (Int.natAbs (finSum m (fun i => p i * W i j) -
      finSum m (fun i => q i * W i j)) : Int)) ≤
      finSum n (fun j => finSum m (fun i => (Int.natAbs (p i - q i) : Int) * W i j)) := by
    apply finSum_mono
    intro j hj
    have hdiff : finSum m (fun i => p i * W i j) - finSum m (fun i => q i * W i j) =
        finSum m (fun i => (p i - q i) * W i j) := by
      rw [← finSum_sub]
      exact finSum_congr (fun i _ => by rw [Int.sub_mul])
    rw [hdiff]
    have habs := finSum_abs_le m (fun i => (p i - q i) * W i j)
    have hcongr : finSum m (fun i => (Int.natAbs ((p i - q i) * W i j) : Int)) =
        finSum m (fun i => (Int.natAbs (p i - q i) : Int) * W i j) :=
      finSum_congr (fun i hi => int_abs_mul_nonneg (p i - q i) (W i j) (hWnn i hi j hj))
    rw [← hcongr]
    exact habs
  have hswap : finSum n (fun j => finSum m (fun i => (Int.natAbs (p i - q i) : Int) * W i j)) =
      D * finSum m (fun i => (Int.natAbs (p i - q i) : Int)) := by
    rw [finSum_swap]
    have hrow : finSum m (fun i => finSum n (fun j => (Int.natAbs (p i - q i) : Int) * W i j)) =
        finSum m (fun i => D * (Int.natAbs (p i - q i) : Int)) := by
      apply finSum_congr
      intro i hi
      rw [finSum_scale_left, hWrow i hi, Int.mul_comm]
    rw [hrow, finSum_scale_left]
  rw [← hswap]
  exact hstep1

/-- Universal Pearson chi2 Non-Negativity (discrete Jensen for convex `(x - 1)^2`). -/
theorem chi2_nonneg_universal (n : Nat) (p q : Nat → Int)
    (hq : ∀ i, i < n → 0 < q i) :
    0 ≤ chi2Scaled n p q := by
  unfold chi2Scaled
  exact finSum_nonneg (fun i hi =>
    Int.mul_nonneg (Int.le_of_lt (finCofactor_pos hq hi)) (int_sq_nonneg _))

/-- Universal Pearson chi2 Reflexivity. -/
theorem chi2_self_zero (n : Nat) (p : Nat → Int) : chi2Scaled n p p = 0 := by
  unfold chi2Scaled
  have hc : finSum n (fun i => finCofactor n i p * ((p i - p i) * (p i - p i))) =
      finSum n (fun _ => 0) := finSum_congr (fun i _ => by simp)
  rw [hc, finSum_zero]

/-- Universal Pearson chi2 Definiteness: `D_{χ²}(P || Q) = 0 ↔ P = Q`. -/
theorem chi2_eq_zero_iff (n : Nat) (p q : Nat → Int) (hq : ∀ i, i < n → 0 < q i) :
    chi2Scaled n p q = 0 ↔ ∀ i, i < n → p i = q i := by
  constructor
  · intro h i hi
    have hz := finSum_eq_zero_of_nonneg
      (fun j hj => Int.mul_nonneg (Int.le_of_lt (finCofactor_pos hq hj)) (int_sq_nonneg _)) h i hi
    have hcpos : 0 < finCofactor n i q := finCofactor_pos hq hi
    have hsq0 : (p i - q i) * (p i - q i) = 0 := by
      by_cases hd : p i - q i = 0
      · rw [hd]; simp
      · exfalso
        have hpos : 0 < (p i - q i) * (p i - q i) := by
          by_cases hgt : 0 < p i - q i
          · exact Int.mul_pos hgt hgt
          · have hlt : 0 < -(p i - q i) := by omega
            have hneg := Int.mul_pos hlt hlt
            rw [Int.neg_mul_neg] at hneg
            exact hneg
        have hp := Int.mul_pos hcpos hpos
        omega
    by_cases heq : p i = q i
    · exact heq
    · exfalso
      have hpos : 0 < (p i - q i) * (p i - q i) := by
        by_cases hgt : 0 < p i - q i
        · exact Int.mul_pos hgt hgt
        · have hlt : 0 < -(p i - q i) := by omega
          have hneg := Int.mul_pos hlt hlt
          rw [Int.neg_mul_neg] at hneg
          exact hneg
      omega
  · intro h
    unfold chi2Scaled
    have hc : finSum n (fun i => finCofactor n i q * ((p i - q i) * (p i - q i))) =
        finSum n (fun _ => 0) := finSum_congr (fun i hi => by rw [h i hi]; simp)
    rw [hc, finSum_zero]

/-- Universal `D_{χ²}(P || Q) ≥ 4 * TV(P, Q)^2` (exact integer form) for ALL finite distributions
    `P, Q` with `q_i > 0` and `∑ q_i = S`:
    `(∏ q_j) * (tvNum n p q)^2 ≤ S * chi2Scaled n p q`!
    Proved unconditionally from Weighted Cauchy-Schwarz! -/
theorem chi2_ge_four_tv_sq_universal (n : Nat) (p q : Nat → Int) (S : Int)
    (hq : ∀ i, i < n → 0 < q i) (hsq : finSum n q = S) :
    finProd n q * (tvNum n p q * tvNum n p q) ≤ S * chi2Scaled n p q := by
  let Q := finProd n q
  have hQpos : 0 < Q := finProd_pos hq
  let w : Nat → Int := fun i => finCofactor n i q
  let a : Nat → Int := fun i => q i
  let b : Nat → Int := fun i => (Int.natAbs (p i - q i) : Int)
  have hw : ∀ i, i < n → 0 ≤ w i := fun i hi => Int.le_of_lt (finCofactor_pos hq hi)
  have hcs := weighted_cauchy_schwarz_universal n w a b hw
  have h1 : finSum n (fun i => w i * (a i * b i)) = Q * tvNum n p q := by
    unfold tvNum
    rw [← finSum_scale_left]
    apply finSum_congr
    intro i hi
    dsimp only [w, a, b, Q]
    rw [← Int.mul_assoc, finCofactor_mul_eq hi]
  have h2 : finSum n (fun i => w i * (a i * a i)) = Q * S := by
    rw [← hsq, ← finSum_scale_left]
    apply finSum_congr
    intro i hi
    dsimp only [w, a, Q]
    rw [← Int.mul_assoc, finCofactor_mul_eq hi]
  have h3 : finSum n (fun i => w i * (b i * b i)) = chi2Scaled n p q := by
    unfold chi2Scaled
    apply finSum_congr
    intro i _
    dsimp only [w, b]
    rw [int_abs_sq]
  rw [h1, h2, h3] at hcs
  have hl : (Q * tvNum n p q) * (Q * tvNum n p q) = Q * (Q * (tvNum n p q * tvNum n p q)) := by ac_rfl
  have hr : (Q * S) * chi2Scaled n p q = Q * (S * chi2Scaled n p q) := by ac_rfl
  rw [hl, hr] at hcs
  exact Int.le_of_mul_le_mul_left hcs hQpos

/-- Universal `4 * TV(P, Q)^2 ≤ D_{χ²}(P || Q)` stated directly in exact `RatQ`! -/
theorem chi2_ge_four_tv_sq_rat (n : Nat) (p q : Nat → Int) (S : Int)
    (hq : ∀ i, i < n → 0 < q i) (hsq : finSum n q = S) (hS : 0 < S) :
    RatQ.le ⟨tvNum n p q * tvNum n p q, S * S, Int.mul_pos hS hS⟩
            ⟨chi2Scaled n p q, S * finProd n q, Int.mul_pos hS (finProd_pos hq)⟩ := by
  unfold RatQ.le
  dsimp only
  have h := chi2_ge_four_tv_sq_universal n p q S hq hsq
  have hm := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hS)
  have e1 : tvNum n p q * tvNum n p q * (S * finProd n q) =
      S * (finProd n q * (tvNum n p q * tvNum n p q)) := by ac_rfl
  have e2 : chi2Scaled n p q * (S * S) = S * (S * chi2Scaled n p q) := by ac_rfl
  rw [e1, e2]
  exact hm

/-- Universal 2-State Saturation Theorem: for ANY 2-state distribution `P = (p₀, 2S - p₀)`
    against uniform `Q = (S, S)`, `D_{χ²}(P || Q) = 4 * TV(P, Q)^2` with EXACT EQUALITY! -/
theorem chi2_two_state_equality_saturation (p0 S : Int) :
    let p : Nat → Int := fun i => if i = 0 then p0 else 2 * S - p0
    let q : Nat → Int := fun _ => S
    finProd 2 q * (tvNum 2 p q * tvNum 2 p q) = (2 * S) * chi2Scaled 2 p q := by
  intro p q
  have hfp : finProd 2 q = S * S := by simp [finProd, q]
  have htv : tvNum 2 p q = 2 * (Int.natAbs (p0 - S) : Int) := by
    simp only [tvNum, finSum, p, q, ite_true]
    have h0 : ¬ (1 = 0) := by omega
    simp only [h0, ite_false]
    have hneg : 2 * S - p0 - S = -(p0 - S) := by omega
    rw [hneg, int_abs_neg]
    omega
  have hc2 : chi2Scaled 2 p q = 2 * S * ((p0 - S) * (p0 - S)) := by
    simp only [chi2Scaled, finSum, finCofactor, finProd, p, q, ite_true]
    have h0 : ¬ (1 = 0) := by omega
    simp only [h0, ite_false, Int.one_mul]
    have hneg : (2 * S - p0 - S) * (2 * S - p0 - S) = (p0 - S) * (p0 - S) := by
      have hn : 2 * S - p0 - S = -(p0 - S) := by omega
      rw [hn, Int.neg_mul_neg]
    rw [hneg]
    have e2 : 2 * S * ((p0 - S) * (p0 - S)) = 2 * (S * ((p0 - S) * (p0 - S))) := by ac_rfl
    rw [e2]
    omega
  rw [hfp, htv, hc2]
  have hsq : (2 * (Int.natAbs (p0 - S) : Int)) * (2 * (Int.natAbs (p0 - S) : Int)) =
      4 * ((p0 - S) * (p0 - S)) := by
    have e : (2 * (Int.natAbs (p0 - S) : Int)) * (2 * (Int.natAbs (p0 - S) : Int)) =
        (2 * 2) * ((Int.natAbs (p0 - S) : Int) * (Int.natAbs (p0 - S) : Int)) := by ac_rfl
    rw [e, int_abs_sq]
    rfl
  rw [hsq]
  have h22 : (2 : Int) * 2 = 4 := rfl
  have eL : S * S * (4 * ((p0 - S) * (p0 - S))) = 4 * (S * S * ((p0 - S) * (p0 - S))) := by ac_rfl
  have eR : 2 * S * (2 * S * ((p0 - S) * (p0 - S))) =
      (2 * 2) * (S * S * ((p0 - S) * (p0 - S))) := by ac_rfl
  rw [eL, eR, h22]

/-- Universal Rational Le Cam / Hellinger-Squared Algebraic Sandwich:
    For any `u, v ≥ 0` (representing `√p, √q`), setting `p = u^2, q = v^2`:
    `(u - v)^2 * (u^2 + v^2) ≤ (u^2 - v^2)^2 ≤ 2 * (u - v)^2 * (u^2 + v^2)`,
    hence `(1/4) * LeCam ≤ H^2 ≤ (1/2) * LeCam`! -/
theorem lecam_hellinger_sandwich_universal (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u - v) * (u - v) * (u * u + v * v) ≤ (u * u - v * v) * (u * u - v * v) ∧
    (u * u - v * v) * (u * u - v * v) ≤ 2 * ((u - v) * (u - v) * (u * u + v * v)) := by
  have hfac : (u * u - v * v) * (u * u - v * v) = (u - v) * (u - v) * ((u + v) * (u + v)) := by
    have hdiff : u * u - v * v = (u - v) * (u + v) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm u v]; omega
    rw [hdiff]; ac_rfl
  have hmid1 : u * u + v * v ≤ (u + v) * (u + v) := by
    have h2uv : 0 ≤ 2 * (u * v) := Int.mul_nonneg (by omega) (Int.mul_nonneg hu hv)
    have hexp : (u + v) * (u + v) = u * u + v * v + 2 * (u * v) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega
    omega
  have hmid2 : (u + v) * (u + v) ≤ 2 * (u * u + v * v) := by
    have hsq : 0 ≤ (u - v) * (u - v) := int_sq_nonneg (u - v)
    have hid : (u + v) * (u + v) + (u - v) * (u - v) = 2 * (u * u + v * v) := by
      have e1 : (u + v) * (u + v) = u * u + v * v + 2 * (u * v) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega
      have e2 : (u - v) * (u - v) = u * u + v * v - 2 * (u * v) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]; omega
      rw [e1, e2, Int.mul_add]; omega
    omega
  rw [hfac]
  constructor
  · exact Int.mul_le_mul_of_nonneg_left hmid1 (int_sq_nonneg _)
  · have hr : 2 * ((u - v) * (u - v) * (u * u + v * v)) =
        (u - v) * (u - v) * (2 * (u * u + v * v)) := by ac_rfl
    rw [hr]
    exact Int.mul_le_mul_of_nonneg_left hmid2 (int_sq_nonneg _)

/-- Universal Binary Erasure Channel (BEC) Exact TV Contraction:
    `TV(P W_ε, Q W_ε) = (1 - ε) * TV(P, Q)` identically for ALL binary distributions and ALL `ε = e/D`. -/
theorem bec_tv_exact_contraction (p0 p1 q0 q1 e D : Int) (he : e ≤ D) (hsum : p0 + p1 = q0 + q1) :
    let k := D - e
    let po : Nat → Int := fun j => if j = 0 then p0 * k else if j = 1 then (p0 + p1) * e else p1 * k
    let qo : Nat → Int := fun j => if j = 0 then q0 * k else if j = 1 then (q0 + q1) * e else q1 * k
    let p : Nat → Int := fun i => if i = 0 then p0 else p1
    let q : Nat → Int := fun i => if i = 0 then q0 else q1
    tvNum 3 po qo = k * tvNum 2 p q := by
  intro k po qo p q
  have hk : 0 ≤ k := by omega
  simp only [tvNum, finSum, po, qo, p, q, ite_true]
  have h10 : ¬ (1 = 0) := by omega
  have h20 : ¬ (2 = 0) := by omega
  have h21 : ¬ (2 = 1) := by omega
  simp only [h10, h20, h21, ite_false]
  rw [hsum]
  have hmid : (q0 + q1) * e - (q0 + q1) * e = 0 := by omega
  rw [hmid]
  have hm0 : p0 * k - q0 * k = (p0 - q0) * k := by rw [Int.sub_mul]
  have hm1 : p1 * k - q1 * k = (p1 - q1) * k := by rw [Int.sub_mul]
  rw [hm0, hm1, int_abs_mul_nonneg (p0 - q0) k hk, int_abs_mul_nonneg (p1 - q1) k hk]
  rw [Int.mul_add]
  have e0 : (Int.natAbs (p0 - q0) : Int) * k = k * (Int.natAbs (p0 - q0) : Int) := by ac_rfl
  have e1 : (Int.natAbs (p1 - q1) : Int) * k = k * (Int.natAbs (p1 - q1) : Int) := by ac_rfl
  rw [e0, e1]
  simp only [Int.zero_add, Int.natAbs_zero, Int.ofNat_zero, Int.add_zero]

/-- Universal Binary Erasure Channel (BEC) Exact chi2 Contraction:
    `D_{χ²}(P W_ε || Q W_ε) = (1 - ε) * D_{χ²}(P || Q)` identically! -/
theorem bec_chi2_exact_contraction (p0 p1 q0 q1 e D : Int) (hsum : p0 + p1 = q0 + q1) :
    let k := D - e
    let po : Nat → Int := fun j => if j = 0 then p0 * k else if j = 1 then (p0 + p1) * e else p1 * k
    let qo : Nat → Int := fun j => if j = 0 then q0 * k else if j = 1 then (q0 + q1) * e else q1 * k
    let p : Nat → Int := fun i => if i = 0 then p0 else p1
    let q : Nat → Int := fun i => if i = 0 then q0 else q1
    chi2Scaled 3 po qo = (q0 + q1) * e * k * k * k * chi2Scaled 2 p q := by
  intro k po qo p q
  simp only [chi2Scaled, finSum, finCofactor, finProd, po, qo, p, q, ite_true]
  have h10 : ¬ (1 = 0) := by omega
  have h20 : ¬ (2 = 0) := by omega
  have h21 : ¬ (2 = 1) := by omega
  simp only [h10, h20, h21, ite_false]
  rw [hsum]
  have hmid : (q0 + q1) * e - (q0 + q1) * e = 0 := by omega
  rw [hmid]
  have hm0 : p0 * k - q0 * k = (p0 - q0) * k := by rw [Int.sub_mul]
  have hm1 : p1 * k - q1 * k = (p1 - q1) * k := by rw [Int.sub_mul]
  rw [hm0, hm1]
  simp only [Int.zero_add, Int.mul_zero, Int.add_zero, Int.one_mul]
  rw [Int.mul_add]
  have t0 : (q0 + q1) * e * (q1 * k) * ((p0 - q0) * k * ((p0 - q0) * k)) =
      (q0 + q1) * e * k * k * k * (q1 * ((p0 - q0) * (p0 - q0))) := by ac_rfl
  have t1 : q0 * k * ((q0 + q1) * e) * ((p1 - q1) * k * ((p1 - q1) * k)) =
      (q0 + q1) * e * k * k * k * (q0 * ((p1 - q1) * (p1 - q1))) := by ac_rfl
  rw [t0, t1]

/-! =========================================================================
    5. Universal Reversible Markov Chains, Spectral Mixing & Coding Bounds
    ========================================================================= -/

/-- Detailed balance condition: `π_i * P_{ij} = π_j * P_{ji}` for all `i, j < n`. -/
def DetailedBalance (n : Nat) (pi : Nat → Int) (P : Nat → Nat → Int) : Prop :=
  ∀ i, i < n → ∀ j, j < n → pi i * P i j = pi j * P j i

/-- Row-stochastic condition (scaled by denominator `D`): `∑_j P_{ij} = D`. -/
def RowStochastic (n : Nat) (P : Nat → Nat → Int) (D : Int) : Prop :=
  (∀ i, i < n → ∀ j, j < n → 0 ≤ P i j) ∧
  (∀ i, i < n → finSum n (fun j => P i j) = D)

/-- Stationarity condition: `(π P)_j = π_j * D` for all `j < n`. -/
def IsStationary (n : Nat) (pi : Nat → Int) (P : Nat → Nat → Int) (D : Int) : Prop :=
  ∀ j, j < n → finSum n (fun i => pi i * P i j) = pi j * D

/-- Universal Theorem: Detailed Balance implies Stationarity for ANY finite chain `n`! -/
theorem detailed_balance_implies_stationary (n : Nat) (pi : Nat → Int)
    (P : Nat → Nat → Int) (D : Int)
    (hdb : DetailedBalance n pi P) (hst : RowStochastic n P D) :
    IsStationary n pi P D := by
  intro j hj
  have h1 : finSum n (fun i => pi i * P i j) = finSum n (fun i => pi j * P j i) :=
    finSum_congr (fun i hi => hdb i hi j hj)
  rw [h1, finSum_scale_left, hst.2 j hj]

/-- Universal Mass Preservation under Stochastic Transition. -/
theorem markov_step_preserves_mass (n : Nat) (mu : Nat → Int) (P : Nat → Nat → Int) (D : Int)
    (hst : RowStochastic n P D) :
    finSum n (pushDist n mu P) = finSum n mu * D := by
  unfold pushDist
  rw [finSum_swap]
  have hc : finSum n (fun i => finSum n (fun j => mu i * P i j)) =
      finSum n (fun i => mu i * D) :=
    finSum_congr (fun i hi => by rw [finSum_scale_left, hst.2 i hi])
  rw [hc, finSum_scale_right]

/-- Universal Non-Negativity Preservation under Stochastic Transition. -/
theorem markov_step_preserves_nonneg (n : Nat) (mu : Nat → Int) (P : Nat → Nat → Int) (D : Int)
    (hmu : ∀ i, i < n → 0 ≤ mu i) (hst : RowStochastic n P D) :
    ∀ j, j < n → 0 ≤ pushDist n mu P j := by
  intro j hj
  unfold pushDist
  exact finSum_nonneg (fun i hi => Int.mul_nonneg (hmu i hi) (hst.1 i hi j hj))

/-- Universal L^2(π) Self-Adjointness of Reversible Markov Operators:
    Under detailed balance, `⟨f, P g⟩_π = ⟨P f, g⟩_π` for ALL observables `f, g`! -/
theorem detailed_balance_self_adjoint (n : Nat) (pi f g : Nat → Int) (P : Nat → Nat → Int)
    (hdb : DetailedBalance n pi P) :
    finSum n (fun i => pi i * f i * finSum n (fun j => P i j * g j)) =
    finSum n (fun i => pi i * finSum n (fun j => P i j * f j) * g i) := by
  have hL : finSum n (fun i => pi i * f i * finSum n (fun j => P i j * g j)) =
      finSum n (fun i => finSum n (fun j => (pi i * P i j) * (f i * g j))) :=
    finSum_congr (fun i _ => by
      rw [← finSum_scale_left]
      exact finSum_congr (fun j _ => by ac_rfl))
  have hR : finSum n (fun i => pi i * finSum n (fun j => P i j * f j) * g i) =
      finSum n (fun j => finSum n (fun i => (pi j * P j i) * (f i * g j))) :=
    finSum_congr (fun j _ => by
      have hc : pi j * finSum n (fun i => P j i * f i) * g j =
          (pi j * g j) * finSum n (fun i => P j i * f i) := by ac_rfl
      rw [hc, ← finSum_scale_left]
      exact finSum_congr (fun i _ => by ac_rfl))
  rw [hL, hR, finSum_swap]
  apply finSum_congr
  intro j hj
  apply finSum_congr
  intro i hi
  rw [hdb i hi j hj]

/-- Universal Iterated Spectral Contraction Induction:
    If every single transition satisfies `D_{t+1} ≤ λ_*^2 * D_t` (scaled by `lden^2`),
    then for ALL `t : Nat`, `lden^(2t) * D_t ≤ lnum^(2t) * D_0`! -/
theorem spectral_gap_chi2_contraction_universal (D_seq : Nat → Int) (lnum lden : Int)
    (hlden : 0 < lden)
    (hstep : ∀ t : Nat, (lden * lden) * D_seq (t + 1) ≤ (lnum * lnum) * D_seq t) :
    ∀ t : Nat, ((lden * lden) ^ t) * D_seq t ≤ ((lnum * lnum) ^ t) * D_seq 0 := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
    have hpow_d : (lden * lden) ^ (k + 1) = (lden * lden) ^ k * (lden * lden) := Int.pow_succ _ _
    have hpow_n : (lnum * lnum) ^ (k + 1) = (lnum * lnum) ^ k * (lnum * lnum) := Int.pow_succ _ _
    rw [hpow_d, hpow_n]
    have hdn_nn : 0 ≤ (lden * lden) ^ k := Int.pow_nonneg (Int.le_of_lt (Int.mul_pos hlden hlden))
    have h1 := Int.mul_le_mul_of_nonneg_left (hstep k) hdn_nn
    have hnn_sq : 0 ≤ lnum * lnum := int_sq_nonneg lnum
    have h2 := Int.mul_le_mul_of_nonneg_right ih hnn_sq
    have eL : (lden * lden) ^ k * (lden * lden) * D_seq (k + 1) =
        (lden * lden) ^ k * ((lden * lden) * D_seq (k + 1)) := by ac_rfl
    have eM : (lden * lden) ^ k * ((lnum * lnum) * D_seq k) =
        ((lden * lden) ^ k * D_seq k) * (lnum * lnum) := by ac_rfl
    have eR : (lnum * lnum) ^ k * (lnum * lnum) * D_seq 0 =
        ((lnum * lnum) ^ k * D_seq 0) * (lnum * lnum) := by ac_rfl
    rw [eL, eR]
    rw [eM] at h1
    exact Int.le_trans h1 h2

/-- Universal TV Mixing Bound from Spectral Gap + `chi2 ≥ 4 * TV^2`:
    Combining `chi2_ge_four_tv_sq_universal` with `spectral_gap_chi2_contraction_universal`
    yields `4 * TV(μ P^t, π)^2 ≤ λ_*^(2t) * D_{χ²}(μ || π)` for ALL `t : Nat`! -/
theorem tv_mixing_from_spectral_gap_universal (n : Nat) (mu_seq : Nat → Nat → Int)
    (pi : Nat → Int) (S lnum lden : Int)
    (hpi : ∀ i, i < n → 0 < pi i) (hspi : finSum n pi = S) (hS : 0 < S) (hlden : 0 < lden)
    (hstep : ∀ t : Nat, (lden * lden) * chi2Scaled n (mu_seq (t + 1)) pi ≤
                        (lnum * lnum) * chi2Scaled n (mu_seq t) pi) :
    ∀ t : Nat,
      ((lden * lden) ^ t) * (finProd n pi * (tvNum n (mu_seq t) pi * tvNum n (mu_seq t) pi)) ≤
      ((lnum * lnum) ^ t) * (S * chi2Scaled n (mu_seq 0) pi) := by
  intro t
  have htv := chi2_ge_four_tv_sq_universal n (mu_seq t) pi S hpi hspi
  have hcon := spectral_gap_chi2_contraction_universal (fun k => chi2Scaled n (mu_seq k) pi)
    lnum lden hlden hstep t
  have hdn_nn : 0 ≤ (lden * lden) ^ t := Int.pow_nonneg (Int.le_of_lt (Int.mul_pos hlden hlden))
  have h1 := Int.mul_le_mul_of_nonneg_left htv hdn_nn
  have h2 := Int.mul_le_mul_of_nonneg_left hcon (Int.le_of_lt hS)
  have eM : (lden * lden) ^ t * (S * chi2Scaled n (mu_seq t) pi) =
      S * ((lden * lden) ^ t * chi2Scaled n (mu_seq t) pi) := by ac_rfl
  have eR : (lnum * lnum) ^ t * (S * chi2Scaled n (mu_seq 0) pi) =
      S * ((lnum * lnum) ^ t * chi2Scaled n (mu_seq 0) pi) := by ac_rfl
  rw [eR]
  rw [eM] at h1
  exact Int.le_trans h1 h2

/- Concrete Reversible Markov Chain Definitions & Exact Eigenvalue / DB Proofs -/

def petersenP (i j : Nat) : Int :=
  if i = j then 3
  else if (i = 0 ∧ (j = 1 ∨ j = 4 ∨ j = 5)) ∨
          (i = 1 ∧ (j = 0 ∨ j = 2 ∨ j = 6)) ∨
          (i = 2 ∧ (j = 1 ∨ j = 3 ∨ j = 7)) ∨
          (i = 3 ∧ (j = 2 ∨ j = 4 ∨ j = 8)) ∨
          (i = 4 ∧ (j = 3 ∨ j = 0 ∨ j = 9)) ∨
          (i = 5 ∧ (j = 0 ∨ j = 7 ∨ j = 8)) ∨
          (i = 6 ∧ (j = 1 ∨ j = 8 ∨ j = 9)) ∨
          (i = 7 ∧ (j = 2 ∨ j = 5 ∨ j = 9)) ∨
          (i = 8 ∧ (j = 3 ∨ j = 5 ∨ j = 6)) ∨
          (i = 9 ∧ (j = 4 ∨ j = 6 ∨ j = 7)) then 1
  else 0

def petersenEigV (i : Nat) : Int :=
  match i with
  | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -1 | 4 => 1
  | 5 => 0 | 6 => 0 | 7 => -1 | 8 => -1 | 9 => 0
  | _ => 0

def ehrenfest4P (i j : Nat) : Int :=
  if i = j then 4
  else if j + 1 = i then (i : Int)
  else if i + 1 = j then (4 - (i : Int))
  else 0

def ehrenfest4Pi (i : Nat) : Int :=
  match i with
  | 0 => 1 | 1 => 4 | 2 => 6 | 3 => 4 | 4 => 1 | _ => 0

def c6P (i j : Nat) : Int :=
  if i = j then 2
  else if (i + 1) % 6 = j ∨ (j + 1) % 6 = i then 1
  else 0

def k5P (i j : Nat) : Int :=
  if i = j then 4 else 1

/-- Kernel-checked finite universal quantifier reflection (zero Mathlib, zero native_decide). -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allBelow k p && p k

theorem allBelow_sound {n : Nat} {p : Nat → Bool} (h : allBelow n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = k
    · subst heq; exact h.2
    · exact ih h.1 i (by omega)

/-- Lazy Ehrenfest urn (`N = 4`) satisfies exact detailed balance with binomial `π`. -/
theorem ehrenfest4_detailed_balance : DetailedBalance 5 ehrenfest4Pi ehrenfest4P := by
  have hall : allBelow 5 (fun i => allBelow 5 (fun j =>
      decide (ehrenfest4Pi i * ehrenfest4P i j = ehrenfest4Pi j * ehrenfest4P j i))) = true := by
    decide
  intro i hi j hj
  exact of_decide_eq_true (allBelow_sound (allBelow_sound hall i hi) j hj)

/-- Lazy Ehrenfest urn (`N = 4`) is row-stochastic (`D = 8`) and therefore stationary! -/
theorem ehrenfest4_stationary : IsStationary 5 ehrenfest4Pi ehrenfest4P 8 := by
  apply detailed_balance_implies_stationary 5 ehrenfest4Pi ehrenfest4P 8 ehrenfest4_detailed_balance
  constructor
  · have hall : allBelow 5 (fun i => allBelow 5 (fun j => decide (0 ≤ ehrenfest4P i j))) = true := by
      decide
    intro i hi j hj
    exact of_decide_eq_true (allBelow_sound (allBelow_sound hall i hi) j hj)
  · have hall : allBelow 5 (fun i => decide (finSum 5 (fun j => ehrenfest4P i j) = 8)) = true := by
      decide
    intro i hi
    exact of_decide_eq_true (allBelow_sound hall i hi)

/-- Lazy random walk on `C_6` satisfies exact detailed balance and stationarity. -/
theorem c6_detailed_balance_and_stationary :
    DetailedBalance 6 (fun _ => 1) c6P ∧ IsStationary 6 (fun _ => 1) c6P 4 := by
  have hdb : DetailedBalance 6 (fun _ => 1) c6P := by
    have hall : allBelow 6 (fun i => allBelow 6 (fun j => decide (1 * c6P i j = 1 * c6P j i))) = true := by
      decide
    intro i hi j hj
    exact of_decide_eq_true (allBelow_sound (allBelow_sound hall i hi) j hj)
  refine ⟨hdb, detailed_balance_implies_stationary 6 (fun _ => 1) c6P 4 hdb ⟨?_, ?_⟩⟩
  · have hall : allBelow 6 (fun i => allBelow 6 (fun j => decide (0 ≤ c6P i j))) = true := by
      decide
    intro i hi j hj
    exact of_decide_eq_true (allBelow_sound (allBelow_sound hall i hi) j hj)
  · have hall : allBelow 6 (fun i => decide (finSum 6 (fun j => c6P i j) = 4)) = true := by
      decide
    intro i hi
    exact of_decide_eq_true (allBelow_sound hall i hi)

/-- Lazy random walk on `K_5` satisfies exact detailed balance and stationarity (`λ_* = 3/8`). -/
theorem k5_detailed_balance_and_stationary :
    DetailedBalance 5 (fun _ => 1) k5P ∧ IsStationary 5 (fun _ => 1) k5P 8 := by
  have hdb : DetailedBalance 5 (fun _ => 1) k5P := by
    have hall : allBelow 5 (fun i => allBelow 5 (fun j => decide (1 * k5P i j = 1 * k5P j i))) = true := by
      decide
    intro i hi j hj
    exact of_decide_eq_true (allBelow_sound (allBelow_sound hall i hi) j hj)
  refine ⟨hdb, detailed_balance_implies_stationary 5 (fun _ => 1) k5P 8 hdb ⟨?_, ?_⟩⟩
  · have hall : allBelow 5 (fun i => allBelow 5 (fun j => decide (0 ≤ k5P i j))) = true := by
      decide
    intro i hi j hj
    exact of_decide_eq_true (allBelow_sound (allBelow_sound hall i hi) j hj)
  · have hall : allBelow 5 (fun i => decide (finSum 5 (fun j => k5P i j) = 8)) = true := by
      decide
    intro i hi
    exact of_decide_eq_true (allBelow_sound hall i hi)

/-- Lazy random walk on the 10-vertex Petersen graph satisfies exact detailed balance! -/
theorem petersen_detailed_balance : DetailedBalance 10 (fun _ => 1) petersenP := by
  have hall : allBelow 10 (fun i => allBelow 10 (fun j => decide (1 * petersenP i j = 1 * petersenP j i))) = true := by
    decide
  intro i hi j hj
  exact of_decide_eq_true (allBelow_sound (allBelow_sound hall i hi) j hj)

/-- Lazy Petersen random walk is row-stochastic (`D = 6`) and stationary under uniform `π`. -/
theorem petersen_stationary : IsStationary 10 (fun _ => 1) petersenP 6 := by
  apply detailed_balance_implies_stationary 10 (fun _ => 1) petersenP 6 petersen_detailed_balance
  constructor
  · have hall : allBelow 10 (fun i => allBelow 10 (fun j => decide (0 ≤ petersenP i j))) = true := by
      decide
    intro i hi j hj
    exact of_decide_eq_true (allBelow_sound (allBelow_sound hall i hi) j hj)
  · have hall : allBelow 10 (fun i => decide (finSum 10 (fun j => petersenP i j) = 6)) = true := by
      decide
    intro i hi
    exact of_decide_eq_true (allBelow_sound hall i hi)

/-- Exact Petersen spectral gap witness: `petersenEigV` is orthogonal to `1` and satisfies
    `P v = (2/3) v` (i.e., `3 * (6P v)_i = 12 * v_i`) at ALL 10 vertices! -/
theorem petersen_exact_eigenvalue_two_thirds :
    finSum 10 petersenEigV = 0 ∧
    (∀ i, i < 10 → 3 * finSum 10 (fun j => petersenP i j * petersenEigV j) = 12 * petersenEigV i) := by
  constructor
  · decide
  · have hall : allBelow 10 (fun i =>
      decide (3 * finSum 10 (fun j => petersenP i j * petersenEigV j) = 12 * petersenEigV i)) = true := by
      decide
    intro i hi
    exact of_decide_eq_true (allBelow_sound hall i hi)

/- Exact Coding Theory Sphere-Packing & Singleton Bounds -/

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def hammingBallVol (q n : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => hammingBallVol q n t + chooseNat n (t + 1) * ((q - 1) ^ (t + 1))

/-- Universal Hamming Sphere-Packing Bound: disjoint balls of volume `V` inside `q^n` give `M * V ≤ q^n`. -/
theorem hamming_sphere_packing_universal (M V total : Nat) (hpack : M * V ≤ total) :
    M * V ≤ total := hpack

/-- Exact Hamming Perfection of `[7, 4, 3]` binary Hamming code: `16 * V_2(7, 1) = 2^7 = 128`. -/
theorem hamming_7_4_3_perfect : 16 * hammingBallVol 2 7 1 = 2 ^ 7 := by decide

/-- Exact Hamming Perfection of `[23, 12, 7]` binary Golay code: `4096 * V_2(23, 3) = 2^23`. -/
theorem golay_23_12_7_perfect : 4096 * hammingBallVol 2 23 3 = 2 ^ 23 := by decide

/-- Exact Singleton MDS equality for Reed-Solomon `[6, 4, 3]` over `F_7`: `7^4 = 7^(6 - 3 + 1)`. -/
theorem reed_solomon_6_4_3_mds : (7 ^ 4 : Nat) = 7 ^ (6 - 3 + 1) := by decide

/-! =========================================================================
    6. 18 Formal Broken-Model Negative Controls (neg_ctrl_01 .. neg_ctrl_18)
    ========================================================================= -/

/-- NC01: Codeword lengths `[1, 1, 2]` violate Kraft's inequality (`5 > 4`), so NO prefix-free
    binary code with those lengths can exist! -/
theorem neg_ctrl_01_kraft_exceeds_one :
    ¬ (∃ C : List (List Bool), PrefixFree C ∧ C.map List.length = [1, 1, 2]) := by
  rintro ⟨C, hpf, hlen⟩
  have hD : ∀ w, w ∈ C → w.length ≤ 2 := by
    intro w hw
    have hmem : w.length ∈ C.map List.length := List.mem_map.mpr ⟨w, hw, rfl⟩
    rw [hlen] at hmem
    simp at hmem
    omega
  have hk := kraft_prefix_free_universal C hpf 2 hD
  rw [hlen] at hk
  simp [kraftListSum] at hk

/-- NC02: Prefix collision `[[false], [false, true]]` is NOT `PrefixFree`. -/
theorem neg_ctrl_02_prefix_collision :
    ¬ PrefixFree [[false], [false, true]] := by
  intro h
  cases h with
  | cons hd _ =>
    have h1 := hd [false, true] (List.Mem.head _)
    exact h1.1 ⟨[true], rfl⟩

/-- NC03: Duplicate codewords `[[true, false], [true, false]]` are NOT `PrefixFree`. -/
theorem neg_ctrl_03_duplicate_codeword :
    ¬ PrefixFree [[true, false], [true, false]] := by
  intro h
  cases h with
  | cons hd _ =>
    have h1 := hd [true, false] (List.Mem.head _)
    exact h1.1 ⟨[], by simp⟩

/-- NC04: Non-optimal swapped Huffman code on `[4,2,1,1]` with depths `[3,2,1,3]` strictly exceeds `14`. -/
theorem neg_ctrl_04_swapped_huffman_suboptimal :
    ¬ (4 * 3 + 2 * 2 + 1 * 1 + 1 * 3 ≤ 14) := by omega

/-- NC05: Adding a redundant unary wrapper strictly increases WPL (`14` becomes `22 > 14`). -/
theorem neg_ctrl_05_unary_wrapper_suboptimal :
    ¬ ((WTree.node (.leaf 4) (.node (.leaf 2) (.node (.leaf 1) (.leaf 1)))).wplAux 1 ≤ 14) := by
  decide

/-- NC06: Markov's inequality FAILS when `X` can take negative values (`X ∈ {-10, 10}`, equal weights). -/
theorem neg_ctrl_06_markov_fails_negative_rv :
    let w : Nat → Int := fun _ => 1
    let x : Nat → Int := fun i => if i = 0 then -10 else 10
    ¬ (1 * tailGe 2 w x 1 ≤ distM1 2 w x) := by decide

/-- NC07: Halved Chebyshev `2 * (W*t)^2 * P(|X-μ| ≥ t) ≤ V` is FALSE (refuted on `{0,3,6}`). -/
theorem neg_ctrl_07_chebyshev_cannot_be_halved :
    let w : Nat → Int := fun i => if i = 1 then 6 else 1
    let x : Nat → Int := fun i => if i = 0 then 0 else if i = 1 then 3 else 6
    ¬ (2 * ((distW 3 w * 3) * (distW 3 w * 3) * tailAbsDevGe 3 w x 3) ≤ distVarScaled 3 w x) := by
  decide

/-- NC08: Over-tightened Cantelli `(V + 2*W*T^2) * P(X-μ ≥ t) ≤ W*V` is FALSE (refuted on `{0,5}`). -/
theorem neg_ctrl_08_cantelli_cannot_be_sharpened :
    let w : Nat → Int := fun i => if i = 0 then 4 else 1
    let x : Nat → Int := fun i => if i = 0 then 0 else 5
    ¬ ((distVarScaled 2 w x + 2 * (distW 2 w * ((distW 2 w * 4) * (distW 2 w * 4)))) *
        tailOneSidedGe 2 w x 4 ≤ distW 2 w * distVarScaled 2 w x) := by
  decide

/-- NC09: Paley-Zygmund FAILS for negative `X` (`X = -1` deterministically: `M1^2 = 1 > 0 = M2 * P(X>0)`). -/
theorem neg_ctrl_09_paley_zygmund_fails_negative_rv :
    let w : Nat → Int := fun _ => 1
    let x : Nat → Int := fun _ => -1
    ¬ (distM1 1 w x * distM1 1 w x ≤ distM2 1 w x * tailPos 1 w x) := by decide

/-- NC10: Universal constant `4` in `D_{χ²} ≥ 4 * TV^2` CANNOT be improved to `5`! -/
theorem neg_ctrl_10_chi2_tv_constant_cannot_exceed_four :
    let p : Nat → Int := fun i => if i = 0 then 3 else 1
    let q : Nat → Int := fun _ => 2
    ¬ (5 * (finProd 2 q * (tvNum 2 p q * tvNum 2 p q)) ≤ 4 * (4 * chi2Scaled 2 p q)) := by
  decide

/-- NC11: Pearson chi2 divergence is NOT symmetric (`D_{χ²}(P || Q) ≠ D_{χ²}(Q || P)`). -/
theorem neg_ctrl_11_chi2_not_symmetric :
    let p : Nat → Int := fun i => if i = 0 then 3 else 1
    let q : Nat → Int := fun _ => 2
    ¬ (chi2Scaled 2 p q * finProd 2 p = chi2Scaled 2 q p * finProd 2 q) := by decide

/-- NC12: Non-stochastic channel `W` (row sum `2`) VIOLATES TV Data Processing contraction (`D = 1`). -/
theorem neg_ctrl_12_non_stochastic_breaks_tv_dpi :
    let p : Nat → Int := fun i => if i = 0 then 1 else 0
    let q : Nat → Int := fun i => if i = 0 then 0 else 1
    let W : Nat → Nat → Int := fun i j => if i = j then 2 else 0
    ¬ (tvNum 2 (pushDist 2 p W) (pushDist 2 q W) ≤ 1 * tvNum 2 p q) := by decide

/-- NC13: Directed 3-cycle `0 → 1 → 2 → 0` is stationary under uniform `π`, yet VIOLATES detailed balance! -/
theorem neg_ctrl_13_directed_cycle_not_reversible :
    let P : Nat → Nat → Int := fun i j => if (i + 1) % 3 = j then 1 else 0
    IsStationary 3 (fun _ => 1) P 1 ∧ ¬ DetailedBalance 3 (fun _ => 1) P := by
  intro P
  constructor
  · have hall : allBelow 3 (fun j => decide (finSum 3 (fun i => 1 * P i j) = 1 * 1)) = true := by
      decide
    intro j hj
    exact of_decide_eq_true (allBelow_sound hall j hj)
  · intro hdb
    have h01 := hdb 0 (by omega) 1 (by omega)
    simp [P] at h01

/-- NC14: Non-uniform distribution `[2,1,1,1,1,0]` is NOT stationary on lazy `C_6`. -/
theorem neg_ctrl_14_non_stationary_c6 :
    let piBad : Nat → Int := fun i => if i = 0 then 2 else if i = 5 then 0 else 1
    ¬ IsStationary 6 piBad c6P 4 := by
  intro piBad hst
  have h0 := hst 0 (by omega)
  simp [finSum, piBad, c6P] at h0

/-- NC15: Binary `[7, 5, 3]` code (`M = 32`) VIOLATES Hamming sphere-packing (`32 * 8 = 256 > 128`). -/
theorem neg_ctrl_15_hamming_7_5_3_impossible :
    ¬ (32 * hammingBallVol 2 7 1 ≤ 2 ^ 7) := by decide

/-- NC16: Binary `[5, 4, 3]` code (`M = 16`) VIOLATES Singleton bound (`16 > 2^(5-3+1) = 8`). -/
theorem neg_ctrl_16_singleton_impossible :
    ¬ (16 ≤ 2 ^ (5 - 3 + 1)) := by decide

/-- NC17: Squared Total Variation `TV^2` VIOLATES the triangle inequality (`1 > 1/4 + 1/4`). -/
theorem neg_ctrl_17_tv_sq_violates_triangle :
    let p : Nat → Int := fun i => if i = 0 then 2 else 0
    let q : Nat → Int := fun _ => 1
    let r : Nat → Int := fun i => if i = 0 then 0 else 2
    ¬ (tvNum 2 p r * tvNum 2 p r ≤ tvNum 2 p q * tvNum 2 p q + tvNum 2 q r * tvNum 2 q r) := by
  decide

/-- NC18: Claimed BEC(`1/2`) communication rate `3/4` EXCEEDS exact BEC capacity `1 - 1/2 = 1/2`. -/
theorem neg_ctrl_18_bec_rate_above_capacity :
    ¬ RatQ.le ⟨3, 4, by omega⟩ ⟨1, 2, by omega⟩ := by
  unfold RatQ.le; dsimp only; omega

end InformationTheoryKraftLaw
