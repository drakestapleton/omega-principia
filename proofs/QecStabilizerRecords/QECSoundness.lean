/-
  QECSoundness.lean — Zero-Semantic-Gap Pure Lean 4.36.0 Master Soundness Framework
  for Pure Binary Quantum Stabilizer Codes [[n, k, 7]].

  Audit guarantees:
  - Zero placeholders, zero kernel-bypass evaluators, zero external dependencies (zero Mathlib).
  - Standard core axioms only (`#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`).
  - Proves from first principles:
      1. `AllCommute G` (every pair of stabilizer generators commutes under GF(2) symplectic inner product)
      2. `LinearIndependentZ2 G` (generators are GF(2)-linearly independent via explicit left-inverse submatrix)
      3. `PureDistanceAtLeast7 G` (every non-identity Pauli operator of weight <= 6 anticommutes with
         at least one stabilizer generator, hence no logical operator or stabilizer has weight 1..6)
      via branchless GMP-primitive sorted-syndrome BTree verification + Pigeonhole bijection on all
      `3n + 9 C(n,2) + 27 C(n,3)` non-identity Paulis of weight <= 3.
-/

namespace QECSoundness

/-! ### Bitwise bridges between raw `Nat.*` primitives and infix operators -/

theorem testBit_land_nat (a b i : Nat) : Nat.testBit (Nat.land a b) i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

theorem testBit_lor_nat (a b i : Nat) : Nat.testBit (Nat.lor a b) i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

theorem testBit_xor_nat (a b i : Nat) : Nat.testBit (Nat.xor a b) i = xor (a.testBit i) (b.testBit i) :=
  Nat.testBit_xor a b i

theorem testBit_shl_nat (a k i : Nat) : Nat.testBit (Nat.shiftLeft a k) i = (decide (k ≤ i) && a.testBit (i - k)) := by
  exact Nat.testBit_shiftLeft a

theorem testBit_shr_nat (a k i : Nat) : Nat.testBit (Nat.shiftRight a k) i = a.testBit (k + i) :=
  Nat.testBit_shiftRight a

theorem lor_zero_nat (a : Nat) : Nat.lor a 0 = a := Nat.or_zero a

theorem left_le_lor (a b : Nat) : a ≤ Nat.lor a b := Nat.left_le_or

theorem right_le_lor (a b : Nat) : b ≤ Nat.lor a b := Nat.right_le_or

theorem shiftLeft_nat_eq (a k : Nat) : Nat.shiftLeft a k = a * 2 ^ k := Nat.shiftLeft_eq a k

/-! ### Pauli Group & Stabilizer Code Definitions (Zero Semantic Gap) -/

/-- Binary symplectic representation of an `n`-qubit Pauli operator (modulo global phase).
    `(x, z)` where `x q` is the X-component and `z q` is the Z-component on qubit `q`. -/
abbrev Pauli (n : Nat) := (Fin n → Bool) × (Fin n → Bool)

/-- Identity Pauli operator `I^{\otimes n}`. -/
def pauliId (n : Nat) : Pauli n := (fun _ => false, fun _ => false)

/-- Multiplication of `n`-qubit Pauli operators (modulo global phase), i.e., bitwise XOR in `GF(2)^{2n}`. -/
def pauliMul {n : Nat} (a b : Pauli n) : Pauli n :=
  (fun q => xor (a.1 q) (b.1 q), fun q => xor (a.2 q) (b.2 q))

/-- Fold `xor` over `Fin m` structurally. -/
def xorFold : (m : Nat) → (Fin m → Bool) → Bool
  | 0, _ => false
  | m + 1, f => xor (xorFold m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨m, Nat.lt_succ_self m⟩)

/-- Count `true` values of a predicate on `Fin m` structurally. -/
def countTrue : (m : Nat) → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m + 1, f =>
    countTrue m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
    (if f ⟨m, Nat.lt_succ_self m⟩ then 1 else 0)

/-- Pauli weight: number of qubits on which `e` acts non-trivially (`X`, `Y`, or `Z`). -/
def pauliWeight {n : Nat} (e : Pauli n) : Nat :=
  countTrue n (fun q => e.1 q || e.2 q)

/-- Standard binary symplectic inner product over `GF(2)`:
    `false` iff `a` and `b` commute, `true` iff they anticommute. -/
def sympIP {n : Nat} (a b : Pauli n) : Bool :=
  xorFold n (fun q => xor (a.1 q && b.2 q) (a.2 q && b.1 q))

/-- All `r` stabilizer generators pairwise commute. -/
def AllCommute {n r : Nat} (G : Fin r → Pauli n) : Prop :=
  ∀ i j : Fin r, sympIP (G i) (G j) = false

/-- The `r` stabilizer generators are linearly independent over `GF(2)` (rank = `r`, so `k = n - r`). -/
def LinearIndependentZ2 {n r : Nat} (G : Fin r → Pauli n) : Prop :=
  ∀ c : Fin r → Bool,
    (∀ q : Fin n,
      xorFold r (fun i => c i && (G i).1 q) = false ∧
      xorFold r (fun i => c i && (G i).2 q) = false) →
    ∀ i : Fin r, c i = false

/-- Pure minimum distance `>= 7`: every non-identity Pauli operator of weight `1..6`
    anticommutes with at least one stabilizer generator (so `C(S) \ {I}` has no element of weight `<= 6`,
    implying both minimum distance `d >= 7` and purity). -/
def PureDistanceAtLeast7 {n r : Nat} (G : Fin r → Pauli n) : Prop :=
  ∀ e : Pauli n, 1 ≤ pauliWeight e → pauliWeight e ≤ 6 → ∃ i : Fin r, sympIP (G i) e = true

/-! ### Basic `xorFold` & `sympIP` algebra -/

theorem xor_false_b (a : Bool) : xor a false = a := by cases a <;> rfl

theorem xorFold_congr : ∀ {m : Nat} {f g : Fin m → Bool},
    (∀ i, f i = g i) → xorFold m f = xorFold m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    simp only [xorFold]
    rw [xorFold_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

theorem xorFold_false : ∀ (m : Nat), xorFold m (fun _ => false) = false
  | 0 => rfl
  | m + 1 => by simp only [xorFold, xorFold_false m, xor_false_b]

theorem xorFold_xor : ∀ (m : Nat) (f g : Fin m → Bool),
    xorFold m (fun i => xor (f i) (g i)) = xor (xorFold m f) (xorFold m g)
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [xorFold, xorFold_xor m]
    cases xorFold m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;>
    cases xorFold m (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;>
    cases f ⟨m, Nat.lt_succ_self m⟩ <;>
    cases g ⟨m, Nat.lt_succ_self m⟩ <;> rfl

theorem xorFold_const_and : ∀ (m : Nat) (b : Bool) (f : Fin m → Bool),
    xorFold m (fun i => b && f i) = (b && xorFold m f)
  | 0, b, _ => by cases b <;> rfl
  | m + 1, b, f => by
    simp only [xorFold, xorFold_const_and m b]
    cases b <;> cases xorFold m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;>
    cases f ⟨m, Nat.lt_succ_self m⟩ <;> rfl

theorem xorFold_swap : ∀ (m k : Nat) (f : Fin m → Fin k → Bool),
    xorFold m (fun i => xorFold k (fun j => f i j)) =
    xorFold k (fun j => xorFold m (fun i => f i j))
  | 0, k, _ => by simp only [xorFold, xorFold_false]
  | m + 1, k, f => by
    simp only [xorFold]
    rw [xorFold_swap m k, ← xorFold_xor]

theorem xorFold_delta : ∀ (m : Nat) (t : Fin m) (f : Fin m → Bool),
    xorFold m (fun i => f i && decide (i = t)) = f t
  | 0, t, _ => absurd t.isLt (Nat.not_lt_zero _)
  | m + 1, t, f => by
    simp only [xorFold]
    by_cases ht : t.val = m
    · have hteq : t = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext ht
      subst hteq
      have h0 : xorFold m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ &&
          decide (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)))) = false := by
        rw [xorFold_congr (g := fun _ => false)]
        · exact xorFold_false m
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
            intro h; exact Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          simp [hne]
      rw [h0]; simp
    · have hlt : t.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) ht
      have hne_m : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ t := fun h => ht (congrArg Fin.val h).symm
      have hlast : (f ⟨m, Nat.lt_succ_self m⟩ && decide ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = t)) = false := by
        simp [hne_m]
      rw [hlast, xor_false_b]
      have hcongr : xorFold m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ &&
          decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = t)) =
          xorFold m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ && decide (i = ⟨t.val, hlt⟩)) := by
        apply xorFold_congr; intro i
        have hdec : decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = t) = decide (i = ⟨t.val, hlt⟩) := by
          by_cases h : i.val = t.val
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = t := Fin.ext h
            have h2 : i = ⟨t.val, hlt⟩ := Fin.ext h
            rw [decide_eq_true h1, decide_eq_true h2]
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ t := fun he => h (congrArg Fin.val he)
            have h2 : i ≠ ⟨t.val, hlt⟩ := fun he => h (congrArg Fin.val he)
            rw [decide_eq_false h1, decide_eq_false h2]
        rw [hdec]
      rw [hcongr, xorFold_delta m ⟨t.val, hlt⟩]

theorem sympIP_pauliMul {n : Nat} (g a b : Pauli n) :
    sympIP g (pauliMul a b) = xor (sympIP g a) (sympIP g b) := by
  unfold sympIP pauliMul
  rw [← xorFold_xor]
  apply xorFold_congr; intro q; dsimp only
  cases g.1 q <;> cases g.2 q <;> cases a.1 q <;> cases a.2 q <;> cases b.1 q <;> cases b.2 q <;> rfl

theorem sympIP_pauliId {n : Nat} (g : Pauli n) :
    sympIP g (pauliId n) = false := by
  unfold sympIP pauliId
  rw [xorFold_congr (g := fun _ => false)]
  · exact xorFold_false n
  · intro q; dsimp only; cases g.1 q <;> cases g.2 q <;> rfl

/-! ### Certifying `AllCommute` and `LinearIndependentZ2` via explicit `r × r` left-inverse -/

def allFin : (m : Nat) → (Fin m → Bool) → Bool
  | 0, _ => true
  | m + 1, f => allFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) && f ⟨m, Nat.lt_succ_self m⟩

theorem allFin_true_iff : ∀ {m : Nat} {f : Fin m → Bool},
    allFin m f = true ↔ ∀ i : Fin m, f i = true
  | 0, _ => ⟨fun _ i => absurd i.isLt (Nat.not_lt_zero _), fun _ => rfl⟩
  | m + 1, f => by
    simp only [allFin, Bool.and_eq_true, allFin_true_iff]
    constructor
    · intro ⟨h1, h2⟩ i
      by_cases hi : i.val = m
      · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
        rw [this]; exact h2
      · exact h1 ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hi⟩
    · intro h
      exact ⟨fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, h ⟨m, Nat.lt_succ_self m⟩⟩

def checkAllCommute {n r : Nat} (G : Fin r → Pauli n) : Bool :=
  allFin r (fun i => allFin r (fun j => !(sympIP (G i) (G j))))

theorem allCommute_of_check {n r : Nat} (G : Fin r → Pauli n)
    (h : checkAllCommute G = true) : AllCommute G := by
  unfold checkAllCommute at h
  rw [allFin_true_iff] at h
  intro i j
  have hi := h i
  rw [allFin_true_iff] at hi
  have hij := hi j
  cases hval : sympIP (G i) (G j)
  · rfl
  · rw [hval] at hij; cases hij

def pauliCoord {n : Nat} (e : Pauli n) (col : Fin n × Bool) : Bool :=
  if col.2 then e.2 col.1 else e.1 col.1

def checkLeftInverse {n r : Nat} (G : Fin r → Pauli n)
    (cols : Fin r → Fin n × Bool) (B : Fin r → Fin r → Bool) : Bool :=
  allFin r (fun i => allFin r (fun t =>
    xorFold r (fun j => pauliCoord (G i) (cols j) && B j t) == decide (i = t)))

theorem linearIndependentZ2_of_check {n r : Nat} (G : Fin r → Pauli n)
    (cols : Fin r → Fin n × Bool) (B : Fin r → Fin r → Bool)
    (hinv : checkLeftInverse G cols B = true) : LinearIndependentZ2 G := by
  unfold checkLeftInverse at hinv
  rw [allFin_true_iff] at hinv
  intro c hc t
  have hcol : ∀ j : Fin r, xorFold r (fun i => c i && pauliCoord (G i) (cols j)) = false := by
    intro j
    have hq := hc (cols j).1
    unfold pauliCoord
    cases (cols j).2
    · exact hq.1
    · exact hq.2
  have hsum0 : xorFold r (fun j => xorFold r (fun i => c i && pauliCoord (G i) (cols j)) && B j t) = false := by
    rw [xorFold_congr (g := fun _ => false)]
    · exact xorFold_false r
    · intro j; rw [hcol j]; rfl
  have hsum1 : xorFold r (fun j => xorFold r (fun i => c i && pauliCoord (G i) (cols j)) && B j t) =
      xorFold r (fun i => c i && xorFold r (fun j => pauliCoord (G i) (cols j) && B j t)) := by
    have h1 : xorFold r (fun j => xorFold r (fun i => c i && pauliCoord (G i) (cols j)) && B j t) =
        xorFold r (fun j => xorFold r (fun i => (c i && pauliCoord (G i) (cols j)) && B j t)) := by
      apply xorFold_congr; intro j
      have hc1 : ∀ b f, (xorFold r f && b) = xorFold r (fun i => f i && b) := by
        intro b f
        rw [Bool.and_comm, ← xorFold_const_and]
        apply xorFold_congr; intro i; exact Bool.and_comm _ _
      exact hc1 (B j t) (fun i => c i && pauliCoord (G i) (cols j))
    rw [h1, xorFold_swap]
    apply xorFold_congr; intro i
    rw [← xorFold_const_and]
    apply xorFold_congr; intro j
    exact Bool.and_assoc _ _ _
  have hsum2 : xorFold r (fun i => c i && xorFold r (fun j => pauliCoord (G i) (cols j) && B j t)) = c t := by
    have hmatch : ∀ i : Fin r, xorFold r (fun j => pauliCoord (G i) (cols j) && B j t) = decide (i = t) := by
      intro i
      have hi := hinv i
      rw [allFin_true_iff] at hi
      exact beq_iff_eq.mp (hi t)
    rw [xorFold_congr (fun i => by rw [hmatch i])]
    exact xorFold_delta r t c
  rw [← hsum2, ← hsum1, hsum0]

/-! ### Syndrome as `r`-bit `Nat` and Homomorphism to `Nat.xor` -/

def syndromeRec {n r : Nat} (G : Fin r → Pauli n) (e : Pauli n) :
    (m : Nat) → m ≤ r → Nat
  | 0, _ => 0
  | m + 1, hm =>
    let prev := syndromeRec G e m (Nat.le_of_succ_le hm)
    if sympIP (G ⟨m, hm⟩) e then prev + (1 <<< m) else prev

def syndrome {n r : Nat} (G : Fin r → Pauli n) (e : Pauli n) : Nat :=
  syndromeRec G e r (Nat.le_refl r)

theorem syndromeRec_lt {n r : Nat} (G : Fin r → Pauli n) (e : Pauli n) :
    ∀ (m : Nat) (hm : m ≤ r), syndromeRec G e m hm < 2 ^ m
  | 0, _ => Nat.zero_lt_one
  | m + 1, hm => by
    simp only [syndromeRec]
    have hlt := syndromeRec_lt G e m (Nat.le_of_succ_le hm)
    have hpow : 1 <<< m = 2 ^ m := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hpow, Nat.pow_succ]
    cases sympIP (G ⟨m, hm⟩) e
    · simp; omega
    · simp; omega

theorem syndrome_lt {n r : Nat} (G : Fin r → Pauli n) (e : Pauli n) :
    syndrome G e < 2 ^ r :=
  syndromeRec_lt G e r (Nat.le_refl r)

theorem testBit_add_pow2 (x m : Nat) (hx : x < 2 ^ m) (i : Nat) :
    Nat.testBit (x + 2 ^ m) i = if i = m then true else Nat.testBit x i := by
  by_cases hi : i = m
  · subst hi
    simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hdiv : (x + 2 ^ i) / 2 ^ i = 1 := by
      rw [Nat.add_div_right x hpos, Nat.div_eq_of_lt hx]
    rw [hdiv]; rfl
  · simp only [hi, ↓reduceIte]
    by_cases hlt : i < m
    · simp only [Nat.testBit_eq_decide_div_mod_eq]
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      have hm_eq : m = i + (m - i - 1 + 1) := by omega
      have hpow : 2 ^ m = 2 ^ i * (2 * 2 ^ (m - i - 1)) := by
        conv => lhs; rw [hm_eq]
        rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ (m - i - 1)) 2]
      rw [hpow, Nat.mul_comm (2 ^ i) _, Nat.add_mul_div_right _ _ hpos]
      have hmod : (x / 2 ^ i + 2 * 2 ^ (m - i - 1)) % 2 = (x / 2 ^ i) % 2 := by omega
      rw [hmod]
    · have hge : m + 1 ≤ i := by omega
      have hpow_le : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      have hsum_lt : x + 2 ^ m < 2 ^ i := by
        have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
        omega
      have hx_lt : x < 2 ^ i := by omega
      rw [Nat.testBit_lt_two_pow hsum_lt, Nat.testBit_lt_two_pow hx_lt]

theorem syndromeRec_testBit {n r : Nat} (G : Fin r → Pauli n) (e : Pauli n) :
    ∀ (m : Nat) (hm : m ≤ r) (i : Nat),
      Nat.testBit (syndromeRec G e m hm) i =
        if h : i < m then sympIP (G ⟨i, Nat.lt_of_lt_of_le h hm⟩) e else false
  | 0, _, i => by simp [syndromeRec]
  | m + 1, hm, i => by
    simp only [syndromeRec]
    have hlt := syndromeRec_lt G e m (Nat.le_of_succ_le hm)
    have hpow : 1 <<< m = 2 ^ m := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have ih := syndromeRec_testBit G e m (Nat.le_of_succ_le hm) i
    cases hb : sympIP (G ⟨m, hm⟩) e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases hi : i < m
      · have hi' : i < m + 1 := Nat.lt_succ_of_lt hi
        simp [hi, hi']
      · by_cases heq : i = m
        · subst heq; simp [hi, hb]
        · have hi' : ¬(i < m + 1) := by omega
          simp [hi, hi']
    · simp only [↓reduceIte, hpow]
      rw [testBit_add_pow2 _ _ hlt, ih]
      by_cases heq : i = m
      · subst heq; simp [hb]
      · simp only [heq, ↓reduceIte]
        by_cases hi : i < m
        · have hi' : i < m + 1 := Nat.lt_succ_of_lt hi
          simp [hi, hi']
        · have hi' : ¬(i < m + 1) := by omega
          simp [hi, hi']

theorem syndrome_testBit {n r : Nat} (G : Fin r → Pauli n) (e : Pauli n) (i : Nat) :
    Nat.testBit (syndrome G e) i =
      if h : i < r then sympIP (G ⟨i, h⟩) e else false :=
  syndromeRec_testBit G e r (Nat.le_refl r) i

theorem syndrome_pauliMul {n r : Nat} (G : Fin r → Pauli n) (a b : Pauli n) :
    syndrome G (pauliMul a b) = Nat.xor (syndrome G a) (syndrome G b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_xor_nat, syndrome_testBit, syndrome_testBit, syndrome_testBit]
  by_cases hi : i < r
  · simp [hi, sympIP_pauliMul]
  · simp [hi]

theorem syndrome_pauliId {n r : Nat} (G : Fin r → Pauli n) :
    syndrome G (pauliId n) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [syndrome_testBit, Nat.zero_testBit]
  by_cases hi : i < r
  · simp [hi, sympIP_pauliId]
  · simp [hi]

theorem syndrome_eq_zero_iff {n r : Nat} (G : Fin r → Pauli n) (e : Pauli n) :
    syndrome G e = 0 ↔ ∀ i : Fin r, sympIP (G i) e = false := by
  constructor
  · intro h0 i
    have ht := congrArg (fun x => Nat.testBit x i.val) h0
    rw [syndrome_testBit, Nat.zero_testBit] at ht
    simpa [i.isLt] using ht
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro i
    rw [syndrome_testBit, Nat.zero_testBit]
    by_cases hi : i < r
    · simp [hi, hall ⟨i, hi⟩]
    · simp [hi]

/-! ### Weight-6 Half-Split Lemma (`wt ≤ 6 → a * b` with `wt a, wt b ≤ 3, a ≠ b`) -/

theorem countTrue_congr : ∀ {m : Nat} {f g : Fin m → Bool},
    (∀ i, f i = g i) → countTrue m f = countTrue m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    simp only [countTrue]
    rw [countTrue_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

theorem countTrue_add_split : ∀ (m : Nat) (p f : Fin m → Bool),
    countTrue m (fun i => f i && p i) + countTrue m (fun i => f i && !(p i)) = countTrue m f
  | 0, _, _ => rfl
  | m + 1, p, f => by
    simp only [countTrue]
    have ih := countTrue_add_split m
      (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    by_cases hf : f ⟨m, Nat.lt_succ_self m⟩ = true <;>
    by_cases hp : p ⟨m, Nat.lt_succ_self m⟩ = true <;>
    simp [hf, hp] <;> omega

theorem countTrue_prefix_exists : ∀ (m : Nat) (f : Fin m → Bool) (t : Nat),
    t ≤ countTrue m f →
    ∃ k : Nat, k ≤ m ∧ countTrue m (fun i => f i && decide (i.val < k)) = t
  | 0, _, t, ht => by
    simp only [countTrue] at ht
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    exact ⟨0, Nat.le_refl 0, rfl⟩
  | m + 1, f, t, ht => by
    simp only [countTrue] at ht
    by_cases hle : t ≤ countTrue m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    · obtain ⟨k, hkm, hck⟩ := countTrue_prefix_exists m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) t hle
      refine ⟨k, Nat.le_succ_of_le hkm, ?_⟩
      simp only [countTrue]
      have hnot : ¬(m < k) := Nat.not_lt.mpr hkm
      simp [hnot, hck]
    · have hfm : f ⟨m, Nat.lt_succ_self m⟩ = true := by
        cases h : f ⟨m, Nat.lt_succ_self m⟩
        · rw [h] at ht; simp at ht; omega
        · rfl
      have hteq : t = countTrue m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + 1 := by
        rw [hfm] at ht; simp at ht; omega
      refine ⟨m + 1, Nat.le_refl _, ?_⟩
      rw [hteq]
      simp only [countTrue, Nat.lt_succ_self, decide_true, Bool.and_true, hfm, ↓reduceIte]
      congr 1
      apply countTrue_congr
      intro i
      have hi : i.val < m + 1 := Nat.lt_succ_of_lt i.isLt
      simp [hi]

theorem exists_true_of_countTrue_pos : ∀ {m : Nat} {f : Fin m → Bool},
    0 < countTrue m f → ∃ i : Fin m, f i = true
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | m + 1, f, h => by
    simp only [countTrue] at h
    cases hf : f ⟨m, Nat.lt_succ_self m⟩
    · rw [hf] at h; simp at h
      obtain ⟨i, hi⟩ := exists_true_of_countTrue_pos h
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, hf⟩

theorem half_split_weight6 {n : Nat} (e : Pauli n)
    (h1 : 1 ≤ pauliWeight e) (h6 : pauliWeight e ≤ 6) :
    ∃ a b : Pauli n, pauliMul a b = e ∧ a ≠ b ∧ pauliWeight a ≤ 3 ∧ pauliWeight b ≤ 3 := by
  let t := min 3 (pauliWeight e)
  have ht_le : t ≤ pauliWeight e := Nat.min_le_right 3 (pauliWeight e)
  have ht_pos : 1 ≤ t := by omega
  have ht_le3 : t ≤ 3 := Nat.min_le_left 3 (pauliWeight e)
  obtain ⟨k, _, hck⟩ := countTrue_prefix_exists n (fun q => e.1 q || e.2 q) t ht_le
  let mask : Fin n → Bool := fun q => decide (q.val < k)
  let a : Pauli n := (fun q => e.1 q && mask q, fun q => e.2 q && mask q)
  let b : Pauli n := (fun q => e.1 q && !(mask q), fun q => e.2 q && !(mask q))
  have hmul : pauliMul a b = e := by
    apply Prod.ext <;> funext q
    · dsimp [pauliMul, a, b]; cases e.1 q <;> cases mask q <;> rfl
    · dsimp [pauliMul, a, b]; cases e.2 q <;> cases mask q <;> rfl
  have hwa : pauliWeight a = t := by
    unfold pauliWeight
    rw [countTrue_congr (g := fun q => (e.1 q || e.2 q) && mask q)]
    · exact hck
    · intro q; dsimp [a]; cases e.1 q <;> cases e.2 q <;> cases mask q <;> rfl
  have hwb_add : pauliWeight a + pauliWeight b = pauliWeight e := by
    unfold pauliWeight
    have ha' : countTrue n (fun q => a.1 q || a.2 q) = countTrue n (fun q => (e.1 q || e.2 q) && mask q) := by
      apply countTrue_congr; intro q; dsimp [a]; cases e.1 q <;> cases e.2 q <;> cases mask q <;> rfl
    have hb' : countTrue n (fun q => b.1 q || b.2 q) = countTrue n (fun q => (e.1 q || e.2 q) && !(mask q)) := by
      apply countTrue_congr; intro q; dsimp [b]; cases e.1 q <;> cases e.2 q <;> cases mask q <;> rfl
    rw [ha', hb']
    exact countTrue_add_split n mask (fun q => e.1 q || e.2 q)
  have hwb_le3 : pauliWeight b ≤ 3 := by omega
  have hne : a ≠ b := by
    intro hab
    have hpos : 0 < pauliWeight a := by omega
    obtain ⟨q, hq⟩ := exists_true_of_countTrue_pos hpos
    have h1q : a.1 q = b.1 q := congrArg (fun p => p.1 q) hab
    have h2q : a.2 q = b.2 q := congrArg (fun p => p.2 q) hab
    dsimp [a, b] at hq h1q h2q
    cases he1 : e.1 q <;> cases he2 : e.2 q <;> cases hm : mask q <;> simp [he1, he2, hm] at hq h1q h2q
  exact ⟨a, b, hmul, hne, by omega, hwb_le3⟩

theorem pureDistanceAtLeast7_of_syndrome_inj {n r : Nat} (G : Fin r → Pauli n)
    (hinj : ∀ a b : Pauli n, pauliWeight a ≤ 3 → pauliWeight b ≤ 3 →
      syndrome G a = syndrome G b → a = b) :
    PureDistanceAtLeast7 G := by
  intro e h1 h6
  obtain ⟨a, b, hmul, hne, hwa, hwb⟩ := half_split_weight6 e h1 h6
  by_cases hex : ∃ i : Fin r, sympIP (G i) e = true
  · exact hex
  · exfalso
    have hall : ∀ i : Fin r, sympIP (G i) e = false := by
      intro i
      cases hval : sympIP (G i) e
      · rfl
      · exact absurd ⟨i, hval⟩ hex
    have hsyn0 : syndrome G e = 0 := (syndrome_eq_zero_iff G e).mpr hall
    rw [← hmul, syndrome_pauliMul] at hsyn0
    have hsame : syndrome G a = syndrome G b := by
      apply Nat.eq_of_testBit_eq
      intro i
      have ht := congrArg (fun x => Nat.testBit x i) hsyn0
      rw [testBit_xor_nat, Nat.zero_testBit] at ht
      cases ha : Nat.testBit (syndrome G a) i <;> cases hb : Nat.testBit (syndrome G b) i <;>
        simp [ha, hb] at ht ⊢
    exact hne (hinj a b hwa hwb hsame)

/-! ### Canonical Encoding of Non-Identity Weight `1..3` Paulis into Packed 27-bit `Nat`s -/

def decodeSingle (n f : Nat) : Pauli n :=
  if f = 0 then pauliId n
  else
    let q0 := (f - 1) / 3
    let p0 := (f - 1) % 3
    (fun q => decide (q.val = q0) && (decide (p0 = 0) || decide (p0 = 2)),
     fun q => decide (q.val = q0) && (decide (p0 = 1) || decide (p0 = 2)))

def decodeTriple (n pk : Nat) : Pauli n :=
  let f0 := Nat.land pk 511
  let f1 := Nat.land (Nat.shiftRight pk 9) 511
  let f2 := Nat.shiftRight pk 18
  pauliMul (pauliMul (decodeSingle n f0) (decodeSingle n f1)) (decodeSingle n f2)

def slotQubit (f : Nat) : Nat := (f + 2) / 3

def ValidTriple (n pk : Nat) : Prop :=
  let f0 := Nat.land pk 511
  let f1 := Nat.land (Nat.shiftRight pk 9) 511
  let f2 := Nat.shiftRight pk 18
  1 ≤ f2 ∧ f2 ≤ 3 * n ∧
  (f1 = 0 ∨ slotQubit f1 < slotQubit f2) ∧
  (f0 = 0 ∨ (1 ≤ f1 ∧ slotQubit f0 < slotQubit f1))

def packTriple (f0 f1 f2 : Nat) : Nat :=
  Nat.lor f0 (Nat.lor (Nat.shiftLeft f1 9) (Nat.shiftLeft f2 18))

theorem packTriple_unpack (f0 f1 f2 : Nat) (h0 : f0 < 512) (h1 : f1 < 512) :
    Nat.land (packTriple f0 f1 f2) 511 = f0 ∧
    Nat.land (Nat.shiftRight (packTriple f0 f1 f2) 9) 511 = f1 ∧
    Nat.shiftRight (packTriple f0 f1 f2) 18 = f2 := by
  have h511 : (511 : Nat) = 2 ^ 9 - 1 := rfl
  have mask_lt : ∀ x, x < 512 → ∀ k, k ≥ 9 → Nat.testBit x k = false := by
    intro x hx k hk
    have hpow : 512 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) hk
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow)
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k
    unfold packTriple
    rw [testBit_land_nat, testBit_lor_nat, testBit_lor_nat, testBit_shl_nat, testBit_shl_nat]
    by_cases hk : k < 9
    · have ht511 : Nat.testBit 511 k = true := by
        rw [h511, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
      have h9 : ¬(9 ≤ k) := by omega
      have h18 : ¬(18 ≤ k) := by omega
      simp [ht511, h9, h18]
    · have hf511 : Nat.testBit 511 k = false := by
        rw [h511, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hk
      have hf0 : Nat.testBit f0 k = false := mask_lt f0 h0 k (by omega)
      simp [hf511, hf0]
  · apply Nat.eq_of_testBit_eq; intro k
    unfold packTriple
    rw [testBit_land_nat, testBit_shr_nat, testBit_lor_nat, testBit_lor_nat,
        testBit_shl_nat, testBit_shl_nat]
    by_cases hk : k < 9
    · have ht511 : Nat.testBit 511 k = true := by
        rw [h511, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
      have hf0 : Nat.testBit f0 (9 + k) = false := mask_lt f0 h0 (9 + k) (by omega)
      have h18 : ¬(18 ≤ 9 + k) := by omega
      have h9 : 9 ≤ 9 + k := by omega
      have hsub : 9 + k - 9 = k := by omega
      simp [ht511, hf0, h18, h9, hsub]
    · have hf511 : Nat.testBit 511 k = false := by
        rw [h511, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hk
      have hf1 : Nat.testBit f1 k = false := mask_lt f1 h1 k (by omega)
      simp [hf511, hf1]
  · apply Nat.eq_of_testBit_eq; intro k
    unfold packTriple
    rw [testBit_shr_nat, testBit_lor_nat, testBit_lor_nat,
        testBit_shl_nat, testBit_shl_nat]
    have hf0 : Nat.testBit f0 (18 + k) = false := mask_lt f0 h0 (18 + k) (by omega)
    have hf1 : Nat.testBit f1 (18 + k - 9) = false := mask_lt f1 h1 (18 + k - 9) (by omega)
    have h9 : 9 ≤ 18 + k := by omega
    have h18 : 18 ≤ 18 + k := by omega
    have hsub : 18 + k - 18 = k := by omega
    simp [hf0, hf1, h9, h18, hsub]

theorem packTriple_of_unpack (pk : Nat) :
    packTriple (Nat.land pk 511) (Nat.land (Nat.shiftRight pk 9) 511) (Nat.shiftRight pk 18) = pk := by
  have h511 : (511 : Nat) = 2 ^ 9 - 1 := rfl
  apply Nat.eq_of_testBit_eq; intro k
  unfold packTriple
  rw [testBit_lor_nat, testBit_lor_nat, testBit_shl_nat, testBit_shl_nat,
      testBit_land_nat, testBit_land_nat, testBit_shr_nat, testBit_shr_nat]
  by_cases h1 : k < 9
  · have ht : Nat.testBit 511 k = true := by rw [h511, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h1
    have h9 : ¬(9 ≤ k) := by omega
    have h18 : ¬(18 ≤ k) := by omega
    simp [ht, h9, h18]
  · by_cases h2 : k < 18
    · have hf : Nat.testBit 511 k = false := by rw [h511, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h1
      have ht : Nat.testBit 511 (k - 9) = true := by
        rw [h511, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
      have h9 : 9 ≤ k := by omega
      have h18 : ¬(18 ≤ k) := by omega
      have hadd : 9 + (k - 9) = k := by omega
      simp [hf, ht, h9, h18, hadd]
    · have hf1 : Nat.testBit 511 k = false := by rw [h511, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h1
      have hf2 : Nat.testBit 511 (k - 9) = false := by
        rw [h511, Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
      have h18 : 18 ≤ k := by omega
      have hadd : 18 + (k - 18) = k := by omega
      simp [hf1, hf2, h18, hadd]

/-! ### Exact Enumeration & Count of `ValidTriple n` -/

def countWt1 : Nat → Nat
  | 0 => 0
  | n + 1 => countWt1 n + 3

def countWt2 : Nat → Nat
  | 0 => 0
  | n + 1 => countWt2 n + 3 * countWt1 n

def countWt3 : Nat → Nat
  | 0 => 0
  | n + 1 => countWt3 n + 3 * countWt2 n

def countValid (n : Nat) : Nat := countWt1 n + countWt2 n + countWt3 n

def tripleExt (f2 : Nat) (l : List Nat) : List Nat :=
  l.map (fun pk => packTriple (Nat.land (Nat.shiftRight pk 9) 511) (Nat.shiftRight pk 18) f2)

def wt1List : Nat → List Nat
  | 0 => []
  | n + 1 => wt1List n ++ [packTriple 0 0 (3 * n + 1), packTriple 0 0 (3 * n + 2), packTriple 0 0 (3 * n + 3)]

def wt2List : Nat → List Nat
  | 0 => []
  | n + 1 =>
    wt2List n ++
    tripleExt (3 * n + 1) (wt1List n) ++
    tripleExt (3 * n + 2) (wt1List n) ++
    tripleExt (3 * n + 3) (wt1List n)

def wt3List : Nat → List Nat
  | 0 => []
  | n + 1 =>
    wt3List n ++
    tripleExt (3 * n + 1) (wt2List n) ++
    tripleExt (3 * n + 2) (wt2List n) ++
    tripleExt (3 * n + 3) (wt2List n)

def allValidTriples (n : Nat) : List Nat := wt1List n ++ wt2List n ++ wt3List n

theorem wt1List_length : ∀ n, (wt1List n).length = countWt1 n
  | 0 => rfl
  | n + 1 => by simp [wt1List, countWt1, wt1List_length n]

theorem wt2List_length : ∀ n, (wt2List n).length = countWt2 n
  | 0 => rfl
  | n + 1 => by
    simp only [wt2List, countWt2, tripleExt, List.length_append, List.length_map, wt2List_length n, wt1List_length n]
    omega

theorem wt3List_length : ∀ n, (wt3List n).length = countWt3 n
  | 0 => rfl
  | n + 1 => by
    simp only [wt3List, countWt3, tripleExt, List.length_append, List.length_map, wt3List_length n, wt2List_length n]
    omega

theorem allValidTriples_length (n : Nat) : (allValidTriples n).length = countValid n := by
  simp only [allValidTriples, countValid, List.length_append, wt1List_length, wt2List_length, wt3List_length]

theorem mem_wt1List_of_valid : ∀ (n f2 : Nat), 3 * n < 512 →
    1 ≤ f2 → f2 ≤ 3 * n → packTriple 0 0 f2 ∈ wt1List n
  | 0, _, _, h1, h2 => by omega
  | n + 1, f2, hn, h1, h2 => by
    simp only [wt1List, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hle : f2 ≤ 3 * n
    · exact Or.inl (mem_wt1List_of_valid n f2 (by omega) h1 hle)
    · right
      have : f2 = 3 * n + 1 ∨ f2 = 3 * n + 2 ∨ f2 = 3 * n + 3 := by omega
      rcases this with rfl | rfl | rfl <;> simp

theorem mem_wt2List_of_valid : ∀ (n f1 f2 : Nat), 3 * n < 512 →
    1 ≤ f1 → 1 ≤ f2 → f2 ≤ 3 * n → slotQubit f1 < slotQubit f2 →
    packTriple 0 f1 f2 ∈ wt2List n
  | 0, _, _, _, _, h2a, h2b, _ => by omega
  | n + 1, f1, f2, hn, h1, h2a, h2b, hlt => by
    simp only [wt2List, List.mem_append]
    by_cases hle : f2 ≤ 3 * n
    · exact Or.inl (Or.inl (Or.inl (mem_wt2List_of_valid n f1 f2 (by omega) h1 h2a hle hlt)))
    · have hf1_le : f1 ≤ 3 * n := by unfold slotQubit at hlt; omega
      have hmem1 : packTriple 0 0 f1 ∈ wt1List n := mem_wt1List_of_valid n f1 (by omega) h1 hf1_le
      have hup := packTriple_unpack 0 0 f1 (by omega) (by omega)
      have hcase : f2 = 3 * n + 1 ∨ f2 = 3 * n + 2 ∨ f2 = 3 * n + 3 := by omega
      rcases hcase with rfl | rfl | rfl
      · left; left; right
        unfold tripleExt
        refine List.mem_map.mpr ⟨packTriple 0 0 f1, hmem1, ?_⟩
        rw [hup.2.1, hup.2.2]
      · left; right
        unfold tripleExt
        refine List.mem_map.mpr ⟨packTriple 0 0 f1, hmem1, ?_⟩
        rw [hup.2.1, hup.2.2]
      · right
        unfold tripleExt
        refine List.mem_map.mpr ⟨packTriple 0 0 f1, hmem1, ?_⟩
        rw [hup.2.1, hup.2.2]

theorem mem_wt3List_of_valid : ∀ (n f0 f1 f2 : Nat), 3 * n < 512 →
    1 ≤ f0 → 1 ≤ f1 → 1 ≤ f2 → f2 ≤ 3 * n →
    slotQubit f0 < slotQubit f1 → slotQubit f1 < slotQubit f2 →
    packTriple f0 f1 f2 ∈ wt3List n
  | 0, _, _, _, _, _, _, h2a, h2b, _, _ => by omega
  | n + 1, f0, f1, f2, hn, h0, h1, h2a, h2b, hlt01, hlt12 => by
    simp only [wt3List, List.mem_append]
    by_cases hle : f2 ≤ 3 * n
    · exact Or.inl (Or.inl (Or.inl (mem_wt3List_of_valid n f0 f1 f2 (by omega) h0 h1 h2a hle hlt01 hlt12)))
    · have hf1_le : f1 ≤ 3 * n := by unfold slotQubit at hlt12; omega
      have hf0_lt : f0 < 512 := by unfold slotQubit at hlt01; omega
      have hmem2 : packTriple 0 f0 f1 ∈ wt2List n :=
        mem_wt2List_of_valid n f0 f1 (by omega) h0 h1 hf1_le hlt01
      have hup := packTriple_unpack 0 f0 f1 (by omega) hf0_lt
      have hcase : f2 = 3 * n + 1 ∨ f2 = 3 * n + 2 ∨ f2 = 3 * n + 3 := by omega
      rcases hcase with rfl | rfl | rfl
      · left; left; right
        unfold tripleExt
        refine List.mem_map.mpr ⟨packTriple 0 f0 f1, hmem2, ?_⟩
        rw [hup.2.1, hup.2.2]
      · left; right
        unfold tripleExt
        refine List.mem_map.mpr ⟨packTriple 0 f0 f1, hmem2, ?_⟩
        rw [hup.2.1, hup.2.2]
      · right
        unfold tripleExt
        refine List.mem_map.mpr ⟨packTriple 0 f0 f1, hmem2, ?_⟩
        rw [hup.2.1, hup.2.2]

theorem mem_allValidTriples_of_valid (n pk : Nat) (hn : 3 * n < 512) (hv : ValidTriple n pk) :
    pk ∈ allValidTriples n := by
  let f0 := Nat.land pk 511
  let f1 := Nat.land (Nat.shiftRight pk 9) 511
  let f2 := Nat.shiftRight pk 18
  have hpk : pk = packTriple f0 f1 f2 := (packTriple_of_unpack pk).symm
  rw [hpk]
  unfold allValidTriples
  simp only [List.mem_append]
  obtain ⟨hf2a, hf2b, hf1_or, hf0_or⟩ := hv
  by_cases hf1z : f1 = 0
  · have hf0z : f0 = 0 := by
      rcases hf0_or with h0 | ⟨h1, _⟩
      · exact h0
      · omega
    rw [hf0z, hf1z]
    exact Or.inl (Or.inl (mem_wt1List_of_valid n f2 hn hf2a hf2b))
  · have hf1pos : 1 ≤ f1 := by omega
    have hlt12 : slotQubit f1 < slotQubit f2 := by
      rcases hf1_or with h0 | hlt
      · exact absurd h0 hf1z
      · exact hlt
    by_cases hf0z : f0 = 0
    · rw [hf0z]
      exact Or.inl (Or.inr (mem_wt2List_of_valid n f1 f2 hn hf1pos hf2a hf2b hlt12))
    · have hf0pos : 1 ≤ f0 := by omega
      have hlt01 : slotQubit f0 < slotQubit f1 := by
        rcases hf0_or with h0 | ⟨_, hlt⟩
        · exact absurd h0 hf0z
        · exact hlt
      exact Or.inr (mem_wt3List_of_valid n f0 f1 f2 hn hf0pos hf1pos hf2a hf2b hlt01 hlt12)

/-! ### Encoding any `Pauli n` of weight `1..3` to a `ValidTriple n` -/

def activeListRec {n : Nat} (e : Pauli n) : (m : Nat) → m ≤ n → List (Fin n)
  | 0, _ => []
  | m + 1, hm =>
    let rest := activeListRec e m (Nat.le_of_succ_le hm)
    if e.1 ⟨m, hm⟩ || e.2 ⟨m, hm⟩ then rest ++ [⟨m, hm⟩] else rest

def activeList {n : Nat} (e : Pauli n) : List (Fin n) :=
  activeListRec e n (Nat.le_refl n)

theorem activeListRec_length {n : Nat} (e : Pauli n) :
    ∀ (m : Nat) (hm : m ≤ n),
      (activeListRec e m hm).length =
      countTrue m (fun i => e.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ || e.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [activeListRec, countTrue]
    have ih := activeListRec_length e m (Nat.le_of_succ_le hm)
    by_cases h : (e.1 ⟨m, hm⟩ || e.2 ⟨m, hm⟩) = true <;> simp [h, ih]

theorem activeList_length {n : Nat} (e : Pauli n) : (activeList e).length = pauliWeight e :=
  activeListRec_length e n (Nat.le_refl n)

theorem activeListRec_mem {n : Nat} (e : Pauli n) :
    ∀ (m : Nat) (hm : m ≤ n) (q : Fin n),
      q ∈ activeListRec e m hm ↔ q.val < m ∧ (e.1 q || e.2 q) = true
  | 0, _, q => by simp [activeListRec]
  | m + 1, hm, q => by
    simp only [activeListRec]
    have ih := activeListRec_mem e m (Nat.le_of_succ_le hm) q
    cases h : (e.1 ⟨m, hm⟩ || e.2 ⟨m, hm⟩)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro ⟨hlt, he⟩; exact ⟨Nat.lt_succ_of_lt hlt, he⟩
      · intro ⟨hlt, he⟩
        by_cases heq : q.val = m
        · have hqf : q = ⟨m, hm⟩ := Fin.ext heq
          rw [hqf, h] at he; cases he
        · exact ⟨by omega, he⟩
    · simp only [↓reduceIte, List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨hlt, he⟩ | rfl)
        · exact ⟨Nat.lt_succ_of_lt hlt, he⟩
        · exact ⟨Nat.lt_succ_self m, h⟩
      · intro ⟨hlt, he⟩
        by_cases heq : q.val = m
        · exact Or.inr (Fin.ext heq)
        · exact Or.inl ⟨by omega, he⟩

theorem activeList_mem {n : Nat} (e : Pauli n) (q : Fin n) :
    q ∈ activeList e ↔ (e.1 q || e.2 q) = true := by
  rw [activeList, activeListRec_mem]
  exact ⟨fun h => h.2, fun h => ⟨q.isLt, h⟩⟩

theorem activeListRec_sorted {n : Nat} (e : Pauli n) :
    ∀ (m : Nat) (hm : m ≤ n),
      List.Pairwise (fun a b : Fin n => a.val < b.val) (activeListRec e m hm)
  | 0, _ => List.Pairwise.nil
  | m + 1, hm => by
    simp only [activeListRec]
    have ih := activeListRec_sorted e m (Nat.le_of_succ_le hm)
    cases h : (e.1 ⟨m, hm⟩ || e.2 ⟨m, hm⟩)
    · simpa using ih
    · simp only [↓reduceIte]
      rw [List.pairwise_append]
      refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb; subst hb
      exact ((activeListRec_mem e m (Nat.le_of_succ_le hm) a).mp ha).1

def pauliSlotCode (q : Nat) (x z : Bool) : Nat :=
  3 * q + (if x && !z then 1 else if !x && z then 2 else 3)

theorem decodeSingle_pauliSlotCode {n : Nat} (q0 : Fin n) (x z : Bool) (hne : (x || z) = true) :
    ∀ q : Fin n,
      (decodeSingle n (pauliSlotCode q0.val x z)).1 q = (decide (q = q0) && x) ∧
      (decodeSingle n (pauliSlotCode q0.val x z)).2 q = (decide (q = q0) && z) := by
  intro q
  unfold decodeSingle pauliSlotCode
  cases x <;> cases z
  · cases hne
  · have hcode : (3 * q0.val + if (false && !true) = true then 1 else if (!false && true) = true then 2 else 3) = 3 * q0.val + 2 := rfl
    rw [hcode]
    have hnz : 3 * q0.val + 2 ≠ 0 := by omega
    have hdiv : (3 * q0.val + 2 - 1) / 3 = q0.val := by omega
    have hmod : (3 * q0.val + 2 - 1) % 3 = 1 := by omega
    simp only [hnz, ↓reduceIte, hdiv, hmod]
    by_cases hq : q = q0
    · subst hq; simp
    · have hqv : q.val ≠ q0.val := fun hv => hq (Fin.ext hv)
      simp [hq, hqv]
  · have hcode : (3 * q0.val + if (true && !false) = true then 1 else if (!true && false) = true then 2 else 3) = 3 * q0.val + 1 := rfl
    rw [hcode]
    have hnz : 3 * q0.val + 1 ≠ 0 := by omega
    have hdiv : (3 * q0.val + 1 - 1) / 3 = q0.val := by omega
    have hmod : (3 * q0.val + 1 - 1) % 3 = 0 := by omega
    simp only [hnz, ↓reduceIte, hdiv, hmod]
    by_cases hq : q = q0
    · subst hq; simp
    · have hqv : q.val ≠ q0.val := fun hv => hq (Fin.ext hv)
      simp [hq, hqv]
  · have hcode : (3 * q0.val + if (true && !true) = true then 1 else if (!true && true) = true then 2 else 3) = 3 * q0.val + 3 := rfl
    rw [hcode]
    have hnz : 3 * q0.val + 3 ≠ 0 := by omega
    have hdiv : (3 * q0.val + 3 - 1) / 3 = q0.val := by omega
    have hmod : (3 * q0.val + 3 - 1) % 3 = 2 := by omega
    simp only [hnz, ↓reduceIte, hdiv, hmod]
    by_cases hq : q = q0
    · subst hq; simp
    · have hqv : q.val ≠ q0.val := fun hv => hq (Fin.ext hv)
      simp [hq, hqv]

theorem slotQubit_pauliSlotCode (q : Nat) (x z : Bool) :
    slotQubit (pauliSlotCode q x z) = q + 1 := by
  unfold slotQubit pauliSlotCode
  cases x <;> cases z <;> simp <;> omega

theorem pauliSlotCode_bounds {n : Nat} (q : Fin n) (x z : Bool) :
    1 ≤ pauliSlotCode q.val x z ∧ pauliSlotCode q.val x z ≤ 3 * n := by
  unfold pauliSlotCode
  have hq := q.isLt
  cases x <;> cases z <;> simp <;> omega

theorem exists_validTriple_of_weight_1_to_3 {n : Nat} (hn : 3 * n < 512) (e : Pauli n)
    (h1 : 1 ≤ pauliWeight e) (h3 : pauliWeight e ≤ 3) :
    ∃ pk : Nat, ValidTriple n pk ∧ decodeTriple n pk = e := by
  have hlen := activeList_length e
  have hsort : List.Pairwise (fun a b : Fin n => a.val < b.val) (activeList e) :=
    activeListRec_sorted e n (Nat.le_refl n)
  cases hact : activeList e with
  | nil => rw [hact] at hlen; simp at hlen; omega
  | cons q0 rest0 =>
    cases rest0 with
    | nil =>
      have hq0_act : (e.1 q0 || e.2 q0) = true := (activeList_mem e q0).mp (by rw [hact]; simp)
      let f2 := pauliSlotCode q0.val (e.1 q0) (e.2 q0)
      have hf2b := pauliSlotCode_bounds q0 (e.1 q0) (e.2 q0)
      have hu := packTriple_unpack 0 0 f2 (by omega) (by omega)
      refine ⟨packTriple 0 0 f2, ?_, ?_⟩
      · unfold ValidTriple; rw [hu.1, hu.2.1, hu.2.2]
        exact ⟨hf2b.1, hf2b.2, Or.inl rfl, Or.inl rfl⟩
      · unfold decodeTriple; rw [hu.1, hu.2.1, hu.2.2]
        apply Prod.ext <;> funext q
        · have hd := (decodeSingle_pauliSlotCode q0 (e.1 q0) (e.2 q0) hq0_act q).1
          dsimp [pauliMul, decodeSingle, pauliId] at hd ⊢
          rw [hd]
          by_cases hq : q = q0
          · subst hq; simp
          · have hnot : (e.1 q || e.2 q) = false := by
              cases hv : (e.1 q || e.2 q)
              · rfl
              · have hm := (activeList_mem e q).mpr hv; rw [hact] at hm; simp [hq] at hm
            cases h1q : e.1 q
            · simp [hq]
            · rw [h1q] at hnot; simp at hnot
        · have hd := (decodeSingle_pauliSlotCode q0 (e.1 q0) (e.2 q0) hq0_act q).2
          dsimp [pauliMul, decodeSingle, pauliId] at hd ⊢
          rw [hd]
          by_cases hq : q = q0
          · subst hq; simp
          · have hnot : (e.1 q || e.2 q) = false := by
              cases hv : (e.1 q || e.2 q)
              · rfl
              · have hm := (activeList_mem e q).mpr hv; rw [hact] at hm; simp [hq] at hm
            cases h2q : e.2 q
            · simp [hq]
            · rw [h2q] at hnot; simp at hnot
    | cons q1 rest1 =>
      cases rest1 with
      | nil =>
        rw [hact] at hsort
        have hlt01 : q0.val < q1.val := (List.pairwise_cons.mp hsort).1 q1 (by simp)
        have hq0_act : (e.1 q0 || e.2 q0) = true := (activeList_mem e q0).mp (by rw [hact]; simp)
        have hq1_act : (e.1 q1 || e.2 q1) = true := (activeList_mem e q1).mp (by rw [hact]; simp)
        let f1 := pauliSlotCode q0.val (e.1 q0) (e.2 q0)
        let f2 := pauliSlotCode q1.val (e.1 q1) (e.2 q1)
        have hf1b := pauliSlotCode_bounds q0 (e.1 q0) (e.2 q0)
        have hf2b := pauliSlotCode_bounds q1 (e.1 q1) (e.2 q1)
        have hu := packTriple_unpack 0 f1 f2 (by omega) (by omega)
        refine ⟨packTriple 0 f1 f2, ?_, ?_⟩
        · unfold ValidTriple; rw [hu.1, hu.2.1, hu.2.2]
          refine ⟨hf2b.1, hf2b.2, Or.inr ?_, Or.inl rfl⟩
          rw [slotQubit_pauliSlotCode, slotQubit_pauliSlotCode]; omega
        · unfold decodeTriple; rw [hu.1, hu.2.1, hu.2.2]
          apply Prod.ext <;> funext q
          · have hd1 := (decodeSingle_pauliSlotCode q0 (e.1 q0) (e.2 q0) hq0_act q).1
            have hd2 := (decodeSingle_pauliSlotCode q1 (e.1 q1) (e.2 q1) hq1_act q).1
            dsimp [pauliMul, decodeSingle, pauliId] at hd1 hd2 ⊢
            rw [hd1, hd2]
            by_cases hq0 : q = q0
            · subst hq0
              have hne : q ≠ q1 := fun h => Nat.ne_of_lt hlt01 (congrArg Fin.val h)
              simp [hne]
            · by_cases hq1 : q = q1
              · subst hq1; simp [hq0]
              · have hnot : (e.1 q || e.2 q) = false := by
                  cases hv : (e.1 q || e.2 q)
                  · rfl
                  · have hm := (activeList_mem e q).mpr hv; rw [hact] at hm; simp [hq0, hq1] at hm
                cases h1q : e.1 q
                · simp [hq0, hq1]
                · rw [h1q] at hnot; simp at hnot
          · have hd1 := (decodeSingle_pauliSlotCode q0 (e.1 q0) (e.2 q0) hq0_act q).2
            have hd2 := (decodeSingle_pauliSlotCode q1 (e.1 q1) (e.2 q1) hq1_act q).2
            dsimp [pauliMul, decodeSingle, pauliId] at hd1 hd2 ⊢
            rw [hd1, hd2]
            by_cases hq0 : q = q0
            · subst hq0
              have hne : q ≠ q1 := fun h => Nat.ne_of_lt hlt01 (congrArg Fin.val h)
              simp [hne]
            · by_cases hq1 : q = q1
              · subst hq1; simp [hq0]
              · have hnot : (e.1 q || e.2 q) = false := by
                  cases hv : (e.1 q || e.2 q)
                  · rfl
                  · have hm := (activeList_mem e q).mpr hv; rw [hact] at hm; simp [hq0, hq1] at hm
                cases h2q : e.2 q
                · simp [hq0, hq1]
                · rw [h2q] at hnot; simp at hnot
      | cons q2 rest2 =>
        cases rest2 with
        | nil =>
          rw [hact] at hsort
          have hlt01 : q0.val < q1.val := (List.pairwise_cons.mp hsort).1 q1 (by simp)
          have hlt02 : q0.val < q2.val := (List.pairwise_cons.mp hsort).1 q2 (by simp)
          have hlt12 : q1.val < q2.val := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 q2 (by simp)
          have hq0_act : (e.1 q0 || e.2 q0) = true := (activeList_mem e q0).mp (by rw [hact]; simp)
          have hq1_act : (e.1 q1 || e.2 q1) = true := (activeList_mem e q1).mp (by rw [hact]; simp)
          have hq2_act : (e.1 q2 || e.2 q2) = true := (activeList_mem e q2).mp (by rw [hact]; simp)
          let f0 := pauliSlotCode q0.val (e.1 q0) (e.2 q0)
          let f1 := pauliSlotCode q1.val (e.1 q1) (e.2 q1)
          let f2 := pauliSlotCode q2.val (e.1 q2) (e.2 q2)
          have hf0b := pauliSlotCode_bounds q0 (e.1 q0) (e.2 q0)
          have hf1b := pauliSlotCode_bounds q1 (e.1 q1) (e.2 q1)
          have hf2b := pauliSlotCode_bounds q2 (e.1 q2) (e.2 q2)
          have hu := packTriple_unpack f0 f1 f2 (by omega) (by omega)
          refine ⟨packTriple f0 f1 f2, ?_, ?_⟩
          · unfold ValidTriple; rw [hu.1, hu.2.1, hu.2.2]
            refine ⟨hf2b.1, hf2b.2, Or.inr ?_, Or.inr ⟨hf1b.1, ?_⟩⟩
            · rw [slotQubit_pauliSlotCode, slotQubit_pauliSlotCode]; omega
            · rw [slotQubit_pauliSlotCode, slotQubit_pauliSlotCode]; omega
          · unfold decodeTriple; rw [hu.1, hu.2.1, hu.2.2]
            apply Prod.ext <;> funext q
            · have hd0 := (decodeSingle_pauliSlotCode q0 (e.1 q0) (e.2 q0) hq0_act q).1
              have hd1 := (decodeSingle_pauliSlotCode q1 (e.1 q1) (e.2 q1) hq1_act q).1
              have hd2 := (decodeSingle_pauliSlotCode q2 (e.1 q2) (e.2 q2) hq2_act q).1
              dsimp [pauliMul]; rw [hd0, hd1, hd2]
              by_cases hq0 : q = q0
              · subst hq0
                have hne1 : q ≠ q1 := fun h => Nat.ne_of_lt hlt01 (congrArg Fin.val h)
                have hne2 : q ≠ q2 := fun h => Nat.ne_of_lt hlt02 (congrArg Fin.val h)
                simp [hne1, hne2]
              · by_cases hq1 : q = q1
                · subst hq1
                  have hne2 : q ≠ q2 := fun h => Nat.ne_of_lt hlt12 (congrArg Fin.val h)
                  simp [hq0, hne2]
                · by_cases hq2 : q = q2
                  · subst hq2; simp [hq0, hq1]
                  · have hnot : (e.1 q || e.2 q) = false := by
                      cases hv : (e.1 q || e.2 q)
                      · rfl
                      · have hm := (activeList_mem e q).mpr hv; rw [hact] at hm; simp [hq0, hq1, hq2] at hm
                    cases h1q : e.1 q
                    · simp [hq0, hq1, hq2]
                    · rw [h1q] at hnot; simp at hnot
            · have hd0 := (decodeSingle_pauliSlotCode q0 (e.1 q0) (e.2 q0) hq0_act q).2
              have hd1 := (decodeSingle_pauliSlotCode q1 (e.1 q1) (e.2 q1) hq1_act q).2
              have hd2 := (decodeSingle_pauliSlotCode q2 (e.1 q2) (e.2 q2) hq2_act q).2
              dsimp [pauliMul]; rw [hd0, hd1, hd2]
              by_cases hq0 : q = q0
              · subst hq0
                have hne1 : q ≠ q1 := fun h => Nat.ne_of_lt hlt01 (congrArg Fin.val h)
                have hne2 : q ≠ q2 := fun h => Nat.ne_of_lt hlt02 (congrArg Fin.val h)
                simp [hne1, hne2]
              · by_cases hq1 : q = q1
                · subst hq1
                  have hne2 : q ≠ q2 := fun h => Nat.ne_of_lt hlt12 (congrArg Fin.val h)
                  simp [hq0, hne2]
                · by_cases hq2 : q = q2
                  · subst hq2; simp [hq0, hq1]
                  · have hnot : (e.1 q || e.2 q) = false := by
                      cases hv : (e.1 q || e.2 q)
                      · rfl
                      · have hm := (activeList_mem e q).mpr hv; rw [hact] at hm; simp [hq0, hq1, hq2] at hm
                    cases h2q : e.2 q
                    · simp [hq0, hq1, hq2]
                    · rw [h2q] at hnot; simp at hnot
        | cons q3 rest3 =>
          rw [hact] at hlen; simp at hlen; omega

theorem pauli_eq_id_of_weight_zero {n : Nat} (e : Pauli n) (hw : pauliWeight e = 0) :
    e = pauliId n := by
  apply Prod.ext <;> funext q
  · dsimp [pauliId]
    cases h1 : e.1 q
    · rfl
    · have hm := (activeList_mem e q).mpr (by simp [h1])
      have hl := activeList_length e
      rw [hw] at hl
      cases hact : activeList e
      · rw [hact] at hm; cases hm
      · rw [hact] at hl; simp at hl
  · dsimp [pauliId]
    cases h2 : e.2 q
    · rfl
    · have hm := (activeList_mem e q).mpr (by simp [h2])
      have hl := activeList_length e
      rw [hw] at hl
      cases hact : activeList e
      · rw [hact] at hm; cases hm
      · rw [hact] at hl; simp at hl

/-! ### List Pigeonhole Lemma (Zero Mathlib) -/

theorem length_erase_of_mem {α : Type} [DecidableEq α] :
    ∀ (l : List α) (a : α), a ∈ l → (l.erase a).length + 1 = l.length
  | [], _, h => by cases h
  | b :: tl, a, h => by
    by_cases hab : b = a
    · subst hab; simp [List.erase_cons_head]
    · have hba : (b == a) = false := beq_false_of_ne hab
      have hmem : a ∈ tl := by
        rcases List.mem_cons.mp h with rfl | htl
        · exact absurd rfl hab
        · exact htl
      simp only [List.erase_cons, hba, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have ih := length_erase_of_mem tl a hmem
      omega

theorem mem_erase_of_ne {α : Type} [DecidableEq α] :
    ∀ (l : List α) (a x : α), x ∈ l → x ≠ a → x ∈ l.erase a
  | [], _, _, h, _ => by cases h
  | b :: tl, a, x, h, hne => by
    by_cases hab : b = a
    · subst hab
      rw [List.erase_cons_head]
      rcases List.mem_cons.mp h with rfl | htl
      · exact absurd rfl hne
      · exact htl
    · have hba : (b == a) = false := beq_false_of_ne hab
      simp only [List.erase_cons, hba, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp h with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (mem_erase_of_ne tl a x htl hne)

theorem mem_of_nodup_subset_len {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → ys.length ≤ xs.length →
      ∀ y ∈ ys, y ∈ xs
  | [], ys, _, _, hlen, y, hy => by
    cases ys with
    | nil => cases hy
    | cons _ _ => simp at hlen
  | a :: tl, ys, hnd, hsub, hlen, y, hy => by
    have ⟨hnotmem, hnd_tl⟩ := List.nodup_cons.mp hnd
    have ha_ys : a ∈ ys := hsub a List.mem_cons_self
    by_cases hya : y = a
    · rw [hya]; exact List.mem_cons_self
    · have hy_er : y ∈ ys.erase a := mem_erase_of_ne ys a y hy hya
      have hsub_tl : ∀ x ∈ tl, x ∈ ys.erase a := by
        intro x hx
        have hxa : x ≠ a := fun h => hnotmem (h ▸ hx)
        exact mem_erase_of_ne ys a x (hsub x (List.mem_cons_of_mem a hx)) hxa
      have hlen_er : (ys.erase a).length ≤ tl.length := by
        have heq := length_erase_of_mem ys a ha_ys
        simp only [List.length_cons] at hlen
        omega
      exact List.mem_cons_of_mem a (mem_of_nodup_subset_len tl (ys.erase a) hnd_tl hsub_tl hlen_er y hy_er)

/-! ### Branchless GMP-Primitive Sorted-Syndrome `BTree` Verifier & Soundness -/

inductive BTree where
  | L1  : Nat → BTree
  | L16 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → BTree
  | N   : BTree → BTree → BTree

def BTree.toList : BTree → List Nat
  | .L1 pk => [pk]
  | .L16 w0 w1 w2 w3 w4 w5 w6 w7 =>
    [Nat.land w0 0x7ffffff, Nat.shiftRight w0 27,
     Nat.land w1 0x7ffffff, Nat.shiftRight w1 27,
     Nat.land w2 0x7ffffff, Nat.shiftRight w2 27,
     Nat.land w3 0x7ffffff, Nat.shiftRight w3 27,
     Nat.land w4 0x7ffffff, Nat.shiftRight w4 27,
     Nat.land w5 0x7ffffff, Nat.shiftRight w5 27,
     Nat.land w6 0x7ffffff, Nat.shiftRight w6 27,
     Nat.land w7 0x7ffffff, Nat.shiftRight w7 27]
  | .N l r => l.toList ++ r.toList

def BTree.size : BTree → Nat
  | .L1 _ => 1
  | .L16 _ _ _ _ _ _ _ _ => 16
  | .N l r => l.size + r.size

theorem BTree.size_eq_length : ∀ t : BTree, t.size = t.toList.length
  | .L1 _ => rfl
  | .L16 _ _ _ _ _ _ _ _ => rfl
  | .N l r => by simp [BTree.size, BTree.toList, BTree.size_eq_length l, BTree.size_eq_length r]

def getSyn (r mask synTbl f : Nat) : Nat :=
  Nat.land (Nat.shiftRight synTbl (Nat.mul f r)) mask

def checkOne (n r mask synTbl pk prev : Nat) : Nat :=
  let f0 := Nat.land pk 511
  let f1 := Nat.land (Nat.shiftRight pk 9) 511
  let f2 := Nat.shiftRight pk 18
  let s := Nat.xor (Nat.xor (getSyn r mask synTbl f0) (getSyn r mask synTbl f1)) (getSyn r mask synTbl f2)
  let q0 := Nat.div (Nat.add f0 2) 3
  let q1 := Nat.div (Nat.add f1 2) 3
  let q2 := Nat.div (Nat.add f2 2) 3
  let bad :=
    Nat.lor (Nat.sub prev s)
      (Nat.lor (Nat.sub 1 f2)
        (Nat.lor (Nat.sub f2 (Nat.mul 3 n))
          (Nat.lor (Nat.mul f1 (Nat.sub (Nat.add q1 1) q2))
            (Nat.lor (Nat.mul f0 (Nat.sub 1 f1))
              (Nat.mul f0 (Nat.sub (Nat.add q0 1) q1))))))
  Nat.lor (Nat.add s 1) (Nat.shiftLeft bad (Nat.add r 1))

def checkTree (n r mask synTbl : Nat) : BTree → Nat → Nat
  | .L1 pk, prev => checkOne n r mask synTbl pk prev
  | .L16 w0 w1 w2 w3 w4 w5 w6 w7, prev =>
    let p := checkOne n r mask synTbl (Nat.land w0 0x7ffffff) prev
    let p := checkOne n r mask synTbl (Nat.shiftRight w0 27) p
    let p := checkOne n r mask synTbl (Nat.land w1 0x7ffffff) p
    let p := checkOne n r mask synTbl (Nat.shiftRight w1 27) p
    let p := checkOne n r mask synTbl (Nat.land w2 0x7ffffff) p
    let p := checkOne n r mask synTbl (Nat.shiftRight w2 27) p
    let p := checkOne n r mask synTbl (Nat.land w3 0x7ffffff) p
    let p := checkOne n r mask synTbl (Nat.shiftRight w3 27) p
    let p := checkOne n r mask synTbl (Nat.land w4 0x7ffffff) p
    let p := checkOne n r mask synTbl (Nat.shiftRight w4 27) p
    let p := checkOne n r mask synTbl (Nat.land w5 0x7ffffff) p
    let p := checkOne n r mask synTbl (Nat.shiftRight w5 27) p
    let p := checkOne n r mask synTbl (Nat.land w6 0x7ffffff) p
    let p := checkOne n r mask synTbl (Nat.shiftRight w6 27) p
    let p := checkOne n r mask synTbl (Nat.land w7 0x7ffffff) p
    checkOne n r mask synTbl (Nat.shiftRight w7 27) p
  | .N tl tr, prev => checkTree n r mask synTbl tr (checkTree n r mask synTbl tl prev)

def checkSynTbl {n r : Nat} (G : Fin r → Pauli n) (synTbl : Nat) : Bool :=
  let mask := (1 <<< r) - 1
  allFin (3 * n + 1) (fun f => getSyn r mask synTbl f.val == syndrome G (decodeSingle n f.val))

/-- O(1)-per-qubit fast single-Pauli symplectic inner product (avoids O(n) fold over zero coordinates). -/
def sympIPSingle {n : Nat} (g : Pauli n) (f : Nat) : Bool :=
  if f = 0 then false
  else
    let q0 := (f - 1) / 3
    let p0 := (f - 1) % 3
    if hq : q0 < n then
      let gx := g.1 ⟨q0, hq⟩
      let gz := g.2 ⟨q0, hq⟩
      if p0 = 0 then gz else if p0 = 1 then gx else xor gx gz
    else false

theorem xorFold_single_eq (m : Nat) (q0 : Fin m) (f : Fin m → Bool)
    (hzero : ∀ q : Fin m, q ≠ q0 → f q = false) : xorFold m f = f q0 := by
  have h : xorFold m f = xorFold m (fun i => f i && decide (i = q0)) := by
    apply xorFold_congr; intro i
    by_cases hi : i = q0
    · subst hi; simp
    · simp [hi, hzero i hi]
  rw [h, xorFold_delta]

theorem sympIP_decodeSingle {n : Nat} (g : Pauli n) (f : Nat) (hf : f ≤ 3 * n) :
    sympIP g (decodeSingle n f) = sympIPSingle g f := by
  unfold sympIPSingle
  by_cases h0 : f = 0
  · subst h0; simp [decodeSingle, sympIP_pauliId]
  · simp only [h0, ↓reduceIte]
    have hq : (f - 1) / 3 < n := by omega
    simp only [hq, ↓reduceDIte]
    unfold sympIP decodeSingle
    simp only [h0, ↓reduceIte]
    rw [xorFold_single_eq n ⟨(f - 1) / 3, hq⟩]
    · dsimp only
      have hmod : (f - 1) % 3 = 0 ∨ (f - 1) % 3 = 1 ∨ (f - 1) % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · simp [hm]
      · simp [hm]
      · simp [hm]
    · intro q hne
      have hqv : q.val ≠ (f - 1) / 3 := fun hv => hne (Fin.ext hv)
      simp [hqv]

def syndromeSingleRec {n r : Nat} (G : Fin r → Pauli n) (f : Nat) : (m : Nat) → m ≤ r → Nat
  | 0, _ => 0
  | m + 1, hm =>
    let prev := syndromeSingleRec G f m (Nat.le_of_succ_le hm)
    if sympIPSingle (G ⟨m, hm⟩) f then prev + (1 <<< m) else prev

def syndromeSingle {n r : Nat} (G : Fin r → Pauli n) (f : Nat) : Nat :=
  syndromeSingleRec G f r (Nat.le_refl r)

theorem syndromeSingleRec_eq {n r : Nat} (G : Fin r → Pauli n) (f : Nat) (hf : f ≤ 3 * n) :
    ∀ (m : Nat) (hm : m ≤ r), syndromeSingleRec G f m hm = syndromeRec G (decodeSingle n f) m hm
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [syndromeSingleRec, syndromeRec]
    rw [syndromeSingleRec_eq G f hf m (Nat.le_of_succ_le hm), sympIP_decodeSingle (G ⟨m, hm⟩) f hf]

def checkSynTblFast {n r : Nat} (G : Fin r → Pauli n) (synTbl : Nat) : Bool :=
  let mask := (1 <<< r) - 1
  allFin (3 * n + 1) (fun f => getSyn r mask synTbl f.val == syndromeSingle G f.val)

theorem checkSynTbl_of_fast {n r : Nat} (G : Fin r → Pauli n) (synTbl : Nat)
    (h : checkSynTblFast G synTbl = true) : checkSynTbl G synTbl = true := by
  unfold checkSynTblFast at h
  unfold checkSynTbl
  rw [allFin_true_iff] at h ⊢
  intro f
  have hf := h f
  have hle : f.val ≤ 3 * n := Nat.le_of_lt_succ f.isLt
  have heq : syndromeSingle G f.val = syndrome G (decodeSingle n f.val) :=
    syndromeSingleRec_eq G f.val hle r (Nat.le_refl r)
  rw [← heq]
  exact hf

theorem getSyn_eq_syndrome {n r : Nat} (G : Fin r → Pauli n) (synTbl : Nat)
    (htbl : checkSynTbl G synTbl = true) (f : Nat) (hf : f ≤ 3 * n) :
    getSyn r ((1 <<< r) - 1) synTbl f = syndrome G (decodeSingle n f) := by
  unfold checkSynTbl at htbl
  rw [allFin_true_iff] at htbl
  exact beq_iff_eq.mp (htbl ⟨f, Nat.lt_succ_of_le hf⟩)

theorem lor_lt_two_pow_shift {a b k : Nat} (h : Nat.lor a (Nat.shiftLeft b k) < 2 ^ k) :
    b = 0 ∧ a < 2 ^ k := by
  have hge_a : a ≤ Nat.lor a (Nat.shiftLeft b k) := left_le_lor _ _
  have hge_b : Nat.shiftLeft b k ≤ Nat.lor a (Nat.shiftLeft b k) := right_le_lor _ _
  have ha : a < 2 ^ k := Nat.lt_of_le_of_lt hge_a h
  have hb_sh : b * 2 ^ k < 2 ^ k := by
    rw [← shiftLeft_nat_eq]
    exact Nat.lt_of_le_of_lt hge_b h
  have hb : b = 0 := by
    cases b with
    | zero => rfl
    | succ b' =>
      have : (b' + 1) * 2 ^ k ≥ 1 * 2 ^ k := Nat.mul_le_mul_right _ (Nat.succ_pos _)
      rw [Nat.one_mul] at this
      omega
  exact ⟨hb, ha⟩

theorem lor_eq_zero_iff {a b : Nat} : Nat.lor a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha : a ≤ Nat.lor a b := left_le_lor _ _
    have hb : b ≤ Nat.lor a b := right_le_lor _ _
    omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem checkOne_sound {n r : Nat} (G : Fin r → Pauli n) (synTbl : Nat)
    (htbl : checkSynTbl G synTbl = true) (pk prev : Nat)
    (hout : checkOne n r ((1 <<< r) - 1) synTbl pk prev < 2 ^ (r + 1)) :
    let s := syndrome G (decodeTriple n pk)
    ValidTriple n pk ∧ prev ≤ s ∧
    checkOne n r ((1 <<< r) - 1) synTbl pk prev = s + 1 ∧
    prev < 2 ^ (r + 1) := by
  unfold checkOne at hout ⊢
  dsimp only at hout ⊢
  have hr1 : Nat.add r 1 = r + 1 := rfl
  rw [hr1] at hout ⊢
  obtain ⟨hbad0, _⟩ := lor_lt_two_pow_shift hout
  have hbad0_copy := hbad0
  simp only [lor_eq_zero_iff] at hbad0
  obtain ⟨hprev_s, hf2_1, hf2_3n, hf1_q, hf0_f1, hf0_q⟩ := hbad0
  have hf2_ge1 : 1 ≤ Nat.shiftRight pk 18 := by
    change 1 - Nat.shiftRight pk 18 = 0 at hf2_1; omega
  have hf2_le3n : Nat.shiftRight pk 18 ≤ 3 * n := by
    change Nat.shiftRight pk 18 - 3 * n = 0 at hf2_3n; omega
  have hf1_valid : Nat.land (Nat.shiftRight pk 9) 511 = 0 ∨
      slotQubit (Nat.land (Nat.shiftRight pk 9) 511) < slotQubit (Nat.shiftRight pk 18) := by
    change Nat.land (Nat.shiftRight pk 9) 511 * (slotQubit (Nat.land (Nat.shiftRight pk 9) 511) + 1 - slotQubit (Nat.shiftRight pk 18)) = 0 at hf1_q
    rcases Nat.mul_eq_zero.mp hf1_q with h0 | hsub
    · exact Or.inl h0
    · exact Or.inr (by omega)
  have hf0_valid : Nat.land pk 511 = 0 ∨
      (1 ≤ Nat.land (Nat.shiftRight pk 9) 511 ∧
       slotQubit (Nat.land pk 511) < slotQubit (Nat.land (Nat.shiftRight pk 9) 511)) := by
    change Nat.land pk 511 * (1 - Nat.land (Nat.shiftRight pk 9) 511) = 0 at hf0_f1
    change Nat.land pk 511 * (slotQubit (Nat.land pk 511) + 1 - slotQubit (Nat.land (Nat.shiftRight pk 9) 511)) = 0 at hf0_q
    rcases Nat.mul_eq_zero.mp hf0_f1 with h0 | hsub1
    · exact Or.inl h0
    · rcases Nat.mul_eq_zero.mp hf0_q with h0' | hsub2
      · exact Or.inl h0'
      · exact Or.inr ⟨by omega, by omega⟩
  have hv : ValidTriple n pk := ⟨hf2_ge1, hf2_le3n, hf1_valid, hf0_valid⟩
  have hf1_le3n : Nat.land (Nat.shiftRight pk 9) 511 ≤ 3 * n := by
    rcases hf1_valid with h0 | hlt
    · omega
    · unfold slotQubit at hlt; omega
  have hf0_le3n : Nat.land pk 511 ≤ 3 * n := by
    rcases hf0_valid with h0 | ⟨_, hlt⟩
    · omega
    · unfold slotQubit at hlt; omega
  have hs0 := getSyn_eq_syndrome G synTbl htbl (Nat.land pk 511) hf0_le3n
  have hs1 := getSyn_eq_syndrome G synTbl htbl (Nat.land (Nat.shiftRight pk 9) 511) hf1_le3n
  have hs2 := getSyn_eq_syndrome G synTbl htbl (Nat.shiftRight pk 18) hf2_le3n
  have hsyn_eq :
      Nat.xor (Nat.xor (getSyn r ((1 <<< r) - 1) synTbl (Nat.land pk 511))
                       (getSyn r ((1 <<< r) - 1) synTbl (Nat.land (Nat.shiftRight pk 9) 511)))
              (getSyn r ((1 <<< r) - 1) synTbl (Nat.shiftRight pk 18)) =
      syndrome G (decodeTriple n pk) := by
    rw [hs0, hs1, hs2]
    unfold decodeTriple
    rw [syndrome_pauliMul, syndrome_pauliMul]
  have hprev_le : prev ≤ syndrome G (decodeTriple n pk) := by
    rw [hsyn_eq] at hprev_s
    change prev - syndrome G (decodeTriple n pk) = 0 at hprev_s
    omega
  have hslt : syndrome G (decodeTriple n pk) < 2 ^ r := syndrome_lt G _
  have hpow : 2 ^ r < 2 ^ (r + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos r; omega
  refine ⟨hv, hprev_le, ?_, by omega⟩
  rw [hbad0_copy, hsyn_eq]
  have hsh0 : Nat.shiftLeft 0 (r + 1) = 0 := by rw [shiftLeft_nat_eq, Nat.zero_mul]
  rw [hsh0, lor_zero_nat]

def ValidSorted {n r : Nat} (G : Fin r → Pauli n) (l : List Nat) (prev out : Nat) : Prop :=
  (∀ pk ∈ l, ValidTriple n pk) ∧
  (∀ pk ∈ l, prev ≤ syndrome G (decodeTriple n pk) ∧ syndrome G (decodeTriple n pk) < out) ∧
  List.Pairwise (fun a b => syndrome G (decodeTriple n a) < syndrome G (decodeTriple n b)) l

theorem validSorted_step {n r : Nat} (G : Fin r → Pauli n) (synTbl : Nat)
    (htbl : checkSynTbl G synTbl = true) (pk prev : Nat)
    (hout : checkOne n r ((1 <<< r) - 1) synTbl pk prev < 2 ^ (r + 1)) :
    ValidSorted G [pk] prev (checkOne n r ((1 <<< r) - 1) synTbl pk prev) ∧
    prev < checkOne n r ((1 <<< r) - 1) synTbl pk prev ∧
    prev < 2 ^ (r + 1) := by
  obtain ⟨hv, hle, heq, hprev_lt⟩ := checkOne_sound G synTbl htbl pk prev hout
  refine ⟨⟨?_, ?_, List.pairwise_singleton _ _⟩, by omega, hprev_lt⟩
  · intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hv
  · intro x hx; rw [List.mem_singleton] at hx; subst hx; rw [heq]; exact ⟨hle, Nat.lt_succ_self _⟩

theorem validSorted_append {n r : Nat} (G : Fin r → Pauli n) {l1 l2 : List Nat} {p0 p1 p2 : Nat}
    (h1 : ValidSorted G l1 p0 p1) (h2 : ValidSorted G l2 p1 p2)
    (h01 : p0 ≤ p1) (h12 : p1 ≤ p2) :
    ValidSorted G (l1 ++ l2) p0 p2 := by
  obtain ⟨hv1, hb1, hp1⟩ := h1
  obtain ⟨hv2, hb2, hp2⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; rcases List.mem_append.mp hx with h | h; exact hv1 x h; exact hv2 x h
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · have ⟨ha, hb⟩ := hb1 x h; exact ⟨ha, Nat.lt_of_lt_of_le hb h12⟩
    · have ⟨ha, hb⟩ := hb2 x h; exact ⟨Nat.le_trans h01 ha, hb⟩
  · rw [List.pairwise_append]
    refine ⟨hp1, hp2, ?_⟩
    intro a ha b hb
    exact Nat.lt_of_lt_of_le (hb1 a ha).2 (hb2 b hb).1

theorem validSorted_cons {n r : Nat} (G : Fin r → Pauli n) {pk : Nat} {tl : List Nat} {p0 p1 p2 : Nat}
    (h1 : ValidSorted G [pk] p0 p1) (h2 : ValidSorted G tl p1 p2) (h01 : p0 ≤ p1) (h12 : p1 ≤ p2) :
    ValidSorted G (pk :: tl) p0 p2 := by
  have happ := validSorted_append G h1 h2 h01 h12
  simpa using happ

theorem checkTree_sound {n r : Nat} (G : Fin r → Pauli n) (synTbl : Nat)
    (htbl : checkSynTbl G synTbl = true) :
    ∀ (t : BTree) (prev : Nat),
      checkTree n r ((1 <<< r) - 1) synTbl t prev < 2 ^ (r + 1) →
      ValidSorted G t.toList prev (checkTree n r ((1 <<< r) - 1) synTbl t prev) ∧
      prev < checkTree n r ((1 <<< r) - 1) synTbl t prev ∧
      prev < 2 ^ (r + 1)
  | .L1 pk, prev, hout => by
    simp only [checkTree, BTree.toList] at hout ⊢
    exact validSorted_step G synTbl htbl pk prev hout
  | .L16 w0 w1 w2 w3 w4 w5 w6 w7, prev, hout => by
    simp only [checkTree, BTree.toList] at hout ⊢
    let f := checkOne n r ((1 <<< r) - 1) synTbl
    let x0 := Nat.land w0 0x7ffffff; let x1 := Nat.shiftRight w0 27
    let x2 := Nat.land w1 0x7ffffff; let x3 := Nat.shiftRight w1 27
    let x4 := Nat.land w2 0x7ffffff; let x5 := Nat.shiftRight w2 27
    let x6 := Nat.land w3 0x7ffffff; let x7 := Nat.shiftRight w3 27
    let x8 := Nat.land w4 0x7ffffff; let x9 := Nat.shiftRight w4 27
    let x10 := Nat.land w5 0x7ffffff; let x11 := Nat.shiftRight w5 27
    let x12 := Nat.land w6 0x7ffffff; let x13 := Nat.shiftRight w6 27
    let x14 := Nat.land w7 0x7ffffff; let x15 := Nat.shiftRight w7 27
    let p1 := f x0 prev; let p2 := f x1 p1; let p3 := f x2 p2; let p4 := f x3 p3
    let p5 := f x4 p4; let p6 := f x5 p5; let p7 := f x6 p6; let p8 := f x7 p7
    let p9 := f x8 p8; let p10 := f x9 p9; let p11 := f x10 p10; let p12 := f x11 p11
    let p13 := f x12 p12; let p14 := f x13 p13; let p15 := f x14 p14
    obtain ⟨s15, m15, h15⟩ := validSorted_step G synTbl htbl x15 p15 hout
    obtain ⟨s14, m14, h14⟩ := validSorted_step G synTbl htbl x14 p14 h15
    obtain ⟨s13, m13, h13⟩ := validSorted_step G synTbl htbl x13 p13 h14
    obtain ⟨s12, m12, h12⟩ := validSorted_step G synTbl htbl x12 p12 h13
    obtain ⟨s11, m11, h11⟩ := validSorted_step G synTbl htbl x11 p11 h12
    obtain ⟨s10, m10, h10⟩ := validSorted_step G synTbl htbl x10 p10 h11
    obtain ⟨s9,  m9,  h9⟩  := validSorted_step G synTbl htbl x9  p9  h10
    obtain ⟨s8,  m8,  h8⟩  := validSorted_step G synTbl htbl x8  p8  h9
    obtain ⟨s7,  m7,  h7⟩  := validSorted_step G synTbl htbl x7  p7  h8
    obtain ⟨s6,  m6,  h6⟩  := validSorted_step G synTbl htbl x6  p6  h7
    obtain ⟨s5,  m5,  h5⟩  := validSorted_step G synTbl htbl x5  p5  h6
    obtain ⟨s4,  m4,  h4⟩  := validSorted_step G synTbl htbl x4  p4  h5
    obtain ⟨s3,  m3,  h3⟩  := validSorted_step G synTbl htbl x3  p3  h4
    obtain ⟨s2,  m2,  h2⟩  := validSorted_step G synTbl htbl x2  p2  h3
    obtain ⟨s1,  m1,  h1⟩  := validSorted_step G synTbl htbl x1  p1  h2
    obtain ⟨s0,  m0,  h0⟩  := validSorted_step G synTbl htbl x0  prev h1
    have t14 := Nat.lt_trans m14 m15
    have t13 := Nat.lt_trans m13 t14
    have t12 := Nat.lt_trans m12 t13
    have t11 := Nat.lt_trans m11 t12
    have t10 := Nat.lt_trans m10 t11
    have t9  := Nat.lt_trans m9  t10
    have t8  := Nat.lt_trans m8  t9
    have t7  := Nat.lt_trans m7  t8
    have t6  := Nat.lt_trans m6  t7
    have t5  := Nat.lt_trans m5  t6
    have t4  := Nat.lt_trans m4  t5
    have t3  := Nat.lt_trans m3  t4
    have t2  := Nat.lt_trans m2  t3
    have t1  := Nat.lt_trans m1  t2
    have t0  := Nat.lt_trans m0  t1
    have v14 := validSorted_cons G s14 s15 (Nat.le_of_lt m14) (Nat.le_of_lt m15)
    have v13 := validSorted_cons G s13 v14 (Nat.le_of_lt m13) (Nat.le_of_lt t14)
    have v12 := validSorted_cons G s12 v13 (Nat.le_of_lt m12) (Nat.le_of_lt t13)
    have v11 := validSorted_cons G s11 v12 (Nat.le_of_lt m11) (Nat.le_of_lt t12)
    have v10 := validSorted_cons G s10 v11 (Nat.le_of_lt m10) (Nat.le_of_lt t11)
    have v9  := validSorted_cons G s9  v10 (Nat.le_of_lt m9)  (Nat.le_of_lt t10)
    have v8  := validSorted_cons G s8  v9  (Nat.le_of_lt m8)  (Nat.le_of_lt t9)
    have v7  := validSorted_cons G s7  v8  (Nat.le_of_lt m7)  (Nat.le_of_lt t8)
    have v6  := validSorted_cons G s6  v7  (Nat.le_of_lt m6)  (Nat.le_of_lt t7)
    have v5  := validSorted_cons G s5  v6  (Nat.le_of_lt m5)  (Nat.le_of_lt t6)
    have v4  := validSorted_cons G s4  v5  (Nat.le_of_lt m4)  (Nat.le_of_lt t5)
    have v3  := validSorted_cons G s3  v4  (Nat.le_of_lt m3)  (Nat.le_of_lt t4)
    have v2  := validSorted_cons G s2  v3  (Nat.le_of_lt m2)  (Nat.le_of_lt t3)
    have v1  := validSorted_cons G s1  v2  (Nat.le_of_lt m1)  (Nat.le_of_lt t2)
    have v0  := validSorted_cons G s0  v1  (Nat.le_of_lt m0)  (Nat.le_of_lt t1)
    exact ⟨v0, t0, h0⟩
  | .N tl tr, prev, hout => by
    simp only [checkTree, BTree.toList] at hout ⊢
    obtain ⟨hvr, hlt_r, hmid_lt⟩ := checkTree_sound G synTbl htbl tr (checkTree n r ((1 <<< r) - 1) synTbl tl prev) hout
    obtain ⟨hvl, hlt_l, hprev_lt⟩ := checkTree_sound G synTbl htbl tl prev hmid_lt
    exact ⟨validSorted_append G hvl hvr (Nat.le_of_lt hlt_l) (Nat.le_of_lt hlt_r), Nat.lt_trans hlt_l hlt_r, hprev_lt⟩

theorem nodup_of_pairwise_syn_lt {n r : Nat} (G : Fin r → Pauli n) :
    ∀ {l : List Nat},
      List.Pairwise (fun a b => syndrome G (decodeTriple n a) < syndrome G (decodeTriple n b)) l →
      l.Nodup
  | [], _ => List.nodup_nil
  | a :: tl, h => by
    rw [List.pairwise_cons] at h
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_pairwise_syn_lt G h.2⟩
    intro hmem
    exact Nat.lt_irrefl _ (h.1 a hmem)

theorem eq_of_mem_pairwise_syn_lt {n r : Nat} (G : Fin r → Pauli n) :
    ∀ {l : List Nat},
      List.Pairwise (fun a b => syndrome G (decodeTriple n a) < syndrome G (decodeTriple n b)) l →
      ∀ a b, a ∈ l → b ∈ l → syndrome G (decodeTriple n a) = syndrome G (decodeTriple n b) → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: tl, h, a, b, ha, hb, heq => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hb with rfl | hbt
      · rfl
      · have hlt := h.1 b hbt; omega
    · rcases List.mem_cons.mp hb with rfl | hbt
      · have hlt := h.1 a hat; omega
      · exact eq_of_mem_pairwise_syn_lt G h.2 a b hat hbt heq

/-! ### MASTER ZERO-GAP THEOREM FOR PURE `[[n, n-r, 7]]` STABILIZER CODES -/

theorem pureDistanceAtLeast7_of_btree {n r : Nat} (hn : 3 * n < 512)
    (G : Fin r → Pauli n) (synTbl : Nat) (t : BTree)
    (htbl : checkSynTbl G synTbl = true)
    (hsize : t.size = countValid n)
    (hcheck : checkTree n r ((1 <<< r) - 1) synTbl t 1 < 2 ^ (r + 1)) :
    PureDistanceAtLeast7 G := by
  obtain ⟨⟨hvalid, hbounds, hpair⟩, _, _⟩ := checkTree_sound G synTbl htbl t 1 hcheck
  have hnd : t.toList.Nodup := nodup_of_pairwise_syn_lt G hpair
  have hsub : ∀ pk ∈ t.toList, pk ∈ allValidTriples n :=
    fun pk hpk => mem_allValidTriples_of_valid n pk hn (hvalid pk hpk)
  have hlen : (allValidTriples n).length ≤ t.toList.length := by
    rw [allValidTriples_length, ← BTree.size_eq_length, hsize]
    exact Nat.le_refl _
  have hcov : ∀ pk, ValidTriple n pk → pk ∈ t.toList :=
    fun pk hv => mem_of_nodup_subset_len t.toList (allValidTriples n) hnd hsub hlen pk
      (mem_allValidTriples_of_valid n pk hn hv)
  apply pureDistanceAtLeast7_of_syndrome_inj G
  intro a b hwa hwb hsyn
  by_cases ha0 : pauliWeight a = 0
  · have ha_id := pauli_eq_id_of_weight_zero a ha0
    by_cases hb0 : pauliWeight b = 0
    · rw [ha_id, pauli_eq_id_of_weight_zero b hb0]
    · obtain ⟨pkb, hvb, hdb⟩ := exists_validTriple_of_weight_1_to_3 hn b (by omega) hwb
      have hmb := hcov pkb hvb
      have hge1 := (hbounds pkb hmb).1
      rw [hdb, ← hsyn, ha_id, syndrome_pauliId] at hge1
      omega
  · by_cases hb0 : pauliWeight b = 0
    · have hb_id := pauli_eq_id_of_weight_zero b hb0
      obtain ⟨pka, hva, hda⟩ := exists_validTriple_of_weight_1_to_3 hn a (by omega) hwa
      have hma := hcov pka hva
      have hge1 := (hbounds pka hma).1
      rw [hda, hsyn, hb_id, syndrome_pauliId] at hge1
      omega
    · obtain ⟨pka, hva, hda⟩ := exists_validTriple_of_weight_1_to_3 hn a (by omega) hwa
      obtain ⟨pkb, hvb, hdb⟩ := exists_validTriple_of_weight_1_to_3 hn b (by omega) hwb
      have hma := hcov pka hva
      have hmb := hcov pkb hvb
      have heq_pk := eq_of_mem_pairwise_syn_lt G hpair pka pkb hma hmb (by rw [hda, hdb]; exact hsyn)
      rw [← hda, ← hdb, heq_pk]

/-! ### Genuine Broken-Model Negative Controls (Gate 3 Audit Requirement) -/

/-- Negative control 1: Non-commuting 2-qubit generators `X_0, Z_0` are rejected by `checkAllCommute` AND violate `AllCommute`. -/
def brokenCommG : Fin 2 → Pauli 2
  | ⟨0, _⟩ => (fun q => decide (q.val = 0), fun _ => false)
  | ⟨1, _⟩ => (fun _ => false, fun q => decide (q.val = 0))

theorem neg_ctrl_comm : checkAllCommute brokenCommG = false ∧ ¬AllCommute brokenCommG := by
  refine ⟨rfl, ?_⟩
  intro h
  have h01 := h ⟨0, by omega⟩ ⟨1, by omega⟩
  revert h01; decide

/-- Negative control 2: Linearly dependent generators `[X_0, X_0]` violate `LinearIndependentZ2`. -/
def brokenRankG : Fin 2 → Pauli 2
  | ⟨0, _⟩ => (fun q => decide (q.val = 0), fun _ => false)
  | ⟨1, _⟩ => (fun q => decide (q.val = 0), fun _ => false)

theorem neg_ctrl_rank : ¬LinearIndependentZ2 brokenRankG := by
  intro h
  have h1 := h (fun _ => true) (by
    intro q
    match q with
    | ⟨0, _⟩ => exact ⟨rfl, rfl⟩
    | ⟨1, _⟩ => exact ⟨rfl, rfl⟩) ⟨0, by omega⟩
  cases h1

/-- Negative control 3: A `[[2, 1, 1]]` code with generator `Z_0` has weight-1 logical `Z_1` commuting with `Z_0`, violating `PureDistanceAtLeast7`. -/
def brokenDistG : Fin 1 → Pauli 2
  | ⟨0, _⟩ => (fun _ => false, fun q => decide (q.val = 0))

theorem neg_ctrl_dist : ¬PureDistanceAtLeast7 brokenDistG := by
  intro h
  let e : Pauli 2 := (fun _ => false, fun q => decide (q.val = 1))
  have h1 : 1 ≤ pauliWeight e := by decide
  have h6 : pauliWeight e ≤ 6 := by decide
  obtain ⟨i, hi⟩ := h e h1 h6
  have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
  rw [hi0] at hi
  revert hi; decide

end QECSoundness

#print axioms QECSoundness.allCommute_of_check
#print axioms QECSoundness.linearIndependentZ2_of_check
#print axioms QECSoundness.pureDistanceAtLeast7_of_btree
#print axioms QECSoundness.neg_ctrl_comm
#print axioms QECSoundness.neg_ctrl_rank
#print axioms QECSoundness.neg_ctrl_dist
