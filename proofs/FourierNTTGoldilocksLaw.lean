/-
  Exact Harmonic Analysis over Finite Abelian Groups:
  Omega Goldilocks-Prime Cooley–Tukey NTT, Universal Parseval–Plancherel,
  Cyclic & XOR Convolution, Boolean Walsh–Hadamard Bent Functions, and the
  Universal Donoho–Stark Discrete Uncertainty Principle

  Standalone Zero-Mathlib Lean 4 Formalization
  (0 sorry, 0 native_decide, 0 custom axioms, standard core axioms only)
-/

namespace FourierNTTGoldilocks

-- ============================================================================
-- Section 1: Abstract Commutative Ring & Universal Finite-Sum Algebra
-- ============================================================================

structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section RingTheory

variable {R : Type} (C : CRing R)

theorem ring_add_zero (a : R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

theorem ring_mul_one (a : R) : C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]

theorem ring_right_distrib (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

theorem ring_add_right_neg (a : R) : C.add a (C.neg a) = C.zero := by
  rw [C.add_comm, C.add_left_neg]

theorem ring_add_left_cancel {a b c : R} (h : C.add a b = C.add a c) : b = c := by
  have h1 : C.add (C.neg a) (C.add a b) = C.add (C.neg a) (C.add a c) :=
    congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at h1
  exact h1

theorem ring_mul_zero (a : R) : C.mul a C.zero = C.zero := by
  have h : C.add (C.mul a C.zero) (C.mul a C.zero) = C.add (C.mul a C.zero) C.zero := by
    rw [← C.left_distrib, C.zero_add, ring_add_zero]
  exact ring_add_left_cancel C h

theorem ring_zero_mul (a : R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm, ring_mul_zero]

theorem ring_neg_mul (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by
  apply ring_add_left_cancel C (a := C.mul a b)
  rw [← ring_right_distrib, ring_add_right_neg, ring_zero_mul, ring_add_right_neg]

theorem ring_mul_neg (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  rw [C.mul_comm, ring_neg_mul, C.mul_comm]

theorem ring_add_comm_left (a b c : R) :
    C.add a (C.add b c) = C.add b (C.add a c) := by
  rw [← C.add_assoc, C.add_comm a b, C.add_assoc]

theorem ring_add_add_add_comm (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc, ring_add_comm_left C b c d, ← C.add_assoc]

def rpow (C : CRing R) (a : R) : Nat → R
  | 0 => C.one
  | n + 1 => C.mul (rpow C a n) a

theorem rpow_zero (a : R) : rpow C a 0 = C.one := rfl

theorem rpow_succ (a : R) (n : Nat) : rpow C a (n + 1) = C.mul (rpow C a n) a := rfl

theorem rpow_one (a : R) : rpow C a 1 = a := by
  simp only [rpow, C.one_mul]

theorem rpow_add (a : R) (m n : Nat) :
    rpow C a (m + n) = C.mul (rpow C a m) (rpow C a n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, rpow, ring_mul_one]
  | succ k ih =>
    rw [Nat.add_succ, rpow_succ, ih, rpow_succ, C.mul_assoc]

theorem rpow_mul (a : R) (m n : Nat) :
    rpow C a (m * n) = rpow C (rpow C a m) n := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero, rpow]
  | succ k ih =>
    rw [Nat.mul_succ, rpow_add, ih, rpow_succ]

theorem one_rpow (n : Nat) : rpow C C.one n = C.one := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [rpow_succ, ih, C.one_mul]

def natCast (C : CRing R) : Nat → R
  | 0 => C.zero
  | n + 1 => C.add (natCast C n) C.one

theorem natCast_zero : natCast C 0 = C.zero := rfl

theorem natCast_succ (n : Nat) : natCast C (n + 1) = C.add (natCast C n) C.one := rfl

theorem natCast_add (m n : Nat) :
    natCast C (m + n) = C.add (natCast C m) (natCast C n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, natCast, ring_add_zero]
  | succ k ih =>
    rw [Nat.add_succ, natCast_succ, ih, natCast_succ, C.add_assoc]

def sumRange (C : CRing R) : Nat → (Nat → R) → R
  | 0, _ => C.zero
  | n + 1, f => C.add (sumRange C n f) (f n)

theorem sumRange_zero (f : Nat → R) : sumRange C 0 f = C.zero := rfl

theorem sumRange_succ (n : Nat) (f : Nat → R) :
    sumRange C (n + 1) f = C.add (sumRange C n f) (f n) := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    sumRange C n f = sumRange C n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_const (n : Nat) (c : R) :
    sumRange C n (fun _ => c) = C.mul (natCast C n) c := by
  induction n with
  | zero =>
    simp only [sumRange, natCast, ring_zero_mul]
  | succ k ih =>
    simp only [sumRange, natCast]
    rw [ih, ring_right_distrib, C.one_mul]

theorem sumRange_zero_fn (n : Nat) : sumRange C n (fun _ => C.zero) = C.zero := by
  rw [sumRange_const, ring_mul_zero]

theorem sumRange_add (n : Nat) (f g : Nat → R) :
    sumRange C n (fun i => C.add (f i) (g i)) = C.add (sumRange C n f) (sumRange C n g) := by
  induction n with
  | zero =>
    simp only [sumRange, C.zero_add]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ring_add_add_add_comm]

theorem sumRange_mul_left (n : Nat) (c : R) (f : Nat → R) :
    sumRange C n (fun i => C.mul c (f i)) = C.mul c (sumRange C n f) := by
  induction n with
  | zero =>
    simp only [sumRange, ring_mul_zero]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, C.left_distrib]

theorem sumRange_mul_right (n : Nat) (f : Nat → R) (c : R) :
    sumRange C n (fun i => C.mul (f i) c) = C.mul (sumRange C n f) c := by
  induction n with
  | zero =>
    simp only [sumRange, ring_zero_mul]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ring_right_distrib]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → R) :
    sumRange C m (fun i => sumRange C n (fun j => f i j)) =
    sumRange C n (fun j => sumRange C m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    rw [sumRange_zero_fn]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

theorem sumRange_succ_front (n : Nat) (f : Nat → R) :
    sumRange C (n + 1) f = C.add (f 0) (sumRange C n (fun i => f (i + 1))) := by
  induction n with
  | zero =>
    simp only [sumRange, C.zero_add, ring_add_zero]
  | succ k ih =>
    rw [sumRange_succ C (k + 1) f, ih, sumRange_succ C k (fun i => f (i + 1)), C.add_assoc]

theorem sumRange_delta (N j : Nat) (c : R) (hj : j < N) :
    sumRange C N (fun k => if k = j then c else C.zero) = c := by
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ m ih =>
    simp only [sumRange]
    by_cases hjm : m = j
    · subst hjm
      have hzero : sumRange C m (fun k => if k = m then c else C.zero) = C.zero := by
        rw [sumRange_congr C (g := fun _ => C.zero) (fun i hi => by
          have hne : i ≠ m := Nat.ne_of_lt hi
          simp only [hne, ↓reduceIte])]
        exact sumRange_zero_fn C m
      simp only [hzero, C.zero_add, ↓reduceIte]
    · have hlt : j < m := by omega
      have hne : m ≠ j := hjm
      simp only [hne, ↓reduceIte, ring_add_zero]
      exact ih hlt

theorem sumRange_shift_one (N : Nat) (hN : N ≥ 1) (f : Nat → R) :
    sumRange C N (fun k => f ((k + 1) % N)) = sumRange C N f := by
  cases N with
  | zero => omega
  | succ m =>
    rw [sumRange_succ, sumRange_succ_front]
    have hlast : (m + 1) % (m + 1) = 0 := Nat.mod_self (m + 1)
    rw [hlast, C.add_comm]
    congr 1
    apply sumRange_congr C
    intro i hi
    have hlt : i + 1 < m + 1 := Nat.succ_lt_succ hi
    rw [Nat.mod_eq_of_lt hlt]

theorem sumRange_shift (N s : Nat) (hN : N ≥ 1) (f : Nat → R) :
    sumRange C N (fun k => f ((k + s) % N)) = sumRange C N f := by
  induction s with
  | zero =>
    apply sumRange_congr C
    intro i hi
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hi]
  | succ t ih =>
    have hstep :
        sumRange C N (fun k => f ((k + (t + 1)) % N)) =
        sumRange C N (fun k => f ((((k + 1) % N) + t) % N)) := by
      apply sumRange_congr C
      intro i _
      have hmod : (i + (t + 1)) % N = (((i + 1) % N) + t) % N := by
        rw [Nat.add_mod ((i + 1) % N) t, Nat.mod_mod, ← Nat.add_mod]
        have heq : i + (t + 1) = (i + 1) + t := by omega
        rw [heq]
      rw [hmod]
    rw [hstep, sumRange_shift_one C N hN (fun u => f ((u + t) % N)), ih]

theorem sumRange_rev (N : Nat) (f : Nat → R) :
    sumRange C N (fun k => f (N - 1 - k)) = sumRange C N f := by
  induction N generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ_front]
    have hlast : m + 1 - 1 - m = 0 := by omega
    rw [hlast, C.add_comm]
    congr 1
    have hcongr :
        sumRange C m (fun k => f (m + 1 - 1 - k)) =
        sumRange C m (fun k => f ((m - 1 - k) + 1)) := by
      apply sumRange_congr C
      intro i hi
      have heq : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
      rw [heq]
    rw [hcongr]
    exact ih (fun u => f (u + 1))

theorem sumRange_neg_mod (N : Nat) (hN : N ≥ 1) (f : Nat → R) :
    sumRange C N (fun k => f ((N - k) % N)) = sumRange C N f := by
  have h1 :
      sumRange C N (fun k => f ((N - k) % N)) =
      sumRange C N (fun k => f (((N - 1 - k) + 1) % N)) := by
    apply sumRange_congr C
    intro i hi
    have heq : N - i = (N - 1 - i) + 1 := by omega
    rw [heq]
  rw [h1, sumRange_rev C N (fun u => f ((u + 1) % N)), sumRange_shift_one C N hN f]

theorem sumRange_geom_telescoping (N : Nat) (r : R) :
    C.mul (C.add r (C.neg C.one)) (sumRange C N (fun k => rpow C r k)) =
    C.add (rpow C r N) (C.neg C.one) := by
  induction N with
  | zero =>
    simp only [sumRange, rpow, ring_mul_zero, ring_add_right_neg]
  | succ m ih =>
    simp only [sumRange]
    rw [C.left_distrib, ih, rpow_succ, ring_right_distrib, ring_neg_mul, C.one_mul, C.mul_comm r (rpow C r m)]
    -- Goal: (r^m + (-1)) + (r^m * r + (-(r^m))) = r^m * r + (-1)
    rw [C.add_comm (rpow C r m) (C.neg C.one)]
    rw [C.add_assoc (C.neg C.one) (rpow C r m)]
    rw [C.add_comm (C.mul (rpow C r m) r) (C.neg (rpow C r m))]
    rw [← C.add_assoc (rpow C r m) (C.neg (rpow C r m)) (C.mul (rpow C r m) r)]
    rw [ring_add_right_neg, C.zero_add, C.add_comm]

end RingTheory

-- ============================================================================
-- Section 2: Universal Abstract Finite-Ring DFT / NTT Theorems (ALL N >= 1)
-- ============================================================================

structure IsPrimRoot {R : Type} (C : CRing R) (N : Nat) (ω : R) where
  hN : N ≥ 1
  pow_N : rpow C ω N = C.one
  orthog : ∀ d : Nat, d < N → d ≠ 0 → sumRange C N (fun k => rpow C ω (d * k)) = C.zero

section UniversalDFT

variable {R : Type} (C : CRing R)

theorem geom_sum_zero_of_root {N : Nat} {ω : R} (hpow : rpow C ω N = C.one)
    (d : Nat) (hreg : ∀ x, C.mul (C.add (rpow C ω d) (C.neg C.one)) x = C.zero → x = C.zero) :
    sumRange C N (fun k => rpow C ω (d * k)) = C.zero := by
  apply hreg
  have heq :
      sumRange C N (fun k => rpow C ω (d * k)) =
      sumRange C N (fun k => rpow C (rpow C ω d) k) := by
    apply sumRange_congr C
    intro k _
    exact rpow_mul C ω d k
  rw [heq, sumRange_geom_telescoping, ← rpow_mul, Nat.mul_comm d N, rpow_mul, hpow, one_rpow, ring_add_right_neg]

theorem rpow_mod_of_pow_one {N : Nat} {ω : R} (hpow : rpow C ω N = C.one) (m : Nat) :
    rpow C ω (m % N) = rpow C ω m := by
  have hdiv : N * (m / N) + m % N = m := Nat.div_add_mod m N
  conv => rhs; rw [← hdiv]
  rw [rpow_add, rpow_mul, hpow, one_rpow, C.one_mul]

theorem rpow_mod_eq_of_mod_eq {N : Nat} {ω : R} (hpow : rpow C ω N = C.one)
    {a b : Nat} (h : a % N = b % N) : rpow C ω a = rpow C ω b := by
  rw [← rpow_mod_of_pow_one C hpow a, h, rpow_mod_of_pow_one C hpow b]

def dft (N : Nat) (ω : R) (a : Nat → R) (k : Nat) : R :=
  sumRange C N (fun j => C.mul (a j) (rpow C ω (j * k)))

def idftRaw (N : Nat) (ω : R) (A : Nat → R) (j : Nat) : R :=
  sumRange C N (fun k => C.mul (A k) (rpow C ω ((N - 1) * (j * k))))

def dftInv (N : Nat) (ω : R) (a : Nat → R) (k : Nat) : R :=
  sumRange C N (fun j => C.mul (a j) (rpow C ω ((N - 1) * (j * k))))

def cycConv (N : Nat) (a b : Nat → R) (k : Nat) : R :=
  sumRange C N (fun i => C.mul (a i) (b ((k + N - i) % N)))

theorem dft_linear_add (N : Nat) (ω : R) (a b : Nat → R) (k : Nat) :
    dft C N ω (fun j => C.add (a j) (b j)) k = C.add (dft C N ω a k) (dft C N ω b k) := by
  simp only [dft]
  rw [← sumRange_add]
  apply sumRange_congr C
  intro j _
  exact ring_right_distrib C (a j) (b j) (rpow C ω (j * k))

theorem dft_linear_scale (N : Nat) (ω : R) (c : R) (a : Nat → R) (k : Nat) :
    dft C N ω (fun j => C.mul c (a j)) k = C.mul c (dft C N ω a k) := by
  simp only [dft]
  rw [← sumRange_mul_left]
  apply sumRange_congr C
  intro j _
  exact C.mul_assoc c (a j) (rpow C ω (j * k))

theorem dft_char_sum_mod {N : Nat} {ω : R} (hp : IsPrimRoot C N ω) (d : Nat) :
    sumRange C N (fun k => rpow C ω (d * k)) =
    if d % N = 0 then natCast C N else C.zero := by
  have hred :
      sumRange C N (fun k => rpow C ω (d * k)) =
      sumRange C N (fun k => rpow C ω ((d % N) * k)) := by
    apply sumRange_congr C
    intro k _
    apply rpow_mod_eq_of_mod_eq C hp.pow_N
    rw [Nat.mul_mod (d % N) k, Nat.mod_mod, ← Nat.mul_mod]
  rw [hred]
  by_cases h0 : d % N = 0
  · simp only [h0, ↓reduceIte, Nat.zero_mul, rpow_zero, sumRange_const, ring_mul_one]
  · simp only [h0, ↓reduceIte]
    exact hp.orthog (d % N) (Nat.mod_lt d (by have := hp.hN; omega)) h0

theorem dft_char_orthogonality_plus {N : Nat} {ω : R} (hp : IsPrimRoot C N ω)
    (j m : Nat) :
    sumRange C N (fun k => C.mul (rpow C ω (j * k)) (rpow C ω (m * k))) =
    if (j + m) % N = 0 then natCast C N else C.zero := by
  have h1 :
      sumRange C N (fun k => C.mul (rpow C ω (j * k)) (rpow C ω (m * k))) =
      sumRange C N (fun k => rpow C ω ((j + m) * k)) := by
    apply sumRange_congr C
    intro k _
    rw [← rpow_add, ← Nat.add_mul]
  rw [h1]
  exact dft_char_sum_mod C hp (j + m)

theorem dft_char_orthogonality {N : Nat} {ω : R} (hp : IsPrimRoot C N ω)
    (j m : Nat) (hj : j < N) (hm : m < N) :
    sumRange C N (fun k => C.mul (rpow C ω (j * k)) (rpow C ω ((N - 1) * (m * k)))) =
    if j = m then natCast C N else C.zero := by
  have h1 :
      sumRange C N (fun k => C.mul (rpow C ω (j * k)) (rpow C ω ((N - 1) * (m * k)))) =
      sumRange C N (fun k => rpow C ω ((j + (N - 1) * m) * k)) := by
    apply sumRange_congr C
    intro k _
    rw [← rpow_add, ← Nat.mul_assoc, ← Nat.add_mul]
  rw [h1, dft_char_sum_mod C hp]
  have hiff : (j + (N - 1) * m) % N = 0 ↔ j = m := by
    have hN := hp.hN
    have hadd : (j + (N - 1) * m) + m = j + N * m := by
      have : (N - 1) * m + m = N * m := by
        cases N with
        | zero => omega
        | succ n => simp only [Nat.add_sub_cancel, Nat.succ_mul]
      omega
    constructor
    · intro hmod
      have h2 : (j + N * m) % N = m % N := by
        rw [← hadd, Nat.add_mod, hmod, Nat.zero_add, Nat.mod_mod]
      have h3 : (j + N * m) % N = j % N := by
        rw [Nat.add_mul_mod_self_left]
      rw [h3, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hm] at h2
      exact h2
    · intro heq
      subst heq
      have hmul : j + (N - 1) * j = N * j := by
        cases N with
        | zero => omega
        | succ n =>
          simp only [Nat.add_sub_cancel, Nat.succ_mul]
          omega
      rw [hmul, Nat.mul_mod_right]
  by_cases hjm : j = m
  · have hmod : (j + (N - 1) * m) % N = 0 := hiff.mpr hjm
    rw [hmod]
    simp only [hjm, ↓reduceIte]
  · have hmod : (j + (N - 1) * m) % N ≠ 0 := fun h => hjm (hiff.mp h)
    simp only [hjm, hmod, ↓reduceIte]

theorem dft_inversion_universal {N : Nat} {ω : R} (hp : IsPrimRoot C N ω)
    (a : Nat → R) (m : Nat) (hm : m < N) :
    idftRaw C N ω (dft C N ω a) m = C.mul (natCast C N) (a m) := by
  simp only [idftRaw, dft]
  have h1 :
      sumRange C N (fun k => C.mul (sumRange C N (fun j => C.mul (a j) (rpow C ω (j * k))))
        (rpow C ω ((N - 1) * (m * k)))) =
      sumRange C N (fun k => sumRange C N (fun j =>
        C.mul (a j) (C.mul (rpow C ω (j * k)) (rpow C ω ((N - 1) * (m * k)))))) := by
    apply sumRange_congr C
    intro k _
    rw [← sumRange_mul_right]
    apply sumRange_congr C
    intro j _
    exact C.mul_assoc (a j) (rpow C ω (j * k)) (rpow C ω ((N - 1) * (m * k)))
  rw [h1, sumRange_swap]
  have h2 :
      sumRange C N (fun j => sumRange C N (fun k =>
        C.mul (a j) (C.mul (rpow C ω (j * k)) (rpow C ω ((N - 1) * (m * k)))))) =
      sumRange C N (fun j => if j = m then C.mul (a m) (natCast C N) else C.zero) := by
    apply sumRange_congr C
    intro j hj
    rw [sumRange_mul_left, dft_char_orthogonality C hp j m hj hm]
    by_cases hjm : j = m
    · subst hjm; simp only [↓reduceIte]
    · simp only [hjm, ↓reduceIte, ring_mul_zero]
  rw [h2, sumRange_delta C N m (C.mul (a m) (natCast C N)) hm, C.mul_comm]

theorem dft_plancherel_universal {N : Nat} {ω : R} (hp : IsPrimRoot C N ω)
    (a b : Nat → R) :
    sumRange C N (fun k => C.mul (dft C N ω a k) (dft C N ω b k)) =
    C.mul (natCast C N) (sumRange C N (fun j => C.mul (a j) (b ((N - j) % N)))) := by
  simp only [dft]
  have h1 :
      sumRange C N (fun k =>
        C.mul (sumRange C N (fun j => C.mul (a j) (rpow C ω (j * k))))
              (sumRange C N (fun m => C.mul (b m) (rpow C ω (m * k))))) =
      sumRange C N (fun j => sumRange C N (fun m =>
        C.mul (C.mul (a j) (b m))
          (sumRange C N (fun k => C.mul (rpow C ω (j * k)) (rpow C ω (m * k)))))) := by
    have step1 :
        sumRange C N (fun k =>
          C.mul (sumRange C N (fun j => C.mul (a j) (rpow C ω (j * k))))
                (sumRange C N (fun m => C.mul (b m) (rpow C ω (m * k))))) =
        sumRange C N (fun k => sumRange C N (fun j => sumRange C N (fun m =>
          C.mul (C.mul (a j) (b m)) (C.mul (rpow C ω (j * k)) (rpow C ω (m * k)))))) := by
      apply sumRange_congr C
      intro k _
      rw [← sumRange_mul_right]
      apply sumRange_congr C
      intro j _
      rw [← sumRange_mul_left]
      apply sumRange_congr C
      intro m _
      -- (aj * w^jk) * (bm * w^mk) = (aj * bm) * (w^jk * w^mk)
      rw [C.mul_assoc, ← C.mul_assoc (rpow C ω (j * k)) (b m),
          C.mul_comm (rpow C ω (j * k)) (b m), C.mul_assoc (b m), ← C.mul_assoc]
    rw [step1, sumRange_swap C N N]
    apply sumRange_congr C
    intro j _
    rw [sumRange_swap C N N]
    apply sumRange_congr C
    intro m _
    rw [sumRange_mul_left]
  rw [h1]
  have h2 :
      sumRange C N (fun j => sumRange C N (fun m =>
        C.mul (C.mul (a j) (b m))
          (sumRange C N (fun k => C.mul (rpow C ω (j * k)) (rpow C ω (m * k)))))) =
      sumRange C N (fun j => C.mul (natCast C N) (C.mul (a j) (b ((N - j) % N)))) := by
    apply sumRange_congr C
    intro j hj
    have hinner :
        sumRange C N (fun m =>
          C.mul (C.mul (a j) (b m))
            (sumRange C N (fun k => C.mul (rpow C ω (j * k)) (rpow C ω (m * k))))) =
        sumRange C N (fun m =>
          if m = (N - j) % N then C.mul (C.mul (a j) (b ((N - j) % N))) (natCast C N)
          else C.zero) := by
      apply sumRange_congr C
      intro m hm
      rw [dft_char_orthogonality_plus C hp j m]
      have hiff : (j + m) % N = 0 ↔ m = (N - j) % N := by
        have hN := hp.hN
        by_cases hj0 : j = 0
        · subst hj0
          simp only [Nat.zero_add, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hm]
        · have hsub : (N - j) % N = N - j := Nat.mod_eq_of_lt (by omega)
          rw [hsub]
          constructor
          · intro h0
            have hdiv_add : N * ((j + m) / N) + (j + m) % N = j + m := Nat.div_add_mod (j + m) N
            rw [h0, Nat.add_zero] at hdiv_add
            have hq : (j + m) / N = 1 := by
              cases hqv : (j + m) / N with
              | zero => rw [hqv, Nat.mul_zero] at hdiv_add; omega
              | succ q =>
                cases q with
                | zero => rfl
                | succ q2 =>
                  rw [hqv, Nat.mul_succ, Nat.mul_succ] at hdiv_add
                  omega
            rw [hq, Nat.mul_one] at hdiv_add
            omega
          · intro heq
            rw [heq]
            have : j + (N - j) = N := by omega
            rw [this, Nat.mod_self]
      by_cases hmeq : m = (N - j) % N
      · have hmod : (j + m) % N = 0 := hiff.mpr hmeq
        subst hmeq
        simp only [hmod, ↓reduceIte]
      · have hmod : (j + m) % N ≠ 0 := fun h => hmeq (hiff.mp h)
        simp only [hmeq, hmod, ↓reduceIte, ring_mul_zero]
    rw [hinner, sumRange_delta C N ((N - j) % N) _ (Nat.mod_lt _ (by have := hp.hN; omega)), C.mul_comm]
  rw [h2, sumRange_mul_left]

theorem dft_parseval_conj_universal {N : Nat} {ω : R} (hp : IsPrimRoot C N ω)
    (a b : Nat → R) :
    sumRange C N (fun k => C.mul (dft C N ω a k) (dftInv C N ω b k)) =
    C.mul (natCast C N) (sumRange C N (fun j => C.mul (a j) (b j))) := by
  simp only [dft, dftInv]
  have h1 :
      sumRange C N (fun k =>
        C.mul (sumRange C N (fun j => C.mul (a j) (rpow C ω (j * k))))
              (sumRange C N (fun m => C.mul (b m) (rpow C ω ((N - 1) * (m * k)))))) =
      sumRange C N (fun j => sumRange C N (fun m =>
        C.mul (C.mul (a j) (b m))
          (sumRange C N (fun k => C.mul (rpow C ω (j * k)) (rpow C ω ((N - 1) * (m * k))))))) := by
    have step1 :
        sumRange C N (fun k =>
          C.mul (sumRange C N (fun j => C.mul (a j) (rpow C ω (j * k))))
                (sumRange C N (fun m => C.mul (b m) (rpow C ω ((N - 1) * (m * k)))))) =
        sumRange C N (fun k => sumRange C N (fun j => sumRange C N (fun m =>
          C.mul (C.mul (a j) (b m)) (C.mul (rpow C ω (j * k)) (rpow C ω ((N - 1) * (m * k))))))) := by
      apply sumRange_congr C
      intro k _
      rw [← sumRange_mul_right]
      apply sumRange_congr C
      intro j _
      rw [← sumRange_mul_left]
      apply sumRange_congr C
      intro m _
      rw [C.mul_assoc, ← C.mul_assoc (rpow C ω (j * k)) (b m),
          C.mul_comm (rpow C ω (j * k)) (b m), C.mul_assoc (b m), ← C.mul_assoc]
    rw [step1, sumRange_swap C N N]
    apply sumRange_congr C
    intro j _
    rw [sumRange_swap C N N]
    apply sumRange_congr C
    intro m _
    rw [sumRange_mul_left]
  rw [h1]
  have h2 :
      sumRange C N (fun j => sumRange C N (fun m =>
        C.mul (C.mul (a j) (b m))
          (sumRange C N (fun k => C.mul (rpow C ω (j * k)) (rpow C ω ((N - 1) * (m * k))))))) =
      sumRange C N (fun j => C.mul (natCast C N) (C.mul (a j) (b j))) := by
    apply sumRange_congr C
    intro j hj
    have hinner :
        sumRange C N (fun m =>
          C.mul (C.mul (a j) (b m))
            (sumRange C N (fun k => C.mul (rpow C ω (j * k)) (rpow C ω ((N - 1) * (m * k)))))) =
        sumRange C N (fun m =>
          if m = j then C.mul (C.mul (a j) (b j)) (natCast C N) else C.zero) := by
      apply sumRange_congr C
      intro m hm
      rw [dft_char_orthogonality C hp j m hj hm]
      by_cases hmj : m = j
      · subst hmj; simp only [↓reduceIte]
      · have hjm : j ≠ m := fun h => hmj h.symm
        simp only [hmj, hjm, ↓reduceIte, ring_mul_zero]
    rw [hinner, sumRange_delta C N j _ hj, C.mul_comm]
  rw [h2, sumRange_mul_left]

theorem dft_cyclic_convolution_universal {N : Nat} {ω : R} (hp : IsPrimRoot C N ω)
    (a b : Nat → R) (k : Nat) :
    dft C N ω (cycConv C N a b) k = C.mul (dft C N ω a k) (dft C N ω b k) := by
  simp only [dft, cycConv]
  have h1 :
      sumRange C N (fun t => C.mul (sumRange C N (fun i => C.mul (a i) (b ((t + N - i) % N))))
        (rpow C ω (t * k))) =
      sumRange C N (fun i => C.mul (a i) (sumRange C N (fun t =>
        C.mul (b ((t + N - i) % N)) (rpow C ω (t * k))))) := by
    have step1 :
        sumRange C N (fun t => C.mul (sumRange C N (fun i => C.mul (a i) (b ((t + N - i) % N))))
          (rpow C ω (t * k))) =
        sumRange C N (fun t => sumRange C N (fun i =>
          C.mul (a i) (C.mul (b ((t + N - i) % N)) (rpow C ω (t * k))))) := by
      apply sumRange_congr C
      intro t _
      rw [← sumRange_mul_right]
      apply sumRange_congr C
      intro i _
      exact C.mul_assoc _ _ _
    rw [step1, sumRange_swap]
    apply sumRange_congr C
    intro i _
    rw [sumRange_mul_left]
  rw [h1]
  have h2 :
      sumRange C N (fun i => C.mul (a i) (sumRange C N (fun t =>
        C.mul (b ((t + N - i) % N)) (rpow C ω (t * k))))) =
      sumRange C N (fun i => C.mul (C.mul (a i) (rpow C ω (i * k)))
        (sumRange C N (fun j => C.mul (b j) (rpow C ω (j * k))))) := by
    apply sumRange_congr C
    intro i hi
    have hshift :
        sumRange C N (fun t => C.mul (b ((t + N - i) % N)) (rpow C ω (t * k))) =
        sumRange C N (fun j => C.mul (b j) (rpow C ω (((j + i) % N) * k))) := by
      rw [← sumRange_shift C N i hp.hN (fun t => C.mul (b ((t + N - i) % N)) (rpow C ω (t * k)))]
      apply sumRange_congr C
      intro j hj
      have hidx : ((j + i) % N + N - i) % N = j := by
        have h1 : (j + i) % N + N - i = (j + i) % N + (N - i) := by omega
        rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : j + i + (N - i) = j + N := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      rw [hidx]
    rw [hshift]
    have hsplit :
        sumRange C N (fun j => C.mul (b j) (rpow C ω (((j + i) % N) * k))) =
        C.mul (rpow C ω (i * k)) (sumRange C N (fun j => C.mul (b j) (rpow C ω (j * k)))) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr C
      intro j _
      have hpow : rpow C ω (((j + i) % N) * k) = C.mul (rpow C ω (i * k)) (rpow C ω (j * k)) := by
        have hmod : (((j + i) % N) * k) % N = ((i + j) * k) % N := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_comm j i]
        rw [rpow_mod_eq_of_mod_eq C hp.pow_N hmod, Nat.add_mul, rpow_add]
      rw [hpow, ← C.mul_assoc, C.mul_comm (b j) (rpow C ω (i * k)), C.mul_assoc]
    rw [hsplit, ← C.mul_assoc]
  rw [h2, sumRange_mul_right]

theorem dft_conv_inversion_universal {N : Nat} {ω : R} (hp : IsPrimRoot C N ω)
    (a b : Nat → R) (m : Nat) (hm : m < N) :
    idftRaw C N ω (fun k => C.mul (dft C N ω a k) (dft C N ω b k)) m =
    C.mul (natCast C N) (cycConv C N a b m) := by
  have heq :
      idftRaw C N ω (fun k => C.mul (dft C N ω a k) (dft C N ω b k)) m =
      idftRaw C N ω (dft C N ω (cycConv C N a b)) m := by
    simp only [idftRaw]
    apply sumRange_congr C
    intro k _
    rw [dft_cyclic_convolution_universal C hp a b k]
  rw [heq]
  exact dft_inversion_universal C hp (cycConv C N a b) m hm

theorem dft_delta_zero {N : Nat} (hN : N ≥ 1) (ω : R) (k : Nat) :
    dft C N ω (fun j => if j = 0 then C.one else C.zero) k = C.one := by
  simp only [dft]
  have h1 :
      sumRange C N (fun j => C.mul (if j = 0 then C.one else C.zero) (rpow C ω (j * k))) =
      sumRange C N (fun j => if j = 0 then C.one else C.zero) := by
    apply sumRange_congr C
    intro j _
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte, Nat.zero_mul, rpow_zero, C.one_mul]
    · simp only [hj, ↓reduceIte, ring_zero_mul]
  rw [h1]
  exact sumRange_delta C N 0 C.one (by omega)

theorem dft_const_one {N : Nat} {ω : R} (hp : IsPrimRoot C N ω) (k : Nat) (hk : k < N) :
    dft C N ω (fun _ => C.one) k = if k = 0 then natCast C N else C.zero := by
  simp only [dft]
  have h1 :
      sumRange C N (fun j => C.mul C.one (rpow C ω (j * k))) =
      sumRange C N (fun j => rpow C ω (k * j)) := by
    apply sumRange_congr C
    intro j _
    rw [C.one_mul, Nat.mul_comm j k]
  rw [h1, dft_char_sum_mod C hp k, Nat.mod_eq_of_lt hk]

theorem dft_shift_modulation {N : Nat} {ω : R} (hp : IsPrimRoot C N ω)
    (a : Nat → R) (s k : Nat) :
    dft C N ω (fun j => a ((j + s) % N)) k =
    C.mul (rpow C ω ((N - 1) * (s * k))) (dft C N ω a k) := by
  simp only [dft]
  rw [← sumRange_shift C N (N - s % N) hp.hN (fun j => C.mul (a ((j + s) % N)) (rpow C ω (j * k)))]
  rw [← sumRange_mul_left]
  apply sumRange_congr C
  intro j hj
  have hN := hp.hN
  have hs_lt : s % N < N := Nat.mod_lt s (by omega)
  have hidx : ((j + (N - s % N)) % N + s) % N = j := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : (j + (N - s % N) + s) % N = (j + (N - s % N) + s % N) % N := by
      rw [Nat.add_mod (j + (N - s % N)) s, Nat.add_mod (j + (N - s % N)) (s % N), Nat.mod_mod]
    rw [h2]
    have h3 : j + (N - s % N) + s % N = j + N := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [hidx]
  have hpow :
      rpow C ω (((j + (N - s % N)) % N) * k) =
      C.mul (rpow C ω ((N - 1) * (s * k))) (rpow C ω (j * k)) := by
    rw [← rpow_add]
    apply rpow_mod_eq_of_mod_eq C hp.pow_N
    have hmod1 : ((j + (N - s % N)) % N * k) % N = ((j + (N - s % N)) * k) % N := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hmod1]
    -- Show ((j + (N - s%N)) * k) % N = ((N - 1) * (s * k) + j * k) % N
    have hsum : (N - 1) * (s * k) + j * k = ((N - 1) * s + j) * k := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hsum]
    have hbase : (j + (N - s % N)) % N = ((N - 1) * s + j) % N := by
      have hsdiv : N * (s / N) + s % N = s := Nat.div_add_mod s N
      have hadd : (N - 1) * s + j + s = N * s + j := by
        cases N with
        | zero => omega
        | succ n =>
          simp only [Nat.add_sub_cancel, Nat.succ_mul]
          omega
      have hadd2 : j + (N - s % N) + s = j + N + N * (s / N) := by omega
      -- Both + s are congruent to j mod N, so both are equal mod N!
      have hlhs : (j + (N - s % N) + s) % N = j % N := by
        have hmul_sum : j + N + N * (s / N) = j + N * (1 + s / N) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        rw [hadd2, hmul_sum, Nat.add_mul_mod_self_left]
      have hrhs : ((N - 1) * s + j + s) % N = j % N := by
        rw [hadd, Nat.mul_add_mod_self_left]
      have heq_s : (j + (N - s % N) + s) % N = ((N - 1) * s + j + s) % N := by
        rw [hlhs, hrhs]
      have hA_lt : (j + (N - s % N)) % N < N := Nat.mod_lt _ (by omega)
      have hB_lt : ((N - 1) * s + j) % N < N := Nat.mod_lt _ (by omega)
      rw [Nat.add_mod (j + (N - s % N)) s, Nat.add_mod ((N - 1) * s + j) s] at heq_s
      let A := (j + (N - s % N)) % N
      let B := ((N - 1) * s + j) % N
      let S := s % N
      have hAB : (A + S) % N = (B + S) % N := heq_s
      have hA_mod : (A + S) % N = if A + S < N then A + S else A + S - N := by
        by_cases hlt : A + S < N
        · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
        · simp only [hlt, ↓reduceIte]
          have hge : N ≤ A + S := by omega
          have hsub_lt : A + S - N < N := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
      have hB_mod : (B + S) % N = if B + S < N then B + S else B + S - N := by
        by_cases hlt : B + S < N
        · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
        · simp only [hlt, ↓reduceIte]
          have hge : N ≤ B + S := by omega
          have hsub_lt : B + S - N < N := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
      rw [hA_mod, hB_mod] at hAB
      by_cases h1 : A + S < N <;> by_cases h2 : B + S < N <;>
        simp only [h1, h2, ↓reduceIte] at hAB <;> omega
    rw [Nat.mul_mod, hbase, ← Nat.mul_mod]
  rw [hpow, ← C.mul_assoc, C.mul_comm (a j) (rpow C ω ((N - 1) * (s * k))), C.mul_assoc]

end UniversalDFT

-- ============================================================================
-- Section 3: Universal Walsh–Hadamard Transform (ALL n : Nat, N = 2^n)
-- ============================================================================

inductive BVec : Nat → Type where
  | nil  : BVec 0
  | cons : {n : Nat} → Bool → BVec n → BVec (n + 1)
  deriving DecidableEq

def bvecXor : {n : Nat} → BVec n → BVec n → BVec n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a u, .cons b v => .cons (xor a b) (bvecXor u v)

def bvecZero : (n : Nat) → BVec n
  | 0 => .nil
  | n + 1 => .cons false (bvecZero n)

def bvecWeight : {n : Nat} → BVec n → Nat
  | 0, .nil => 0
  | _ + 1, .cons b u => (if b then 1 else 0) + bvecWeight u

def bvecChi : {n : Nat} → BVec n → BVec n → Int
  | 0, .nil, .nil => 1
  | _ + 1, .cons a u, .cons b v => (if a && b then -1 else 1) * bvecChi u v

def sumBVec : {n : Nat} → (BVec n → Int) → Int
  | 0, f => f .nil
  | _ + 1, f => sumBVec (fun u => f (.cons false u)) + sumBVec (fun u => f (.cons true u))

def sumBVecNat : {n : Nat} → (BVec n → Nat) → Nat
  | 0, f => f .nil
  | _ + 1, f => sumBVecNat (fun u => f (.cons false u)) + sumBVecNat (fun u => f (.cons true u))

def wht : {n : Nat} → (BVec n → Int) → BVec n → Int
  | 0, f, .nil => f .nil
  | _ + 1, f, .cons false s =>
      wht (fun u => f (.cons false u)) s + wht (fun u => f (.cons true u)) s
  | _ + 1, f, .cons true s =>
      wht (fun u => f (.cons false u)) s - wht (fun u => f (.cons true u)) s

theorem bvecXor_self : ∀ {n : Nat} (u : BVec n), bvecXor u u = bvecZero n
  | 0, .nil => rfl
  | _ + 1, .cons b u => by
    cases b <;> simp only [bvecXor, bvecZero, Bool.xor_self, bvecXor_self u]

theorem bvecXor_comm : ∀ {n : Nat} (u v : BVec n), bvecXor u v = bvecXor v u
  | 0, .nil, .nil => rfl
  | _ + 1, .cons a u, .cons b v => by
    cases a <;> cases b <;> simp only [bvecXor, bvecXor_comm u v] <;> rfl

theorem bvecXor_zero_left : ∀ {n : Nat} (u : BVec n), bvecXor (bvecZero n) u = u
  | 0, .nil => rfl
  | _ + 1, .cons b u => by
    cases b <;> simp only [bvecXor, bvecZero, bvecXor_zero_left u] <;> rfl

theorem sumBVec_add : ∀ {n : Nat} (f g : BVec n → Int),
    sumBVec (fun x => f x + g x) = sumBVec f + sumBVec g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumBVec]
    rw [sumBVec_add (fun u => f (.cons false u)) (fun u => g (.cons false u)),
        sumBVec_add (fun u => f (.cons true u)) (fun u => g (.cons true u))]
    omega

theorem sumBVec_sub : ∀ {n : Nat} (f g : BVec n → Int),
    sumBVec (fun x => f x - g x) = sumBVec f - sumBVec g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumBVec]
    rw [sumBVec_sub (fun u => f (.cons false u)) (fun u => g (.cons false u)),
        sumBVec_sub (fun u => f (.cons true u)) (fun u => g (.cons true u))]
    omega

theorem sumBVec_mul_left : ∀ {n : Nat} (c : Int) (f : BVec n → Int),
    sumBVec (fun x => c * f x) = c * sumBVec f
  | 0, _, _ => rfl
  | _ + 1, c, f => by
    simp only [sumBVec]
    rw [sumBVec_mul_left c (fun u => f (.cons false u)),
        sumBVec_mul_left c (fun u => f (.cons true u)), Int.mul_add]

theorem sumBVec_const : ∀ (n : Nat) (c : Int),
    sumBVec (n := n) (fun _ => c) = ((2 ^ n : Nat) : Int) * c
  | 0, c => by simp only [sumBVec, Nat.pow_zero, Int.natCast_one, Int.one_mul]
  | n + 1, c => by
    simp only [sumBVec]
    rw [sumBVec_const n c, Nat.pow_succ, Int.natCast_mul]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2, Int.mul_comm ((2 ^ n : Nat) : Int) 2, Int.mul_assoc]
    omega

theorem sumBVec_congr : ∀ {n : Nat} {f g : BVec n → Int} (_ : ∀ x, f x = g x),
    sumBVec f = sumBVec g
  | 0, _, _, h => h .nil
  | _ + 1, _, _, h => by
    simp only [sumBVec]
    rw [sumBVec_congr (fun u => h (.cons false u)),
        sumBVec_congr (fun u => h (.cons true u))]

theorem wht_congr : ∀ {n : Nat} {f g : BVec n → Int} (_ : ∀ x, f x = g x) (s : BVec n),
    wht f s = wht g s
  | 0, _, _, h, .nil => h .nil
  | _ + 1, _, _, h, .cons false s => by
    simp only [wht]
    rw [wht_congr (fun u => h (.cons false u)) s, wht_congr (fun u => h (.cons true u)) s]
  | _ + 1, _, _, h, .cons true s => by
    simp only [wht]
    rw [wht_congr (fun u => h (.cons false u)) s, wht_congr (fun u => h (.cons true u)) s]

theorem wht_add : ∀ {n : Nat} (f g : BVec n → Int) (s : BVec n),
    wht (fun x => f x + g x) s = wht f s + wht g s
  | 0, _, _, .nil => rfl
  | _ + 1, f, g, .cons false s => by
    simp only [wht]
    rw [wht_add (fun u => f (.cons false u)) (fun u => g (.cons false u)) s,
        wht_add (fun u => f (.cons true u)) (fun u => g (.cons true u)) s]
    omega
  | _ + 1, f, g, .cons true s => by
    simp only [wht]
    rw [wht_add (fun u => f (.cons false u)) (fun u => g (.cons false u)) s,
        wht_add (fun u => f (.cons true u)) (fun u => g (.cons true u)) s]
    omega

theorem wht_sub : ∀ {n : Nat} (f g : BVec n → Int) (s : BVec n),
    wht (fun x => f x - g x) s = wht f s - wht g s
  | 0, _, _, .nil => rfl
  | _ + 1, f, g, .cons false s => by
    simp only [wht]
    rw [wht_sub (fun u => f (.cons false u)) (fun u => g (.cons false u)) s,
        wht_sub (fun u => f (.cons true u)) (fun u => g (.cons true u)) s]
    omega
  | _ + 1, f, g, .cons true s => by
    simp only [wht]
    rw [wht_sub (fun u => f (.cons false u)) (fun u => g (.cons false u)) s,
        wht_sub (fun u => f (.cons true u)) (fun u => g (.cons true u)) s]
    omega

theorem wht_scale : ∀ {n : Nat} (c : Int) (f : BVec n → Int) (s : BVec n),
    wht (fun x => c * f x) s = c * wht f s
  | 0, _, _, .nil => rfl
  | _ + 1, c, f, .cons false s => by
    simp only [wht]
    rw [wht_scale c (fun u => f (.cons false u)) s,
        wht_scale c (fun u => f (.cons true u)) s, Int.mul_add]
  | _ + 1, c, f, .cons true s => by
    simp only [wht]
    rw [wht_scale c (fun u => f (.cons false u)) s,
        wht_scale c (fun u => f (.cons true u)) s, Int.mul_sub]

theorem wht_eq_sum_chi : ∀ {n : Nat} (f : BVec n → Int) (s : BVec n),
    wht f s = sumBVec (fun x => f x * bvecChi x s)
  | 0, f, .nil => by simp only [wht, sumBVec, bvecChi, Int.mul_one]
  | _ + 1, f, .cons false s => by
    simp only [wht, sumBVec, bvecChi, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    rw [wht_eq_sum_chi (fun u => f (.cons false u)) s,
        wht_eq_sum_chi (fun u => f (.cons true u)) s]
  | _ + 1, f, .cons true s => by
    simp only [wht, sumBVec, bvecChi, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    rw [wht_eq_sum_chi (fun u => f (.cons false u)) s,
        wht_eq_sum_chi (fun u => f (.cons true u)) s]
    have hneg :
        sumBVec (fun u => f (.cons true u) * (-1 * bvecChi u s)) =
        -1 * sumBVec (fun u => f (.cons true u) * bvecChi u s) := by
      rw [← sumBVec_mul_left]
      apply sumBVec_congr
      intro u
      rw [← Int.mul_assoc, Int.mul_comm (f (.cons true u)) (-1), Int.mul_assoc]
    rw [hneg]
    omega

theorem wht_involution_universal : ∀ {n : Nat} (f : BVec n → Int) (x : BVec n),
    wht (wht f) x = ((2 ^ n : Nat) : Int) * f x
  | 0, f, .nil => by simp only [wht, Nat.pow_zero, Int.natCast_one, Int.one_mul]
  | n + 1, f, .cons false u => by
    simp only [wht]
    rw [wht_add, wht_sub,
        wht_involution_universal (fun v => f (.cons false v)) u,
        wht_involution_universal (fun v => f (.cons true v)) u,
        Nat.pow_succ, Int.natCast_mul]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2, Int.mul_comm ((2 ^ n : Nat) : Int) 2, Int.mul_assoc]
    omega
  | n + 1, f, .cons true u => by
    simp only [wht]
    rw [wht_add, wht_sub,
        wht_involution_universal (fun v => f (.cons false v)) u,
        wht_involution_universal (fun v => f (.cons true v)) u,
        Nat.pow_succ, Int.natCast_mul]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2, Int.mul_comm ((2 ^ n : Nat) : Int) 2, Int.mul_assoc]
    omega

theorem wht_plancherel_universal : ∀ {n : Nat} (f g : BVec n → Int),
    sumBVec (fun s => wht f s * wht g s) =
    ((2 ^ n : Nat) : Int) * sumBVec (fun x => f x * g x)
  | 0, f, g => by simp only [sumBVec, wht, Nat.pow_zero, Int.natCast_one, Int.one_mul]
  | n + 1, f, g => by
    simp only [sumBVec, wht]
    have hcomb :
        sumBVec (fun s => (wht (fun u => f (.cons false u)) s + wht (fun u => f (.cons true u)) s) *
                          (wht (fun u => g (.cons false u)) s + wht (fun u => g (.cons true u)) s)) +
        sumBVec (fun s => (wht (fun u => f (.cons false u)) s - wht (fun u => f (.cons true u)) s) *
                          (wht (fun u => g (.cons false u)) s - wht (fun u => g (.cons true u)) s)) =
        2 * (sumBVec (fun s => wht (fun u => f (.cons false u)) s * wht (fun u => g (.cons false u)) s) +
             sumBVec (fun s => wht (fun u => f (.cons true u)) s * wht (fun u => g (.cons true u)) s)) := by
      rw [← sumBVec_add, ← sumBVec_add, ← sumBVec_mul_left]
      apply sumBVec_congr
      intro s
      have hring (a b c d : Int) : (a + b) * (c + d) + (a - b) * (c - d) = 2 * (a * c + b * d) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      exact hring _ _ _ _
    rw [hcomb,
        wht_plancherel_universal (fun u => f (.cons false u)) (fun u => g (.cons false u)),
        wht_plancherel_universal (fun u => f (.cons true u)) (fun u => g (.cons true u)),
        ← Int.mul_add, ← Int.mul_assoc, Nat.pow_succ, Int.natCast_mul, Int.mul_comm 2 ((2 ^ n : Nat) : Int)]
    rfl

theorem wht_parseval_universal {n : Nat} (f : BVec n → Int) :
    sumBVec (fun s => wht f s * wht f s) =
    ((2 ^ n : Nat) : Int) * sumBVec (fun x => f x * f x) :=
  wht_plancherel_universal f f

def xorConv {n : Nat} (f g : BVec n → Int) (y : BVec n) : Int :=
  sumBVec (fun x => f x * g (bvecXor y x))

theorem wht_xor_convolution_universal : ∀ {n : Nat} (f g : BVec n → Int) (s : BVec n),
    wht (xorConv f g) s = wht f s * wht g s
  | 0, f, g, .nil => by simp only [wht, xorConv, sumBVec, bvecXor]
  | _ + 1, f, g, .cons false s => by
    simp only [wht]
    have h0 : ∀ u, xorConv f g (.cons false u) =
        xorConv (fun v => f (.cons false v)) (fun v => g (.cons false v)) u +
        xorConv (fun v => f (.cons true v)) (fun v => g (.cons true v)) u := by
      intro u
      simp only [xorConv, sumBVec, bvecXor, Bool.false_xor]
    have h1 : ∀ u, xorConv f g (.cons true u) =
        xorConv (fun v => f (.cons false v)) (fun v => g (.cons true v)) u +
        xorConv (fun v => f (.cons true v)) (fun v => g (.cons false v)) u := by
      intro u
      simp only [xorConv, sumBVec, bvecXor, Bool.true_xor, Bool.not_false, Bool.not_true]
    rw [wht_congr h0, wht_congr h1, wht_add, wht_add,
        wht_xor_convolution_universal (fun v => f (.cons false v)) (fun v => g (.cons false v)) s,
        wht_xor_convolution_universal (fun v => f (.cons true v)) (fun v => g (.cons true v)) s,
        wht_xor_convolution_universal (fun v => f (.cons false v)) (fun v => g (.cons true v)) s,
        wht_xor_convolution_universal (fun v => f (.cons true v)) (fun v => g (.cons false v)) s]
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  | _ + 1, f, g, .cons true s => by
    simp only [wht]
    have h0 : ∀ u, xorConv f g (.cons false u) =
        xorConv (fun v => f (.cons false v)) (fun v => g (.cons false v)) u +
        xorConv (fun v => f (.cons true v)) (fun v => g (.cons true v)) u := by
      intro u
      simp only [xorConv, sumBVec, bvecXor, Bool.false_xor]
    have h1 : ∀ u, xorConv f g (.cons true u) =
        xorConv (fun v => f (.cons false v)) (fun v => g (.cons true v)) u +
        xorConv (fun v => f (.cons true v)) (fun v => g (.cons false v)) u := by
      intro u
      simp only [xorConv, sumBVec, bvecXor, Bool.true_xor, Bool.not_false, Bool.not_true]
    rw [wht_congr h0, wht_congr h1, wht_add, wht_add,
        wht_xor_convolution_universal (fun v => f (.cons false v)) (fun v => g (.cons false v)) s,
        wht_xor_convolution_universal (fun v => f (.cons true v)) (fun v => g (.cons true v)) s,
        wht_xor_convolution_universal (fun v => f (.cons false v)) (fun v => g (.cons true v)) s,
        wht_xor_convolution_universal (fun v => f (.cons true v)) (fun v => g (.cons false v)) s]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega

-- Universal Dirichlet Energy & Total Boolean Influence Identity
def dirichletEnergy : {n : Nat} → (BVec n → Int) → Int
  | 0, _ => 0
  | _ + 1, f =>
      dirichletEnergy (fun u => f (.cons false u)) +
      dirichletEnergy (fun u => f (.cons true u)) +
      2 * sumBVec (fun u => (f (.cons false u) - f (.cons true u)) *
                            (f (.cons false u) - f (.cons true u)))

def combBoundaryEdges : {n : Nat} → (BVec n → Int) → Int
  | 0, _ => 0
  | _ + 1, f =>
      combBoundaryEdges (fun u => f (.cons false u)) +
      combBoundaryEdges (fun u => f (.cons true u)) +
      2 * sumBVec (fun u => if f (.cons false u) = f (.cons true u) then 0 else 1)

-- Clean helper lemma for x*x = 1 in Int
theorem int_sq_eq_one_iff (x : Int) (h : x * x = 1) : x = 1 ∨ x = -1 := by
  have h1 : x * x - 1 = 0 := by omega
  have hfac : (x - 1) * (x + 1) = 0 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  rcases Int.mul_eq_zero.mp hfac with hl | hr
  · left; omega
  · right; omega

theorem dirichlet_eq_four_boundary : ∀ {n : Nat} (f : BVec n → Int),
    (∀ x, f x * f x = 1) → dirichletEnergy f = 4 * combBoundaryEdges f
  | 0, _, _ => rfl
  | _ + 1, f, hbool => by
    simp only [dirichletEnergy, combBoundaryEdges]
    rw [dirichlet_eq_four_boundary (fun u => f (.cons false u)) (fun u => hbool (.cons false u)),
        dirichlet_eq_four_boundary (fun u => f (.cons true u)) (fun u => hbool (.cons true u))]
    have hpair :
        sumBVec (fun u => (f (.cons false u) - f (.cons true u)) *
                          (f (.cons false u) - f (.cons true u))) =
        4 * sumBVec (fun u => if f (.cons false u) = f (.cons true u) then 0 else 1) := by
      rw [← sumBVec_mul_left]
      apply sumBVec_congr
      intro u
      have hb0 := int_sq_eq_one_iff (f (.cons false u)) (hbool (.cons false u))
      have hb1 := int_sq_eq_one_iff (f (.cons true u)) (hbool (.cons true u))
      rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;> rw [h0, h1] <;> decide
    rw [hpair]
    omega

theorem wht_dirichlet_energy_universal : ∀ {n : Nat} (f : BVec n → Int),
    4 * sumBVec (fun s => (bvecWeight s : Int) * (wht f s * wht f s)) =
    ((2 ^ n : Nat) : Int) * dirichletEnergy f
  | 0, f => by simp only [sumBVec, bvecWeight, dirichletEnergy, Int.natCast_zero, Int.zero_mul, Int.mul_zero]
  | n + 1, f => by
    simp only [sumBVec, bvecWeight, wht, dirichletEnergy]
    have hsplit :
        sumBVec (fun s => ((0 + bvecWeight s : Nat) : Int) *
            ((wht (fun u => f (.cons false u)) s + wht (fun u => f (.cons true u)) s) *
             (wht (fun u => f (.cons false u)) s + wht (fun u => f (.cons true u)) s))) +
        sumBVec (fun s => ((1 + bvecWeight s : Nat) : Int) *
            ((wht (fun u => f (.cons false u)) s - wht (fun u => f (.cons true u)) s) *
             (wht (fun u => f (.cons false u)) s - wht (fun u => f (.cons true u)) s))) =
        2 * (sumBVec (fun s => (bvecWeight s : Int) *
                (wht (fun u => f (.cons false u)) s * wht (fun u => f (.cons false u)) s)) +
             sumBVec (fun s => (bvecWeight s : Int) *
                (wht (fun u => f (.cons true u)) s * wht (fun u => f (.cons true u)) s))) +
        sumBVec (fun s =>
            wht (fun u => f (.cons false u) - f (.cons true u)) s *
            wht (fun u => f (.cons false u) - f (.cons true u)) s) := by
      have hterm :
          sumBVec (fun s =>
            wht (fun u => f (.cons false u) - f (.cons true u)) s *
            wht (fun u => f (.cons false u) - f (.cons true u)) s) =
          sumBVec (fun s =>
            (wht (fun u => f (.cons false u)) s - wht (fun u => f (.cons true u)) s) *
            (wht (fun u => f (.cons false u)) s - wht (fun u => f (.cons true u)) s)) := by
        apply sumBVec_congr
        intro s
        rw [wht_sub]
      rw [hterm, ← sumBVec_add, ← sumBVec_add, ← sumBVec_mul_left, ← sumBVec_add]
      apply sumBVec_congr
      intro s
      have h0 : ((0 + bvecWeight s : Nat) : Int) = (bvecWeight s : Int) := by omega
      have h1 : ((1 + bvecWeight s : Nat) : Int) = 1 + (bvecWeight s : Int) := by omega
      rw [h0, h1]
      have halg (w a b : Int) :
          w * ((a + b) * (a + b)) + (1 + w) * ((a - b) * (a - b)) =
          2 * (w * (a * a) + w * (b * b)) + (a - b) * (a - b) := by
        have hpar : (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
          omega
        rw [Int.add_mul 1 w ((a - b) * (a - b)), Int.one_mul,
            ← Int.add_assoc, Int.add_comm (w * ((a + b) * (a + b))) ((a - b) * (a - b)),
            Int.add_assoc, ← Int.mul_add, hpar, Int.mul_add, Int.mul_add]
        have hcomm : w * (2 * (a * a)) = 2 * (w * (a * a)) := by
          rw [← Int.mul_assoc, Int.mul_comm w 2, Int.mul_assoc]
        have hcomm2 : w * (2 * (b * b)) = 2 * (w * (b * b)) := by
          rw [← Int.mul_assoc, Int.mul_comm w 2, Int.mul_assoc]
        rw [Int.mul_add, hcomm, hcomm2]
        omega
      exact halg _ _ _
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hsplit, wht_parseval_universal (fun u => f (.cons false u) - f (.cons true u))]
    have ih0 := wht_dirichlet_energy_universal (fun u => f (.cons false u))
    have ih1 := wht_dirichlet_energy_universal (fun u => f (.cons true u))
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
      rw [Nat.pow_succ, Int.natCast_mul]
      have h2 : ((2 : Nat) : Int) = 2 := rfl
      rw [h2, Int.mul_comm]
    rw [hpow]
    have hmul_dist :
        2 * ((2 ^ n : Nat) : Int) *
          ((dirichletEnergy (fun u => f (.cons false u)) + dirichletEnergy (fun u => f (.cons true u))) +
           2 * sumBVec (fun u => (f (.cons false u) - f (.cons true u)) * (f (.cons false u) - f (.cons true u)))) =
        2 * (((2 ^ n : Nat) : Int) * dirichletEnergy (fun u => f (.cons false u)) +
             ((2 ^ n : Nat) : Int) * dirichletEnergy (fun u => f (.cons true u))) +
        4 * (((2 ^ n : Nat) : Int) *
             sumBVec (fun u => (f (.cons false u) - f (.cons true u)) * (f (.cons false u) - f (.cons true u)))) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_assoc 2 ((2 ^ n : Nat) : Int),
          Int.mul_assoc 2 ((2 ^ n : Nat) : Int), Int.mul_assoc 2 ((2 ^ n : Nat) : Int)]
      have h4 : 2 * (((2 ^ n : Nat) : Int) * (2 * sumBVec (fun u => (f (.cons false u) - f (.cons true u)) *
                    (f (.cons false u) - f (.cons true u))))) =
                4 * (((2 ^ n : Nat) : Int) * sumBVec (fun u => (f (.cons false u) - f (.cons true u)) *
                    (f (.cons false u) - f (.cons true u)))) := by
        rw [← Int.mul_assoc ((2 ^ n : Nat) : Int) 2, Int.mul_comm ((2 ^ n : Nat) : Int) 2,
            Int.mul_assoc 2 ((2 ^ n : Nat) : Int), ← Int.mul_assoc 2 2]
        rfl
      rw [h4, Int.mul_add 2]
    rw [hmul_dist]
    omega

theorem wht_boolean_influence_universal {n : Nat} (f : BVec n → Int)
    (hbool : ∀ x, f x * f x = 1) :
    sumBVec (fun s => (bvecWeight s : Int) * (wht f s * wht f s)) =
    ((2 ^ n : Nat) : Int) * combBoundaryEdges f := by
  have h1 := wht_dirichlet_energy_universal f
  rw [dirichlet_eq_four_boundary f hbool, ← Int.mul_assoc,
      Int.mul_comm ((2 ^ n : Nat) : Int) 4, Int.mul_assoc] at h1
  omega

-- ============================================================================
-- Section 4: Universal Donoho–Stark Discrete Uncertainty Principle & Saturation
-- ============================================================================

def suppCount : {n : Nat} → (BVec n → Int) → Nat
  | 0, f => if f .nil = 0 then 0 else 1
  | _ + 1, f => suppCount (fun u => f (.cons false u)) + suppCount (fun u => f (.cons true u))

def bvecToList : {n : Nat} → (BVec n → Nat) → List Nat
  | 0, f => [f .nil]
  | _ + 1, f => bvecToList (fun u => f (.cons false u)) ++ bvecToList (fun u => f (.cons true u))

def listSum : List Nat → Nat
  | [] => 0
  | a :: t => a + listSum t

def listSumSq : List Nat → Nat
  | [] => 0
  | a :: t => a * a + listSumSq t

def listNonzero : List Nat → Nat
  | [] => 0
  | a :: t => (if a = 0 then 0 else 1) + listNonzero t

theorem listSum_append (l1 l2 : List Nat) : listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, listSum, Nat.zero_add]
  | cons a t ih => simp only [List.cons_append, listSum, ih, Nat.add_assoc]

theorem listSumSq_append (l1 l2 : List Nat) : listSumSq (l1 ++ l2) = listSumSq l1 + listSumSq l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, listSumSq, Nat.zero_add]
  | cons a t ih => simp only [List.cons_append, listSumSq, ih, Nat.add_assoc]

theorem listNonzero_append (l1 l2 : List Nat) :
    listNonzero (l1 ++ l2) = listNonzero l1 + listNonzero l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, listNonzero, Nat.zero_add]
  | cons a t ih => simp only [List.cons_append, listNonzero, ih, Nat.add_assoc]

theorem list_cauchy_schwarz_support (l : List Nat) :
    listSum l * listSum l ≤ listNonzero l * listSumSq l := by
  induction l with
  | nil => simp only [listSum, listNonzero, listSumSq, Nat.mul_zero, Nat.le_refl]
  | cons a t ih =>
    simp only [listSum, listNonzero, listSumSq]
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte, Nat.zero_add, Nat.zero_mul]
      exact ih
    · simp only [ha, ↓reduceIte]
      let S := listSum t
      let c := listNonzero t
      let Q := listSumSq t
      have hih_s : S * S ≤ c * Q := ih
      by_cases hc : c = 0
      · have hS0 : S = 0 := by
          rw [hc, Nat.zero_mul] at hih_s
          have h0 : S * S = 0 := Nat.eq_zero_of_le_zero hih_s
          rcases Nat.mul_eq_zero.mp h0 with h | h <;> exact h
        change (a + S) * (a + S) ≤ (1 + c) * (a * a + Q)
        rw [hc, hS0]
        simp only [Nat.add_zero, Nat.one_mul]
        exact Nat.le_add_right _ _
      · have hcpos : (0 : Int) < (c : Int) := by omega
        have hih_int : (S : Int) * (S : Int) ≤ (c : Int) * (Q : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_mul]
          exact Int.ofNat_le.mpr hih_s
        have hsq_nonneg : (0 : Int) ≤ ((c : Int) * (a : Int) - (S : Int)) * ((c : Int) * (a : Int) - (S : Int)) := by
          let z : Int := (c : Int) * (a : Int) - (S : Int)
          change 0 ≤ z * z
          cases z with
          | ofNat n =>
            simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul]
            exact Int.natCast_nonneg _
          | negSucc n =>
            have h1 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
            rw [h1, Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.natCast_mul]
            exact Int.natCast_nonneg _
        have hid :
            (c : Int) * (((1 + (c : Int)) * ((a : Int) * (a : Int) + (Q : Int))) -
                         (((a : Int) + (S : Int)) * ((a : Int) + (S : Int)))) =
            ((c : Int) + 1) * ((c : Int) * (Q : Int) - (S : Int) * (S : Int)) +
            ((c : Int) * (a : Int) - (S : Int)) * ((c : Int) * (a : Int) - (S : Int)) := by
          have expand_l :
              (c : Int) * (((1 + (c : Int)) * ((a : Int) * (a : Int) + (Q : Int))) -
                           (((a : Int) + (S : Int)) * ((a : Int) + (S : Int)))) =
              (c : Int) * (c : Int) * (a : Int) * (a : Int) - 2 * (c : Int) * (a : Int) * (S : Int) +
              (c : Int) * (Q : Int) + (c : Int) * (c : Int) * (Q : Int) - (c : Int) * (S : Int) * (S : Int) := by
            simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_assoc]
            have hca : (a : Int) * (S : Int) = (S : Int) * (a : Int) := Int.mul_comm _ _
            have h1 : (c : Int) * ((S : Int) * (a : Int)) = (c : Int) * ((a : Int) * (S : Int)) := by rw [hca]
            rw [h1]
            omega
          have expand_r :
              ((c : Int) + 1) * ((c : Int) * (Q : Int) - (S : Int) * (S : Int)) +
              ((c : Int) * (a : Int) - (S : Int)) * ((c : Int) * (a : Int) - (S : Int)) =
              (c : Int) * (c : Int) * (a : Int) * (a : Int) - 2 * (c : Int) * (a : Int) * (S : Int) +
              (c : Int) * (Q : Int) + (c : Int) * (c : Int) * (Q : Int) - (c : Int) * (S : Int) * (S : Int) := by
            simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_assoc]
            have h1 : (a : Int) * ((c : Int) * (a : Int)) = (c : Int) * ((a : Int) * (a : Int)) := by
              rw [← Int.mul_assoc, Int.mul_comm (a : Int) (c : Int), Int.mul_assoc]
            have h2 : (S : Int) * ((c : Int) * (a : Int)) = (c : Int) * ((a : Int) * (S : Int)) := by
              rw [← Int.mul_assoc, Int.mul_comm (S : Int) (c : Int), Int.mul_assoc, Int.mul_comm (S : Int) (a : Int)]
            rw [h1, h2]
            omega
          rw [expand_l, expand_r]
        have hterm1 : (0 : Int) ≤ ((c : Int) + 1) * ((c : Int) * (Q : Int) - (S : Int) * (S : Int)) :=
          Int.mul_nonneg (by omega) (by omega)
        have hprod_nonneg :
            (0 : Int) ≤ (c : Int) * (((1 + (c : Int)) * ((a : Int) * (a : Int) + (Q : Int))) -
                                     (((a : Int) + (S : Int)) * ((a : Int) + (S : Int)))) := by
          rw [hid]
          omega
        have hdiff_nonneg :
            (0 : Int) ≤ (1 + (c : Int)) * ((a : Int) * (a : Int) + (Q : Int)) -
                        ((a : Int) + (S : Int)) * ((a : Int) + (S : Int)) := by
          by_cases hneg : (1 + (c : Int)) * ((a : Int) * (a : Int) + (Q : Int)) -
                          ((a : Int) + (S : Int)) * ((a : Int) + (S : Int)) < 0
          · have hprod_neg : (c : Int) * (((1 + (c : Int)) * ((a : Int) * (a : Int) + (Q : Int))) -
                             (((a : Int) + (S : Int)) * ((a : Int) + (S : Int)))) < 0 :=
              Int.mul_neg_of_pos_of_neg hcpos hneg
            omega
          · omega
        have hnat : (((a + S) * (a + S) : Nat) : Int) ≤ (((1 + c) * (a * a + Q) : Nat) : Int) := by
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
          omega
        exact Int.ofNat_le.mp hnat

theorem sumBVecNat_eq_listSum : ∀ {n : Nat} (f : BVec n → Nat),
    sumBVecNat f = listSum (bvecToList f)
  | 0, f => by simp only [sumBVecNat, bvecToList, listSum, Nat.add_zero]
  | _ + 1, f => by
    simp only [sumBVecNat, bvecToList, listSum_append]
    rw [sumBVecNat_eq_listSum (fun u => f (.cons false u)),
        sumBVecNat_eq_listSum (fun u => f (.cons true u))]

theorem sumBVecNat_sq_eq_listSumSq : ∀ {n : Nat} (f : BVec n → Nat),
    sumBVecNat (fun x => f x * f x) = listSumSq (bvecToList f)
  | 0, f => by simp only [sumBVecNat, bvecToList, listSumSq, Nat.add_zero]
  | _ + 1, f => by
    simp only [sumBVecNat, bvecToList, listSumSq_append]
    rw [sumBVecNat_sq_eq_listSumSq (fun u => f (.cons false u)),
        sumBVecNat_sq_eq_listSumSq (fun u => f (.cons true u))]

theorem suppCount_eq_listNonzero : ∀ {n : Nat} (f : BVec n → Int),
    suppCount f = listNonzero (bvecToList (fun x => (f x).natAbs))
  | 0, f => by
    simp only [suppCount, bvecToList, listNonzero, Nat.add_zero]
    by_cases h : f .nil = 0
    · simp only [h, Int.natAbs_zero, ↓reduceIte]
    · have hna : (f .nil).natAbs ≠ 0 := fun hz => h (Int.natAbs_eq_zero.mp hz)
      simp only [h, hna, ↓reduceIte]
  | _ + 1, f => by
    simp only [suppCount, bvecToList, listNonzero_append]
    rw [suppCount_eq_listNonzero (fun u => f (.cons false u)),
        suppCount_eq_listNonzero (fun u => f (.cons true u))]

theorem bvec_cauchy_schwarz_support {n : Nat} (f : BVec n → Int) :
    sumBVecNat (fun x => (f x).natAbs) * sumBVecNat (fun x => (f x).natAbs) ≤
    suppCount f * sumBVecNat (fun x => (f x).natAbs * (f x).natAbs) := by
  rw [sumBVecNat_eq_listSum, sumBVecNat_sq_eq_listSumSq, suppCount_eq_listNonzero]
  exact list_cauchy_schwarz_support _

theorem wht_natAbs_le_l1 : ∀ {n : Nat} (f : BVec n → Int) (s : BVec n),
    (wht f s).natAbs ≤ sumBVecNat (fun x => (f x).natAbs)
  | 0, f, .nil => by simp only [wht, sumBVecNat, Nat.le_refl]
  | _ + 1, f, .cons false s => by
    simp only [wht, sumBVecNat]
    have h0 := wht_natAbs_le_l1 (fun u => f (.cons false u)) s
    have h1 := wht_natAbs_le_l1 (fun u => f (.cons true u)) s
    have htri := Int.natAbs_add_le (wht (fun u => f (.cons false u)) s)
                                   (wht (fun u => f (.cons true u)) s)
    omega
  | _ + 1, f, .cons true s => by
    simp only [wht, sumBVecNat]
    have h0 := wht_natAbs_le_l1 (fun u => f (.cons false u)) s
    have h1 := wht_natAbs_le_l1 (fun u => f (.cons true u)) s
    have htri : (wht (fun u => f (.cons false u)) s - wht (fun u => f (.cons true u)) s).natAbs ≤
                (wht (fun u => f (.cons false u)) s).natAbs + (wht (fun u => f (.cons true u)) s).natAbs := by
      have hsub : wht (fun u => f (.cons false u)) s - wht (fun u => f (.cons true u)) s =
                  wht (fun u => f (.cons false u)) s + -(wht (fun u => f (.cons true u)) s) := rfl
      rw [hsub]
      have := Int.natAbs_add_le (wht (fun u => f (.cons false u)) s) (-(wht (fun u => f (.cons true u)) s))
      rw [Int.natAbs_neg] at this
      exact this
    omega

theorem sumBVecNat_sq_le_supp_mul_bound : ∀ {n : Nat} (g : BVec n → Int) (M : Nat),
    (∀ s, (g s).natAbs ≤ M) →
    sumBVecNat (fun s => (g s).natAbs * (g s).natAbs) ≤ suppCount g * (M * M)
  | 0, g, M, hM => by
    simp only [sumBVecNat, suppCount]
    by_cases hg : g .nil = 0
    · simp only [hg, Int.natAbs_zero, Nat.mul_zero, ↓reduceIte, Nat.zero_mul, Nat.le_refl]
    · simp only [hg, ↓reduceIte, Nat.one_mul]
      exact Nat.mul_le_mul (hM .nil) (hM .nil)
  | _ + 1, g, M, hM => by
    simp only [sumBVecNat, suppCount, Nat.add_mul]
    have h0 := sumBVecNat_sq_le_supp_mul_bound (fun u => g (.cons false u)) M (fun u => hM (.cons false u))
    have h1 := sumBVecNat_sq_le_supp_mul_bound (fun u => g (.cons true u)) M (fun u => hM (.cons true u))
    omega

theorem int_mul_self_eq_natAbs (x : Int) :
    x * x = ((x.natAbs * x.natAbs : Nat) : Int) := by
  cases x with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, Int.natCast_mul]
  | negSucc n =>
    have h1 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    have h2 : (Int.negSucc n).natAbs = n + 1 := rfl
    rw [h2, h1, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.natCast_mul]

theorem sumBVec_sq_eq_natCast : ∀ {n : Nat} (f : BVec n → Int),
    sumBVec (fun x => f x * f x) = (sumBVecNat (fun x => (f x).natAbs * (f x).natAbs) : Int)
  | 0, f => by
    simp only [sumBVec, sumBVecNat]
    exact int_mul_self_eq_natAbs (f .nil)
  | _ + 1, f => by
    simp only [sumBVec, sumBVecNat, Int.natCast_add]
    rw [sumBVec_sq_eq_natCast (fun u => f (.cons false u)),
        sumBVec_sq_eq_natCast (fun u => f (.cons true u))]

theorem sumBVecNat_sq_pos_of_exists : ∀ {n : Nat} (f : BVec n → Int),
    (∃ x, f x ≠ 0) → 0 < sumBVecNat (fun x => (f x).natAbs * (f x).natAbs)
  | 0, f, ⟨.nil, hx⟩ => by
    simp only [sumBVecNat]
    have hna : 0 < (f .nil).natAbs := Nat.pos_of_ne_zero (fun hz => hx (Int.natAbs_eq_zero.mp hz))
    exact Nat.mul_pos hna hna
  | _ + 1, f, ⟨.cons false u, hx⟩ => by
    simp only [sumBVecNat]
    have h0 := sumBVecNat_sq_pos_of_exists (fun v => f (.cons false v)) ⟨u, hx⟩
    omega
  | _ + 1, f, ⟨.cons true u, hx⟩ => by
    simp only [sumBVecNat]
    have h1 := sumBVecNat_sq_pos_of_exists (fun v => f (.cons true v)) ⟨u, hx⟩
    omega

theorem donoho_stark_uncertainty_universal {n : Nat} (f : BVec n → Int)
    (hnonzero : ∃ x, f x ≠ 0) :
    2 ^ n ≤ suppCount f * suppCount (wht f) := by
  let E := sumBVecNat (fun x => (f x).natAbs * (f x).natAbs)
  let M := sumBVecNat (fun x => (f x).natAbs)
  have hEpos : 0 < E := sumBVecNat_sq_pos_of_exists f hnonzero
  have hpar_int := wht_parseval_universal f
  rw [sumBVec_sq_eq_natCast (wht f), sumBVec_sq_eq_natCast f] at hpar_int
  have hpar : sumBVecNat (fun s => (wht f s).natAbs * (wht f s).natAbs) = 2 ^ n * E := by
    rw [← Int.natCast_mul] at hpar_int
    exact Int.ofNat.inj hpar_int
  have hbound1 : sumBVecNat (fun s => (wht f s).natAbs * (wht f s).natAbs) ≤
                 suppCount (wht f) * (M * M) :=
    sumBVecNat_sq_le_supp_mul_bound (wht f) M (wht_natAbs_le_l1 f)
  have hcs : M * M ≤ suppCount f * E := bvec_cauchy_schwarz_support f
  have hbound2 : suppCount (wht f) * (M * M) ≤ suppCount (wht f) * (suppCount f * E) :=
    Nat.mul_le_mul_left _ hcs
  have hcomb : 2 ^ n * E ≤ (suppCount f * suppCount (wht f)) * E := by
    rw [← hpar]
    have hcomm : suppCount (wht f) * (suppCount f * E) = (suppCount f * suppCount (wht f)) * E := by
      rw [← Nat.mul_assoc, Nat.mul_comm (suppCount (wht f)) (suppCount f)]
    rw [← hcomm]
    exact Nat.le_trans hbound1 hbound2
  exact Nat.le_of_mul_le_mul_right hcomb hEpos

-- Exact Fin (2^n) bridge so Donoho-Stark also holds directly on Fin (2^n) → Int
def bvecToNat : {n : Nat} → BVec n → Nat
  | 0, .nil => 0
  | _ + 1, .cons b u => (if b then 1 else 0) + 2 * bvecToNat u

theorem bvecToNat_lt : ∀ {n : Nat} (u : BVec n), bvecToNat u < 2 ^ n
  | 0, .nil => by simp only [bvecToNat, Nat.pow_zero]; omega
  | n + 1, .cons b u => by
    simp only [bvecToNat, Nat.pow_succ]
    have ih := bvecToNat_lt u
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

def natToBVec : (n : Nat) → Nat → BVec n
  | 0, _ => .nil
  | n + 1, k => .cons (k % 2 == 1) (natToBVec n (k / 2))

theorem bvecToNat_natToBVec_exact : ∀ (n k : Nat), k < 2 ^ n → bvecToNat (natToBVec n k) = k
  | 0, k, hk => by simp only [bvecToNat, natToBVec, Nat.pow_zero] at *; omega
  | n + 1, k, hk => by
    simp only [natToBVec, bvecToNat]
    have hdiv : k / 2 < 2 ^ n := by rw [Nat.pow_succ] at hk; omega
    rw [bvecToNat_natToBVec_exact n (k / 2) hdiv]
    by_cases hmod : k % 2 = 1
    · simp only [hmod, beq_self_eq_true, ↓reduceIte]; omega
    · have hne : (k % 2 == 1) = false := by
        cases h : (k % 2 == 1)
        · rfl
        · exact False.elim (hmod (beq_iff_eq.mp h))
      simp only [hne, Bool.false_eq_true, ↓reduceIte]; omega

def finToBVecFn {n : Nat} (f : Fin (2 ^ n) → Int) (u : BVec n) : Int :=
  f ⟨bvecToNat u, bvecToNat_lt u⟩

def whtFin {n : Nat} (f : Fin (2 ^ n) → Int) (s : Fin (2 ^ n)) : Int :=
  wht (finToBVecFn f) (natToBVec n s.val)

def suppFin {n : Nat} (f : Fin (2 ^ n) → Int) : Nat :=
  suppCount (finToBVecFn f)

theorem finToBVecFn_whtFin {n : Nat} (f : Fin (2 ^ n) → Int) (u : BVec n) :
    finToBVecFn (whtFin f) u = wht (finToBVecFn f) u := by
  simp only [finToBVecFn, whtFin]
  congr 1
  exact natToBVec_bvecToNat u
where
  natToBVec_bvecToNat : ∀ {m : Nat} (v : BVec m), natToBVec m (bvecToNat v) = v
    | 0, .nil => rfl
    | _ + 1, .cons false v => by
      simp only [bvecToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, natToBVec]
      have hmod : (2 * bvecToNat v) % 2 = 0 := by omega
      have hdiv : (2 * bvecToNat v) / 2 = bvecToNat v := by omega
      simp only [hmod, hdiv]
      exact congrArg (BVec.cons false) (natToBVec_bvecToNat v)
    | _ + 1, .cons true v => by
      simp only [bvecToNat, ↓reduceIte, natToBVec]
      have hmod : (1 + 2 * bvecToNat v) % 2 = 1 := by omega
      have hdiv : (1 + 2 * bvecToNat v) / 2 = bvecToNat v := by omega
      simp only [hmod, hdiv, beq_self_eq_true]
      exact congrArg (BVec.cons true) (natToBVec_bvecToNat v)

theorem suppCount_congr : ∀ {n : Nat} {f g : BVec n → Int} (_ : ∀ x, f x = g x),
    suppCount f = suppCount g
  | 0, _, _, h => by simp only [suppCount, h .nil]
  | _ + 1, _, _, h => by
    simp only [suppCount]
    rw [suppCount_congr (fun u => h (.cons false u)),
        suppCount_congr (fun u => h (.cons true u))]

theorem donoho_stark_uncertainty_fin (n : Nat) (f : Fin (2 ^ n) → Int)
    (hnonzero : ∃ i : Fin (2 ^ n), f i ≠ 0) :
    2 ^ n ≤ suppFin f * suppFin (whtFin f) := by
  rcases hnonzero with ⟨⟨k, hk⟩, hfk⟩
  have hnz : ∃ u : BVec n, finToBVecFn f u ≠ 0 := by
    refine ⟨natToBVec n k, ?_⟩
    simp only [finToBVecFn]
    have heq : (⟨bvecToNat (natToBVec n k), bvecToNat_lt _⟩ : Fin (2 ^ n)) = ⟨k, hk⟩ := by
      apply Fin.ext
      exact bvecToNat_natToBVec_exact n k hk
    rw [heq]
    exact hfk
  have hmain := donoho_stark_uncertainty_universal (finToBVecFn f) hnz
  simp only [suppFin]
  rw [suppCount_congr (finToBVecFn_whtFin f)]
  exact hmain

-- Universal Exact Saturation Families (|supp f| * |supp (wht f)| == 2^n)
def deltaBVec {n : Nat} (x0 : BVec n) (x : BVec n) : Int :=
  if x = x0 then 1 else 0

theorem suppCount_delta : ∀ {n : Nat} (x0 : BVec n), suppCount (deltaBVec x0) = 1
  | 0, .nil => by simp only [suppCount, deltaBVec, ↓reduceIte]; decide
  | _ + 1, .cons false u => by
    simp only [suppCount]
    have h0 : suppCount (fun v => deltaBVec (.cons false u) (.cons false v)) = 1 := by
      rw [suppCount_congr (g := deltaBVec u) (fun v => by
        simp only [deltaBVec]
        by_cases h : v = u
        · subst h; simp only [↓reduceIte]
        · have hne : BVec.cons false v ≠ BVec.cons false u := fun heq => h (BVec.cons.inj heq).2
          simp only [h, hne, ↓reduceIte])]
      exact suppCount_delta u
    have h1 : suppCount (fun v => deltaBVec (.cons false u) (.cons true v)) = 0 := by
      rw [suppCount_congr (g := fun _ => 0) (fun v => by
        simp only [deltaBVec]
        have hne : BVec.cons true v ≠ BVec.cons false u := fun heq => by cases heq
        simp only [hne, ↓reduceIte])]
      exact suppCount_zero _
    omega
  | _ + 1, .cons true u => by
    simp only [suppCount]
    have h0 : suppCount (fun v => deltaBVec (.cons true u) (.cons false v)) = 0 := by
      rw [suppCount_congr (g := fun _ => 0) (fun v => by
        simp only [deltaBVec]
        have hne : BVec.cons false v ≠ BVec.cons true u := fun heq => by cases heq
        simp only [hne, ↓reduceIte])]
      exact suppCount_zero _
    have h1 : suppCount (fun v => deltaBVec (.cons true u) (.cons true v)) = 1 := by
      rw [suppCount_congr (g := deltaBVec u) (fun v => by
        simp only [deltaBVec]
        by_cases h : v = u
        · subst h; simp only [↓reduceIte]
        · have hne : BVec.cons true v ≠ BVec.cons true u := fun heq => h (BVec.cons.inj heq).2
          simp only [h, hne, ↓reduceIte])]
      exact suppCount_delta u
    omega
where
  suppCount_zero : ∀ (m : Nat), suppCount (n := m) (fun _ => 0) = 0
    | 0 => by simp only [suppCount, ↓reduceIte]
    | m + 1 => by simp only [suppCount, suppCount_zero m]

theorem suppCount_const_nonzero : ∀ (n : Nat) (c : Int), c ≠ 0 →
    suppCount (n := n) (fun _ => c) = 2 ^ n
  | 0, c, hc => by simp only [suppCount, hc, ↓reduceIte, Nat.pow_zero]
  | n + 1, c, hc => by
    simp only [suppCount, suppCount_const_nonzero n c hc, Nat.pow_succ]
    omega

theorem wht_delta_eq_chi : ∀ {n : Nat} (x0 s : BVec n),
    wht (deltaBVec x0) s = bvecChi x0 s
  | 0, .nil, .nil => by simp only [wht, deltaBVec, bvecChi, ↓reduceIte]
  | _ + 1, .cons false u, .cons false s => by
    simp only [wht, bvecChi, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    have h0 : wht (fun v => deltaBVec (.cons false u) (.cons false v)) s = wht (deltaBVec u) s :=
      wht_congr (fun v => by
        simp only [deltaBVec]
        by_cases h : v = u
        · subst h; simp only [↓reduceIte]
        · have hne : BVec.cons false v ≠ BVec.cons false u := fun heq => h (BVec.cons.inj heq).2
          simp only [h, hne, ↓reduceIte]) s
    have h1 : wht (fun v => deltaBVec (.cons false u) (.cons true v)) s = wht (fun _ => 0) s :=
      wht_congr (fun v => by
        simp only [deltaBVec]
        have hne : BVec.cons true v ≠ BVec.cons false u := fun heq => by cases heq
        simp only [hne, ↓reduceIte]) s
    rw [h0, h1, wht_delta_eq_chi u s, wht_zero, Int.add_zero]
  | _ + 1, .cons false u, .cons true s => by
    simp only [wht, bvecChi, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    have h0 : wht (fun v => deltaBVec (.cons false u) (.cons false v)) s = wht (deltaBVec u) s :=
      wht_congr (fun v => by
        simp only [deltaBVec]
        by_cases h : v = u
        · subst h; simp only [↓reduceIte]
        · have hne : BVec.cons false v ≠ BVec.cons false u := fun heq => h (BVec.cons.inj heq).2
          simp only [h, hne, ↓reduceIte]) s
    have h1 : wht (fun v => deltaBVec (.cons false u) (.cons true v)) s = wht (fun _ => 0) s :=
      wht_congr (fun v => by
        simp only [deltaBVec]
        have hne : BVec.cons true v ≠ BVec.cons false u := fun heq => by cases heq
        simp only [hne, ↓reduceIte]) s
    rw [h0, h1, wht_delta_eq_chi u s, wht_zero, Int.sub_zero]
  | _ + 1, .cons true u, .cons false s => by
    simp only [wht, bvecChi, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    have h0 : wht (fun v => deltaBVec (.cons true u) (.cons false v)) s = wht (fun _ => 0) s :=
      wht_congr (fun v => by
        simp only [deltaBVec]
        have hne : BVec.cons false v ≠ BVec.cons true u := fun heq => by cases heq
        simp only [hne, ↓reduceIte]) s
    have h1 : wht (fun v => deltaBVec (.cons true u) (.cons true v)) s = wht (deltaBVec u) s :=
      wht_congr (fun v => by
        simp only [deltaBVec]
        by_cases h : v = u
        · subst h; simp only [↓reduceIte]
        · have hne : BVec.cons true v ≠ BVec.cons true u := fun heq => h (BVec.cons.inj heq).2
          simp only [h, hne, ↓reduceIte]) s
    rw [h0, h1, wht_delta_eq_chi u s, wht_zero, Int.zero_add]
  | _ + 1, .cons true u, .cons true s => by
    simp only [wht, bvecChi, Bool.true_and, ↓reduceIte]
    have h0 : wht (fun v => deltaBVec (.cons true u) (.cons false v)) s = wht (fun _ => 0) s :=
      wht_congr (fun v => by
        simp only [deltaBVec]
        have hne : BVec.cons false v ≠ BVec.cons true u := fun heq => by cases heq
        simp only [hne, ↓reduceIte]) s
    have h1 : wht (fun v => deltaBVec (.cons true u) (.cons true v)) s = wht (deltaBVec u) s :=
      wht_congr (fun v => by
        simp only [deltaBVec]
        by_cases h : v = u
        · subst h; simp only [↓reduceIte]
        · have hne : BVec.cons true v ≠ BVec.cons true u := fun heq => h (BVec.cons.inj heq).2
          simp only [h, hne, ↓reduceIte]) s
    rw [h0, h1, wht_delta_eq_chi u s, wht_zero]
    omega
where
  wht_zero : ∀ {m : Nat} (t : BVec m), wht (fun _ => 0) t = 0
    | 0, .nil => rfl
    | _ + 1, .cons false t => by simp only [wht, wht_zero t, Int.add_zero]
    | _ + 1, .cons true t => by simp only [wht, wht_zero t, Int.sub_zero]

theorem bvecChi_nonzero : ∀ {n : Nat} (x s : BVec n), bvecChi x s ≠ 0
  | 0, .nil, .nil => by simp only [bvecChi]; decide
  | _ + 1, .cons a u, .cons b v => by
    simp only [bvecChi]
    have ih := bvecChi_nonzero u v
    cases a <;> cases b <;>
      simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Int.one_mul] <;>
      omega

theorem suppCount_all_nonzero : ∀ {n : Nat} (f : BVec n → Int),
    (∀ x, f x ≠ 0) → suppCount f = 2 ^ n
  | 0, f, hf => by simp only [suppCount, hf .nil, ↓reduceIte, Nat.pow_zero]
  | n + 1, f, hf => by
    simp only [suppCount,
      suppCount_all_nonzero (fun u => f (.cons false u)) (fun u => hf (.cons false u)),
      suppCount_all_nonzero (fun u => f (.cons true u)) (fun u => hf (.cons true u)),
      Nat.pow_succ]
    omega

theorem donoho_stark_sat_delta {n : Nat} (x0 : BVec n) :
    suppCount (deltaBVec x0) * suppCount (wht (deltaBVec x0)) = 2 ^ n := by
  rw [suppCount_delta, suppCount_congr (wht_delta_eq_chi x0),
      suppCount_all_nonzero (bvecChi x0) (bvecChi_nonzero x0), Nat.one_mul]

theorem wht_const_one : ∀ {n : Nat} (s : BVec n),
    wht (fun _ => 1) s = if s = bvecZero n then ((2 ^ n : Nat) : Int) else 0
  | 0, .nil => by simp only [wht, bvecZero, ↓reduceIte, Nat.pow_zero, Int.natCast_one]
  | n + 1, .cons false s => by
    simp only [wht, bvecZero]
    rw [wht_const_one s]
    by_cases hs : s = bvecZero n
    · subst hs
      simp only [↓reduceIte, Nat.pow_succ, Int.natCast_mul]
      have h2 : ((2 : Nat) : Int) = 2 := rfl
      rw [h2]; omega
    · have hne : BVec.cons false s ≠ BVec.cons false (bvecZero n) :=
        fun heq => hs (BVec.cons.inj heq).2
      simp only [hs, hne, ↓reduceIte, Int.add_zero]
  | n + 1, .cons true s => by
    simp only [wht, bvecZero]
    have hne : BVec.cons true s ≠ BVec.cons false (bvecZero n) := fun heq => by cases heq
    simp only [hne, ↓reduceIte, Int.sub_self]

theorem donoho_stark_sat_const (n : Nat) :
    suppCount (n := n) (fun _ => 1) * suppCount (wht (n := n) (fun _ => 1)) = 2 ^ n := by
  rw [suppCount_const_nonzero n 1 (by decide)]
  have h1 : suppCount (wht (n := n) (fun _ => 1)) = 1 := by
    have hpow_nz : ((2 ^ n : Nat) : Int) ≠ 0 := by
      have : 0 < 2 ^ n := Nat.pow_pos (by omega)
      omega
    have heq : suppCount (wht (n := n) (fun _ => 1)) = suppCount (deltaBVec (bvecZero n)) := by
      apply suppCount_congr_nz
      intro s
      rw [wht_const_one s]
      simp only [deltaBVec]
      by_cases hs : s = bvecZero n
      · simp only [hs, ↓reduceIte, hpow_nz]; decide
      · simp only [hs, ↓reduceIte]
    rw [heq, suppCount_delta]
  rw [h1, Nat.mul_one]
where
  suppCount_congr_nz : ∀ {m : Nat} {f g : BVec m → Int},
      (∀ x, (f x = 0) ↔ (g x = 0)) → suppCount f = suppCount g
    | 0, f, g, h => by
      simp only [suppCount]
      by_cases hf : f .nil = 0
      · have hg := (h .nil).mp hf
        simp only [hf, hg, ↓reduceIte]
      · have hg : g .nil ≠ 0 := fun hz => hf ((h .nil).mpr hz)
        simp only [hf, hg, ↓reduceIte]
    | _ + 1, f, g, h => by
      simp only [suppCount]
      rw [suppCount_congr_nz (fun u => h (.cons false u)),
          suppCount_congr_nz (fun u => h (.cons true u))]

-- Clean subspace indicator parameterized by (m, k) so (m + k) + 1 = m + (k + 1) definitionally!
def subInd : (m k : Nat) → BVec (m + k) → Int
  | m, 0, v => deltaBVec (bvecZero m) v
  | m, k + 1, .cons _ u => subInd m k u

theorem suppCount_subInd : ∀ (m k : Nat), suppCount (subInd m k) = 2 ^ k
  | m, 0 => by simp only [subInd, suppCount_delta, Nat.pow_zero]
  | m, k + 1 => by
    simp only [subInd, suppCount, suppCount_subInd m k, Nat.pow_succ]
    omega

theorem wht_subInd_supp : ∀ (m k : Nat), suppCount (wht (subInd m k)) = 2 ^ m
  | m, 0 => by
    simp only [subInd]
    rw [suppCount_congr (wht_delta_eq_chi (bvecZero m)),
        suppCount_all_nonzero _ (bvecChi_nonzero (bvecZero m))]
  | m, k + 1 => by
    simp only [suppCount, wht, subInd]
    change suppCount (fun s => wht (subInd m k) s + wht (subInd m k) s) +
           suppCount (fun s => wht (subInd m k) s - wht (subInd m k) s) = 2 ^ m
    have h0 : suppCount (fun s => wht (subInd m k) s + wht (subInd m k) s) =
              suppCount (wht (subInd m k)) := by
      apply suppCount_congr_double
      intro s
      constructor <;> intro h <;> omega
    have h1 : suppCount (fun s => wht (subInd m k) s - wht (subInd m k) s) = 0 := by
      rw [suppCount_congr (g := fun _ => 0) (fun s => Int.sub_self _)]
      exact suppCount_zero_helper _
    rw [h0, h1, Nat.add_zero, wht_subInd_supp m k]
where
  suppCount_congr_double : ∀ {n : Nat} {f g : BVec n → Int},
      (∀ x, (f x = 0) ↔ (g x = 0)) → suppCount f = suppCount g
    | 0, f, g, h => by
      simp only [suppCount]
      by_cases hf : f .nil = 0
      · have hg := (h .nil).mp hf; simp only [hf, hg, ↓reduceIte]
      · have hg : g .nil ≠ 0 := fun hz => hf ((h .nil).mpr hz); simp only [hf, hg, ↓reduceIte]
    | _ + 1, f, g, h => by
      simp only [suppCount]
      rw [suppCount_congr_double (fun u => h (.cons false u)),
          suppCount_congr_double (fun u => h (.cons true u))]
  suppCount_zero_helper : ∀ (n : Nat), suppCount (n := n) (fun _ => 0) = 0
    | 0 => by simp only [suppCount, ↓reduceIte]
    | n + 1 => by simp only [suppCount, suppCount_zero_helper n]

theorem donoho_stark_sat_subspace (m k : Nat) :
    suppCount (subInd m k) * suppCount (wht (subInd m k)) = 2 ^ (m + k) := by
  rw [suppCount_subInd, wht_subInd_supp, Nat.mul_comm, ← Nat.pow_add]

-- ============================================================================
-- Section 5: Universal Rothaus Bent-Function Inductive Construction
-- ============================================================================

def IsBent {n : Nat} (f : BVec n → Int) : Prop :=
  (∀ x, f x * f x = 1) ∧ (∀ s, wht f s * wht f s = ((2 ^ n : Nat) : Int))

def quad2 (b0 b1 : Bool) : Int :=
  if b0 && b1 then -1 else 1

def whtQuad2 (s0 s1 : Bool) : Int :=
  match s0, s1 with
  | false, false => 2
  | false, true  => 2
  | true, false  => 2
  | true, true   => -2

theorem quad2_sq_eq_one (b0 b1 : Bool) : quad2 b0 b1 * quad2 b0 b1 = 1 := by
  cases b0 <;> cases b1 <;> decide

theorem whtQuad2_sq_eq_four (s0 s1 : Bool) : whtQuad2 s0 s1 * whtQuad2 s0 s1 = 4 := by
  cases s0 <;> cases s1 <;> decide

def bentExtend {n : Nat} (f : BVec n → Int) : BVec (n + 2) → Int
  | .cons b0 (.cons b1 u) => quad2 b0 b1 * f u

theorem wht_bentExtend {n : Nat} (f : BVec n → Int) (s0 s1 : Bool) (t : BVec n) :
    wht (bentExtend f) (.cons s0 (.cons s1 t)) = whtQuad2 s0 s1 * wht f t := by
  have heta : (fun u => f u) = f := rfl
  cases s0 <;> cases s1
  · simp only [wht, bentExtend, quad2, whtQuad2, Bool.false_and, Bool.true_and,
               Bool.false_eq_true, ↓reduceIte, Int.one_mul, heta]
    rw [wht_scale (-1) f t]
    omega
  · simp only [wht, bentExtend, quad2, whtQuad2, Bool.false_and, Bool.true_and,
               Bool.false_eq_true, ↓reduceIte, Int.one_mul, heta]
    rw [wht_scale (-1) f t]
    omega
  · simp only [wht, bentExtend, quad2, whtQuad2, Bool.false_and, Bool.true_and,
               Bool.false_eq_true, ↓reduceIte, Int.one_mul, heta]
    rw [wht_scale (-1) f t]
    omega
  · simp only [wht, bentExtend, quad2, whtQuad2, Bool.false_and, Bool.true_and,
               Bool.false_eq_true, ↓reduceIte, Int.one_mul, heta]
    rw [wht_scale (-1) f t]
    omega

theorem rothaus_bent_inductive_step {n : Nat} (f : BVec n → Int) (hf : IsBent f) :
    IsBent (bentExtend f) := by
  constructor
  · intro x
    match x with
    | .cons b0 (.cons b1 u) =>
      simp only [bentExtend]
      have hq := quad2_sq_eq_one b0 b1
      have hfu := hf.1 u
      have hmul : (quad2 b0 b1 * f u) * (quad2 b0 b1 * f u) =
                  (quad2 b0 b1 * quad2 b0 b1) * (f u * f u) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (f u) (quad2 b0 b1),
            Int.mul_comm (f u) (quad2 b0 b1), Int.mul_assoc (quad2 b0 b1), ← Int.mul_assoc]
      rw [hmul, hq, hfu, Int.one_mul]
  · intro s
    match s with
    | .cons s0 (.cons s1 t) =>
      rw [wht_bentExtend]
      have hq := whtQuad2_sq_eq_four s0 s1
      have hft := hf.2 t
      have hmul : (whtQuad2 s0 s1 * wht f t) * (whtQuad2 s0 s1 * wht f t) =
                  (whtQuad2 s0 s1 * whtQuad2 s0 s1) * (wht f t * wht f t) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (wht f t) (whtQuad2 s0 s1),
            Int.mul_comm (wht f t) (whtQuad2 s0 s1), Int.mul_assoc (whtQuad2 s0 s1), ← Int.mul_assoc]
      rw [hmul, hq, hft, Nat.pow_succ, Nat.pow_succ, Int.natCast_mul, Int.natCast_mul]
      have h2 : ((2 : Nat) : Int) = 2 := rfl
      rw [h2]
      omega

def rothausBent : (k : Nat) → BVec (2 * k) → Int
  | 0, .nil => 1
  | k + 1, v => bentExtend (rothausBent k) v

theorem rothaus_bent_base : IsBent (rothausBent 0) := by
  constructor
  · intro x; cases x; decide
  · intro s; cases s; decide

theorem rothaus_bent_infinite_family (k : Nat) : IsBent (rothausBent k) := by
  induction k with
  | zero => exact rothaus_bent_base
  | succ m ih => exact rothaus_bent_inductive_step (rothausBent m) ih

theorem no_int_sq_eq_odd_pow2 : ∀ (k : Nat) (m : Int), m * m ≠ ((2 ^ (2 * k + 1) : Nat) : Int)
  | 0, m => by
    intro h
    have hna : m.natAbs * m.natAbs = 2 := by
      have hcast : ((m.natAbs * m.natAbs : Nat) : Int) = ((2 : Nat) : Int) := by
        rw [← int_mul_self_eq_natAbs m]; exact h
      exact Int.ofNat.inj hcast
    have hlt : m.natAbs < 2 := by
      cases Nat.lt_or_ge m.natAbs 2 with
      | inl hl => exact hl
      | inr hge =>
        have : 2 * 2 ≤ m.natAbs * m.natAbs := Nat.mul_le_mul hge hge
        omega
    have : m.natAbs = 0 ∨ m.natAbs = 1 := by omega
    rcases this with h0 | h0 <;> rw [h0] at hna <;> omega
  | k + 1, m => by
    intro h
    have hna : m.natAbs * m.natAbs = 2 ^ (2 * (k + 1) + 1) := by
      have hcast : ((m.natAbs * m.natAbs : Nat) : Int) = ((2 ^ (2 * (k + 1) + 1) : Nat) : Int) := by
        rw [← int_mul_self_eq_natAbs m]; exact h
      exact Int.ofNat.inj hcast
    have heven : m.natAbs % 2 = 0 := by
      have hpow : 2 ^ (2 * (k + 1) + 1) % 2 = 0 := by
        have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
        rw [h1, Nat.pow_succ, Nat.mul_mod_left]
      cases Nat.mod_two_eq_zero_or_one m.natAbs with
      | inl hm0 => exact hm0
      | inr hm1 =>
        have hsq1 : (m.natAbs * m.natAbs) % 2 = 1 := by rw [Nat.mul_mod, hm1]
        rw [hna] at hsq1
        omega
    let q := m.natAbs / 2
    have hmq : m.natAbs = 2 * q := by omega
    have hqsq : q * q = 2 ^ (2 * k + 1) := by
      rw [hmq] at hna
      have h4q : (2 * q) * (2 * q) = 4 * (q * q) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc q 2, Nat.mul_comm q 2, Nat.mul_assoc, ← Nat.mul_assoc 2 2]
      have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
        have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [h1, Nat.pow_add]
        omega
      rw [h4q, hpow] at hna
      omega
    apply no_int_sq_eq_odd_pow2 k (q : Int)
    rw [← Int.natCast_mul]
    exact congrArg Int.ofNat hqsq

theorem bent_no_odd_dimension (k : Nat) (f : BVec (2 * k + 1) → Int) : ¬ IsBent f := by
  intro hf
  exact no_int_sq_eq_odd_pow2 k (wht f (bvecZero (2 * k + 1))) (hf.2 (bvecZero (2 * k + 1)))

theorem parseval_max_walsh_lower_bound {n : Nat} (f : BVec n → Int)
    (hbool : ∀ x, f x * f x = 1) : ∃ s : BVec n, ((2 ^ n : Nat) : Int) ≤ wht f s * wht f s := by
  have hsum : sumBVec (fun s => wht f s * wht f s) =
              ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
    rw [wht_parseval_universal f, sumBVec_congr hbool, sumBVec_const, Int.mul_one]
  exact exists_ge_avg (fun s => wht f s * wht f s) ((2 ^ n : Nat) : Int)
    (by rw [hsum]; exact Int.le_refl _)
where
  exists_ge_avg : ∀ {m : Nat} (g : BVec m → Int) (t : Int),
      ((2 ^ m : Nat) : Int) * t ≤ sumBVec g → ∃ s : BVec m, t ≤ g s
    | 0, g, t, h => by
      simp only [sumBVec, Nat.pow_zero, Int.natCast_one, Int.one_mul] at h
      exact ⟨.nil, h⟩
    | m + 1, g, t, h => by
      simp only [sumBVec] at h
      have hpow : ((2 ^ (m + 1) : Nat) : Int) * t =
                  ((2 ^ m : Nat) : Int) * t + ((2 ^ m : Nat) : Int) * t := by
        rw [Nat.pow_succ, Int.natCast_mul]
        have h2 : ((2 : Nat) : Int) = 2 := rfl
        rw [h2, Int.mul_comm ((2 ^ m : Nat) : Int) 2, Int.mul_assoc]
        omega
      rw [hpow] at h
      by_cases h0 : ((2 ^ m : Nat) : Int) * t ≤ sumBVec (fun u => g (.cons false u))
      · rcases exists_ge_avg (fun u => g (.cons false u)) t h0 with ⟨u, hu⟩
        exact ⟨.cons false u, hu⟩
      · have h1 : ((2 ^ m : Nat) : Int) * t ≤ sumBVec (fun u => g (.cons true u)) := by omega
        rcases exists_ge_avg (fun u => g (.cons true u)) t h1 with ⟨u, hu⟩
        exact ⟨.cons true u, hu⟩

theorem bent_achieves_sharp_walsh_minimax {n : Nat} (f : BVec n → Int) (hf : IsBent f)
    (g : BVec n → Int) (hg : ∀ x, g x * g x = 1) :
    ∃ s : BVec n, ∀ t : BVec n, wht f t * wht f t ≤ wht g s * wht g s := by
  rcases parseval_max_walsh_lower_bound g hg with ⟨s, hs⟩
  refine ⟨s, fun t => ?_⟩
  rw [hf.2 t]
  exact hs

-- ============================================================================
-- Section 6: Exact Omega Goldilocks Prime p = 2^64 - 2^32 + 1 Certificates
--            & ZMod CRing Instantiation of Universal DFT/NTT Theorems
-- ============================================================================

def goldilocksP : Nat := 18446744069414584321
def goldilocksG : Nat := 7
def goldilocksW32 : Nat := 1753635133440165772
def goldilocksInv2 : Nat := 9223372034707292161

def modPowFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, base, exp, m =>
      if exp = 0 then 1 % m
      else
        let half := modPowFuel fuel base (exp / 2) m
        let sq := (half * half) % m
        if exp % 2 = 1 then (sq * (base % m)) % m else sq

def modPow (base exp m : Nat) : Nat :=
  modPowFuel 65 base exp m

theorem modPowFuel_correct : ∀ (fuel base exp m : Nat),
    exp < 2 ^ fuel → modPowFuel fuel base exp m = (base ^ exp) % m
  | 0, base, exp, m, hlt => by
    have h0 : exp = 0 := by simp only [Nat.pow_zero] at hlt; omega
    subst h0
    simp only [modPowFuel, Nat.pow_zero]
  | fuel + 1, base, exp, m, hlt => by
    simp only [modPowFuel]
    by_cases h0 : exp = 0
    · subst h0; simp only [↓reduceIte, Nat.pow_zero]
    · simp only [h0, ↓reduceIte]
      have hdiv : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hlt
        omega
      rw [modPowFuel_correct fuel base (exp / 2) m hdiv]
      have hsq : ((base ^ (exp / 2) % m) * (base ^ (exp / 2) % m)) % m = (base ^ (2 * (exp / 2))) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add]
        have : exp / 2 + exp / 2 = 2 * (exp / 2) := by omega
        rw [this]
      rw [hsq]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [← Nat.mul_mod, ← Nat.pow_succ]
        have : (2 * (exp / 2)).succ = exp := by omega
        rw [this]
      · simp only [hodd, ↓reduceIte]
        have : 2 * (exp / 2) = exp := by omega
        rw [this]

theorem modPow_correct (base exp m : Nat) (hlt : exp < 2 ^ 65) :
    modPow base exp m = (base ^ exp) % m :=
  modPowFuel_correct 65 base exp m hlt

-- ZMod m as a CRing for ANY m >= 1
def zmodRing (m : Nat) (hm : m ≥ 1) : CRing (Fin m) where
  zero := ⟨0, by omega⟩
  one := ⟨1 % m, Nat.mod_lt 1 (by omega)⟩
  add a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % m, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(m - a.val % m) % m, Nat.mod_lt _ (by omega)⟩
  add_assoc a b c := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod]
  add_comm a b := by
    apply Fin.ext
    dsimp only
    rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply Fin.ext
    dsimp only
    have hlt := a.isLt
    rw [Nat.mod_eq_of_lt hlt]
    by_cases ha : a.val = 0
    · simp only [ha, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · have hsub : m - a.val < m := by omega
      rw [Nat.mod_eq_of_lt hsub]
      have : m - a.val + a.val = m := by omega
      rw [this, Nat.mod_self]
  mul_assoc a b c := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod]
  mul_comm a b := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm]
  one_mul a := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  left_distrib a b c := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod (a.val * b.val) (a.val * c.val)]

def intRing : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

theorem zmod_rpow_val (m : Nat) (hm : m ≥ 1) (a : Fin m) (k : Nat) :
    (rpow (zmodRing m hm) a k).val = (a.val ^ k) % m := by
  induction k with
  | zero =>
    simp only [rpow, zmodRing, Nat.pow_zero]
  | succ t ih =>
    change ((rpow (zmodRing m hm) a t).val * a.val) % m = (a.val ^ (t + 1)) % m
    rw [ih, Nat.mod_mul_mod, Nat.pow_succ]

-- Exact Goldilocks prime and primitive root certificates (kernel-verified via rfl / decide)
theorem goldilocks_p_formula : goldilocksP = 2 ^ 64 - 2 ^ 32 + 1 := by decide

theorem goldilocks_p_ge_one : goldilocksP ≥ 1 := by decide

theorem goldilocks_two_pow_64_mod : modPow 2 64 goldilocksP = 2 ^ 32 - 1 := by decide

theorem goldilocks_two_pow_96_mod : modPow 2 96 goldilocksP = goldilocksP - 1 := by decide

set_option maxRecDepth 8192 in
theorem goldilocks_w32_from_gen :
    modPow goldilocksG (2 ^ 32 - 1) goldilocksP = goldilocksW32 := by decide

set_option maxRecDepth 8192 in
theorem goldilocks_w32_half_order :
    modPow goldilocksW32 (2 ^ 31) goldilocksP = goldilocksP - 1 := by decide

set_option maxRecDepth 8192 in
theorem goldilocks_w32_full_order :
    modPow goldilocksW32 (2 ^ 32) goldilocksP = 1 := by decide

theorem goldilocks_inv2_exact :
    (2 * goldilocksInv2) % goldilocksP = 1 := by decide

def goldilocksW8 : Nat := modPow goldilocksW32 (2 ^ 29) goldilocksP

theorem goldilocks_w8_half_order :
    modPow goldilocksW8 4 goldilocksP = goldilocksP - 1 := by decide

theorem goldilocks_w8_full_order :
    modPow goldilocksW8 8 goldilocksP = 1 := by decide

def gfRing : CRing (Fin goldilocksP) := zmodRing goldilocksP goldilocks_p_ge_one

def gfW8 : Fin goldilocksP := ⟨goldilocksW8, by decide⟩

theorem goldilocks_w8_is_prim_root : IsPrimRoot gfRing 8 gfW8 where
  hN := by decide
  pow_N := by
    apply Fin.ext
    simp only [gfRing, gfW8]
    rw [zmod_rpow_val, ← modPow_correct goldilocksW8 8 goldilocksP (by decide)]
    exact goldilocks_w8_full_order
  orthog := by
    intro d hd hne
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- Direct instantiation of Universal Inversion, Parseval, and Cyclic Convolution on Goldilocks F_p!
theorem goldilocks_ntt8_inversion (a : Nat → Fin goldilocksP) (j : Nat) (hj : j < 8) :
    idftRaw gfRing 8 gfW8 (dft gfRing 8 gfW8 a) j =
    gfRing.mul (natCast gfRing 8) (a j) :=
  dft_inversion_universal gfRing goldilocks_w8_is_prim_root a j hj

theorem goldilocks_ntt8_parseval (a b : Nat → Fin goldilocksP) :
    sumRange gfRing 8 (fun k => gfRing.mul (dft gfRing 8 gfW8 a k) (dft gfRing 8 gfW8 b k)) =
    gfRing.mul (natCast gfRing 8)
      (sumRange gfRing 8 (fun j => gfRing.mul (a j) (b ((8 - j) % 8)))) :=
  dft_plancherel_universal gfRing goldilocks_w8_is_prim_root a b

theorem goldilocks_ntt8_cyclic_conv (a b : Nat → Fin goldilocksP) (k : Nat) :
    dft gfRing 8 gfW8 (cycConv gfRing 8 a b) k =
    gfRing.mul (dft gfRing 8 gfW8 a k) (dft gfRing 8 gfW8 b k) :=
  dft_cyclic_convolution_universal gfRing goldilocks_w8_is_prim_root a b k

-- ============================================================================
-- Section 7: 18 Formal Broken-Model Negative Control Theorems (neg_ctrl_*)
-- ============================================================================

theorem neg_ctrl_01_trivial_root_not_prim :
    ¬ IsPrimRoot gfRing 8 gfRing.one := by
  intro hp
  have h1 := hp.orthog 1 (by decide) (by decide)
  have hne : sumRange gfRing 8 (fun k => rpow gfRing gfRing.one (1 * k)) ≠ gfRing.zero := by decide
  exact hne h1

theorem neg_ctrl_02_half_order_root_not_prim :
    ¬ IsPrimRoot gfRing 8 (gfRing.mul gfW8 gfW8) := by
  intro hp
  have h4 := hp.orthog 4 (by decide) (by decide)
  have hne : sumRange gfRing 8 (fun k => rpow gfRing (gfRing.mul gfW8 gfW8) (4 * k)) ≠ gfRing.zero := by
    decide
  exact hne h4

theorem neg_ctrl_03_goldilocks_w32_pow30_not_neg1 :
    modPow goldilocksW32 (2 ^ 30) goldilocksP ≠ goldilocksP - 1 := by decide

theorem neg_ctrl_04_goldilocks_w32_pow31_not_one :
    modPow goldilocksW32 (2 ^ 31) goldilocksP ≠ 1 := by decide

theorem neg_ctrl_05_unscaled_idft_fails_inversion :
    ∃ (a : Nat → Fin goldilocksP),
      idftRaw gfRing 8 gfW8 (dft gfRing 8 gfW8 a) 0 ≠ a 0 := by
  refine ⟨fun j => if j = 0 then gfRing.one else gfRing.zero, ?_⟩
  rw [goldilocks_ntt8_inversion _ 0 (by decide)]
  decide

theorem neg_ctrl_06_tampered_dft_breaks_parseval :
    ∃ (a b : Nat → Fin goldilocksP),
      sumRange gfRing 8 (fun k =>
        gfRing.mul (if k = 0 then gfRing.add (dft gfRing 8 gfW8 a k) gfRing.one
                    else dft gfRing 8 gfW8 a k)
                   (dft gfRing 8 gfW8 b k)) ≠
      gfRing.mul (natCast gfRing 8)
        (sumRange gfRing 8 (fun j => gfRing.mul (a j) (b ((8 - j) % 8)))) := by
  refine ⟨fun j => if j = 0 then gfRing.one else gfRing.zero,
          fun j => if j = 0 then gfRing.one else gfRing.zero, ?_⟩
  decide

theorem neg_ctrl_07_wrong_conv_index_fails :
    ∃ (a b : Nat → Int),
      cycConv intRing 4 a b 1 ≠
      sumRange intRing 4 (fun i => intRing.mul (a i) (b ((1 + i) % 4))) := by
  refine ⟨fun i => if i = 1 then 1 else 0, fun i => if i = 0 then 2 else if i = 2 then 5 else 0, ?_⟩
  decide

theorem neg_ctrl_08_unpadded_poly_aliases :
    cycConv intRing 2 (fun _ => 1) (fun _ => 1) 0 ≠ 1 := by decide

theorem neg_ctrl_09_unscaled_wht_not_id :
    ∃ (f : BVec 2 → Int), wht (wht f) (bvecZero 2) ≠ f (bvecZero 2) := by
  refine ⟨fun _ => 1, ?_⟩
  rw [wht_involution_universal]
  decide

theorem neg_ctrl_10_tampered_wht_breaks_parseval :
    ∃ (f : BVec 2 → Int),
      sumBVec (fun s =>
        (if s = bvecZero 2 then wht f s + 1 else wht f s) *
        (if s = bvecZero 2 then wht f s + 1 else wht f s)) ≠
      ((2 ^ 2 : Nat) : Int) * sumBVec (fun x => f x * f x) := by
  refine ⟨fun _ => 1, ?_⟩
  decide

theorem neg_ctrl_11_xor_conv_neq_cyclic_conv :
    ∃ (a b : Nat → Int),
      xorConv (n := 2) (fun u => a (bvecToNat u)) (fun u => b (bvecToNat u)) (.cons false (.cons true .nil)) ≠
      cycConv intRing 4 a b 2 := by
  refine ⟨fun i => (i + 1 : Int), fun i => (2 * i + 1 : Int), ?_⟩
  decide

theorem neg_ctrl_12_const_not_bent :
    ¬ IsBent (n := 2) (fun _ => 1) := by
  intro hf
  have h0 := hf.2 (.cons false (.cons false .nil))
  have hval : wht (n := 2) (fun _ => 1) (.cons false (.cons false .nil)) = 4 := by decide
  rw [hval] at h0
  omega

theorem neg_ctrl_13_dictator_not_bent :
    ¬ IsBent (n := 2) (fun v => match v with | .cons true _ => -1 | .cons false _ => 1) := by
  intro hf
  have h1 := hf.2 (.cons true (.cons false .nil))
  have hval : wht (n := 2) (fun v => match v with | .cons true _ => -1 | .cons false _ => 1)
                (.cons true (.cons false .nil)) = 4 := by decide
  rw [hval] at h1
  omega

theorem neg_ctrl_14_and4_not_bent :
    ¬ IsBent (n := 4) (fun v => match v with
      | .cons true (.cons true (.cons true (.cons true .nil))) => -1
      | _ => 1) := by
  intro hf
  have h0 := hf.2 (bvecZero 4)
  have hval : wht (n := 4) (fun v => match v with
      | .cons true (.cons true (.cons true (.cons true .nil))) => -1
      | _ => 1) (bvecZero 4) = 14 := by decide
  rw [hval] at h0
  omega

theorem neg_ctrl_15_odd_dim_n1_no_bent (f : BVec 1 → Int) : ¬ IsBent f :=
  bent_no_odd_dimension 0 f

theorem neg_ctrl_16_odd_dim_n3_no_bent (f : BVec 3 → Int) : ¬ IsBent f :=
  bent_no_odd_dimension 1 f

theorem neg_ctrl_17_donoho_stark_strict_lt_impossible (n : Nat) (f : BVec n → Int)
    (hnonzero : ∃ x, f x ≠ 0) :
    ¬ (suppCount f * suppCount (wht f) < 2 ^ n) := by
  have h := donoho_stark_uncertainty_universal f hnonzero
  omega

theorem neg_ctrl_18_donoho_stark_two_sparse_n3_impossible (f : BVec 3 → Int)
    (hsupp : suppCount f = 2) :
    ¬ (suppCount (wht f) ≤ 3) := by
  intro hle
  have hnz : ∃ x, f x ≠ 0 := exists_nonzero_of_suppCount_pos f (by omega)
  have hds := donoho_stark_uncertainty_universal f hnz
  rw [hsupp] at hds
  omega
where
  exists_nonzero_of_suppCount_pos : ∀ {m : Nat} (g : BVec m → Int), 0 < suppCount g → ∃ x, g x ≠ 0
    | 0, g, h => by
      simp only [suppCount] at h
      by_cases hg : g .nil = 0
      · simp only [hg, ↓reduceIte] at h; omega
      · exact ⟨.nil, hg⟩
    | _ + 1, g, h => by
      simp only [suppCount] at h
      by_cases h0 : 0 < suppCount (fun u => g (.cons false u))
      · rcases exists_nonzero_of_suppCount_pos (fun u => g (.cons false u)) h0 with ⟨u, hu⟩
        exact ⟨.cons false u, hu⟩
      · have h1 : 0 < suppCount (fun u => g (.cons true u)) := by omega
        rcases exists_nonzero_of_suppCount_pos (fun u => g (.cons true u)) h1 with ⟨u, hu⟩
        exact ⟨.cons true u, hu⟩

end FourierNTTGoldilocks

-- ============================================================================
-- Axiom Footprint Audit (Standard Core Axioms Only)
-- ============================================================================

#print axioms FourierNTTGoldilocks.dft_inversion_universal
#print axioms FourierNTTGoldilocks.dft_plancherel_universal
#print axioms FourierNTTGoldilocks.dft_cyclic_convolution_universal
#print axioms FourierNTTGoldilocks.wht_involution_universal
#print axioms FourierNTTGoldilocks.wht_parseval_universal
#print axioms FourierNTTGoldilocks.wht_xor_convolution_universal
#print axioms FourierNTTGoldilocks.wht_boolean_influence_universal
#print axioms FourierNTTGoldilocks.donoho_stark_uncertainty_universal
#print axioms FourierNTTGoldilocks.donoho_stark_uncertainty_fin
#print axioms FourierNTTGoldilocks.donoho_stark_sat_subspace
#print axioms FourierNTTGoldilocks.rothaus_bent_infinite_family
#print axioms FourierNTTGoldilocks.bent_no_odd_dimension
#print axioms FourierNTTGoldilocks.goldilocks_w32_from_gen
#print axioms FourierNTTGoldilocks.goldilocks_ntt8_inversion
#print axioms FourierNTTGoldilocks.neg_ctrl_17_donoho_stark_strict_lt_impossible
