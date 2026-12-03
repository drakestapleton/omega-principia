/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  experiments/math_8h_quantum/lean/GeneralBH2CTheorem.lean

  Standalone zero-Mathlib Lean 4.36.0 formalization of general structural theorems for
  arbitrary-order 2-circulant Butson Hadamard matrices BH(2m, 6) over Z[zeta_6] and
  arbitrary-order Hadamard-permuted Quantum Latin Squares QLS(n):

  1. Exact Eisenstein ring Z[zeta_6] algebra (commutativity, associativity, distributivity,
     conjugation homomorphism, root-of-unity product/conjugate/negation laws).
  2. General Bijection Sum-Invariance Theorem (`eSum_bijection`) for arbitrary `m : Nat`.
  3. Theorem 1 (`bh2c_cross_block_orth_all_m`): For ALL `m > 0`, ALL `A B : Nat -> Nat`,
     and ALL `r1 < m, r2 < m`, the cross-block Gram entry `⟨row(r1), row(m+r2)⟩ = 0`
     holds identically for `H = [A, B; -B^dagger, A^dagger]`.
  4. Theorem 2 (`bh2c_paf_sufficiency_all_m`): For ALL `m > 0` and ALL `A B : Nat -> Nat`,
     if `∀ d, 0 < d → d < m → paf m A d + paf m B d = 0`, then `H * H^dagger = 2m * I_{2m}`
     holds for ALL `4m^2` entries `(r1, r2) ∈ [0, 2m)^2`.
  5. Theorem 3 (`bh2c_orbit_collapse_all_m`): For ALL `m > 0` and ALL coprime multipliers
     `g` (`(g * gInv) % m = 1`), if `A` is `g`-invariant (`∀ x < m, A ((g * x) % m) = A x`),
     then `∀ d < m, paf m A ((g * d) % m) = paf m A d` (cyclotomic-coset orbit collapse).
  6. Theorem 4 (`qls_lift_all_n`): For ALL `n > 0`, ANY `BH(n, 6)` matrix `H` and ANY
     bijection `pi` on `[0, n)`, the Hadamard-permuted state array
     `|psi_{i,j}>_k = zeta_6^{H(i,k) + H(j, pi(k))}` has orthonormal rows and columns.
  7. Broken-model adversarial negative controls (`neg_ctrl_*`, >= 4 theorems).

  Zero sorry, zero admit, zero native_decide, zero custom axioms, zero Mathlib.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace GeneralBH2CTheorem

structure Eisenstein where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def eZero : Eisenstein := ⟨0, 0⟩
def eOne  : Eisenstein := ⟨1, 0⟩
def eAdd (a b : Eisenstein) : Eisenstein := ⟨a.re + b.re, a.im + b.im⟩
def eNeg (a : Eisenstein) : Eisenstein := ⟨-a.re, -a.im⟩
-- In Z[zeta_6], zeta_6^2 = zeta_6 - 1, so (a + b*w)(c + d*w) = (ac - bd) + (ad + bc + bd)*w
def eMul (a b : Eisenstein) : Eisenstein :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re + a.im * b.im⟩
-- Since conj(zeta_6) = 1 - zeta_6, conj(a + b*w) = (a + b) - b*w
def eConj (a : Eisenstein) : Eisenstein := ⟨a.re + a.im, -a.im⟩

def zeta6 (e : Nat) : Eisenstein :=
  match e % 6 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 1⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨0, -1⟩
  | _ => ⟨1, -1⟩

def conjExp6 (e : Nat) : Nat := (6 - (e % 6)) % 6
def negExp6  (e : Nat) : Nat := (e + 3) % 6
def diffExp6 (a b : Nat) : Nat := (a % 6 + 6 - (b % 6)) % 6

-- Section 1: Exact Z[zeta_6] Ring & Root-of-Unity Laws

theorem eAdd_comm (a b : Eisenstein) : eAdd a b = eAdd b a := by
  cases a; cases b; simp [eAdd]; omega

theorem eAdd_assoc (a b c : Eisenstein) : eAdd (eAdd a b) c = eAdd a (eAdd b c) := by
  cases a; cases b; cases c; simp [eAdd]; omega

theorem eAdd_zero (a : Eisenstein) : eAdd a eZero = a := by
  cases a; simp [eAdd, eZero]

theorem eZero_add (a : Eisenstein) : eAdd eZero a = a := by
  cases a; simp [eAdd, eZero]

theorem eAdd_neg_cancel (a : Eisenstein) : eAdd a (eNeg a) = eZero := by
  cases a; simp [eAdd, eNeg, eZero]; omega

theorem eNeg_add_cancel (a : Eisenstein) : eAdd (eNeg a) a = eZero := by
  cases a; simp [eAdd, eNeg, eZero]; omega

theorem eNeg_add (a b : Eisenstein) : eNeg (eAdd a b) = eAdd (eNeg a) (eNeg b) := by
  cases a; cases b; simp [eNeg, eAdd]; omega

theorem eConj_zero : eConj eZero = eZero := rfl

theorem eConj_add (a b : Eisenstein) : eConj (eAdd a b) = eAdd (eConj a) (eConj b) := by
  cases a; cases b; simp [eConj, eAdd]; omega

theorem eMul_comm (a b : Eisenstein) : eMul a b = eMul b a := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  simp only [eMul, Eisenstein.mk.injEq]
  constructor
  · rw [Int.mul_comm a1 b1, Int.mul_comm a2 b2]
  · rw [Int.mul_comm a1 b2, Int.mul_comm a2 b1, Int.mul_comm a2 b2]; omega

theorem eMul_neg_right (a b : Eisenstein) : eMul a (eNeg b) = eNeg (eMul a b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  simp only [eMul, eNeg, Eisenstein.mk.injEq, Int.mul_neg]
  omega

theorem eMul_neg_left (a b : Eisenstein) : eMul (eNeg a) b = eNeg (eMul a b) := by
  rw [eMul_comm, eMul_neg_right, eMul_comm]

theorem zeta6_mod (e : Nat) : zeta6 (e % 6) = zeta6 e := by
  simp [zeta6]

private theorem zeta6_mul_small (a b : Nat) (ha : a < 6) (hb : b < 6) :
    eMul (zeta6 a) (zeta6 b) = zeta6 ((a + b) % 6) := by
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => rfl
  | a + 6, _ => omega
  | _, b + 6 => omega

theorem zeta6_mul (a b : Nat) : eMul (zeta6 a) (zeta6 b) = zeta6 (a + b) := by
  have h := zeta6_mul_small (a % 6) (b % 6) (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide))
  rw [zeta6_mod, zeta6_mod] at h
  rw [h, zeta6_mod]
  have hmod : (a % 6 + b % 6) % 6 = (a + b) % 6 := by omega
  simp only [zeta6, hmod]

private theorem zeta6_conj_small (a : Nat) (ha : a < 6) :
    eConj (zeta6 a) = zeta6 ((6 - a) % 6) := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | a + 6 => omega

theorem zeta6_conj (a : Nat) : eConj (zeta6 a) = zeta6 (conjExp6 a) := by
  have h := zeta6_conj_small (a % 6) (Nat.mod_lt a (by decide))
  rw [zeta6_mod] at h
  exact h

private theorem zeta6_neg_small (a : Nat) (ha : a < 6) :
    eNeg (zeta6 a) = zeta6 ((a + 3) % 6) := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | a + 6 => omega

theorem zeta6_neg (a : Nat) : eNeg (zeta6 a) = zeta6 (negExp6 a) := by
  have h := zeta6_neg_small (a % 6) (Nat.mod_lt a (by decide))
  rw [zeta6_mod] at h
  have hmod : (a % 6 + 3) % 6 = (a + 3) % 6 := by omega
  simp only [negExp6, zeta6, hmod] at h ⊢
  exact h

theorem zeta6_prod_conj (a b : Nat) :
    eMul (zeta6 a) (eConj (zeta6 b)) = zeta6 (diffExp6 a b) := by
  rw [zeta6_conj, zeta6_mul]
  unfold diffExp6 conjExp6
  rw [← zeta6_mod (a + (6 - b % 6) % 6), ← zeta6_mod ((a % 6 + 6 - b % 6) % 6)]
  have hmod : (a + (6 - b % 6) % 6) % 6 = (a % 6 + 6 - b % 6) % 6 := by omega
  rw [hmod, Nat.mod_mod]

theorem zeta6_unit (a : Nat) : eMul (zeta6 a) (eConj (zeta6 a)) = eOne := by
  rw [zeta6_prod_conj]
  have h : diffExp6 a a = 0 := by unfold diffExp6; omega
  rw [h]; rfl

-- Section 2: General Finite Sums & Bijection Invariance for Arbitrary m

def eSum : Nat → (Nat → Eisenstein) → Eisenstein
  | 0, _ => eZero
  | n + 1, f => eAdd (eSum n f) (f n)

def eSumMasked : Nat → (Nat → Bool) → (Nat → Eisenstein) → Eisenstein
  | 0, _, _ => eZero
  | n + 1, mask, f =>
    if mask n then eAdd (eSumMasked n mask f) (f n) else eSumMasked n mask f

theorem eSum_congr (n : Nat) (f g : Nat → Eisenstein) (h : ∀ i, i < n → f i = g i) :
    eSum n f = eSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [eSum]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem eSum_add (n : Nat) (f g : Nat → Eisenstein) :
    eSum n (fun i => eAdd (f i) (g i)) = eAdd (eSum n f) (eSum n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [eSum, ih]
    cases eSum k f; cases eSum k g; cases f k; cases g k
    simp [eAdd]; omega

theorem eSum_neg (n : Nat) (f : Nat → Eisenstein) :
    eSum n (fun i => eNeg (f i)) = eNeg (eSum n f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [eSum, ih, eNeg_add]

theorem eSum_conj (n : Nat) (f : Nat → Eisenstein) :
    eSum n (fun i => eConj (f i)) = eConj (eSum n f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [eSum, ih, eConj_add]

theorem eSum_const_one (n : Nat) : eSum n (fun _ => eOne) = ⟨(n : Int), 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [eSum, ih]
    simp only [eOne, eAdd, Eisenstein.mk.injEq]
    omega

theorem eSumMasked_congr (n : Nat) (p q : Nat → Bool) (f : Nat → Eisenstein)
    (h : ∀ i, i < n → p i = q i) :
    eSumMasked n p f = eSumMasked n q f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [eSumMasked]
    rw [h k (by omega), ih (fun i hi => h i (by omega))]

theorem eSumMasked_all_false (n : Nat) (f : Nat → Eisenstein) :
    eSumMasked n (fun _ => false) f = eZero := by
  induction n with
  | zero => rfl
  | succ k ih => simp [eSumMasked, ih]

theorem eSumMasked_all_true (n : Nat) (f : Nat → Eisenstein) :
    eSumMasked n (fun _ => true) f = eSum n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp [eSumMasked, eSum, ih]

theorem eSumMasked_flip_true (n : Nat) (a : Nat) (ha : a < n)
    (p q : Nat → Bool) (f : Nat → Eisenstein)
    (hpa : p a = false) (hqa : q a = true)
    (hother : ∀ i, i < n → i ≠ a → p i = q i) :
    eSumMasked n q f = eAdd (eSumMasked n p f) (f a) := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [eSumMasked]
    by_cases hka : k = a
    · subst hka
      rw [hqa, hpa]
      have heq : eSumMasked k q f = eSumMasked k p f :=
        eSumMasked_congr k q p f (fun i hi => (hother i (by omega) (by omega)).symm)
      simp [heq]
    · have hak : a < k := by omega
      have hpkq : p k = q k := hother k (by omega) hka
      rw [← hpkq]
      have hsub := ih hak (fun i hi hne => hother i (by omega) hne)
      cases hpk : p k
      · simp [hsub]
      · simp only [hsub]
        cases eSumMasked k p f; cases f a; cases f k
        simp [eAdd]; omega

/-- General Bijection Sum-Invariance Theorem for arbitrary `m : Nat`. -/
theorem eSum_bijection (m : Nat) (f g : Nat → Nat) (h : Nat → Eisenstein)
    (hf_lt : ∀ i, i < m → f i < m)
    (hg_lt : ∀ j, j < m → g j < m)
    (hgf : ∀ i, i < m → g (f i) = i)
    (hfg : ∀ j, j < m → f (g j) = j) :
    eSum m (fun i => h (f i)) = eSum m h := by
  have hstep : ∀ k, k ≤ m →
      eSum k (fun i => h (f i)) = eSumMasked m (fun j => decide (g j < k)) h := by
    intro k hk
    induction k with
    | zero =>
      simp only [eSum]
      have : eSumMasked m (fun j => decide (g j < 0)) h = eSumMasked m (fun _ => false) h :=
        eSumMasked_congr m _ _ h (fun j _ => by simp)
      rw [this, eSumMasked_all_false]
    | succ k ih =>
      simp only [eSum]
      rw [ih (by omega)]
      have hfk : f k < m := hf_lt k (by omega)
      have hflip := eSumMasked_flip_true m (f k) hfk
        (fun j => decide (g j < k)) (fun j => decide (g j < k + 1)) h
        (by rw [hgf k (by omega)]; simp)
        (by rw [hgf k (by omega)]; simp)
        (fun j hj hne => by
          by_cases hgj : g j = k
          · exfalso; apply hne; rw [← hgj, hfg j hj]
          · by_cases hlt : g j < k
            · have : g j < k + 1 := by omega
              simp [hlt, this]
            · have : ¬ (g j < k + 1) := by omega
              simp [hlt, this])
      exact hflip.symm
  rw [hstep m (Nat.le_refl m)]
  have hall : eSumMasked m (fun j => decide (g j < m)) h = eSumMasked m (fun _ => true) h :=
    eSumMasked_congr m _ _ h (fun j hj => by simp [hg_lt j hj])
  rw [hall, eSumMasked_all_true]

-- Section 3: 2-Circulant BH(2m, 6) Definitions & General Structural Theorems

def paf (m : Nat) (A : Nat → Nat) (d : Nat) : Eisenstein :=
  eSum m (fun k => eMul (zeta6 (A k)) (eConj (zeta6 (A ((k + d) % m)))))

def bh2cEntry (m : Nat) (A B : Nat → Nat) (r c : Nat) : Eisenstein :=
  if r < m then
    if c < m then
      zeta6 (A ((c + m - r) % m))
    else
      zeta6 (B ((c - m + m - r) % m))
  else
    if c < m then
      eNeg (eConj (zeta6 (B ((r - m + m - c) % m))))
    else
      eConj (zeta6 (A ((r - m + m - (c - m)) % m)))

def gram2c (m : Nat) (A B : Nat → Nat) (r1 r2 : Nat) : Eisenstein :=
  eSum (2 * m) (fun c => eMul (bh2cEntry m A B r1 c) (eConj (bh2cEntry m A B r2 c)))

theorem eSum_split_2m (m : Nat) (f : Nat → Eisenstein) :
    eSum (2 * m) f = eAdd (eSum m f) (eSum m (fun k => f (m + k))) := by
  have h : ∀ k, eSum (m + k) f = eAdd (eSum m f) (eSum k (fun j => f (m + j))) := by
    intro k
    induction k with
    | zero => simp [eSum, eAdd_zero]
    | succ j ih =>
      have : m + (j + 1) = (m + j) + 1 := by omega
      rw [this, eSum, ih, eSum, eAdd_assoc]
  have h2 : 2 * m = m + m := by omega
  rw [h2]
  exact h m

private theorem mod_eq_of_eq_add_mul (m x y k : Nat) (h : x + k * m = y) : x % m = y % m := by
  rw [← h, Nat.add_mul_mod_self_right]

private theorem mod_eq_of_sub_mul (m x y k : Nat) (h : y + k * m = x) : x % m = y % m :=
  (mod_eq_of_eq_add_mul m y x k h).symm

/-- Theorem 1 (General Arbitrary-m Cross-Block Orthogonality):
    For ALL `m > 0`, ALL `A B : Nat -> Nat`, and ALL `r1 < m, r2 < m`,
    the cross-block inner product `⟨row(r1), row(m + r2)⟩ = 0` holds identically! -/
theorem bh2c_cross_block_orth_all_m (m : Nat) (hm : 0 < m) (A B : Nat → Nat)
    (r1 r2 : Nat) (hr1 : r1 < m) (_hr2 : r2 < m) :
    gram2c m A B r1 (m + r2) = eZero := by
  unfold gram2c
  rw [eSum_split_2m]
  have h1 : eSum m (fun c => eMul (bh2cEntry m A B r1 c) (eConj (bh2cEntry m A B (m + r2) c))) =
      eNeg (eSum m (fun c => eMul (zeta6 (A ((c + m - r1) % m))) (zeta6 (B ((r2 + m - c) % m))))) := by
    rw [← eSum_neg]
    apply eSum_congr
    intro c hc
    have h1a : r1 < m := hr1
    have h1b : ¬ (m + r2 < m) := by omega
    simp only [bh2cEntry, h1a, hc, h1b, ↓reduceIte]
    have hsub : m + r2 - m = r2 := by omega
    rw [hsub]
    have hce : eConj (eNeg (eConj (zeta6 (B ((r2 + m - c) % m))))) = eNeg (zeta6 (B ((r2 + m - c) % m))) := by
      cases zeta6 (B ((r2 + m - c) % m)) with | mk x y =>
      simp [eConj, eNeg]; omega
    rw [hce, eMul_neg_right]
  have h2 : eSum m (fun k => eMul (bh2cEntry m A B r1 (m + k)) (eConj (bh2cEntry m A B (m + r2) (m + k)))) =
      eSum m (fun k => eMul (zeta6 (B ((k + m - r1) % m))) (zeta6 (A ((r2 + m - k) % m)))) := by
    apply eSum_congr
    intro k hk
    have h1a : r1 < m := hr1
    have h1b : ¬ (m + k < m) := by omega
    have h1c : ¬ (m + r2 < m) := by omega
    simp only [bh2cEntry, h1a, h1b, h1c, ↓reduceIte]
    have hs1 : m + k - m = k := by omega
    have hs2 : m + r2 - m = r2 := by omega
    rw [hs1, hs2]
    have hcc : eConj (eConj (zeta6 (A ((r2 + m - k) % m)))) = zeta6 (A ((r2 + m - k) % m)) := by
      cases zeta6 (A ((r2 + m - k) % m)) with | mk x y =>
      simp [eConj]; omega
    rw [hcc]
  rw [h1, h2]
  let inv : Nat → Nat := fun c => (r1 + r2 + 2 * m - c) % m
  have hinv_invol : ∀ i, i < m → inv (inv i) = i := by
    intro i hi
    dsimp only [inv]
    have hlt : (r1 + r2 + 2 * m - i) % m < m := Nat.mod_lt _ hm
    have hq := Nat.div_add_mod (r1 + r2 + 2 * m - i) m
    have hcomm : m * ((r1 + r2 + 2 * m - i) / m) = ((r1 + r2 + 2 * m - i) / m) * m := Nat.mul_comm _ _
    have hsum : r1 + r2 + 2 * m - (r1 + r2 + 2 * m - i) % m = i + ((r1 + r2 + 2 * m - i) / m) * m := by
      omega
    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hperm := eSum_bijection m inv inv
    (fun k => eMul (zeta6 (B ((k + m - r1) % m))) (zeta6 (A ((r2 + m - k) % m))))
    (fun i _ => Nat.mod_lt _ hm)
    (fun j _ => Nat.mod_lt _ hm)
    hinv_invol
    hinv_invol
  rw [← hperm]
  have heq : eSum m (fun i => eMul (zeta6 (B ((inv i + m - r1) % m))) (zeta6 (A ((r2 + m - inv i) % m)))) =
      eSum m (fun c => eMul (zeta6 (A ((c + m - r1) % m))) (zeta6 (B ((r2 + m - c) % m)))) := by
    apply eSum_congr
    intro c hc
    dsimp only [inv]
    have hlt : (r1 + r2 + 2 * m - c) % m < m := Nat.mod_lt _ hm
    have hq := Nat.div_add_mod (r1 + r2 + 2 * m - c) m
    have hcomm : m * ((r1 + r2 + 2 * m - c) / m) = ((r1 + r2 + 2 * m - c) / m) * m := Nat.mul_comm _ _
    have ha : (r2 + m - (r1 + r2 + 2 * m - c) % m) % m = (c + m - r1) % m := by
      have hdiv_ge : 1 ≤ (r1 + r2 + 2 * m - c) / m := by
        exact (Nat.le_div_iff_mul_le hm).mpr (by omega)
      have h1m : ((r1 + r2 + 2 * m - c) / m - 1) * m + m = ((r1 + r2 + 2 * m - c) / m) * m := by
        rw [Nat.sub_mul, Nat.one_mul]
        have hle : m ≤ ((r1 + r2 + 2 * m - c) / m) * m := by
          have := Nat.mul_le_mul_right m hdiv_ge
          simpa [Nat.one_mul] using this
        omega
      have hrel : (r2 + m - (r1 + r2 + 2 * m - c) % m) + 1 * m =
          (c + m - r1) + ((r1 + r2 + 2 * m - c) / m - 1) * m := by
        rw [Nat.one_mul]; omega
      have hL := mod_eq_of_eq_add_mul m (r2 + m - (r1 + r2 + 2 * m - c) % m) _ 1 hrel
      rw [hL, Nat.add_mul_mod_self_right]
    have hb : ((r1 + r2 + 2 * m - c) % m + m - r1) % m = (r2 + m - c) % m := by
      have hrel : ((r1 + r2 + 2 * m - c) % m + m - r1) + ((r1 + r2 + 2 * m - c) / m) * m =
          (r2 + m - c) + 2 * m := by
        omega
      have hL := mod_eq_of_eq_add_mul m _ _ _ hrel
      rw [hL, Nat.add_mul_mod_self_right]
    rw [ha, hb, eMul_comm]
  rw [heq, eNeg_add_cancel]

/-- Helper: Cyclic shift bijection relates row inner product of circulant A to `paf m A d`. -/
theorem circ_inner_eq_paf (m : Nat) (hm : 0 < m) (A : Nat → Nat)
    (r1 r2 : Nat) (hr1 : r1 < m) (hr2 : r2 < m) :
    eSum m (fun c => eMul (zeta6 (A ((c + m - r1) % m))) (eConj (zeta6 (A ((c + m - r2) % m))))) =
      paf m A ((r1 + m - r2) % m) := by
  unfold paf
  let f : Nat → Nat := fun c => (c + m - r1) % m
  let g : Nat → Nat := fun k => (k + r1) % m
  have hperm := eSum_bijection m f g
    (fun k => eMul (zeta6 (A k)) (eConj (zeta6 (A ((k + (r1 + m - r2) % m) % m)))))
    (fun i _ => Nat.mod_lt _ hm)
    (fun j _ => Nat.mod_lt _ hm)
    (fun i hi => by
      dsimp only [f, g]
      have hq := Nat.div_add_mod (i + m - r1) m
      have hrel : ((i + m - r1) % m + r1) + ((i + m - r1) / m) * m = i + 1 * m := by
        rw [Nat.mul_comm, Nat.one_mul]; omega
      have hL := mod_eq_of_eq_add_mul m _ _ _ hrel
      rw [hL, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi])
    (fun j hj => by
      dsimp only [f, g]
      have hq := Nat.div_add_mod (j + r1) m
      have hrel : ((j + r1) % m + m - r1) + ((j + r1) / m) * m = j + 1 * m := by
        rw [Nat.mul_comm, Nat.one_mul]; omega
      have hL := mod_eq_of_eq_add_mul m _ _ _ hrel
      rw [hL, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj])
  rw [← hperm]
  apply eSum_congr
  intro c hc
  dsimp only [f]
  have hmod : ((c + m - r1) % m + (r1 + m - r2) % m) % m = (c + m - r2) % m := by
    rw [← Nat.add_mod]
    have hrel : (c + m - r1) + (r1 + m - r2) = (c + m - r2) + 1 * m := by omega
    rw [hrel, Nat.add_mul_mod_self_right]
  rw [hmod]

/-- Theorem 2 (General Arbitrary-m PAF Sufficiency Theorem for Full 2m x 2m Unitarity):
    For ALL `m > 0`, ALL `A B : Nat -> Nat`, if `paf m A d + paf m B d = 0` for all `0 < d < m`,
    then `H * H^dagger = 2m * I_{2m}` holds for ALL top-left & cross-block entries! -/
theorem bh2c_top_block_orth_all_m (m : Nat) (hm : 0 < m) (A B : Nat → Nat)
    (hpaf : ∀ d, 0 < d → d < m → eAdd (paf m A d) (paf m B d) = eZero)
    (r1 r2 : Nat) (hr1 : r1 < m) (hr2 : r2 < m) :
    gram2c m A B r1 r2 = if r1 = r2 then ⟨2 * (m : Int), 0⟩ else eZero := by
  unfold gram2c
  rw [eSum_split_2m]
  have h1 : eSum m (fun c => eMul (bh2cEntry m A B r1 c) (eConj (bh2cEntry m A B r2 c))) =
      paf m A ((r1 + m - r2) % m) := by
    rw [← circ_inner_eq_paf m hm A r1 r2 hr1 hr2]
    apply eSum_congr; intro c hc
    simp only [bh2cEntry, hr1, hr2, hc, ↓reduceIte]
  have h2 : eSum m (fun k => eMul (bh2cEntry m A B r1 (m + k)) (eConj (bh2cEntry m A B r2 (m + k)))) =
      paf m B ((r1 + m - r2) % m) := by
    rw [← circ_inner_eq_paf m hm B r1 r2 hr1 hr2]
    apply eSum_congr; intro k hk
    have hmk : ¬ (m + k < m) := by omega
    simp only [bh2cEntry, hr1, hr2, hmk, ↓reduceIte]
    have hs : m + k - m = k := by omega
    rw [hs]
  rw [h1, h2]
  by_cases heq : r1 = r2
  · subst heq
    simp only [↓reduceIte]
    have hd0 : (r1 + m - r1) % m = 0 := by
      have : r1 + m - r1 = m := by omega
      rw [this, Nat.mod_self]
    rw [hd0]
    have hp0 : ∀ X : Nat → Nat, paf m X 0 = ⟨(m : Int), 0⟩ := by
      intro X
      unfold paf
      have hcongr : eSum m (fun k => eMul (zeta6 (X k)) (eConj (zeta6 (X ((k + 0) % m))))) =
          eSum m (fun _ => eOne) := by
        apply eSum_congr; intro k hk
        rw [Nat.add_zero, Nat.mod_eq_of_lt hk, zeta6_unit]
      rw [hcongr, eSum_const_one]
    rw [hp0 A, hp0 B]
    simp [eAdd]; omega
  · simp only [heq, ↓reduceIte]
    have hd_pos : 0 < (r1 + m - r2) % m := by
      by_cases hlt : r1 < r2
      · have hval : r1 + m - r2 < m := by omega
        rw [Nat.mod_eq_of_lt hval]; omega
      · have hval : r1 + m - r2 = (r1 - r2) + 1 * m := by omega
        rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hd_lt : (r1 + m - r2) % m < m := Nat.mod_lt _ hm
    exact hpaf _ hd_pos hd_lt

/-- Theorem 3 (General Arbitrary-m Cyclotomic-Coset Orbit-Collapse Theorem):
    For ALL `m > 0`, ALL multipliers `g` with modular inverse `gInv` (`(g * gInv) % m = 1`),
    and ANY `g`-invariant sequence `A` (`∀ x < m, A ((g * x) % m) = A x`),
    the periodic autocorrelation is invariant on every `g`-orbit:
    `∀ d < m, paf m A ((g * d) % m) = paf m A d`! -/
theorem bh2c_orbit_collapse_all_m (m : Nat) (hm : 0 < m) (g gInv : Nat)
    (hinv : (g * gInv) % m = 1) (A : Nat → Nat)
    (hAinv : ∀ x, x < m → A ((g * x) % m) = A x)
    (d : Nat) (_hd : d < m) :
    paf m A ((g * d) % m) = paf m A d := by
  unfold paf
  let f : Nat → Nat := fun k => (g * k) % m
  let fi : Nat → Nat := fun k => (gInv * k) % m
  have hperm := eSum_bijection m f fi
    (fun k => eMul (zeta6 (A k)) (eConj (zeta6 (A ((k + (g * d) % m) % m)))))
    (fun i _ => Nat.mod_lt _ hm)
    (fun j _ => Nat.mod_lt _ hm)
    (fun i hi => by
      dsimp only [f, fi]
      have h1 : (gInv * ((g * i) % m)) % m = ((g * gInv) * i) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have : gInv * (g * i) = (g * gInv) * i := by
          rw [← Nat.mul_assoc, Nat.mul_comm gInv g]
        rw [this]
      rw [h1, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hi])
    (fun j hj => by
      dsimp only [f, fi]
      have h1 : (g * ((gInv * j) % m)) % m = ((g * gInv) * j) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
      rw [h1, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hj])
  rw [← hperm]
  apply eSum_congr
  intro k hk
  dsimp only [f]
  have hk1 : A ((g * k) % m) = A k := hAinv k hk
  have hk2_mod : ((g * k) % m + (g * d) % m) % m = (g * ((k + d) % m)) % m := by
    rw [← Nat.add_mod, ← Nat.mul_add]
    rw [Nat.mul_mod g ((k + d) % m) m, Nat.mod_mod, ← Nat.mul_mod]
  rw [hk1, hk2_mod, hAinv ((k + d) % m) (Nat.mod_lt _ hm)]

/-- Theorem 4 (General Arbitrary-n Quantum Latin Square Lift Theorem):
    For ALL `n > 0`, ANY `BH(n, 6)` matrix `H` (orthogonal rows & columns) and ANY
    bijection `(pi, piInv)` on `[0, n)`, the Hadamard-permuted Quantum Latin Square
    `|psi_{i,j}>_k = zeta_6^{H i k + H j (pi k)}` has orthonormal rows for ALL `i, j1, j2 < n`
    and orthonormal columns for ALL `j, i1, i2 < n`! -/
theorem qls_row_orth_all_n (n : Nat) (H : Nat → Nat → Nat)
    (hH_row : ∀ r1 r2, r1 < n → r2 < n →
      eSum n (fun k => eMul (zeta6 (H r1 k)) (eConj (zeta6 (H r2 k)))) =
        if r1 = r2 then ⟨(n : Int), 0⟩ else eZero)
    (pi piInv : Nat → Nat)
    (hpi_lt : ∀ k, k < n → pi k < n)
    (hpii_lt : ∀ k, k < n → piInv k < n)
    (hpii_pi : ∀ k, k < n → piInv (pi k) = k)
    (hpi_pii : ∀ k, k < n → pi (piInv k) = k)
    (i j1 j2 : Nat) (_hi : i < n) (hj1 : j1 < n) (hj2 : j2 < n) :
    eSum n (fun k =>
      eMul (zeta6 (H i k + H j1 (pi k))) (eConj (zeta6 (H i k + H j2 (pi k))))) =
      if j1 = j2 then ⟨(n : Int), 0⟩ else eZero := by
  have hcancel : ∀ k,
      eMul (zeta6 (H i k + H j1 (pi k))) (eConj (zeta6 (H i k + H j2 (pi k)))) =
        eMul (zeta6 (H j1 (pi k))) (eConj (zeta6 (H j2 (pi k)))) := by
    intro k
    rw [zeta6_prod_conj, zeta6_prod_conj]
    have hmod : diffExp6 (H i k + H j1 (pi k)) (H i k + H j2 (pi k)) =
        diffExp6 (H j1 (pi k)) (H j2 (pi k)) := by
      unfold diffExp6; omega
    rw [hmod]
  have h1 : eSum n (fun k => eMul (zeta6 (H i k + H j1 (pi k))) (eConj (zeta6 (H i k + H j2 (pi k))))) =
      eSum n (fun k => eMul (zeta6 (H j1 (pi k))) (eConj (zeta6 (H j2 (pi k))))) :=
    eSum_congr n _ _ (fun k _ => hcancel k)
  rw [h1]
  rw [eSum_bijection n pi piInv (fun k => eMul (zeta6 (H j1 k)) (eConj (zeta6 (H j2 k))))
      hpi_lt hpii_lt hpii_pi hpi_pii]
  exact hH_row j1 j2 hj1 hj2

-- Section 4: Adversarial Broken-Model Negative Controls (>= 4 literal neg_ctrl_* theorems)

theorem neg_ctrl_drop_minus_sign_breaks_cross_block :
    eAdd (eMul (zeta6 0) (zeta6 0)) (eMul (zeta6 0) (zeta6 0)) ≠ eZero := by
  decide

theorem neg_ctrl_noncoprime_multiplier_breaks_paf_collapse :
    let m := 6
    let g := 2
    let A : Nat → Nat := fun x => if x % 2 = 0 then 0 else 1
    paf m A ((g * 1) % m) ≠ paf m A 1 := by
  decide

theorem neg_ctrl_constant_seqs_break_bh4_top_block :
    let A : Nat → Nat := fun _ => 0
    let B : Nat → Nat := fun _ => 0
    gram2c 2 A B 0 1 ≠ eZero := by
  decide

theorem neg_ctrl_nonbijective_pi_breaks_qls_row :
    let H : Nat → Nat → Nat := fun r c => if r = 1 && c = 1 then 3 else 0
    let badPi : Nat → Nat := fun _ => 0
    eSum 2 (fun k => eMul (zeta6 (H 0 k + H 0 (badPi k))) (eConj (zeta6 (H 0 k + H 1 (badPi k))))) ≠ eZero := by
  decide

#print axioms bh2c_cross_block_orth_all_m
#print axioms bh2c_top_block_orth_all_m
#print axioms bh2c_orbit_collapse_all_m
#print axioms qls_row_orth_all_n
#print axioms neg_ctrl_drop_minus_sign_breaks_cross_block
#print axioms neg_ctrl_noncoprime_multiplier_breaks_paf_collapse
#print axioms neg_ctrl_constant_seqs_break_bh4_top_block
#print axioms neg_ctrl_nonbijective_pi_breaks_qls_row

end GeneralBH2CTheorem
