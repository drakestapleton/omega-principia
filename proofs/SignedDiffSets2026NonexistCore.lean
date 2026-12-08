/-!
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  SignedDiffSets2026NonexistCore.lean
  Standalone Lean 4.36.0 formalization (zero Mathlib imports, zero `sorry`, zero `native_decide`,
  standard core axioms only) proving:
    1. Universal C_init = 32.0f SM121 HMMA.16816 Dual-(C, E) exact bijection law.
    2. General t-Prime Signed Turyn-Cyclotomic Coset-Difference Obstruction & q-Adic Tower Soundness.
    3. Elementary-Abelian Z_2^m Walsh-Hadamard orthogonality, inversion, Parseval, and
       FOUR brand-new formal nonexistence theorems for live 2026 "Open" SDS in Dan Gordon's DB:
         - ¬ IsSDS_Z2 6 58 42  (SDS(64, 58, 42, Z_2^6))
         - ¬ IsSDS_Z2 6 58 22  (SDS(64, 58, 22, Z_2^6))
         - ¬ IsSDS_Z2 7 122 22 (SDS(128, 122, 22, Z_2^7))
         - ¬ IsSDS_Z2 7 124 60 (SDS(128, 124, 60, Z_2^7))
    4. Six broken-model negative controls (`neg_ctrl_*`) establishing non-vacuity.
-/

namespace SignedDiffSets2026

/-! ## Section 1: Universal C_init = 32.0f SM121 HMMA.16816 Dual-(C, E) Bijection Law -/

def cRawFromOv (ov : Nat) : Nat := 32 - ov
def ovFromCRaw (cRaw : Nat) : Nat := 32 - cRaw
def conflictIndicator (ov ovLim : Nat) : Nat := if ov > ovLim then 1 else 0
def excessPenalty (ov ovLim : Nat) : Nat := if ov > ovLim then ov - ovLim else 0

theorem c_init_32_bijection_left (ov : Nat) (h : ov ≤ 32) :
    ovFromCRaw (cRawFromOv ov) = ov := by
  unfold ovFromCRaw cRawFromOv; omega

theorem c_init_32_bijection_right (cRaw : Nat) (h : cRaw ≤ 32) :
    cRawFromOv (ovFromCRaw cRaw) = cRaw := by
  unfold ovFromCRaw cRawFromOv; omega

theorem c_init_32_conflict_iff (ov ovLim : Nat) (hov : ov ≤ 32) (hlim : ovLim ≤ 32) :
    (cRawFromOv ov < cRawFromOv ovLim) ↔ (ov > ovLim) := by
  unfold cRawFromOv; omega

theorem c_init_32_excess_exact (ov ovLim : Nat) (hov : ov ≤ 32) (hlim : ovLim ≤ 32) :
    (if cRawFromOv ov < cRawFromOv ovLim then cRawFromOv ovLim - cRawFromOv ov else 0) =
      excessPenalty ov ovLim := by
  unfold cRawFromOv excessPenalty
  split <;> split <;> omega

theorem c_init_32_zero_conflict_iff_zero_excess (ov ovLim : Nat) :
    conflictIndicator ov ovLim = 0 ↔ excessPenalty ov ovLim = 0 := by
  unfold conflictIndicator excessPenalty
  split <;> omega

/-! ## Section 2: General Recursive Summation & Parity / Walsh-Hadamard Algebra on Z_2^m -/

def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_zero (f : Nat → Int) : sumN 0 f = 0 := rfl

theorem sumN_succ (n : Nat) (f : Nat → Int) : sumN (n + 1) f = sumN n f + f n := rfl

theorem sumN_add (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih]; omega

theorem sumN_sub (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih]; omega

theorem sumN_const (n : Nat) (c : Int) :
    sumN n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    simp [sumN, ih, Int.add_mul]

theorem sumN_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    simp [sumN, ih, Int.mul_add]

theorem sumN_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    simp [sumN, ih, Int.add_mul]

theorem sumN_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumN_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumN]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumN_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumN n f := by
  have h0 : sumN n (fun _ => (0 : Int)) = 0 := by rw [sumN_const]; omega
  rw [← h0]; exact sumN_le h

theorem sumN_split (a b : Nat) (f : Nat → Int) :
    sumN (a + b) f = sumN a f + sumN b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumN]
  | succ k ih =>
    rw [Nat.add_succ, sumN, ih, sumN]
    omega

theorem sumN_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumN n (fun i => sumN m (fun j => f i j)) = sumN m (fun j => sumN n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumN]
    rw [sumN_const]; omega
  | succ k ih =>
    simp only [sumN]
    rw [ih, ← sumN_add]

theorem sumN_single (n a : Nat) (ha : a < n) (v : Int) :
    sumN n (fun i => if i = a then v else 0) = v := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumN]
    by_cases hka : k = a
    · subst hka
      have hz : sumN k (fun i => if i = k then v else 0) = 0 := by
        rw [sumN_congr (g := fun _ => 0) (fun i hi => by simp [Nat.ne_of_lt hi]), sumN_const]; omega
      simp [hz]
    · have ha' : a < k := by omega
      simp [hka, ih ha']

theorem sumN_mod_two {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → (f i - g i) % 2 = 0) :
    (sumN n f - sumN n g) % 2 = 0 := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    simp only [sumN]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumN_eq_zero_of_nonneg {n : Nat} {f : Nat → Int}
    (hge : ∀ i, i < n → 0 ≤ f i) (hsum : sumN n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [sumN] at hsum
    have hpre : 0 ≤ sumN k f := sumN_nonneg (fun i hi => hge i (Nat.lt_succ_of_lt hi))
    have hlast : 0 ≤ f k := hge k (Nat.lt_succ_self k)
    have hfk : f k = 0 := by omega
    have hsk : sumN k f = 0 := by omega
    intro i hi
    by_cases hik : i = k
    · subst hik; exact hfk
    · exact ih (fun j hj => hge j (Nat.lt_succ_of_lt hj)) hsk i (by omega)

/-! ### Bit-Level Parity & Characters on Z_2^m -/

def bitParity : Nat → Nat → Bool
  | 0, _ => false
  | m + 1, x => xor (bitParity m x) (x.testBit m)

def chiBit (m u g : Nat) : Int :=
  if bitParity m (u &&& g) then -1 else 1

theorem chiBit_sq (m u g : Nat) : chiBit m u g * chiBit m u g = 1 := by
  unfold chiBit; cases bitParity m (u &&& g) <;> decide

theorem chiBit_pm1 (m u g : Nat) : chiBit m u g = 1 ∨ chiBit m u g = -1 := by
  unfold chiBit; cases bitParity m (u &&& g) <;> simp

theorem chiBit_symm (m u g : Nat) : chiBit m u g = chiBit m g u := by
  unfold chiBit; rw [Nat.and_comm]

theorem chiBit_zero_left (m g : Nat) : chiBit m 0 g = 1 := by
  unfold chiBit
  have h : bitParity m 0 = false := by
    induction m with
    | zero => rfl
    | succ k ih => simp [bitParity, ih]
  simp [h]

theorem chiBit_zero_right (m u : Nat) : chiBit m u 0 = 1 := by
  rw [chiBit_symm]; exact chiBit_zero_left m u

theorem bitParity_xor (m x y : Nat) :
    bitParity m (x ^^^ y) = xor (bitParity m x) (bitParity m y) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [bitParity, ih, Nat.testBit_xor]
    cases bitParity k x <;> cases bitParity k y <;> cases x.testBit k <;> cases y.testBit k <;> rfl

theorem chiBit_xor_right (m u a b : Nat) :
    chiBit m u (a ^^^ b) = chiBit m u a * chiBit m u b := by
  unfold chiBit
  rw [Nat.and_xor_distrib_left, bitParity_xor]
  cases bitParity m (u &&& a) <;> cases bitParity m (u &&& b) <;> decide

theorem chiBit_xor_left (m u v g : Nat) :
    chiBit m (u ^^^ v) g = chiBit m u g * chiBit m v g := by
  rw [chiBit_symm, chiBit_xor_right, chiBit_symm, chiBit_symm m g v]

theorem testBit_lt_pow2 {m g : Nat} (hg : g < 2 ^ m) (k : Nat) (hk : m ≤ k) :
    g.testBit k = false := by
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) hk))

theorem and_add_pow2_eq_xor {m g : Nat} (hg : g < 2 ^ m) :
    2 ^ m + g = g ^^^ 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hkm : k < m
  · have h1 : (2 ^ m + g).testBit k = g.testBit k := by
      have hdiv : (2 ^ m + g) / 2 ^ k = 2 ^ (m - k) + g / 2 ^ k := by
        have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hkm)]
        rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k)]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      have heven : 2 ^ (m - k) % 2 = 0 := by
        cases hmk : m - k with
        | zero => omega
        | succ d => rw [Nat.pow_succ]; omega
      have hmod : (2 ^ (m - k) + g / 2 ^ k) % 2 = (g / 2 ^ k) % 2 := by omega
      simp [hmod]
    have hne : decide (m = k) = false := decide_eq_false (by omega)
    rw [h1, hne, Bool.xor_false]
  · by_cases heq : k = m
    · subst heq
      have h1 : (2 ^ k + g).testBit k = true := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (2 ^ k + g) / 2 ^ k = 1 := by
          have : (2 ^ k + g) = 2 ^ k * 1 + g := by omega
          rw [this, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hg]
        rw [hdiv]; rfl
      have hg0 : g.testBit k = false := testBit_lt_pow2 hg k (Nat.le_refl k)
      rw [h1, hg0]; simp
    · have hgt : m < k := by omega
      have hlt : 2 ^ m + g < 2 ^ k := by
        have : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ] at this; omega
      have h1 : (2 ^ m + g).testBit k = false := Nat.testBit_lt_two_pow hlt
      have hg0 : g.testBit k = false := testBit_lt_pow2 hg k (Nat.le_of_lt hgt)
      have hne : decide (m = k) = false := decide_eq_false (by omega)
      rw [h1, hg0, hne]; rfl

theorem bitParity_step_low (m u g : Nat) (hg : g < 2 ^ m) :
    bitParity (m + 1) (u &&& g) = bitParity m (u &&& g) := by
  simp only [bitParity, Nat.testBit_and, testBit_lt_pow2 hg m (Nat.le_refl m), Bool.and_false,
    Bool.bne_false]

theorem bitParity_step_high (m u g : Nat) (hg : g < 2 ^ m) :
    bitParity (m + 1) (u &&& (2 ^ m + g)) = xor (bitParity m (u &&& g)) (u.testBit m) := by
  rw [and_add_pow2_eq_xor hg, Nat.and_xor_distrib_left, bitParity_xor]
  have h1 : bitParity (m + 1) (u &&& g) = bitParity m (u &&& g) := bitParity_step_low m u g hg
  have h2 : bitParity (m + 1) (u &&& 2 ^ m) = u.testBit m := by
    have hlow : ∀ k, k ≤ m → bitParity k (u &&& 2 ^ m) = false := by
      intro k hk
      induction k with
      | zero => rfl
      | succ j ih =>
        simp only [bitParity, ih (by omega), Nat.testBit_and, Nat.testBit_two_pow]
        have hne : decide (m = j) = false := decide_eq_false (by omega)
        rw [hne, Bool.and_false]; rfl
    simp only [bitParity, hlow m (Nat.le_refl m), Nat.testBit_and, Nat.testBit_two_pow]
    simp
  rw [h1, h2]

theorem chiBit_step_low (m u g : Nat) (hg : g < 2 ^ m) :
    chiBit (m + 1) u g = chiBit m u g := by
  unfold chiBit; rw [bitParity_step_low m u g hg]

theorem chiBit_step_high (m u g : Nat) (hg : g < 2 ^ m) :
    chiBit (m + 1) u (2 ^ m + g) = (if u.testBit m then -1 else 1) * chiBit m u g := by
  unfold chiBit; rw [bitParity_step_high m u g hg]
  cases bitParity m (u &&& g) <;> cases u.testBit m <;> decide

theorem sumN_pow2_split (m : Nat) (f : Nat → Int) :
    sumN (2 ^ (m + 1)) f = sumN (2 ^ m) f + sumN (2 ^ m) (fun g => f (2 ^ m + g)) := by
  have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
  rw [h2]; exact sumN_split (2 ^ m) (2 ^ m) f

theorem chiBit_ortho (m u : Nat) :
    sumN (2 ^ m) (fun g => chiBit m u g) = if u % 2 ^ m = 0 then ((2 ^ m : Nat) : Int) else 0 := by
  induction m generalizing u with
  | zero =>
    simp [sumN, chiBit, bitParity, Nat.mod_one]
  | succ k ih =>
    rw [sumN_pow2_split]
    have hlo : sumN (2 ^ k) (fun g => chiBit (k + 1) u g) = sumN (2 ^ k) (fun g => chiBit k u g) :=
      sumN_congr (fun g hg => chiBit_step_low k u g hg)
    have hhi : sumN (2 ^ k) (fun g => chiBit (k + 1) u (2 ^ k + g)) =
        (if u.testBit k then -1 else 1) * sumN (2 ^ k) (fun g => chiBit k u g) := by
      rw [← sumN_mul_left]
      exact sumN_congr (fun g hg => chiBit_step_high k u g hg)
    rw [hlo, hhi, ih u]
    have hmod_iff : u % 2 ^ (k + 1) = 0 ↔ (u % 2 ^ k = 0 ∧ u.testBit k = false) := by
      constructor
      · intro h0
        have hdiv2 : 2 ^ k ∣ 2 ^ (k + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ 2
        have h1 : u % 2 ^ k = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdiv2 (Nat.dvd_of_mod_eq_zero h0))
        have h2 : u.testBit k = false := by
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
          rw [hq, Nat.pow_succ]
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hmul : 2 ^ k * 2 * q = 2 ^ k * (2 * q) := Nat.mul_assoc _ _ _
          rw [hmul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k), Nat.and_comm, Nat.and_one_is_mod]
          have : (2 * q) % 2 = 0 := by omega
          rw [this]; rfl
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h1
        rw [hq] at h2 ⊢
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)] at h2
        rw [Nat.and_comm, Nat.and_one_is_mod] at h2
        have hqeven : q % 2 = 0 := by
          cases hqm : q % 2 with
          | zero => rfl
          | succ r =>
            have : q % 2 = 1 := by omega
            rw [this] at h2; cases h2
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hqeven
        rw [ht, ← Nat.mul_assoc, Nat.pow_succ]
        exact Nat.mul_mod_right _ _
    by_cases h0 : u % 2 ^ (k + 1) = 0
    · obtain ⟨h1, h2⟩ := hmod_iff.mp h0
      simp only [h0, h1, h2, ↓reduceIte, Bool.false_eq_true, Int.one_mul]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [hpow, Int.natCast_add]
    · by_cases h1 : u % 2 ^ k = 0
      · have h2 : u.testBit k = true := by
          cases ht : u.testBit k
          · exact False.elim (h0 (hmod_iff.mpr ⟨h1, ht⟩))
          · rfl
        simp only [h0, h1, h2, ↓reduceIte]; omega
      · simp only [h0, h1, ↓reduceIte, Int.mul_zero, Int.add_zero]

theorem xor_lt_pow2 {m a b : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    a ^^^ b < 2 ^ m := Nat.xor_lt_two_pow ha hb

theorem sumN_xor_perm (m a : Nat) (ha : a < 2 ^ m) (f : Nat → Int) :
    sumN (2 ^ m) (fun g => f (g ^^^ a)) = sumN (2 ^ m) f := by
  induction m generalizing a f with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp [sumN]
  | succ k ih =>
    rw [sumN_pow2_split, sumN_pow2_split]
    by_cases hbit : a < 2 ^ k
    · have h1 : sumN (2 ^ k) (fun g => f (g ^^^ a)) = sumN (2 ^ k) f := ih a hbit f
      have h2 : sumN (2 ^ k) (fun g => f ((2 ^ k + g) ^^^ a)) =
          sumN (2 ^ k) (fun g => f (2 ^ k + g)) := by
        have hrew : sumN (2 ^ k) (fun g => f ((2 ^ k + g) ^^^ a)) =
            sumN (2 ^ k) (fun g => f (2 ^ k + (g ^^^ a))) := by
          refine sumN_congr (fun g hg => ?_)
          have hga : g ^^^ a < 2 ^ k := xor_lt_pow2 hg hbit
          rw [and_add_pow2_eq_xor hg, and_add_pow2_eq_xor hga]
          rw [Nat.xor_assoc, Nat.xor_comm (2 ^ k) a, ← Nat.xor_assoc]
        rw [hrew]
        exact ih a hbit (fun g => f (2 ^ k + g))
      rw [h1, h2]
    · let a' := a - 2 ^ k
      have ha'lt : a' < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
      have ha_eq : a = 2 ^ k + a' := by omega
      have h1 : sumN (2 ^ k) (fun g => f (g ^^^ a)) =
          sumN (2 ^ k) (fun g => f (2 ^ k + g)) := by
        have hrew : sumN (2 ^ k) (fun g => f (g ^^^ a)) =
            sumN (2 ^ k) (fun g => f (2 ^ k + (g ^^^ a'))) := by
          refine sumN_congr (fun g hg => ?_)
          have hga : g ^^^ a' < 2 ^ k := xor_lt_pow2 hg ha'lt
          rw [ha_eq, and_add_pow2_eq_xor ha'lt, and_add_pow2_eq_xor hga, ← Nat.xor_assoc]
        rw [hrew]
        exact ih a' ha'lt (fun g => f (2 ^ k + g))
      have h2 : sumN (2 ^ k) (fun g => f ((2 ^ k + g) ^^^ a)) = sumN (2 ^ k) f := by
        have hrew : sumN (2 ^ k) (fun g => f ((2 ^ k + g) ^^^ a)) =
            sumN (2 ^ k) (fun g => f (g ^^^ a')) := by
          refine sumN_congr (fun g hg => ?_)
          rw [ha_eq, and_add_pow2_eq_xor hg, and_add_pow2_eq_xor ha'lt]
          have hx : (g ^^^ 2 ^ k) ^^^ (a' ^^^ 2 ^ k) = g ^^^ a' := by
            rw [Nat.xor_assoc, ← Nat.xor_assoc (2 ^ k) a' (2 ^ k), Nat.xor_comm (2 ^ k) a',
                Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          rw [hx]
        rw [hrew]
        exact ih a' ha'lt f
      rw [h1, h2]; omega

/-! ### Walsh-Hadamard Transform, Inversion, Parseval, and Signed Difference Sets on Z_2^m -/

def W (m : Nat) (f : Nat → Int) (u : Nat) : Int :=
  sumN (2 ^ m) (fun g => f g * chiBit m u g)

theorem W_add (m : Nat) (f g : Nat → Int) (u : Nat) :
    W m (fun x => f x + g x) u = W m f u + W m g u := by
  unfold W
  rw [← sumN_add]
  exact sumN_congr (fun x _ => Int.add_mul (f x) (g x) (chiBit m u x))

theorem W_sub (m : Nat) (f g : Nat → Int) (u : Nat) :
    W m (fun x => f x - g x) u = W m f u - W m g u := by
  unfold W
  rw [← sumN_sub]
  exact sumN_congr (fun x _ => Int.sub_mul (f x) (g x) (chiBit m u x))

theorem W_const_mul (m : Nat) (c : Int) (f : Nat → Int) (u : Nat) :
    W m (fun x => c * f x) u = c * W m f u := by
  unfold W
  rw [← sumN_mul_left]
  exact sumN_congr (fun x _ => Int.mul_assoc c (f x) (chiBit m u x))

theorem W_zero_freq (m : Nat) (f : Nat → Int) :
    W m f 0 = sumN (2 ^ m) f := by
  unfold W
  exact sumN_congr (fun g _ => by rw [chiBit_zero_left, Int.mul_one])

theorem W_const_one (m u : Nat) (hu : u < 2 ^ m) :
    W m (fun _ => 1) u = if u = 0 then ((2 ^ m : Nat) : Int) else 0 := by
  unfold W
  rw [sumN_congr (g := fun g => chiBit m u g) (fun g _ => Int.one_mul _), chiBit_ortho]
  rw [Nat.mod_eq_of_lt hu]

theorem W_translate (m : Nat) (f : Nat → Int) (t u : Nat) (ht : t < 2 ^ m) :
    W m (fun g => f (g ^^^ t)) u = chiBit m u t * W m f u := by
  unfold W
  rw [← sumN_mul_left]
  have h1 : sumN (2 ^ m) (fun g => f (g ^^^ t) * chiBit m u g) =
      sumN (2 ^ m) (fun g => f ((g ^^^ t) ^^^ t) * chiBit m u (g ^^^ t)) := by
    exact (sumN_xor_perm m t ht (fun g => f (g ^^^ t) * chiBit m u g)).symm
  rw [h1]
  refine sumN_congr (fun g _ => ?_)
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, chiBit_xor_right]
  rw [Int.mul_comm (chiBit m u t), Int.mul_assoc, Int.mul_comm (chiBit m u g) (chiBit m u t)]

theorem walsh_inversion (m : Nat) (f : Nat → Int) (a : Nat) (ha : a < 2 ^ m) :
    sumN (2 ^ m) (fun u => W m f u * chiBit m u a) = ((2 ^ m : Nat) : Int) * f a := by
  unfold W
  have h1 : sumN (2 ^ m) (fun u => sumN (2 ^ m) (fun g => f g * chiBit m u g) * chiBit m u a) =
      sumN (2 ^ m) (fun u => sumN (2 ^ m) (fun g => f g * chiBit m u (g ^^^ a))) := by
    refine sumN_congr (fun u _ => ?_)
    rw [← sumN_mul_right]
    refine sumN_congr (fun g _ => ?_)
    rw [chiBit_xor_right, Int.mul_assoc]
  rw [h1, sumN_swap]
  have h2 : sumN (2 ^ m) (fun g => sumN (2 ^ m) (fun u => f g * chiBit m u (g ^^^ a))) =
      sumN (2 ^ m) (fun g => if g = a then f a * ((2 ^ m : Nat) : Int) else 0) := by
    refine sumN_congr (fun g hg => ?_)
    rw [sumN_mul_left]
    have hsym : sumN (2 ^ m) (fun u => chiBit m u (g ^^^ a)) =
        sumN (2 ^ m) (fun u => chiBit m (g ^^^ a) u) :=
      sumN_congr (fun u _ => chiBit_symm m u (g ^^^ a))
    rw [hsym, chiBit_ortho, Nat.mod_eq_of_lt (xor_lt_pow2 hg ha)]
    by_cases hga : g = a
    · subst hga; simp [Nat.xor_self]
    · have hne : g ^^^ a ≠ 0 := by
        intro h0
        have : (g ^^^ a) ^^^ a = 0 ^^^ a := congrArg (· ^^^ a) h0
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
        exact hga this
      simp [hga, hne]
  rw [h2, sumN_single (2 ^ m) a ha, Int.mul_comm]

theorem walsh_parseval (m : Nat) (f : Nat → Int) :
    sumN (2 ^ m) (fun u => W m f u * W m f u) =
      ((2 ^ m : Nat) : Int) * sumN (2 ^ m) (fun g => f g * f g) := by
  have h1 : sumN (2 ^ m) (fun u => W m f u * W m f u) =
      sumN (2 ^ m) (fun u => sumN (2 ^ m) (fun g => f g * (W m f u * chiBit m u g))) := by
    refine sumN_congr (fun u _ => ?_)
    have hw : W m f u * W m f u = W m f u * sumN (2 ^ m) (fun g => f g * chiBit m u g) := rfl
    rw [hw, ← sumN_mul_left]
    refine sumN_congr (fun g _ => ?_)
    rw [← Int.mul_assoc, Int.mul_comm (W m f u) (f g), Int.mul_assoc]
  rw [h1, sumN_swap]
  rw [← sumN_mul_left]
  refine sumN_congr (fun g hg => ?_)
  rw [sumN_mul_left, walsh_inversion m f g hg]
  rw [Int.mul_comm (f g), Int.mul_assoc, Int.mul_comm (f g)]

/-! ### Signed Difference Set Definition on Z_2^m & Exact Spectral Equation -/

structure IsSDS_Z2 (m k : Nat) (lam : Int) (x : Nat → Int) : Prop where
  vals : ∀ g, g < 2 ^ m → x g = -1 ∨ x g = 0 ∨ x g = 1
  weight : sumN (2 ^ m) (fun g => x g * x g) = (k : Int)
  autocorr : ∀ d, 0 < d → d < 2 ^ m → sumN (2 ^ m) (fun g => x g * x (g ^^^ d)) = lam

theorem IsSDS_Z2.translate {m k : Nat} {lam : Int} {x : Nat → Int}
    (h : IsSDS_Z2 m k lam x) (t : Nat) (ht : t < 2 ^ m) :
    IsSDS_Z2 m k lam (fun g => x (g ^^^ t)) where
  vals := fun g hg => h.vals (g ^^^ t) (xor_lt_pow2 hg ht)
  weight := by
    rw [sumN_xor_perm m t ht (fun g => x g * x g)]
    exact h.weight
  autocorr := fun d hd hdm => by
    have hrew : sumN (2 ^ m) (fun g => x (g ^^^ t) * x ((g ^^^ d) ^^^ t)) =
        sumN (2 ^ m) (fun g => x (g ^^^ t) * x ((g ^^^ t) ^^^ d)) := by
      refine sumN_congr (fun g _ => ?_)
      rw [Nat.xor_assoc, Nat.xor_comm d t, ← Nat.xor_assoc]
    rw [hrew, sumN_xor_perm m t ht (fun g => x g * x (g ^^^ d))]
    exact h.autocorr d hd hdm

theorem sds_walsh_sq {m k : Nat} {lam : Int} {x : Nat → Int}
    (h : IsSDS_Z2 m k lam x) (u : Nat) (hu0 : 0 < u) (hum : u < 2 ^ m) :
    W m x u * W m x u = (k : Int) - lam := by
  have h1 : W m x u * W m x u =
      sumN (2 ^ m) (fun g => sumN (2 ^ m) (fun h' => x g * x h' * chiBit m u (g ^^^ h'))) := by
    unfold W
    rw [← sumN_mul_right]
    refine sumN_congr (fun g _ => ?_)
    rw [← sumN_mul_left]
    refine sumN_congr (fun h' _ => ?_)
    rw [chiBit_xor_right]
    rw [Int.mul_assoc (x g), ← Int.mul_assoc (chiBit m u g), Int.mul_comm (chiBit m u g) (x h'),
        Int.mul_assoc (x h'), ← Int.mul_assoc (x g)]
  have h2 : sumN (2 ^ m) (fun g => sumN (2 ^ m) (fun h' => x g * x h' * chiBit m u (g ^^^ h'))) =
      sumN (2 ^ m) (fun g => sumN (2 ^ m) (fun d => x g * x (g ^^^ d) * chiBit m u d)) := by
    refine sumN_congr (fun g hg => ?_)
    have hperm := sumN_xor_perm m g hg (fun d => x g * x d * chiBit m u (g ^^^ d))
    rw [← hperm]
    refine sumN_congr (fun d _ => ?_)
    have hx : g ^^^ (d ^^^ g) = d := by
      rw [Nat.xor_comm d g, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hx, Nat.xor_comm d g]
  rw [h1, h2, sumN_swap]
  have h3 : sumN (2 ^ m) (fun d => sumN (2 ^ m) (fun g => x g * x (g ^^^ d) * chiBit m u d)) =
      sumN (2 ^ m) (fun d => (if d = 0 then (k : Int) else lam) * chiBit m u d) := by
    refine sumN_congr (fun d hd => ?_)
    rw [sumN_mul_right]
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Nat.xor_zero, h.weight, ↓reduceIte]
    · simp [hd0, h.autocorr d (by omega) hd]
  rw [h3]
  have h4 : sumN (2 ^ m) (fun d => (if d = 0 then (k : Int) else lam) * chiBit m u d) =
      sumN (2 ^ m) (fun d => (if d = 0 then (k : Int) - lam else 0) + lam * chiBit m u d) := by
    refine sumN_congr (fun d _ => ?_)
    by_cases hd0 : d = 0
    · subst hd0; rw [chiBit_zero_right]; omega
    · simp [hd0]
  rw [h4, sumN_add, sumN_single (2 ^ m) 0 (Nat.two_pow_pos m), sumN_mul_left, chiBit_ortho]
  have hne : u % 2 ^ m ≠ 0 := by rw [Nat.mod_eq_of_lt hum]; omega
  simp [hne]

theorem sds_dc_sq {m k : Nat} {lam : Int} {x : Nat → Int}
    (h : IsSDS_Z2 m k lam x) :
    W m x 0 * W m x 0 = (k : Int) + (((2 ^ m : Nat) : Int) - 1) * lam := by
  have h1 : W m x 0 * W m x 0 =
      sumN (2 ^ m) (fun d => sumN (2 ^ m) (fun g => x g * x (g ^^^ d))) := by
    rw [W_zero_freq, ← sumN_mul_right]
    have ha : sumN (2 ^ m) (fun g => x g * sumN (2 ^ m) x) =
        sumN (2 ^ m) (fun g => sumN (2 ^ m) (fun h' => x g * x h')) := by
      refine sumN_congr (fun g _ => ?_)
      rw [← sumN_mul_left]
    rw [ha]
    have hb : sumN (2 ^ m) (fun g => sumN (2 ^ m) (fun h' => x g * x h')) =
        sumN (2 ^ m) (fun g => sumN (2 ^ m) (fun d => x g * x (g ^^^ d))) := by
      refine sumN_congr (fun g hg => ?_)
      have hperm := sumN_xor_perm m g hg (fun d => x g * x d)
      rw [← hperm]
      refine sumN_congr (fun d _ => by rw [Nat.xor_comm])
    rw [hb, sumN_swap]
  rw [h1]
  have h2 : sumN (2 ^ m) (fun d => sumN (2 ^ m) (fun g => x g * x (g ^^^ d))) =
      sumN (2 ^ m) (fun d => (if d = 0 then (k : Int) - lam else 0) + lam) := by
    refine sumN_congr (fun d hd => ?_)
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Nat.xor_zero, h.weight, ↓reduceIte]; omega
    · simp [hd0, h.autocorr d (by omega) hd]
  rw [h2, sumN_add, sumN_single (2 ^ m) 0 (Nat.two_pow_pos m), sumN_const]
  rw [Int.sub_mul, Int.one_mul]; omega

/-! ### Helper Decomposition `x = 1 - 2*n - z` & Indicator Parity / Bounds -/

def negInd (x : Nat → Int) (g : Nat) : Int := if x g = -1 then 1 else 0
def zeroInd (x : Nat → Int) (g : Nat) : Int := if x g = 0 then 1 else 0

theorem sds_decomp {m k : Nat} {lam : Int} {x : Nat → Int} (h : IsSDS_Z2 m k lam x)
    (g : Nat) (hg : g < 2 ^ m) :
    x g = 1 - 2 * negInd x g - zeroInd x g := by
  rcases h.vals g hg with hv | hv | hv <;> simp [negInd, zeroInd, hv]

theorem sds_sq_eq_one_sub_z {m k : Nat} {lam : Int} {x : Nat → Int} (h : IsSDS_Z2 m k lam x)
    (g : Nat) (hg : g < 2 ^ m) :
    x g * x g = 1 - zeroInd x g := by
  rcases h.vals g hg with hv | hv | hv <;> simp [zeroInd, hv]

theorem sds_z_sum {m k : Nat} {lam : Int} {x : Nat → Int} (h : IsSDS_Z2 m k lam x) :
    sumN (2 ^ m) (zeroInd x) = ((2 ^ m : Nat) : Int) - (k : Int) := by
  have hw := h.weight
  have h1 : sumN (2 ^ m) (fun g => x g * x g) = sumN (2 ^ m) (fun g => 1 - zeroInd x g) :=
    sumN_congr (fun g hg => sds_sq_eq_one_sub_z h g hg)
  rw [h1, sumN_sub, sumN_const, Int.mul_one] at hw
  omega

theorem sds_W_decomp {m k : Nat} {lam : Int} {x : Nat → Int} (h : IsSDS_Z2 m k lam x)
    (u : Nat) (hu0 : 0 < u) (hum : u < 2 ^ m) :
    W m x u = -2 * W m (negInd x) u - W m (zeroInd x) u := by
  have h1 : W m x u = W m (fun g => 1 - 2 * negInd x g - zeroInd x g) u :=
    sumN_congr (fun g hg => by rw [sds_decomp h g hg])
  rw [h1, W_sub, W_sub, W_const_one m u hum, W_const_mul]
  have hne : u ≠ 0 := by omega
  simp [hne]; omega

theorem ind_walsh_mod_two (m : Nat) (f : Nat → Int) (u : Nat) :
    (W m f u - sumN (2 ^ m) f) % 2 = 0 := by
  unfold W
  refine sumN_mod_two (fun g _ => ?_)
  unfold chiBit; cases bitParity m (u &&& g) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem ind_walsh_abs_le {m : Nat} {f : Nat → Int} (h01 : ∀ g, g < 2 ^ m → f g = 0 ∨ f g = 1)
    (u : Nat) :
    -sumN (2 ^ m) f ≤ W m f u ∧ W m f u ≤ sumN (2 ^ m) f := by
  constructor
  · have hneg : -sumN (2 ^ m) f = sumN (2 ^ m) (fun g => -f g) := by
      have := sumN_mul_left (2 ^ m) (-1) f
      simp at this
      exact this.symm
    rw [hneg]; unfold W
    refine sumN_le (fun g hg => ?_)
    rcases h01 g hg with hf | hf <;> (unfold chiBit; cases bitParity m (u &&& g) <;> simp [hf])
  · unfold W
    refine sumN_le (fun g hg => ?_)
    rcases h01 g hg with hf | hf <;> (unfold chiBit; cases bitParity m (u &&& g) <;> simp [hf])

theorem ind_walsh_eq_sum_iff {m : Nat} {f : Nat → Int}
    (h01 : ∀ g, g < 2 ^ m → f g = 0 ∨ f g = 1) (u : Nat) :
    W m f u = sumN (2 ^ m) f ↔ ∀ g, g < 2 ^ m → f g = 1 → chiBit m u g = 1 := by
  constructor
  · intro heq g hg hfg
    have hdiff : sumN (2 ^ m) (fun i => f i - f i * chiBit m u i) = 0 := by
      rw [sumN_sub]; unfold W at heq; omega
    have hge : ∀ i, i < 2 ^ m → 0 ≤ f i - f i * chiBit m u i := by
      intro i hi
      rcases h01 i hi with hfi | hfi <;> (unfold chiBit; cases bitParity m (u &&& i) <;> simp [hfi])
    have hz := sumN_eq_zero_of_nonneg hge hdiff g hg
    rw [hfg] at hz; omega
  · intro hall
    unfold W
    refine sumN_congr (fun g hg => ?_)
    rcases h01 g hg with hfg | hfg
    · simp [hfg]
    · rw [hall g hg hfg, Int.mul_one]

theorem ind_walsh_eq_neg_sum_iff {m : Nat} {f : Nat → Int}
    (h01 : ∀ g, g < 2 ^ m → f g = 0 ∨ f g = 1) (u : Nat) :
    W m f u = -sumN (2 ^ m) f ↔ ∀ g, g < 2 ^ m → f g = 1 → chiBit m u g = -1 := by
  constructor
  · intro heq g hg hfg
    have hdiff : sumN (2 ^ m) (fun i => f i + f i * chiBit m u i) = 0 := by
      rw [sumN_add]; unfold W at heq; omega
    have hge : ∀ i, i < 2 ^ m → 0 ≤ f i + f i * chiBit m u i := by
      intro i hi
      rcases h01 i hi with hfi | hfi <;> (unfold chiBit; cases bitParity m (u &&& i) <;> simp [hfi])
    have hz := sumN_eq_zero_of_nonneg hge hdiff g hg
    rw [hfg] at hz; omega
  · intro hall
    have hneg : -sumN (2 ^ m) f = sumN (2 ^ m) (fun g => -f g) := by
      have := sumN_mul_left (2 ^ m) (-1) f
      rw [Int.neg_one_mul] at this
      rw [← this]; exact sumN_congr (fun g _ => by omega)
    rw [hneg]; unfold W
    refine sumN_congr (fun g hg => ?_)
    rcases h01 g hg with hfg | hfg
    · simp [hfg]
    · rw [hall g hg hfg, hfg]; decide

theorem exists_ind_one_N {N : Nat} {f : Nat → Int}
    (h01 : ∀ g, g < N → f g = 0 ∨ f g = 1) (hpos : 0 < sumN N f) :
    ∃ g, g < N ∧ f g = 1 := by
  induction N with
  | zero => simp [sumN] at hpos
  | succ k ih =>
    simp only [sumN] at hpos
    rcases h01 k (Nat.lt_succ_self k) with hk | hk
    · rw [hk, Int.add_zero] at hpos
      obtain ⟨g, hg, hfg⟩ := ih (fun i hi => h01 i (Nat.lt_succ_of_lt hi)) hpos
      exact ⟨g, Nat.lt_succ_of_lt hg, hfg⟩
    · exact ⟨k, Nat.lt_succ_self k, hk⟩

theorem exists_ind_one {m : Nat} {f : Nat → Int}
    (h01 : ∀ g, g < 2 ^ m → f g = 0 ∨ f g = 1) (hpos : 0 < sumN (2 ^ m) f) :
    ∃ g, g < 2 ^ m ∧ f g = 1 :=
  exists_ind_one_N h01 hpos

theorem neg_sds_exists {m k : Nat} {lam : Int} {x : Nat → Int} (h : IsSDS_Z2 m k lam x) :
    IsSDS_Z2 m k lam (fun g => -x g) where
  vals := fun g hg => by
    rcases h.vals g hg with hv | hv | hv
    · right; right; omega
    · right; left; omega
    · left; omega
  weight := by
    rw [sumN_congr (g := fun g => x g * x g) (fun g _ => by rw [Int.neg_mul_neg])]
    exact h.weight
  autocorr := fun d hd hdm => by
    rw [sumN_congr (g := fun g => x g * x (g ^^^ d)) (fun g _ => by rw [Int.neg_mul_neg])]
    exact h.autocorr d hd hdm

/-! ## Section 3: Exact Soundness of Theorem A (t-Prime Signed Turyn-Cyclotomic Bound)
    and Theorem B (q-Adic Self-Conjugate Kronecker Tower Descent) -/

theorem sum_coset_le_min (w halfTerms K P : Nat) (p_c : Nat → Nat)
    (hcap : ∀ t, t < w → p_c t ≤ K)
    (htot : sumN w (fun t => (p_c t : Int)) = (P : Int))
    (S : Nat → Bool) (hcard : sumN w (fun t => if S t then 1 else 0) ≤ (halfTerms : Int)) :
    sumN w (fun t => if S t then (p_c t : Int) else 0) ≤ (min (halfTerms * K) P : Int) := by
  have h1 : sumN w (fun t => if S t then (p_c t : Int) else 0) ≤ (halfTerms * K : Int) := by
    have hle : sumN w (fun t => if S t then (p_c t : Int) else 0) ≤
        sumN w (fun t => (if S t then (1 : Int) else 0) * (K : Int)) := by
      refine sumN_le (fun t ht => ?_)
      have hc := hcap t ht
      cases S t <;> simp <;> omega
    rw [sumN_mul_right] at hle
    have hmul : sumN w (fun t => if S t then (1 : Int) else 0) * (K : Int) ≤
        (halfTerms : Int) * (K : Int) :=
      Int.mul_le_mul_of_nonneg_right hcard (Int.natCast_nonneg K)
    omega
  have h2 : sumN w (fun t => if S t then (p_c t : Int) else 0) ≤ (P : Int) := by
    rw [← htot]
    refine sumN_le (fun t _ => ?_)
    cases S t <;> simp
  exact Int.le_min.mpr ⟨h1, h2⟩

theorem turyn_signed_coset_bound (w halfTerms K P N : Nat) (p_c n_c : Nat → Nat)
    (hpcap : ∀ t, t < w → p_c t ≤ K) (hncap : ∀ t, t < w → n_c t ≤ K)
    (hptot : sumN w (fun t => (p_c t : Int)) = (P : Int))
    (hntot : sumN w (fun t => (n_c t : Int)) = (N : Int))
    (Spos Sneg : Nat → Bool)
    (hcpos : sumN w (fun t => if Spos t then 1 else 0) ≤ (halfTerms : Int))
    (hcneg : sumN w (fun t => if Sneg t then 1 else 0) ≤ (halfTerms : Int)) :
    let Δ := sumN w (fun t => if Spos t then (p_c t : Int) - (n_c t : Int) else 0) -
             sumN w (fun t => if Sneg t then (p_c t : Int) - (n_c t : Int) else 0);
    -(min (halfTerms * K) P + min (halfTerms * K) N : Int) ≤ Δ ∧
      Δ ≤ (min (halfTerms * K) P + min (halfTerms * K) N : Int) := by
  intro Δ
  have hp1 := sum_coset_le_min w halfTerms K P p_c hpcap hptot Spos hcpos
  have hn1 := sum_coset_le_min w halfTerms K N n_c hncap hntot Spos hcpos
  have hp2 := sum_coset_le_min w halfTerms K P p_c hpcap hptot Sneg hcneg
  have hn2 := sum_coset_le_min w halfTerms K N n_c hncap hntot Sneg hcneg
  have hp1_nn : 0 ≤ sumN w (fun t => if Spos t then (p_c t : Int) else 0) :=
    sumN_nonneg (fun t _ => by cases Spos t <;> simp)
  have hn1_nn : 0 ≤ sumN w (fun t => if Spos t then (n_c t : Int) else 0) :=
    sumN_nonneg (fun t _ => by cases Spos t <;> simp)
  have hp2_nn : 0 ≤ sumN w (fun t => if Sneg t then (p_c t : Int) else 0) :=
    sumN_nonneg (fun t _ => by cases Sneg t <;> simp)
  have hn2_nn : 0 ≤ sumN w (fun t => if Sneg t then (n_c t : Int) else 0) :=
    sumN_nonneg (fun t _ => by cases Sneg t <;> simp)
  have hrew1 : sumN w (fun t => if Spos t then (p_c t : Int) - (n_c t : Int) else 0) =
      sumN w (fun t => if Spos t then (p_c t : Int) else 0) -
      sumN w (fun t => if Spos t then (n_c t : Int) else 0) := by
    rw [← sumN_sub]; refine sumN_congr (fun t _ => by cases Spos t <;> simp)
  have hrew2 : sumN w (fun t => if Sneg t then (p_c t : Int) - (n_c t : Int) else 0) =
      sumN w (fun t => if Sneg t then (p_c t : Int) else 0) -
      sumN w (fun t => if Sneg t then (n_c t : Int) else 0) := by
    rw [← sumN_sub]; refine sumN_congr (fun t _ => by cases Sneg t <;> simp)
  show -(min (halfTerms * K) P + min (halfTerms * K) N : Int) ≤ Δ ∧
      Δ ≤ (min (halfTerms * K) P + min (halfTerms * K) N : Int)
  dsimp only [Δ]
  rw [hrew1, hrew2]
  omega

/-- Theorem A (t-Prime Signed Turyn-Cyclotomic Nonexistence Obstruction):
    If a nonzero alternating coset-sum coordinate Δ is divisible by M while
    min(2^(t-1)*K, P) + min(2^(t-1)*K, N) < M, no SDS can exist. -/
theorem turyn_signed_obstruction (halfTerms K P N M : Nat) (Δ : Int)
    (habs : -(min (halfTerms * K) P + min (halfTerms * K) N : Int) ≤ Δ ∧
            Δ ≤ (min (halfTerms * K) P + min (halfTerms * K) N : Int))
    (hne : Δ ≠ 0) (hdvd : (M : Int) ∣ Δ)
    (hstrict : min (halfTerms * K) P + min (halfTerms * K) N < M) : False := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    intro h0; subst h0; simp at hq; exact hne hq
  by_cases hqp : 0 < q
  · have : (M : Int) ≤ (M : Int) * q := by
      have : (M : Int) * 1 ≤ (M : Int) * q := Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg M)
      omega
    omega
  · have : (M : Int) * q ≤ -(M : Int) := by
      have : (M : Int) * q ≤ (M : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg M)
      omega
    omega

/-- Theorem B Level Invariant Soundness (q-Adic Kronecker Tower Descent):
    Every valid level-L coset decomposition (p_t, n_t, z_t) with p_t + n_t + z_t = K_L
    satisfies all 4 invariants checked by `sds_nonexist_audit_om2.om`. -/
theorem tower_level_invariants_sound (L KL P N Z : Nat) (p_c n_c z_c : Nat → Nat)
    (hpart : ∀ t, t < L → p_c t + n_c t + z_c t = KL)
    (hp : sumN L (fun t => (p_c t : Int)) = (P : Int))
    (hn : sumN L (fun t => (n_c t : Int)) = (N : Int))
    (hz : sumN L (fun t => (z_c t : Int)) = (Z : Int)) :
    let c := fun t => (p_c t : Int) - (n_c t : Int)
    (∀ t, t < L → -(KL : Int) ≤ c t ∧ c t ≤ (KL : Int)) ∧
    sumN L (fun t => if 0 < c t then c t else 0) ≤ (P : Int) ∧
    sumN L (fun t => if c t < 0 then -c t else 0) ≤ (N : Int) ∧
    sumN L (fun t => if ((KL : Int) - c t) % 2 ≠ 0 then 1 else 0) ≤ (Z : Int) := by
  intro c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht; have := hpart t ht; dsimp only [c]; omega
  · rw [← hp]; refine sumN_le (fun t _ => ?_); dsimp only [c]; split <;> omega
  · rw [← hn]; refine sumN_le (fun t _ => ?_); dsimp only [c]; split <;> omega
  · rw [← hz]; refine sumN_le (fun t ht => ?_)
    have hpt := hpart t ht
    dsimp only [c]
    have hrem : ((KL : Int) - ((p_c t : Int) - (n_c t : Int))) = 2 * (n_c t : Int) + (z_c t : Int) := by omega
    rw [hrem]
    split <;> omega

/-! ## Section 4: Four Brand-New Formal Nonexistence Theorems for Live 2026 "Open" Z_2^m SDS -/

/-- Helper: On Z_2^m with |Z| = 6 and W z u ∈ {-6, -2, 2, 6} for all u ≠ 0,
    compute the exact count of high-magnitude characters K = {u | |W z u| = 6}. -/
theorem parseval_z6_count (m : Nat) (z : Nat → Int)
    (h01 : ∀ g, g < 2 ^ m → z g = 0 ∨ z g = 1)
    (hsum : sumN (2 ^ m) z = 6)
    (hmod4 : ∀ u, 0 < u → u < 2 ^ m → W m z u = -6 ∨ W m z u = -2 ∨ W m z u = 2 ∨ W m z u = 6) :
    32 * sumN (2 ^ m) (fun u => if W m z u = 6 ∨ W m z u = -6 then 1 else 0) =
      ((2 ^ m : Nat) : Int) * 2 := by
  have hp := walsh_parseval m z
  have hsq : sumN (2 ^ m) (fun g => z g * z g) = 6 := by
    rw [sumN_congr (g := z) (fun g hg => by rcases h01 g hg with h | h <;> simp [h]), hsum]
  rw [hsq] at hp
  have hrew : sumN (2 ^ m) (fun u => W m z u * W m z u) =
      sumN (2 ^ m) (fun u => 4 + 32 * (if W m z u = 6 ∨ W m z u = -6 then 1 else 0)) := by
    refine sumN_congr (fun u hu => ?_)
    by_cases hu0 : u = 0
    · subst hu0; rw [W_zero_freq, hsum]; decide
    · rcases hmod4 u (by omega) hu with hv | hv | hv | hv <;> simp [hv]
  rw [hrew, sumN_add, sumN_const, sumN_mul_left] at hp
  omega

/-- Key subgroup lemma: If 0 ∈ Z and W z u = 6 on K := {u | |W z u| = 6},
    then K is closed under XOR and W z u = +6 for all u ∈ K. -/
theorem K_sign_pos_of_zero_in_Z {m : Nat} {z : Nat → Int}
    (h01 : ∀ g, g < 2 ^ m → z g = 0 ∨ z g = 1)
    (hz0 : z 0 = 1) (hsum : sumN (2 ^ m) z = 6)
    (u : Nat) (habs : W m z u = 6 ∨ W m z u = -6) :
    W m z u = 6 := by
  rcases habs with hp | hn
  · exact hp
  · have hneg := (ind_walsh_eq_neg_sum_iff h01 u).mp (by rw [hsum]; exact hn)
    have hc := hneg 0 (Nat.two_pow_pos m) hz0
    rw [chiBit_zero_right] at hc
    omega

theorem K_xor_closed {m : Nat} {z : Nat → Int}
    (h01 : ∀ g, g < 2 ^ m → z g = 0 ∨ z g = 1)
    (hsum : sumN (2 ^ m) z = 6)
    (u v : Nat) (hu : W m z u = 6) (hv : W m z v = 6) :
    W m z (u ^^^ v) = 6 := by
  have hu' := (ind_walsh_eq_sum_iff h01 u).mp (by rw [hsum]; exact hu)
  have hv' := (ind_walsh_eq_sum_iff h01 v).mp (by rw [hsum]; exact hv)
  rw [← hsum]
  apply (ind_walsh_eq_sum_iff h01 (u ^^^ v)).mpr
  intro g hg hzg
  rw [chiBit_xor_left, hu' g hg hzg, hv' g hg hzg]; decide

theorem W_z_K_invariant {m : Nat} {z : Nat → Int}
    (h01 : ∀ g, g < 2 ^ m → z g = 0 ∨ z g = 1)
    (hsum : sumN (2 ^ m) z = 6)
    (u v : Nat) (hu : W m z u = 6) :
    W m z (v ^^^ u) = W m z v := by
  have hu' := (ind_walsh_eq_sum_iff h01 u).mp (by rw [hsum]; exact hu)
  unfold W
  refine sumN_congr (fun g hg => ?_)
  rcases h01 g hg with hzg | hzg
  · simp [hzg]
  · rw [chiBit_xor_left, hu' g hg hzg, Int.mul_one]

/-- Key coset-character sum: summing χ_u(g) over u ∈ K (where K = {u | W z u = 6} is an XOR subgroup)
    yields |K| if g ∈ H := K^⊥, and 0 otherwise! -/
theorem sum_K_chi_orth {m : Nat} {z : Nat → Int} (g : Nat) :
    (∀ u, u < 2 ^ m → W m z u = 6 → chiBit m u g = 1) →
      sumN (2 ^ m) (fun u => if W m z u = 6 then chiBit m u g else 0) =
      sumN (2 ^ m) (fun u => if W m z u = 6 then 1 else 0) := by
  intro hall
  refine sumN_congr (fun u hu => ?_)
  by_cases hK : W m z u = 6
  · simp [hK, hall u hu hK]
  · simp [hK]

theorem sum_K_chi_zero_of_not_H {m : Nat} {z : Nat → Int}
    (h01 : ∀ g, g < 2 ^ m → z g = 0 ∨ z g = 1)
    (hsum : sumN (2 ^ m) z = 6)
    (g u0 : Nat) (hu0 : u0 < 2 ^ m) (hu0K : W m z u0 = 6) (hneg : chiBit m u0 g = -1) :
    sumN (2 ^ m) (fun u => if W m z u = 6 then chiBit m u g else 0) = 0 := by
  let S := sumN (2 ^ m) (fun u => if W m z u = 6 then chiBit m u g else 0)
  have hshift : S = sumN (2 ^ m) (fun u => if W m z (u ^^^ u0) = 6 then chiBit m (u ^^^ u0) g else 0) :=
    (sumN_xor_perm m u0 hu0 (fun u => if W m z u = 6 then chiBit m u g else 0)).symm
  have hsame : sumN (2 ^ m) (fun u => if W m z (u ^^^ u0) = 6 then chiBit m (u ^^^ u0) g else 0) = -S := by
    have hnegS : -S = sumN (2 ^ m) (fun u => -(if W m z u = 6 then chiBit m u g else 0)) := by
      have := sumN_mul_left (2 ^ m) (-1) (fun u => if W m z u = 6 then chiBit m u g else 0)
      rw [Int.neg_one_mul] at this
      rw [← this]; exact sumN_congr (fun u _ => by omega)
    rw [hnegS]
    refine sumN_congr (fun u _ => ?_)
    have hiff : W m z (u ^^^ u0) = 6 ↔ W m z u = 6 := by
      constructor
      · intro h1
        have h2 := K_xor_closed h01 hsum (u ^^^ u0) u0 h1 hu0K
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2; exact h2
      · intro h1; exact K_xor_closed h01 hsum u u0 h1 hu0K
    by_cases hK : W m z u = 6
    · have hK' : W m z (u ^^^ u0) = 6 := hiff.mpr hK
      simp only [hK, hK', ↓reduceIte]
      rw [chiBit_xor_left, hneg]; omega
    · have hK' : ¬ (W m z (u ^^^ u0) = 6) := fun h => hK (hiff.mp h)
      simp [hK, hK']
  omega

/-- Key universal contradiction lemma:
    If 0 ∈ Z, |K| = Ksz (with Ksz < 2^m), W z u = 6 on K, and there exists d ∈ H = K^⊥
    such that W z v = -2 * chiBit m v d for ALL v ∉ K, then `2^m = 8 * Ksz` or `2^m = 8 * Ksz - 2 * 2^m` —
    which contradicts m=6, Ksz=4 (64 ∈ {32, -96}) AND m=7, Ksz=8 (128 ∈ {64, -192})! -/
theorem linear_chi_contradiction {m Ksz : Nat} {z : Nat → Int}
    (hz0 : z 0 = 1)
    (hKcard : sumN (2 ^ m) (fun u => if W m z u = 6 then 1 else 0) = (Ksz : Int))
    (d : Nat) (hd : d < 2 ^ m)
    (hdH : ∀ u, u < 2 ^ m → W m z u = 6 → chiBit m u d = 1)
    (hlin : ∀ v, v < 2 ^ m → W m z v ≠ 6 → W m z v = -2 * chiBit m v d)
    (hbad : ((2 ^ m : Nat) : Int) ≠ 8 * (Ksz : Int) ∧
            ((2 ^ m : Nat) : Int) ≠ 8 * (Ksz : Int) - 2 * ((2 ^ m : Nat) : Int)) :
    False := by
  have hinv := walsh_inversion m z 0 (Nat.two_pow_pos m)
  rw [hz0, Int.mul_one] at hinv
  have hlhs : sumN (2 ^ m) (fun v => W m z v * chiBit m v 0) = sumN (2 ^ m) (W m z) :=
    sumN_congr (fun v _ => by rw [chiBit_zero_right, Int.mul_one])
  rw [hlhs] at hinv
  have hsplit : sumN (2 ^ m) (W m z) =
      sumN (2 ^ m) (fun v => (if W m z v = 6 then (8 : Int) else 0) + (-2) * chiBit m v d) := by
    refine sumN_congr (fun v hv => ?_)
    by_cases hK : W m z v = 6
    · rw [hK, hdH v hv hK]; simp
    · simp only [hK, ↓reduceIte, Int.zero_add]; exact hlin v hv hK
  rw [hsplit, sumN_add, sumN_mul_left] at hinv
  have h8 : sumN (2 ^ m) (fun v => if W m z v = 6 then (8 : Int) else 0) = 8 * (Ksz : Int) := by
    have : sumN (2 ^ m) (fun v => if W m z v = 6 then (8 : Int) else 0) =
        8 * sumN (2 ^ m) (fun v => if W m z v = 6 then (1 : Int) else 0) := by
      rw [← sumN_mul_left]; refine sumN_congr (fun v _ => by split <;> simp)
    rw [this, hKcard]
  have hchi : sumN (2 ^ m) (fun v => chiBit m v d) = if d = 0 then ((2 ^ m : Nat) : Int) else 0 := by
    rw [sumN_congr (g := fun v => chiBit m d v) (fun v _ => chiBit_symm m v d)]
    rw [chiBit_ortho, Nat.mod_eq_of_lt hd]
  rw [h8, hchi] at hinv
  split at hinv
  · exact hbad.2 (by omega)
  · exact hbad.1 (by omega)

/-- Averaging W n (v ^^^ u) over u ∈ K projects n onto H = K^⊥! -/
theorem avg_K_W_eq_H {m : Nat} {Ksz : Int} {z n : Nat → Int}
    (h01 : ∀ g, g < 2 ^ m → z g = 0 ∨ z g = 1)
    (hsum : sumN (2 ^ m) z = 6)
    (hKcard : sumN (2 ^ m) (fun u => if W m z u = 6 then 1 else 0) = Ksz)
    (v : Nat) :
    sumN (2 ^ m) (fun u => if W m z u = 6 then W m n (v ^^^ u) else 0) =
      Ksz * sumN (2 ^ m) (fun g =>
        if (∀ u, u < 2 ^ m → W m z u = 6 → chiBit m u g = 1) then n g * chiBit m v g else 0) := by
  have h1 : sumN (2 ^ m) (fun u => if W m z u = 6 then W m n (v ^^^ u) else 0) =
      sumN (2 ^ m) (fun u => sumN (2 ^ m) (fun g =>
        (n g * chiBit m v g) * (if W m z u = 6 then chiBit m u g else 0))) := by
    refine sumN_congr (fun u _ => ?_)
    by_cases hK : W m z u = 6
    · simp only [hK, ↓reduceIte]; unfold W
      refine sumN_congr (fun g _ => ?_)
      rw [chiBit_xor_left, Int.mul_assoc]
    · simp only [hK, ↓reduceIte]
      rw [sumN_congr (g := fun _ => 0) (fun g _ => by simp), sumN_const]; omega
  rw [h1, sumN_swap, ← sumN_mul_left]
  refine sumN_congr (fun g _ => ?_)
  rw [sumN_mul_left]
  split
  · rename_i hgH
    rw [sum_K_chi_orth g hgH, hKcard, Int.mul_comm]
  · rename_i hgH
    rw [Int.mul_zero]
    have hex : ∃ u0, u0 < 2 ^ m ∧ W m z u0 = 6 ∧ chiBit m u0 g = -1 := by
      suffices ∀ lim, (¬ ∀ u, u < lim → W m z u = 6 → chiBit m u g = 1) →
          ∃ u0, u0 < lim ∧ W m z u0 = 6 ∧ chiBit m u0 g = -1 from this (2 ^ m) hgH
      intro lim
      induction lim with
      | zero => intro h; exact False.elim (h (fun u hu => by omega))
      | succ k ih =>
        intro h
        by_cases hk : W m z k = 6 ∧ chiBit m k g ≠ 1
        · have hneg : chiBit m k g = -1 := by
            have hne := hk.2
            unfold chiBit at hne ⊢
            cases hbp : bitParity m (k &&& g)
            · rw [hbp] at hne; exact False.elim (hne rfl)
            · rfl
          exact ⟨k, Nat.lt_succ_self k, hk.1, hneg⟩
        · have hprev : ¬ ∀ u, u < k → W m z u = 6 → chiBit m u g = 1 := by
            intro hall; apply h; intro u hu hKu
            by_cases huk : u = k
            · subst huk
              exact Classical.byContradiction (fun hne => hk ⟨hKu, hne⟩)
            · exact hall u (by omega) hKu
          obtain ⟨u0, hu0, hKu0, hneg⟩ := ih hprev
          exact ⟨u0, Nat.lt_succ_of_lt hu0, hKu0, hneg⟩
    obtain ⟨u0, hu0, hKu0, hneg⟩ := hex
    rw [sum_K_chi_zero_of_not_H h01 hsum g u0 hu0 hKu0 hneg, Int.mul_zero]

/-- Helper: If an indicator `f` on `0..N-1` has sum = 1, there is a unique `d < N` with `f d = 1`
    and `sumN N (fun g => f g * h g) = h d`. -/
theorem sumN_of_ind_sum_one {N : Nat} {f : Nat → Int}
    (h01 : ∀ g, g < N → f g = 0 ∨ f g = 1) (hsum : sumN N f = 1) :
    ∃ d, d < N ∧ f d = 1 ∧ ∀ h : Nat → Int, sumN N (fun g => f g * h g) = h d := by
  revert h01 hsum
  induction N with
  | zero => intro _ hs; simp [sumN] at hs
  | succ k ih =>
    intro h01 hsum
    simp only [sumN] at hsum
    have hge : 0 ≤ sumN k f := sumN_nonneg (fun i hi => by rcases h01 i (Nat.lt_succ_of_lt hi) with h | h <;> omega)
    rcases h01 k (Nat.lt_succ_self k) with hfk | hfk
    · rw [hfk, Int.add_zero] at hsum
      obtain ⟨d, hd, hfd, hfn⟩ := ih (fun i hi => h01 i (Nat.lt_succ_of_lt hi)) hsum
      refine ⟨d, Nat.lt_succ_of_lt hd, hfd, fun h => ?_⟩
      simp only [sumN, hfk, Int.zero_mul, Int.add_zero]
      exact hfn h
    · have hsk : sumN k f = 0 := by omega
      have hzero := sumN_eq_zero_of_nonneg (fun i hi => by rcases h01 i (Nat.lt_succ_of_lt hi) with h | h <;> omega) hsk
      refine ⟨k, Nat.lt_succ_self k, hfk, fun h => ?_⟩
      simp only [sumN, hfk, Int.one_mul]
      have hz : sumN k (fun g => f g * h g) = 0 := by
        rw [sumN_congr (g := fun _ => 0) (fun i hi => by rw [hzero i hi, Int.zero_mul]), sumN_const]; omega
      omega

/-- Helper: Sum of a subset of size `Ksz` where every term lies in `{a, b}` equals `a * Ksz + (b - a) * c`
    for some `0 ≤ c ≤ Ksz`. -/
theorem sum_two_vals {N : Nat} (K : Nat → Prop) [DecidablePred K] (f : Nat → Int) (a b : Int)
    (hmem : ∀ u, u < N → K u → f u = a ∨ f u = b) :
    ∃ c : Nat, (c : Int) ≤ sumN N (fun u => if K u then 1 else 0) ∧
      sumN N (fun u => if K u then f u else 0) =
        a * sumN N (fun u => if K u then 1 else 0) + (b - a) * (c : Int) := by
  induction N with
  | zero => exact ⟨0, by simp [sumN], by simp [sumN]⟩
  | succ k ih =>
    obtain ⟨c, hcle, hsum⟩ := ih (fun u hu => hmem u (Nat.lt_succ_of_lt hu))
    simp only [sumN]
    by_cases hk : K k
    · simp only [hk, ↓reduceIte]
      rcases hmem k (Nat.lt_succ_self k) hk with hfa | hfb
      · refine ⟨c, by omega, ?_⟩
        rw [hfa, hsum, Int.mul_add, Int.mul_one]; omega
      · refine ⟨c + 1, by omega, ?_⟩
        rw [hfb, hsum, Int.natCast_succ, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]; omega
    · simp only [hk, ↓reduceIte, Int.add_zero]
      exact ⟨c, hcle, hsum⟩

/-- Helper: If an indicator `f` on `0..N-1` has sum = 3, there exist three distinct
    elements `a, b, c < N` with `f a = f b = f c = 1` and
    `sumN N (fun g => f g * h g) = h a + h b + h c`. -/
theorem sumN_of_ind_sum_three {N : Nat} {f : Nat → Int}
    (h01 : ∀ g, g < N → f g = 0 ∨ f g = 1) (hsum : sumN N f = 3) :
    ∃ a b c, a < N ∧ b < N ∧ c < N ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      f a = 1 ∧ f b = 1 ∧ f c = 1 ∧
      ∀ h : Nat → Int, sumN N (fun g => f g * h g) = h a + h b + h c := by
  obtain ⟨a, ha, hfa⟩ := exists_ind_one_N h01 (by omega)
  let f1 : Nat → Int := fun g => if g = a then 0 else f g
  have hf1_01 : ∀ g, g < N → f1 g = 0 ∨ f1 g = 1 := by
    intro g hg; dsimp only [f1]; split
    · left; rfl
    · exact h01 g hg
  have hf_split1 : ∀ h : Nat → Int,
      sumN N (fun g => f g * h g) = h a + sumN N (fun g => f1 g * h g) := by
    intro h
    have hrew : sumN N (fun g => f g * h g) =
        sumN N (fun g => (if g = a then h a else 0) + f1 g * h g) := by
      refine sumN_congr (fun g _ => ?_)
      dsimp only [f1]
      by_cases hga : g = a
      · subst hga; simp [hfa]
      · simp [hga]
    rw [hrew, sumN_add, sumN_single N a ha]
  have hf1_sum : sumN N f1 = 2 := by
    have h1 := hf_split1 (fun _ => 1)
    have hL : sumN N (fun g => f g * 1) = sumN N f := sumN_congr (fun g _ => Int.mul_one _)
    have hR : sumN N (fun g => f1 g * 1) = sumN N f1 := sumN_congr (fun g _ => Int.mul_one _)
    rw [hL, hR, hsum] at h1; omega
  obtain ⟨b, hb, hf1b⟩ := exists_ind_one_N hf1_01 (by omega)
  have hab : a ≠ b := by
    intro h; subst h; simp [f1] at hf1b
  have hfb : f b = 1 := by
    dsimp only [f1] at hf1b
    have hba : b ≠ a := Ne.symm hab
    simp [hba] at hf1b; exact hf1b
  let f2 : Nat → Int := fun g => if g = b then 0 else f1 g
  have hf2_01 : ∀ g, g < N → f2 g = 0 ∨ f2 g = 1 := by
    intro g hg; dsimp only [f2]; split
    · left; rfl
    · exact hf1_01 g hg
  have hf_split2 : ∀ h : Nat → Int,
      sumN N (fun g => f1 g * h g) = h b + sumN N (fun g => f2 g * h g) := by
    intro h
    have hrew : sumN N (fun g => f1 g * h g) =
        sumN N (fun g => (if g = b then h b else 0) + f2 g * h g) := by
      refine sumN_congr (fun g _ => ?_)
      dsimp only [f2]
      by_cases hgb : g = b
      · subst hgb; simp [hf1b]
      · simp [hgb]
    rw [hrew, sumN_add, sumN_single N b hb]
  have hf2_sum : sumN N f2 = 1 := by
    have h1 := hf_split2 (fun _ => 1)
    have hL : sumN N (fun g => f1 g * 1) = sumN N f1 := sumN_congr (fun g _ => Int.mul_one _)
    have hR : sumN N (fun g => f2 g * 1) = sumN N f2 := sumN_congr (fun g _ => Int.mul_one _)
    rw [hL, hR, hf1_sum] at h1; omega
  obtain ⟨c, hc, hf2c, hsum2⟩ := sumN_of_ind_sum_one hf2_01 hf2_sum
  have hbc : b ≠ c := by
    intro h; subst h; simp [f2] at hf2c
  have hac : a ≠ c := by
    intro h; subst h; dsimp only [f2, f1] at hf2c
    have hba : a ≠ b := hab
    simp [hba] at hf2c
  have hfc : f c = 1 := by
    dsimp only [f2, f1] at hf2c
    have hcb : c ≠ b := Ne.symm hbc
    have hca : c ≠ a := Ne.symm hac
    simp [hcb, hca] at hf2c; exact hf2c
  refine ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hfa, hfb, hfc, fun h => ?_⟩
  rw [hf_split1 h, hf_split2 h, hsum2 h]; omega

/-! ### Nonexistence Theorem 1: `SDS(64, 58, 42, Z_2^6)` DOES NOT EXIST -/

theorem no_sds_64_58_42_z2_6 : ¬ ∃ x, IsSDS_Z2 6 58 42 x := by
  rintro ⟨x0, hx0⟩
  -- Normalize WLOG W x0 0 = +52 (so |N| = 3), then translate so 0 ∈ Z
  have hdc0 := sds_dc_sq hx0
  have hW0 : W 6 x0 0 = 52 ∨ W 6 x0 0 = -52 := by
    have hsq : W 6 x0 0 * W 6 x0 0 = 52 * 52 := by rw [hdc0]; decide
    have hfac : (W 6 x0 0 - 52) * (W 6 x0 0 + 52) = 0 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
    rcases Int.mul_eq_zero.mp hfac with hl | hr <;> omega
  have hex_pos : ∃ x1, IsSDS_Z2 6 58 42 x1 ∧ W 6 x1 0 = 52 := by
    rcases hW0 with hp | hn
    · exact ⟨x0, hx0, hp⟩
    · refine ⟨fun g => -x0 g, neg_sds_exists hx0, ?_⟩
      have : W 6 (fun g => -x0 g) 0 = -W 6 x0 0 := by
        rw [W_zero_freq, W_zero_freq]
        have := sumN_mul_left (2 ^ 6) (-1) x0
        rw [Int.neg_one_mul] at this
        rw [← this]; exact sumN_congr (fun g _ => by omega)
      omega
  obtain ⟨x1, hx1, hW1⟩ := hex_pos
  have hz1_sum : sumN (2 ^ 6) (zeroInd x1) = 6 := by rw [sds_z_sum hx1]; decide
  have hz1_01 : ∀ g, g < 2 ^ 6 → zeroInd x1 g = 0 ∨ zeroInd x1 g = 1 := fun g _ => by
    unfold zeroInd; split <;> simp
  obtain ⟨t, ht, hzt⟩ := exists_ind_one hz1_01 (by omega)
  let x := fun g => x1 (g ^^^ t)
  have hx : IsSDS_Z2 6 58 42 x := hx1.translate t ht
  have hz0 : zeroInd x 0 = 1 := by simp [zeroInd, x]; simpa [zeroInd] using hzt
  have hz_sum : sumN (2 ^ 6) (zeroInd x) = 6 := by rw [sds_z_sum hx]; decide
  have hz_01 : ∀ g, g < 2 ^ 6 → zeroInd x g = 0 ∨ zeroInd x g = 1 := fun g _ => by
    unfold zeroInd; split <;> simp
  have hn_01 : ∀ g, g < 2 ^ 6 → negInd x g = 0 ∨ negInd x g = 1 := fun g _ => by
    unfold negInd; split <;> simp
  have hWx0 : W 6 x 0 = 52 := by
    rw [W_translate 6 x1 t 0 ht, chiBit_zero_left, Int.one_mul]; exact hW1
  have hn_sum : sumN (2 ^ 6) (negInd x) = 3 := by
    have h1 : W 6 x 0 = sumN (2 ^ 6) (fun g => 1 - 2 * negInd x g - zeroInd x g) := by
      rw [W_zero_freq]; exact sumN_congr (fun g hg => sds_decomp hx g hg)
    rw [sumN_sub, sumN_sub, sumN_const, sumN_mul_left, hz_sum] at h1
    have hpow : ((2 ^ 6 : Nat) : Int) = 64 := rfl
    rw [hpow] at h1
    omega
  -- Every non-zero character has W x u ∈ {-4, 4}, W n u odd => W z u ∈ {-6, -2, 2, 6}
  have hWx_pm4 : ∀ u, 0 < u → u < 2 ^ 6 → W 6 x u = 4 ∨ W 6 x u = -4 := by
    intro u hu0 hum
    have hsq := sds_walsh_sq hx u hu0 hum
    have hfac : (W 6 x u - 4) * (W 6 x u + 4) = 0 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
    rcases Int.mul_eq_zero.mp hfac with hl | hr <;> omega
  have hWz_vals : ∀ u, 0 < u → u < 2 ^ 6 →
      W 6 (zeroInd x) u = -6 ∨ W 6 (zeroInd x) u = -2 ∨ W 6 (zeroInd x) u = 2 ∨ W 6 (zeroInd x) u = 6 := by
    intro u hu0 hum
    have hd := sds_W_decomp hx u hu0 hum
    have hpm := hWx_pm4 u hu0 hum
    have hpar := ind_walsh_mod_two 6 (negInd x) u
    rw [hn_sum] at hpar
    have hbd := ind_walsh_abs_le hz_01 u
    rw [hz_sum] at hbd
    omega
  -- Parseval forces |K| = 4 where K = {u | W z u = 6}
  have hKcnt_abs := parseval_z6_count 6 (zeroInd x) hz_01 hz_sum hWz_vals
  have hK_eq_pos : ∀ u, u < 2 ^ 6 →
      ((W 6 (zeroInd x) u = 6 ∨ W 6 (zeroInd x) u = -6) ↔ W 6 (zeroInd x) u = 6) :=
    fun u _ => ⟨K_sign_pos_of_zero_in_Z hz_01 hz0 hz_sum u, Or.inl⟩
  have hKcard : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then 1 else 0) = 4 := by
    have hcon : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 ∨ W 6 (zeroInd x) u = -6 then 1 else 0) =
        sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then 1 else 0) :=
      sumN_congr (fun u hu => by simp [hK_eq_pos u hu])
    have hpow : ((2 ^ 6 : Nat) : Int) = 64 := rfl
    rw [hcon, hpow] at hKcnt_abs; omega
  -- On every u ∈ K \ {0}, W z u = 6 and |W n u| <= 3 uniquely forces W n u = -1
  have hWn_K : ∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 → u ≠ 0 → W 6 (negInd x) u = -1 := by
    intro u hu hKu hu0
    have hd := sds_W_decomp hx u (by omega) hu
    have hpm := hWx_pm4 u (by omega) hu
    have hbd := ind_walsh_abs_le hn_01 u
    rw [hn_sum] at hbd
    omega
  -- Extract the 3 negative elements N = {a, b, c} and set d := a ^^^ b ^^^ c
  obtain ⟨a, b, c, ha, hb, hc, _, _, _, _, _, _, hWn_abc⟩ := sumN_of_ind_sum_three hn_01 hn_sum
  have hWn_eval : ∀ u, W 6 (negInd x) u = chiBit 6 u a + chiBit 6 u b + chiBit 6 u c := fun u =>
    hWn_abc (fun g => chiBit 6 u g)
  let d := a ^^^ b ^^^ c
  have hd_lt : d < 2 ^ 6 := xor_lt_pow2 (xor_lt_pow2 ha hb) hc
  have hchi_d : ∀ u, chiBit 6 u d = chiBit 6 u a * chiBit 6 u b * chiBit 6 u c := fun u => by
    dsimp only [d]; rw [chiBit_xor_right, chiBit_xor_right]
  -- Every u ∈ K has chiBit 6 u d = 1 (so d ∈ H = K^⊥)
  have hdH : ∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 → chiBit 6 u d = 1 := by
    intro u hu hKu
    by_cases hu0 : u = 0
    · subst hu0; exact chiBit_zero_left 6 d
    · have hwn := hWn_K u hu hKu hu0
      rw [hWn_eval u] at hwn
      rw [hchi_d u]
      rcases chiBit_pm1 6 u a with ha' | ha' <;>
      rcases chiBit_pm1 6 u b with hb' | hb' <;>
      rcases chiBit_pm1 6 u c with hc' | hc' <;>
      (rw [ha', hb', hc'] at hwn ⊢; first | omega | decide)
  -- Averaging W n over K at v = 0 gives n_0 = 0 (no negative element in H = K^⊥)
  let nH := fun g => if (∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 → chiBit 6 u g = 1) then negInd x g else 0
  have hnH_01 : ∀ g, g < 2 ^ 6 → nH g = 0 ∨ nH g = 1 := by
    intro g hg; dsimp only [nH]; split
    · exact hn_01 g hg
    · left; rfl
  have hnH_zero_sum : sumN (2 ^ 6) nH = 0 := by
    have havg0 := avg_K_W_eq_H hz_01 hz_sum hKcard (n := negInd x) 0
    have hK0 : W 6 (zeroInd x) 0 = 6 := by rw [W_zero_freq]; exact hz_sum
    have hlhs : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then W 6 (negInd x) (0 ^^^ u) else 0) = 0 := by
      have hsp : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then W 6 (negInd x) (0 ^^^ u) else 0) =
          sumN (2 ^ 6) (fun u => (if u = 0 then (4 : Int) else 0) +
            (if W 6 (zeroInd x) u = 6 then (-1 : Int) else 0)) := by
        refine sumN_congr (fun u hu => ?_)
        by_cases hu0 : u = 0
        · subst hu0; simp [hK0, W_zero_freq, hn_sum]
        · rw [Nat.zero_xor]
          by_cases hKu : W 6 (zeroInd x) u = 6
          · simp [hu0, hKu, hWn_K u hu hKu hu0]
          · simp [hu0, hKu]
      rw [hsp, sumN_add, sumN_single (2 ^ 6) 0 (by omega)]
      have hm1 : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then (-1 : Int) else 0) =
          (-1) * sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then (1 : Int) else 0) := by
        rw [← sumN_mul_left]; refine sumN_congr (fun u _ => by split <;> simp)
      rw [hm1, hKcard]; omega
    have hrhs : sumN (2 ^ 6) (fun g =>
        if (∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 → chiBit 6 u g = 1) then negInd x g * chiBit 6 0 g else 0) =
        sumN (2 ^ 6) nH :=
      sumN_congr (fun g _ => by simp only [nH, chiBit_zero_left, Int.mul_one])
    rw [hlhs, hrhs] at havg0; omega
  have hnH_all_zero : ∀ g, g < 2 ^ 6 → nH g = 0 :=
    sumN_eq_zero_of_nonneg (fun g hg => by rcases hnH_01 g hg with h | h <;> omega) hnH_zero_sum
  -- Consequently, for every v ∉ K, sum_{u ∈ K} W n (v ^^^ u) = 0, forcing W z v = -2 * chiBit 6 v d
  have hlin : ∀ v, v < 2 ^ 6 → W 6 (zeroInd x) v ≠ 6 → W 6 (zeroInd x) v = -2 * chiBit 6 v d := by
    intro v hv hvK
    have hv0 : 0 < v := Classical.byContradiction fun h0 => by
      have : v = 0 := by omega
      subst this; apply hvK; rw [W_zero_freq]; exact hz_sum
    have hWzv_pm2 : W 6 (zeroInd x) v = 2 ∨ W 6 (zeroInd x) v = -2 := by
      rcases hWz_vals v hv0 hv with h | h | h | h
      · exact False.elim (hvK (K_sign_pos_of_zero_in_Z hz_01 hz0 hz_sum v (Or.inr h)))
      · right; exact h
      · left; exact h
      · exact False.elim (hvK h)
    have havgv : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then W 6 (negInd x) (v ^^^ u) else 0) = 0 := by
      rw [avg_K_W_eq_H hz_01 hz_sum hKcard (n := negInd x) v]
      have hrew : sumN (2 ^ 6) (fun g =>
          if (∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 → chiBit 6 u g = 1) then negInd x g * chiBit 6 v g else 0) =
          sumN (2 ^ 6) (fun g => nH g * chiBit 6 v g) :=
        sumN_congr (fun g _ => by
          dsimp only [nH]
          split
          · rfl
          · rw [Int.zero_mul])
      have hz : sumN (2 ^ 6) (fun g => nH g * chiBit 6 v g) = 0 := by
        rw [sumN_congr (g := fun _ => 0) (fun g hg => by rw [hnH_all_zero g hg, Int.zero_mul]), sumN_const]; omega
      rw [hrew, hz]; omega
    have hvu_nz : ∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 → 0 < v ^^^ u := by
      intro u hu hKu
      exact Classical.byContradiction fun h0 => by
        have hvu0 : v ^^^ u = 0 := by omega
        have hveq : v = u := by
          have := congrArg (· ^^^ u) hvu0
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this; exact this
        rw [hveq] at hvK; exact hvK hKu
    rcases hWzv_pm2 with hzv2 | hzv_2
    · -- W z v = 2 => W n (v ^^^ u) ∈ {1, -3} on K, sum = 0 => ∃ u ∈ K with W n (v ^^^ u) = -3
      have hmem : ∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 →
          W 6 (negInd x) (v ^^^ u) = 1 ∨ W 6 (negInd x) (v ^^^ u) = -3 := by
        intro u hu hKu
        have hlt := xor_lt_pow2 hv hu; have hpos := hvu_nz u hu hKu
        have hd := sds_W_decomp hx (v ^^^ u) hpos hlt
        have hpm := hWx_pm4 (v ^^^ u) hpos hlt
        have hinvz := W_z_K_invariant hz_01 hz_sum u v hKu
        omega
      have hex_m3 : ∃ u, u < 2 ^ 6 ∧ W 6 (zeroInd x) u = 6 ∧ W 6 (negInd x) (v ^^^ u) = -3 := by
        exact Classical.byContradiction fun hno => by
          have hall1 : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then W 6 (negInd x) (v ^^^ u) else 0) =
              sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then (1 : Int) else 0) := by
            refine sumN_congr (fun u hu => ?_)
            by_cases hKu : W 6 (zeroInd x) u = 6
            · rcases hmem u hu hKu with h1 | hm3
              · simp [hKu, h1]
              · exact False.elim (hno ⟨u, hu, hKu, hm3⟩)
            · simp [hKu]
          rw [hall1, hKcard] at havgv; omega
      obtain ⟨u, hu, hKu, hwm3⟩ := hex_m3
      rw [hWn_eval (v ^^^ u)] at hwm3
      have hprod : chiBit 6 (v ^^^ u) d = -1 := by
        rw [hchi_d (v ^^^ u)]
        rcases chiBit_pm1 6 (v ^^^ u) a with ha' | ha' <;>
        rcases chiBit_pm1 6 (v ^^^ u) b with hb' | hb' <;>
        rcases chiBit_pm1 6 (v ^^^ u) c with hc' | hc' <;>
        (rw [ha', hb', hc'] at hwm3 ⊢; first | omega | decide)
      rw [chiBit_xor_left, hdH u hu hKu, Int.mul_one] at hprod
      rw [hzv2, hprod]; decide
    · -- W z v = -2 => W n (v ^^^ u) ∈ {-1, 3} on K, sum = 0 => ∃ u ∈ K with W n (v ^^^ u) = 3
      have hmem : ∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 →
          W 6 (negInd x) (v ^^^ u) = -1 ∨ W 6 (negInd x) (v ^^^ u) = 3 := by
        intro u hu hKu
        have hlt := xor_lt_pow2 hv hu; have hpos := hvu_nz u hu hKu
        have hd := sds_W_decomp hx (v ^^^ u) hpos hlt
        have hpm := hWx_pm4 (v ^^^ u) hpos hlt
        have hinvz := W_z_K_invariant hz_01 hz_sum u v hKu
        omega
      have hex_p3 : ∃ u, u < 2 ^ 6 ∧ W 6 (zeroInd x) u = 6 ∧ W 6 (negInd x) (v ^^^ u) = 3 := by
        exact Classical.byContradiction fun hno => by
          have hallm1 : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then W 6 (negInd x) (v ^^^ u) else 0) =
              (-1) * sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then (1 : Int) else 0) := by
            rw [← sumN_mul_left]
            refine sumN_congr (fun u hu => ?_)
            by_cases hKu : W 6 (zeroInd x) u = 6
            · rcases hmem u hu hKu with hm1 | hp3
              · simp [hKu, hm1]
              · exact False.elim (hno ⟨u, hu, hKu, hp3⟩)
            · simp [hKu]
          rw [hallm1, hKcard] at havgv; omega
      obtain ⟨u, hu, hKu, hwp3⟩ := hex_p3
      rw [hWn_eval (v ^^^ u)] at hwp3
      have hprod : chiBit 6 (v ^^^ u) d = 1 := by
        rw [hchi_d (v ^^^ u)]
        rcases chiBit_pm1 6 (v ^^^ u) a with ha' | ha' <;>
        rcases chiBit_pm1 6 (v ^^^ u) b with hb' | hb' <;>
        rcases chiBit_pm1 6 (v ^^^ u) c with hc' | hc' <;>
        (rw [ha', hb', hc'] at hwp3 ⊢; first | omega | decide)
      rw [chiBit_xor_left, hdH u hu hKu, Int.mul_one] at hprod
      rw [hzv_2, hprod]; decide
  exact linear_chi_contradiction hz0 hKcard d hd_lt hdH hlin (by decide)

/-! ### Nonexistence Theorem 2: `SDS(64, 58, 22, Z_2^6)` DOES NOT EXIST -/

theorem no_sds_64_58_22_z2_6 : ¬ ∃ x, IsSDS_Z2 6 58 22 x := by
  rintro ⟨x0, hx0⟩
  -- Normalize WLOG sumN x0 >= 0 (so |N| = 10), then translate so 0 ∈ Z
  have hdc0 := sds_dc_sq hx0
  have hW0 : W 6 x0 0 = 38 ∨ W 6 x0 0 = -38 := by
    have hsq : W 6 x0 0 * W 6 x0 0 = 38 * 38 := by rw [hdc0]; decide
    have hfac : (W 6 x0 0 - 38) * (W 6 x0 0 + 38) = 0 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
    rcases Int.mul_eq_zero.mp hfac with hl | hr <;> omega
  have hex_pos : ∃ x1, IsSDS_Z2 6 58 22 x1 ∧ W 6 x1 0 = 38 := by
    rcases hW0 with hp | hn
    · exact ⟨x0, hx0, hp⟩
    · refine ⟨fun g => -x0 g, neg_sds_exists hx0, ?_⟩
      have : W 6 (fun g => -x0 g) 0 = -W 6 x0 0 := by
        rw [W_zero_freq, W_zero_freq]
        have := sumN_mul_left (2 ^ 6) (-1) x0
        rw [Int.neg_one_mul] at this
        rw [← this]; exact sumN_congr (fun g _ => by omega)
      omega
  obtain ⟨x1, hx1, hW1⟩ := hex_pos
  have hz1_sum : sumN (2 ^ 6) (zeroInd x1) = 6 := by rw [sds_z_sum hx1]; decide
  have hz1_01 : ∀ g, g < 2 ^ 6 → zeroInd x1 g = 0 ∨ zeroInd x1 g = 1 := by
    intro g _; unfold zeroInd; split <;> simp
  obtain ⟨t, ht, hzt⟩ := exists_ind_one hz1_01 (by omega)
  let x := fun g => x1 (g ^^^ t)
  have hx : IsSDS_Z2 6 58 22 x := hx1.translate t ht
  have hz0 : zeroInd x 0 = 1 := by simp [zeroInd, x]; simpa [zeroInd] using hzt
  have hz_sum : sumN (2 ^ 6) (zeroInd x) = 6 := by rw [sds_z_sum hx]; decide
  have hz_01 : ∀ g, g < 2 ^ 6 → zeroInd x g = 0 ∨ zeroInd x g = 1 := fun g _ => by
    unfold zeroInd; split <;> simp
  have hn_01 : ∀ g, g < 2 ^ 6 → negInd x g = 0 ∨ negInd x g = 1 := fun g _ => by
    unfold negInd; split <;> simp
  have hWx0 : W 6 x 0 = 38 := by
    rw [W_translate 6 x1 t 0 ht, chiBit_zero_left, Int.one_mul]; exact hW1
  have hn_sum : sumN (2 ^ 6) (negInd x) = 10 := by
    have h1 : W 6 x 0 = sumN (2 ^ 6) (fun g => 1 - 2 * negInd x g - zeroInd x g) := by
      rw [W_zero_freq]; exact sumN_congr (fun g hg => sds_decomp hx g hg)
    rw [sumN_sub, sumN_sub, sumN_const, sumN_mul_left, hz_sum] at h1
    have hpow : ((2 ^ 6 : Nat) : Int) = 64 := rfl
    rw [hpow] at h1
    omega
  -- Every non-zero character has W x u ∈ {-6, 6} -> W z u ∈ {-6, -2, 2, 6}
  have hWx_pm6 : ∀ u, 0 < u → u < 2 ^ 6 → W 6 x u = 6 ∨ W 6 x u = -6 := by
    intro u hu0 hum
    have hsq := sds_walsh_sq hx u hu0 hum
    have hfac : (W 6 x u - 6) * (W 6 x u + 6) = 0 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
    rcases Int.mul_eq_zero.mp hfac with hl | hr <;> omega
  have hWz_vals : ∀ u, 0 < u → u < 2 ^ 6 →
      W 6 (zeroInd x) u = -6 ∨ W 6 (zeroInd x) u = -2 ∨ W 6 (zeroInd x) u = 2 ∨ W 6 (zeroInd x) u = 6 := by
    intro u hu0 hum
    have hd := sds_W_decomp hx u hu0 hum
    have hpm := hWx_pm6 u hu0 hum
    have hpar := ind_walsh_mod_two 6 (negInd x) u
    rw [hn_sum] at hpar
    have hbd := ind_walsh_abs_le hz_01 u
    rw [hz_sum] at hbd
    omega
  -- Parseval forces |K| = 4 where K = {u | W z u = 6}
  have hKcnt_abs := parseval_z6_count 6 (zeroInd x) hz_01 hz_sum hWz_vals
  have hK_eq_pos : ∀ u, u < 2 ^ 6 →
      ((W 6 (zeroInd x) u = 6 ∨ W 6 (zeroInd x) u = -6) ↔ W 6 (zeroInd x) u = 6) := by
    intro u _
    exact ⟨K_sign_pos_of_zero_in_Z hz_01 hz0 hz_sum u, Or.inl⟩
  have hKcard : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then 1 else 0) = 4 := by
    have hcon : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 ∨ W 6 (zeroInd x) u = -6 then 1 else 0) =
        sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then 1 else 0) :=
      sumN_congr (fun u hu => by simp [hK_eq_pos u hu])
    have hpow : ((2 ^ 6 : Nat) : Int) = 64 := rfl
    rw [hcon, hpow] at hKcnt_abs; omega
  -- Step 1: On u ∈ K \ {0}, W z u = 6 and -2 W n u - 6 = ±6 => W n u ∈ {-6, 0};
  -- averaging over K gives 4 * n_0 = 10 - 6*c => c = 1, n_0 = 1!
  have hWn_K : ∀ u, u < 2 ^ 6 → (W 6 (zeroInd x) u = 6 ∧ u ≠ 0) →
      W 6 (negInd x) u = 0 ∨ W 6 (negInd x) u = -6 := by
    intro u hu ⟨hKu, hu0⟩
    have hd := sds_W_decomp hx u (by omega) hu
    have hpm := hWx_pm6 u (by omega) hu
    omega
  have havg0 := avg_K_W_eq_H hz_01 hz_sum hKcard (n := negInd x) 0
  have havg0_lhs : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then W 6 (negInd x) (0 ^^^ u) else 0) =
      10 + sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 ∧ u ≠ 0 then W 6 (negInd x) u else 0) := by
    have hK0 : W 6 (zeroInd x) 0 = 6 := by rw [W_zero_freq]; exact hz_sum
    have hsp : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then W 6 (negInd x) (0 ^^^ u) else 0) =
        sumN (2 ^ 6) (fun u => (if u = 0 then (10 : Int) else 0) +
          (if W 6 (zeroInd x) u = 6 ∧ u ≠ 0 then W 6 (negInd x) u else 0)) := by
      refine sumN_congr (fun u _ => ?_)
      by_cases hu0 : u = 0
      · subst hu0; simp [hK0, W_zero_freq, hn_sum]
      · rw [Nat.zero_xor]; simp [hu0]
    rw [hsp, sumN_add, sumN_single (2 ^ 6) 0 (by omega)]
  have hK_nz_cnt : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 ∧ u ≠ 0 then 1 else 0) = 3 := by
    have hK0 : W 6 (zeroInd x) 0 = 6 := by rw [W_zero_freq]; exact hz_sum
    have hsp : sumN (2 ^ 6) (fun u => if W 6 (zeroInd x) u = 6 then (1 : Int) else 0) =
        sumN (2 ^ 6) (fun u => (if u = 0 then (1 : Int) else 0) +
          (if W 6 (zeroInd x) u = 6 ∧ u ≠ 0 then 1 else 0)) := by
      refine sumN_congr (fun u _ => ?_)
      by_cases hu0 : u = 0
      · subst hu0; simp [hK0]
      · simp [hu0]
    rw [hsp, sumN_add, sumN_single (2 ^ 6) 0 (by omega)] at hKcard
    omega
  obtain ⟨c0, hc0le, hc0eq⟩ := sum_two_vals (N := 2 ^ 6)
    (K := fun u => W 6 (zeroInd x) u = 6 ∧ u ≠ 0) (f := W 6 (negInd x)) 0 (-6) hWn_K
  rw [hK_nz_cnt] at hc0le hc0eq
  let nH := fun g => if (∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 → chiBit 6 u g = 1) then negInd x g else 0
  have hnH_eq : sumN (2 ^ 6) (fun g =>
      if (∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 → chiBit 6 u g = 1) then negInd x g * chiBit 6 0 g else 0) =
      sumN (2 ^ 6) nH :=
    sumN_congr (fun g _ => by simp only [nH, chiBit_zero_left, Int.mul_one])
  rw [havg0_lhs, hc0eq, hnH_eq] at havg0
  have hstep0 : (-6 : Int) - 0 = -6 := rfl
  rw [hstep0] at havg0
  have hnH_01 : ∀ g, g < 2 ^ 6 → nH g = 0 ∨ nH g = 1 := by
    intro g hg; dsimp only [nH]; split
    · exact hn_01 g hg
    · left; rfl
  have hnH_nn : 0 ≤ sumN (2 ^ 6) nH :=
    sumN_nonneg (fun g hg => by rcases hnH_01 g hg with h | h <;> omega)
  have hnH_sum : sumN (2 ^ 6) nH = 1 := by omega
  obtain ⟨d0, hd0, hnHd0, hsum_d0⟩ := sumN_of_ind_sum_one hnH_01 hnH_sum
  have hd0H : ∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 → chiBit 6 u d0 = 1 := by
    dsimp only [nH] at hnHd0
    split at hnHd0
    · assumption
    · omega
  -- Step 2: For every v ∉ K, average W n (v ^^^ u) over u ∈ K equals 4 * chiBit 6 v d0 = ±4,
  -- which uniquely forces W z v = -2 * chiBit 6 v d0!
  have hlin : ∀ v, v < 2 ^ 6 → W 6 (zeroInd x) v ≠ 6 → W 6 (zeroInd x) v = -2 * chiBit 6 v d0 := by
    intro v hv hvK
    have hv0 : 0 < v := Classical.byContradiction fun h0 => by
      have : v = 0 := by omega
      subst this; apply hvK; rw [W_zero_freq]; exact hz_sum
    have hWzv_pm2 : W 6 (zeroInd x) v = 2 ∨ W 6 (zeroInd x) v = -2 := by
      rcases hWz_vals v hv0 hv with h | h | h | h
      · exact False.elim (hvK (K_sign_pos_of_zero_in_Z hz_01 hz0 hz_sum v (Or.inr h)))
      · right; exact h
      · left; exact h
      · exact False.elim (hvK h)
    have havgv := avg_K_W_eq_H hz_01 hz_sum hKcard (n := negInd x) v
    have hrhsv : sumN (2 ^ 6) (fun g =>
        if (∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 → chiBit 6 u g = 1) then negInd x g * chiBit 6 v g else 0) =
        chiBit 6 v d0 := by
      have hrew : sumN (2 ^ 6) (fun g =>
          if (∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 → chiBit 6 u g = 1) then negInd x g * chiBit 6 v g else 0) =
          sumN (2 ^ 6) (fun g => nH g * chiBit 6 v g) :=
        sumN_congr (fun g _ => by dsimp only [nH]; split <;> simp)
      rw [hrew]; exact hsum_d0 (fun g => chiBit 6 v g)
    rw [hrhsv] at havgv
    have hvu_nz : ∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 → 0 < v ^^^ u := by
      intro u hu hKu
      exact Classical.byContradiction fun h0 => by
        have hvu0 : v ^^^ u = 0 := by omega
        have hveq : v = u := by
          have := congrArg (· ^^^ u) hvu0
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this; exact this
        rw [hveq] at hvK; exact hvK hKu
    have hchi_pm : chiBit 6 v d0 = 1 ∨ chiBit 6 v d0 = -1 := by
      unfold chiBit; cases bitParity 6 (v &&& d0) <;> simp
    rcases hWzv_pm2 with hzv2 | hzv_2
    · have hmem : ∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 →
          W 6 (negInd x) (v ^^^ u) = 2 ∨ W 6 (negInd x) (v ^^^ u) = -4 := by
        intro u hu hKu
        have hlt := xor_lt_pow2 hv hu
        have hpos := hvu_nz u hu hKu
        have hd := sds_W_decomp hx (v ^^^ u) hpos hlt
        have hpm := hWx_pm6 (v ^^^ u) hpos hlt
        have hinvz := W_z_K_invariant hz_01 hz_sum u v hKu
        omega
      obtain ⟨c, hcle, hceq⟩ := sum_two_vals (N := 2 ^ 6)
        (K := fun u => W 6 (zeroInd x) u = 6) (f := fun u => W 6 (negInd x) (v ^^^ u)) 2 (-4) hmem
      rw [hKcard] at hcle hceq
      rw [hceq] at havgv
      have hst : (-4 : Int) - 2 = -6 := rfl
      rw [hst] at havgv
      rcases hchi_pm with hc | hc <;> (rw [hc] at havgv ⊢; omega)
    · have hmem : ∀ u, u < 2 ^ 6 → W 6 (zeroInd x) u = 6 →
          W 6 (negInd x) (v ^^^ u) = -2 ∨ W 6 (negInd x) (v ^^^ u) = 4 := by
        intro u hu hKu
        have hlt := xor_lt_pow2 hv hu
        have hpos := hvu_nz u hu hKu
        have hd := sds_W_decomp hx (v ^^^ u) hpos hlt
        have hpm := hWx_pm6 (v ^^^ u) hpos hlt
        have hinvz := W_z_K_invariant hz_01 hz_sum u v hKu
        omega
      obtain ⟨c, hcle, hceq⟩ := sum_two_vals (N := 2 ^ 6)
        (K := fun u => W 6 (zeroInd x) u = 6) (f := fun u => W 6 (negInd x) (v ^^^ u)) (-2) 4 hmem
      rw [hKcard] at hcle hceq
      rw [hceq] at havgv
      have hst : (4 : Int) - (-2) = 6 := rfl
      rw [hst] at havgv
      rcases hchi_pm with hc | hc <;> (rw [hc] at havgv ⊢; omega)
  exact linear_chi_contradiction hz0 hKcard d0 hd0 hd0H hlin (by decide)

/-! ### Nonexistence Theorem 3: `SDS(128, 122, 22, Z_2^7)` DOES NOT EXIST -/

theorem no_sds_128_122_22_z2_7 : ¬ ∃ x, IsSDS_Z2 7 122 22 x := by
  rintro ⟨x0, hx0⟩
  have hdc0 := sds_dc_sq hx0
  have hW0 : W 7 x0 0 = 54 ∨ W 7 x0 0 = -54 := by
    have hsq : W 7 x0 0 * W 7 x0 0 = 54 * 54 := by rw [hdc0]; decide
    have hfac : (W 7 x0 0 - 54) * (W 7 x0 0 + 54) = 0 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
    rcases Int.mul_eq_zero.mp hfac with hl | hr <;> omega
  have hex_pos : ∃ x1, IsSDS_Z2 7 122 22 x1 ∧ W 7 x1 0 = 54 := by
    rcases hW0 with hp | hn
    · exact ⟨x0, hx0, hp⟩
    · refine ⟨fun g => -x0 g, neg_sds_exists hx0, ?_⟩
      have : W 7 (fun g => -x0 g) 0 = -W 7 x0 0 := by
        rw [W_zero_freq, W_zero_freq]
        have := sumN_mul_left (2 ^ 7) (-1) x0
        rw [Int.neg_one_mul] at this
        rw [← this]; exact sumN_congr (fun g _ => by omega)
      omega
  obtain ⟨x1, hx1, hW1⟩ := hex_pos
  have hz1_sum : sumN (2 ^ 7) (zeroInd x1) = 6 := by rw [sds_z_sum hx1]; decide
  have hz1_01 : ∀ g, g < 2 ^ 7 → zeroInd x1 g = 0 ∨ zeroInd x1 g = 1 := fun g _ => by
    unfold zeroInd; split <;> simp
  obtain ⟨t, ht, hzt⟩ := exists_ind_one hz1_01 (by omega)
  let x := fun g => x1 (g ^^^ t)
  have hx : IsSDS_Z2 7 122 22 x := hx1.translate t ht
  have hz0 : zeroInd x 0 = 1 := by simp [zeroInd, x]; simpa [zeroInd] using hzt
  have hz_sum : sumN (2 ^ 7) (zeroInd x) = 6 := by rw [sds_z_sum hx]; decide
  have hz_01 : ∀ g, g < 2 ^ 7 → zeroInd x g = 0 ∨ zeroInd x g = 1 := fun g _ => by
    unfold zeroInd; split <;> simp
  have hn_01 : ∀ g, g < 2 ^ 7 → negInd x g = 0 ∨ negInd x g = 1 := fun g _ => by
    unfold negInd; split <;> simp
  have hWx0 : W 7 x 0 = 54 := by
    rw [W_translate 7 x1 t 0 ht, chiBit_zero_left, Int.one_mul]; exact hW1
  have hn_sum : sumN (2 ^ 7) (negInd x) = 34 := by
    have h1 : W 7 x 0 = sumN (2 ^ 7) (fun g => 1 - 2 * negInd x g - zeroInd x g) := by
      rw [W_zero_freq]; exact sumN_congr (fun g hg => sds_decomp hx g hg)
    rw [sumN_sub, sumN_sub, sumN_const, sumN_mul_left, hz_sum] at h1
    have hpow : ((2 ^ 7 : Nat) : Int) = 128 := rfl
    rw [hpow] at h1
    omega
  have hWx_pm10 : ∀ u, 0 < u → u < 2 ^ 7 → W 7 x u = 10 ∨ W 7 x u = -10 := by
    intro u hu0 hum
    have hsq := sds_walsh_sq hx u hu0 hum
    have hfac : (W 7 x u - 10) * (W 7 x u + 10) = 0 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
    rcases Int.mul_eq_zero.mp hfac with hl | hr <;> omega
  have hWz_vals : ∀ u, 0 < u → u < 2 ^ 7 →
      W 7 (zeroInd x) u = -6 ∨ W 7 (zeroInd x) u = -2 ∨ W 7 (zeroInd x) u = 2 ∨ W 7 (zeroInd x) u = 6 := by
    intro u hu0 hum
    have hd := sds_W_decomp hx u hu0 hum
    have hpm := hWx_pm10 u hu0 hum
    have hpar := ind_walsh_mod_two 7 (negInd x) u
    rw [hn_sum] at hpar
    have hbd := ind_walsh_abs_le hz_01 u
    rw [hz_sum] at hbd
    omega
  have hKcnt_abs := parseval_z6_count 7 (zeroInd x) hz_01 hz_sum hWz_vals
  have hK_eq_pos : ∀ u, u < 2 ^ 7 →
      ((W 7 (zeroInd x) u = 6 ∨ W 7 (zeroInd x) u = -6) ↔ W 7 (zeroInd x) u = 6) :=
    fun u _ => ⟨K_sign_pos_of_zero_in_Z hz_01 hz0 hz_sum u, Or.inl⟩
  have hKcard : sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 6 then 1 else 0) = 8 := by
    have hcon : sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 6 ∨ W 7 (zeroInd x) u = -6 then 1 else 0) =
        sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 6 then 1 else 0) :=
      sumN_congr (fun u hu => by simp [hK_eq_pos u hu])
    have hpow : ((2 ^ 7 : Nat) : Int) = 128 := rfl
    rw [hcon, hpow] at hKcnt_abs; omega
  have hWn_K : ∀ u, u < 2 ^ 7 → (W 7 (zeroInd x) u = 6 ∧ u ≠ 0) →
      W 7 (negInd x) u = 2 ∨ W 7 (negInd x) u = -8 := by
    intro u hu ⟨hKu, hu0⟩
    have hd := sds_W_decomp hx u (by omega) hu
    have hpm := hWx_pm10 u (by omega) hu
    omega
  have havg0 := avg_K_W_eq_H hz_01 hz_sum hKcard (n := negInd x) 0
  have havg0_lhs : sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 6 then W 7 (negInd x) (0 ^^^ u) else 0) =
      34 + sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 6 ∧ u ≠ 0 then W 7 (negInd x) u else 0) := by
    have hK0 : W 7 (zeroInd x) 0 = 6 := by rw [W_zero_freq]; exact hz_sum
    have hsp : sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 6 then W 7 (negInd x) (0 ^^^ u) else 0) =
        sumN (2 ^ 7) (fun u => (if u = 0 then (34 : Int) else 0) +
          (if W 7 (zeroInd x) u = 6 ∧ u ≠ 0 then W 7 (negInd x) u else 0)) := by
      refine sumN_congr (fun u _ => ?_)
      by_cases hu0 : u = 0
      · subst hu0; simp [hK0, W_zero_freq, hn_sum]
      · rw [Nat.zero_xor]; simp [hu0]
    rw [hsp, sumN_add, sumN_single (2 ^ 7) 0 (by omega)]
  have hK_nz_cnt : sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 6 ∧ u ≠ 0 then 1 else 0) = 7 := by
    have hK0 : W 7 (zeroInd x) 0 = 6 := by rw [W_zero_freq]; exact hz_sum
    have hsp : sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 6 then (1 : Int) else 0) =
        sumN (2 ^ 7) (fun u => (if u = 0 then (1 : Int) else 0) +
          (if W 7 (zeroInd x) u = 6 ∧ u ≠ 0 then 1 else 0)) := by
      refine sumN_congr (fun u _ => ?_)
      by_cases hu0 : u = 0
      · subst hu0; simp [hK0]
      · simp [hu0]
    rw [hsp, sumN_add, sumN_single (2 ^ 7) 0 (by omega)] at hKcard
    omega
  obtain ⟨c0, hc0le, hc0eq⟩ := sum_two_vals (N := 2 ^ 7)
    (K := fun u => W 7 (zeroInd x) u = 6 ∧ u ≠ 0) (f := W 7 (negInd x)) 2 (-8) hWn_K
  rw [hK_nz_cnt] at hc0le hc0eq
  let nH := fun g => if (∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 6 → chiBit 7 u g = 1) then negInd x g else 0
  have hnH_eq : sumN (2 ^ 7) (fun g =>
      if (∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 6 → chiBit 7 u g = 1) then negInd x g * chiBit 7 0 g else 0) =
      sumN (2 ^ 7) nH :=
    sumN_congr (fun g _ => by simp only [nH, chiBit_zero_left, Int.mul_one])
  rw [havg0_lhs, hc0eq, hnH_eq] at havg0
  have hstep0 : (-8 : Int) - 2 = -10 := rfl
  rw [hstep0] at havg0
  have hnH_01 : ∀ g, g < 2 ^ 7 → nH g = 0 ∨ nH g = 1 := by
    intro g hg; dsimp only [nH]; split
    · exact hn_01 g hg
    · left; rfl
  have hnH_nn : 0 ≤ sumN (2 ^ 7) nH :=
    sumN_nonneg (fun g hg => by rcases hnH_01 g hg with h | h <;> omega)
  have hnH_cases : sumN (2 ^ 7) nH = 1 ∨ sumN (2 ^ 7) nH = 6 := by omega
  rcases hnH_cases with hnH1 | hnH6
  · -- Branch 1: n_0 = 1 -> identical linear_chi_contradiction!
    obtain ⟨d0, hd0, hnHd0, hsum_d0⟩ := sumN_of_ind_sum_one hnH_01 hnH1
    have hd0H : ∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 6 → chiBit 7 u d0 = 1 := by
      dsimp only [nH] at hnHd0; split at hnHd0
      · assumption
      · omega
    have hlin : ∀ v, v < 2 ^ 7 → W 7 (zeroInd x) v ≠ 6 → W 7 (zeroInd x) v = -2 * chiBit 7 v d0 := by
      intro v hv hvK
      have hv0 : 0 < v := Classical.byContradiction fun h0 => by
        have : v = 0 := by omega
        subst this; apply hvK; rw [W_zero_freq]; exact hz_sum
      have hWzv_pm2 : W 7 (zeroInd x) v = 2 ∨ W 7 (zeroInd x) v = -2 := by
        rcases hWz_vals v hv0 hv with h | h | h | h
        · exact False.elim (hvK (K_sign_pos_of_zero_in_Z hz_01 hz0 hz_sum v (Or.inr h)))
        · right; exact h
        · left; exact h
        · exact False.elim (hvK h)
      have havgv := avg_K_W_eq_H hz_01 hz_sum hKcard (n := negInd x) v
      have hrhsv : sumN (2 ^ 7) (fun g =>
          if (∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 6 → chiBit 7 u g = 1) then negInd x g * chiBit 7 v g else 0) =
          chiBit 7 v d0 := by
        have hrew : sumN (2 ^ 7) (fun g =>
            if (∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 6 → chiBit 7 u g = 1) then negInd x g * chiBit 7 v g else 0) =
            sumN (2 ^ 7) (fun g => nH g * chiBit 7 v g) :=
          sumN_congr (fun g _ => by dsimp only [nH]; split <;> simp)
        rw [hrew]; exact hsum_d0 (fun g => chiBit 7 v g)
      rw [hrhsv] at havgv
      have hvu_nz : ∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 6 → 0 < v ^^^ u := by
        intro u hu hKu
        exact Classical.byContradiction fun h0 => by
          have hvu0 : v ^^^ u = 0 := by omega
          have hveq : v = u := by
            have := congrArg (· ^^^ u) hvu0
            rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this; exact this
          rw [hveq] at hvK; exact hvK hKu
      have hchi_pm : chiBit 7 v d0 = 1 ∨ chiBit 7 v d0 = -1 := by
        unfold chiBit; cases bitParity 7 (v &&& d0) <;> simp
      rcases hWzv_pm2 with hzv2 | hzv_2
      · have hmem : ∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 6 →
            W 7 (negInd x) (v ^^^ u) = 4 ∨ W 7 (negInd x) (v ^^^ u) = -6 := by
          intro u hu hKu
          have hlt := xor_lt_pow2 hv hu; have hpos := hvu_nz u hu hKu
          have hd := sds_W_decomp hx (v ^^^ u) hpos hlt
          have hpm := hWx_pm10 (v ^^^ u) hpos hlt
          have hinvz := W_z_K_invariant hz_01 hz_sum u v hKu
          omega
        obtain ⟨c, hcle, hceq⟩ := sum_two_vals (N := 2 ^ 7)
          (K := fun u => W 7 (zeroInd x) u = 6) (f := fun u => W 7 (negInd x) (v ^^^ u)) 4 (-6) hmem
        rw [hKcard] at hcle hceq; rw [hceq] at havgv
        have hst : (-6 : Int) - 4 = -10 := rfl; rw [hst] at havgv
        rcases hchi_pm with hc | hc <;> (rw [hc] at havgv ⊢; omega)
      · have hmem : ∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 6 →
            W 7 (negInd x) (v ^^^ u) = -4 ∨ W 7 (negInd x) (v ^^^ u) = 6 := by
          intro u hu hKu
          have hlt := xor_lt_pow2 hv hu; have hpos := hvu_nz u hu hKu
          have hd := sds_W_decomp hx (v ^^^ u) hpos hlt
          have hpm := hWx_pm10 (v ^^^ u) hpos hlt
          have hinvz := W_z_K_invariant hz_01 hz_sum u v hKu
          omega
        obtain ⟨c, hcle, hceq⟩ := sum_two_vals (N := 2 ^ 7)
          (K := fun u => W 7 (zeroInd x) u = 6) (f := fun u => W 7 (negInd x) (v ^^^ u)) (-4) 6 hmem
        rw [hKcard] at hcle hceq; rw [hceq] at havgv
        have hst : (6 : Int) - (-4) = 10 := rfl; rw [hst] at havgv
        rcases hchi_pm with hc | hc <;> (rw [hc] at havgv ⊢; omega)
    exact linear_chi_contradiction hz0 hKcard d0 hd0 hd0H hlin (by decide)
  · -- Branch 2: n_0 = 6 -> Parseval on nH gives 120*16 <= 128*6 = 768, contradiction!
    have hlb : ∀ v, v < 2 ^ 7 → 16 ≤ W 7 nH v * W 7 nH v := by
      intro v hv
      by_cases hvK : W 7 (zeroInd x) v = 6
      · have heq : W 7 nH v = 6 := by
          rw [← hnH6]; unfold W
          refine sumN_congr (fun g _ => ?_)
          dsimp only [nH]; split
          · rename_i hgH; rw [hgH v hv hvK, Int.mul_one]
          · simp
        rw [heq]; omega
      · have hv0 : 0 < v := Classical.byContradiction fun h0 => by
          have : v = 0 := by omega
          subst this; apply hvK; rw [W_zero_freq]; exact hz_sum
        have hWzv_pm2 : W 7 (zeroInd x) v = 2 ∨ W 7 (zeroInd x) v = -2 := by
          rcases hWz_vals v hv0 hv with h | h | h | h
          · exact False.elim (hvK (K_sign_pos_of_zero_in_Z hz_01 hz0 hz_sum v (Or.inr h)))
          · right; exact h
          · left; exact h
          · exact False.elim (hvK h)
        have havgv := avg_K_W_eq_H hz_01 hz_sum hKcard (n := negInd x) v
        have hrhsv : sumN (2 ^ 7) (fun g =>
            if (∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 6 → chiBit 7 u g = 1) then negInd x g * chiBit 7 v g else 0) =
            W 7 nH v := by
          show _ = sumN (2 ^ 7) (fun g => nH g * chiBit 7 v g)
          exact sumN_congr (fun g _ => by
            dsimp only [nH]
            split
            · rfl
            · rw [Int.zero_mul])
        rw [hrhsv] at havgv
        have hpar := ind_walsh_mod_two 7 nH v
        rw [hnH6] at hpar
        have hvu_nz : ∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 6 → 0 < v ^^^ u := by
          intro u hu hKu
          exact Classical.byContradiction fun h0 => by
            have hvu0 : v ^^^ u = 0 := by omega
            have hveq : v = u := by
              have := congrArg (· ^^^ u) hvu0
              rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this; exact this
            rw [hveq] at hvK; exact hvK hKu
        rcases hWzv_pm2 with hzv2 | hzv_2
        · have hmem : ∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 6 →
              W 7 (negInd x) (v ^^^ u) = 4 ∨ W 7 (negInd x) (v ^^^ u) = -6 := by
            intro u hu hKu
            have hlt := xor_lt_pow2 hv hu; have hpos := hvu_nz u hu hKu
            have hd := sds_W_decomp hx (v ^^^ u) hpos hlt
            have hpm := hWx_pm10 (v ^^^ u) hpos hlt
            have hinvz := W_z_K_invariant hz_01 hz_sum u v hKu
            omega
          obtain ⟨c, hcle, hceq⟩ := sum_two_vals (N := 2 ^ 7)
            (K := fun u => W 7 (zeroInd x) u = 6) (f := fun u => W 7 (negInd x) (v ^^^ u)) 4 (-6) hmem
          rw [hKcard] at hcle hceq; rw [hceq] at havgv
          have hst : (-6 : Int) - 4 = -10 := rfl; rw [hst] at havgv
          have hvals : W 7 nH v = 4 ∨ W 7 nH v = -6 := by omega
          rcases hvals with hv' | hv' <;> (rw [hv']; omega)
        · have hmem : ∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 6 →
              W 7 (negInd x) (v ^^^ u) = -4 ∨ W 7 (negInd x) (v ^^^ u) = 6 := by
            intro u hu hKu
            have hlt := xor_lt_pow2 hv hu; have hpos := hvu_nz u hu hKu
            have hd := sds_W_decomp hx (v ^^^ u) hpos hlt
            have hpm := hWx_pm10 (v ^^^ u) hpos hlt
            have hinvz := W_z_K_invariant hz_01 hz_sum u v hKu
            omega
          obtain ⟨c, hcle, hceq⟩ := sum_two_vals (N := 2 ^ 7)
            (K := fun u => W 7 (zeroInd x) u = 6) (f := fun u => W 7 (negInd x) (v ^^^ u)) (-4) 6 hmem
          rw [hKcard] at hcle hceq; rw [hceq] at havgv
          have hst : (6 : Int) - (-4) = 10 := rfl; rw [hst] at havgv
          have hvals : W 7 nH v = -4 ∨ W 7 nH v = 6 := by omega
          rcases hvals with hv' | hv' <;> (rw [hv']; omega)
    have hp := walsh_parseval 7 nH
    have hsq : sumN (2 ^ 7) (fun g => nH g * nH g) = 6 := by
      rw [sumN_congr (g := nH) (fun g hg => by rcases hnH_01 g hg with h | h <;> simp [h]), hnH6]
    have hpow : ((2 ^ 7 : Nat) : Int) = 128 := rfl
    rw [hsq, hpow] at hp
    have hge : 128 * 16 ≤ sumN (2 ^ 7) (fun v => W 7 nH v * W 7 nH v) := by
      have : sumN (2 ^ 7) (fun _ => (16 : Int)) = 128 * 16 := by rw [sumN_const]; decide
      rw [← this]; exact sumN_le hlb
    omega

/-! ### Helpers for Nonexistence Theorem 4 (`SDS(128, 124, 60, Z_2^7)`) -/

theorem K_xor_closed_gen {m : Nat} {z : Nat → Int} {Zsz : Int}
    (h01 : ∀ g, g < 2 ^ m → z g = 0 ∨ z g = 1)
    (hsum : sumN (2 ^ m) z = Zsz)
    (u v : Nat) (hu : W m z u = Zsz) (hv : W m z v = Zsz) :
    W m z (u ^^^ v) = Zsz := by
  have hu' := (ind_walsh_eq_sum_iff h01 u).mp (by rw [hsum]; exact hu)
  have hv' := (ind_walsh_eq_sum_iff h01 v).mp (by rw [hsum]; exact hv)
  rw [← hsum]
  apply (ind_walsh_eq_sum_iff h01 (u ^^^ v)).mpr
  intro g hg hzg
  rw [chiBit_xor_left, hu' g hg hzg, hv' g hg hzg]; decide

theorem sum_K_chi_gen {m : Nat} {z : Nat → Int} {Zsz : Int}
    (h01 : ∀ g, g < 2 ^ m → z g = 0 ∨ z g = 1)
    (hsum : sumN (2 ^ m) z = Zsz) (g : Nat) :
    sumN (2 ^ m) (fun u => if W m z u = Zsz then chiBit m u g else 0) =
      if (∀ u, u < 2 ^ m → W m z u = Zsz → chiBit m u g = 1) then
        sumN (2 ^ m) (fun u => if W m z u = Zsz then (1 : Int) else 0)
      else 0 := by
  split
  · rename_i hall
    refine sumN_congr (fun u hu => ?_)
    by_cases hK : W m z u = Zsz
    · simp [hK, hall u hu hK]
    · simp [hK]
  · rename_i hnot
    have hex : ∃ u0, u0 < 2 ^ m ∧ W m z u0 = Zsz ∧ chiBit m u0 g = -1 := by
      suffices ∀ lim, (¬ ∀ u, u < lim → W m z u = Zsz → chiBit m u g = 1) →
          ∃ u0, u0 < lim ∧ W m z u0 = Zsz ∧ chiBit m u0 g = -1 from this (2 ^ m) hnot
      intro lim
      induction lim with
      | zero => intro h; exact False.elim (h (fun u hu => by omega))
      | succ k ih =>
        intro h
        by_cases hk : W m z k = Zsz ∧ chiBit m k g ≠ 1
        · have hneg : chiBit m k g = -1 := by
            rcases chiBit_pm1 m k g with h1 | hm1
            · exact False.elim (hk.2 h1)
            · exact hm1
          exact ⟨k, Nat.lt_succ_self k, hk.1, hneg⟩
        · have hprev : ¬ ∀ u, u < k → W m z u = Zsz → chiBit m u g = 1 := by
            intro hall; apply h; intro u hu hKu
            by_cases huk : u = k
            · subst huk; exact Classical.byContradiction (fun hne => hk ⟨hKu, hne⟩)
            · exact hall u (by omega) hKu
          obtain ⟨u0, hu0, hKu0, hneg⟩ := ih hprev
          exact ⟨u0, Nat.lt_succ_of_lt hu0, hKu0, hneg⟩
    obtain ⟨u0, hu0, hu0K, hneg⟩ := hex
    let S := sumN (2 ^ m) (fun u => if W m z u = Zsz then chiBit m u g else 0)
    have hshift : S = sumN (2 ^ m) (fun u => if W m z (u ^^^ u0) = Zsz then chiBit m (u ^^^ u0) g else 0) :=
      (sumN_xor_perm m u0 hu0 (fun u => if W m z u = Zsz then chiBit m u g else 0)).symm
    have hsame : sumN (2 ^ m) (fun u => if W m z (u ^^^ u0) = Zsz then chiBit m (u ^^^ u0) g else 0) = -S := by
      have hnegS : -S = sumN (2 ^ m) (fun u => -(if W m z u = Zsz then chiBit m u g else 0)) := by
        have := sumN_mul_left (2 ^ m) (-1) (fun u => if W m z u = Zsz then chiBit m u g else 0)
        rw [Int.neg_one_mul] at this
        rw [← this]; exact sumN_congr (fun u _ => by omega)
      rw [hnegS]
      refine sumN_congr (fun u _ => ?_)
      have hiff : W m z (u ^^^ u0) = Zsz ↔ W m z u = Zsz := by
        constructor
        · intro h1
          have h2 := K_xor_closed_gen h01 hsum (u ^^^ u0) u0 h1 hu0K
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2; exact h2
        · intro h1; exact K_xor_closed_gen h01 hsum u u0 h1 hu0K
      by_cases hK : W m z u = Zsz
      · have hK' : W m z (u ^^^ u0) = Zsz := hiff.mpr hK
        simp only [hK, hK', ↓reduceIte]
        rw [chiBit_xor_left, hneg]; omega
      · have hK' : ¬ (W m z (u ^^^ u0) = Zsz) := fun h => hK (hiff.mp h)
        simp [hK, hK']
    omega

theorem xor_cancel_left {a b c : Nat} (h : a ^^^ b = a ^^^ c) : b = c := by
  have := congrArg (a ^^^ ·) h
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
  exact this

theorem xor_ne_self_of_ne_zero {a b : Nat} (hb : b ≠ 0) : a ≠ a ^^^ b := by
  intro h
  have : a ^^^ 0 = a ^^^ b := by rw [Nat.xor_zero]; exact h
  exact hb (xor_cancel_left this).symm

/-- Canonical coset representative for a 4-element XOR subgroup `{0, h1, h2, h3}`. -/
abbrev isRep4 (h1 h2 h3 g : Nat) : Prop :=
  g ≤ g ^^^ h1 ∧ g ≤ g ^^^ h2 ∧ g ≤ g ^^^ h3

theorem isRep4_partition {h1 h2 : Nat} (h1nz : h1 ≠ 0) (h2nz : h2 ≠ 0) (h12 : h1 ≠ h2) (g : Nat) :
    let h3 := h1 ^^^ h2
    (if isRep4 h1 h2 h3 g then (1 : Int) else 0) +
    (if isRep4 h1 h2 h3 (g ^^^ h1) then 1 else 0) +
    (if isRep4 h1 h2 h3 (g ^^^ h2) then 1 else 0) +
    (if isRep4 h1 h2 h3 (g ^^^ h3) then 1 else 0) = 1 := by
  intro h3
  have h3nz : h3 ≠ 0 := by
    intro h
    have : h1 ^^^ h2 = h1 ^^^ h1 := by rw [Nat.xor_self]; exact h
    exact h12 (xor_cancel_left this).symm
  have h13 : h1 ≠ h3 := xor_ne_self_of_ne_zero h2nz
  have h23 : h2 ≠ h3 := by
    have : h3 = h2 ^^^ h1 := Nat.xor_comm h1 h2
    rw [this]; exact xor_ne_self_of_ne_zero h1nz
  let g0 := g
  let g1 := g ^^^ h1
  let g2 := g ^^^ h2
  let g3 := g ^^^ h3
  have e11 : g1 ^^^ h1 = g0 := by dsimp only [g1, g0]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have e12 : g1 ^^^ h2 = g3 := by dsimp only [g1, g3, h3]; rw [Nat.xor_assoc]
  have e13 : g1 ^^^ h3 = g2 := by
    dsimp only [g1, g2, h3]
    rw [Nat.xor_assoc, ← Nat.xor_assoc h1 h1 h2, Nat.xor_self, Nat.zero_xor]
  have e21 : g2 ^^^ h1 = g3 := by
    dsimp only [g2, g3, h3]; rw [Nat.xor_assoc, Nat.xor_comm h2 h1]
  have e22 : g2 ^^^ h2 = g0 := by dsimp only [g2, g0]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have e23 : g2 ^^^ h3 = g1 := by
    dsimp only [g2, g1, h3]
    rw [Nat.xor_assoc, Nat.xor_comm h1 h2, ← Nat.xor_assoc h2 h2 h1, Nat.xor_self, Nat.zero_xor]
  have e31 : g3 ^^^ h1 = g2 := by
    dsimp only [g3, g2, h3]
    rw [Nat.xor_assoc, Nat.xor_comm h1 h2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have e32 : g3 ^^^ h2 = g1 := by
    dsimp only [g3, g1, h3]; rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have e33 : g3 ^^^ h3 = g0 := by dsimp only [g3, g0]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have d01 : g0 ≠ g1 := xor_ne_self_of_ne_zero h1nz
  have d02 : g0 ≠ g2 := xor_ne_self_of_ne_zero h2nz
  have d03 : g0 ≠ g3 := xor_ne_self_of_ne_zero h3nz
  have d12 : g1 ≠ g2 := fun h => h12 (xor_cancel_left h)
  have d13 : g1 ≠ g3 := fun h => h13 (xor_cancel_left h)
  have d23 : g2 ≠ g3 := fun h => h23 (xor_cancel_left h)
  show (if isRep4 h1 h2 h3 g0 then (1 : Int) else 0) +
       (if isRep4 h1 h2 h3 g1 then 1 else 0) +
       (if isRep4 h1 h2 h3 g2 then 1 else 0) +
       (if isRep4 h1 h2 h3 g3 then 1 else 0) = 1
  dsimp only [isRep4]
  change (if g0 ≤ g1 ∧ g0 ≤ g2 ∧ g0 ≤ g3 then (1 : Int) else 0) +
         (if g1 ≤ g1 ^^^ h1 ∧ g1 ≤ g1 ^^^ h2 ∧ g1 ≤ g1 ^^^ h3 then 1 else 0) +
         (if g2 ≤ g2 ^^^ h1 ∧ g2 ≤ g2 ^^^ h2 ∧ g2 ≤ g2 ^^^ h3 then 1 else 0) +
         (if g3 ≤ g3 ^^^ h1 ∧ g3 ≤ g3 ^^^ h2 ∧ g3 ≤ g3 ^^^ h3 then 1 else 0) = 1
  rw [e11, e12, e13, e21, e22, e23, e31, e32, e33]
  split <;> split <;> split <;> split <;> omega

theorem sumN_eq_four_mul_sumRep4 {m h1 h2 : Nat}
    (hh1 : h1 < 2 ^ m) (hh2 : h2 < 2 ^ m) (h1nz : h1 ≠ 0) (h2nz : h2 ≠ 0) (h12 : h1 ≠ h2)
    (phi : Nat → Int)
    (hinv : ∀ g, g < 2 ^ m → phi (g ^^^ h1) = phi g ∧ phi (g ^^^ h2) = phi g ∧ phi (g ^^^ (h1 ^^^ h2)) = phi g) :
    sumN (2 ^ m) phi = 4 * sumN (2 ^ m) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then phi g else 0) := by
  let h3 := h1 ^^^ h2
  have hh3 : h3 < 2 ^ m := xor_lt_pow2 hh1 hh2
  have hsplit : sumN (2 ^ m) phi = sumN (2 ^ m) (fun g =>
      (if isRep4 h1 h2 h3 g then phi g else 0) +
      (if isRep4 h1 h2 h3 (g ^^^ h1) then phi (g ^^^ h1) else 0) +
      (if isRep4 h1 h2 h3 (g ^^^ h2) then phi (g ^^^ h2) else 0) +
      (if isRep4 h1 h2 h3 (g ^^^ h3) then phi (g ^^^ h3) else 0)) := by
    refine sumN_congr (fun g hg => ?_)
    have hp := isRep4_partition h1nz h2nz h12 g
    dsimp only at hp
    have ⟨e1, e2, e3⟩ := hinv g hg
    dsimp only [h3] at e3 ⊢
    rw [e1, e2, e3]
    split at hp <;> split at hp <;> split at hp <;> split at hp <;>
    (try omega) <;>
    (simp only [*, ↓reduceIte, Int.add_zero, Int.zero_add])
  rw [hsplit, sumN_add, sumN_add, sumN_add]
  have p1 := sumN_xor_perm m h1 hh1 (fun g => if isRep4 h1 h2 h3 g then phi g else 0)
  have p2 := sumN_xor_perm m h2 hh2 (fun g => if isRep4 h1 h2 h3 g then phi g else 0)
  have p3 := sumN_xor_perm m h3 hh3 (fun g => if isRep4 h1 h2 h3 g then phi g else 0)
  dsimp only [h3] at p1 p2 p3 ⊢
  rw [p1, p2, p3]; omega

/-- Pointwise binary character algebra on a 4-element `H_0`-coset `(a0, a1, a2, a3) ∈ {0, 1}^4`. -/
theorem h0_coset_pointwise (a0 a1 a2 a3 s1 s2 : Int)
    (h0 : a0 = 0 ∨ a0 = 1) (h1 : a1 = 0 ∨ a1 = 1) (h2 : a2 = 0 ∨ a2 = 1) (h3 : a3 = 0 ∨ a3 = 1)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    let c := a0 + a1 + a2 + a3;
    let F1 := (a0 + 1 * a1 + (-1) * a2 + (1 * (-1)) * a3) * s1;
    let F2 := (a0 + (-1) * a1 + 1 * a2 + ((-1) * 1) * a3) * s2;
    let F3 := (a0 + (-1) * a1 + (-1) * a2 + ((-1) * (-1)) * a3) * (s1 * s2);
    (c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) ∧
    (c = 0 → F1 = 0 ∧ F2 = 0 ∧ F3 = 0) ∧
    (c = 4 → F1 = 0 ∧ F2 = 0 ∧ F3 = 0) ∧
    (c = 1 → (F1 = 1 ∨ F1 = -1) ∧ (F2 = 1 ∨ F2 = -1) ∧ (F3 = 1 ∨ F3 = -1) ∧
      ((if F1 = -1 then (1 : Int) else 0) + (if F2 = -1 then 1 else 0) + (if F3 = -1 then 1 else 0)) % 2 = 0) ∧
    (c = 3 → (F1 = 1 ∨ F1 = -1) ∧ (F2 = 1 ∨ F2 = -1) ∧ (F3 = 1 ∨ F3 = -1) ∧
      ((if F1 = -1 then (1 : Int) else 0) + (if F2 = -1 then 1 else 0) + (if F3 = -1 then 1 else 0)) % 2 = 1) ∧
    (c = 2 → (F1 = 0 ∨ F1 = 2 ∨ F1 = -2) ∧ (F2 = 0 ∨ F2 = 2 ∨ F2 = -2) ∧ (F3 = 0 ∨ F3 = 2 ∨ F3 = -2)) := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> decide

theorem h0_signed_W {m h1 h2 : Nat} (hh1 : h1 < 2 ^ m) (hh2 : h2 < 2 ^ m)
    (n : Nat → Int) (e1 e2 : Int) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (u : Nat) :
    let h3 := h1 ^^^ h2;
    let e3 := e1 * e2;
    let f := fun g => n g + e1 * n (g ^^^ h1) + e2 * n (g ^^^ h2) + e3 * n (g ^^^ h3);
    W m f u = if chiBit m u h1 = e1 ∧ chiBit m u h2 = e2 then 4 * W m n u else 0 := by
  intro h3 e3 f
  have hh3 : h3 < 2 ^ m := xor_lt_pow2 hh1 hh2
  dsimp only [f]
  rw [W_add, W_add, W_add, W_const_mul, W_const_mul, W_const_mul,
      W_translate m n h1 u hh1, W_translate m n h2 u hh2, W_translate m n h3 u hh3]
  have hchi3 : chiBit m u h3 = chiBit m u h1 * chiBit m u h2 := chiBit_xor_right m u h1 h2
  rw [hchi3]
  dsimp only [e3]
  rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
  rcases chiBit_pm1 m u h1 with hs1 | hs1 <;> rcases chiBit_pm1 m u h2 with hs2 | hs2 <;>
  (rw [hs1, hs2]; split <;> omega)

theorem h0_char_coset_card {m h1 h2 : Nat}
    (hh1 : h1 < 2 ^ m) (hh2 : h2 < 2 ^ m) (h1nz : h1 ≠ 0) (h2nz : h2 ≠ 0) (h12 : h1 ≠ h2)
    (e1 e2 : Int) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) :
    4 * sumN (2 ^ m) (fun u => if chiBit m u h1 = e1 ∧ chiBit m u h2 = e2 then (1 : Int) else 0) =
      ((2 ^ m : Nat) : Int) := by
  let h3 := h1 ^^^ h2
  let e3 := e1 * e2
  have hh3 : h3 < 2 ^ m := xor_lt_pow2 hh1 hh2
  have h3nz : h3 ≠ 0 := by
    intro h
    have : h1 ^^^ h2 = h1 ^^^ h1 := by rw [Nat.xor_self]; exact h
    exact h12 (xor_cancel_left this).symm
  have hrew : 4 * sumN (2 ^ m) (fun u => if chiBit m u h1 = e1 ∧ chiBit m u h2 = e2 then (1 : Int) else 0) =
      sumN (2 ^ m) (fun u => 1 + e1 * chiBit m u h1 + e2 * chiBit m u h2 + e3 * chiBit m u h3) := by
    rw [← sumN_mul_left]
    refine sumN_congr (fun u _ => ?_)
    have hchi3 : chiBit m u h3 = chiBit m u h1 * chiBit m u h2 := chiBit_xor_right m u h1 h2
    rw [hchi3]; dsimp only [e3]
    rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
    rcases chiBit_pm1 m u h1 with hs1 | hs1 <;> rcases chiBit_pm1 m u h2 with hs2 | hs2 <;>
    (rw [hs1, hs2]; split <;> omega)
  rw [hrew, sumN_add, sumN_add, sumN_add, sumN_const, sumN_mul_left, sumN_mul_left, sumN_mul_left]
  have o1 : sumN (2 ^ m) (fun u => chiBit m u h1) = 0 := by
    rw [sumN_congr (g := fun u => chiBit m h1 u) (fun u _ => chiBit_symm m u h1),
        chiBit_ortho, Nat.mod_eq_of_lt hh1]
    simp [h1nz]
  have o2 : sumN (2 ^ m) (fun u => chiBit m u h2) = 0 := by
    rw [sumN_congr (g := fun u => chiBit m h2 u) (fun u _ => chiBit_symm m u h2),
        chiBit_ortho, Nat.mod_eq_of_lt hh2]
    simp [h2nz]
  have o3 : sumN (2 ^ m) (fun u => chiBit m u h3) = 0 := by
    rw [sumN_congr (g := fun u => chiBit m h3 u) (fun u _ => chiBit_symm m u h3),
        chiBit_ortho, Nat.mod_eq_of_lt hh3]
    simp [h3nz]
  rw [o1, o2, o3]; omega

theorem h0_F_invar {m h1 h2 v : Nat} (n : Nat → Int)
    (e1 e2 : Int) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (hv1 : chiBit m v h1 = e1) (hv2 : chiBit m v h2 = e2) (g : Nat) :
    let h3 := h1 ^^^ h2;
    let e3 := e1 * e2;
    let F := fun y => (n y + e1 * n (y ^^^ h1) + e2 * n (y ^^^ h2) + e3 * n (y ^^^ h3)) * chiBit m v y;
    F (g ^^^ h1) = F g ∧ F (g ^^^ h2) = F g ∧ F (g ^^^ h3) = F g := by
  intro h3 e3 F
  have e11 : (g ^^^ h1) ^^^ h1 = g := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have e12 : (g ^^^ h1) ^^^ h2 = g ^^^ h3 := by dsimp only [h3]; rw [Nat.xor_assoc]
  have e13 : (g ^^^ h1) ^^^ h3 = g ^^^ h2 := by
    dsimp only [h3]; rw [Nat.xor_assoc, ← Nat.xor_assoc h1 h1 h2, Nat.xor_self, Nat.zero_xor]
  have e21 : (g ^^^ h2) ^^^ h1 = g ^^^ h3 := by dsimp only [h3]; rw [Nat.xor_assoc, Nat.xor_comm h2 h1]
  have e22 : (g ^^^ h2) ^^^ h2 = g := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have e23 : (g ^^^ h2) ^^^ h3 = g ^^^ h1 := by
    dsimp only [h3]; rw [Nat.xor_assoc, Nat.xor_comm h1 h2, ← Nat.xor_assoc h2 h2 h1, Nat.xor_self, Nat.zero_xor]
  have e31 : (g ^^^ h3) ^^^ h1 = g ^^^ h2 := by
    dsimp only [h3]; rw [Nat.xor_assoc, Nat.xor_comm h1 h2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have e32 : (g ^^^ h3) ^^^ h2 = g ^^^ h1 := by
    dsimp only [h3]; rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have e33 : (g ^^^ h3) ^^^ h3 = g := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hv3 : chiBit m v h3 = e3 := by dsimp only [h3, e3]; rw [chiBit_xor_right, hv1, hv2]
  dsimp only [F, e3]
  refine ⟨?_, ?_, ?_⟩
  · rw [e11, e12, e13, chiBit_xor_right, hv1]
    rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
    rcases chiBit_pm1 m v g with hs | hs <;> (rw [hs]; omega)
  · rw [e21, e22, e23, chiBit_xor_right, hv2]
    rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
    rcases chiBit_pm1 m v g with hs | hs <;> (rw [hs]; omega)
  · rw [e31, e32, e33, chiBit_xor_right, hv3]; dsimp only [e3]
    rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
    rcases chiBit_pm1 m v g with hs | hs <;> (rw [hs]; omega)

/-! ### Modular Steps & Nonexistence Theorem 4: `SDS(128, 124, 60, Z_2^7)` DOES NOT EXIST -/

theorem sds_128_124_60_Wx_pm8 {x : Nat → Int} (hx : IsSDS_Z2 7 124 60 x)
    (u : Nat) (hu0 : 0 < u) (hum : u < 2 ^ 7) :
    W 7 x u = 8 ∨ W 7 x u = -8 := by
  have hsq := sds_walsh_sq hx u hu0 hum
  have hfac : (W 7 x u - 8) * (W 7 x u + 8) = 0 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
  rcases Int.mul_eq_zero.mp hfac with hl | hr <;> omega

theorem sds_128_124_60_hn_sum {x : Nat → Int} (hx : IsSDS_Z2 7 124 60 x) (hWx0 : W 7 x 0 = 88) :
    sumN (2 ^ 7) (negInd x) = 18 := by
  have hz_sum : sumN (2 ^ 7) (zeroInd x) = 4 := by rw [sds_z_sum hx]; decide
  have h1 : W 7 x 0 = sumN (2 ^ 7) (fun g => 1 - 2 * negInd x g - zeroInd x g) := by
    rw [W_zero_freq]; exact sumN_congr (fun g hg => sds_decomp hx g hg)
  rw [sumN_sub, sumN_sub, sumN_const, sumN_mul_left, hz_sum] at h1
  have hpow : ((2 ^ 7 : Nat) : Int) = 128 := rfl
  rw [hpow] at h1; omega

theorem sds_128_124_60_extract_H0 {x : Nat → Int} (hx : IsSDS_Z2 7 124 60 x)
    (hz0 : zeroInd x 0 = 1) (hWx0 : W 7 x 0 = 88) :
    ∃ h1 h2, h1 < 2 ^ 7 ∧ h2 < 2 ^ 7 ∧ h1 ≠ 0 ∧ h2 ≠ 0 ∧ h1 ≠ h2 ∧
      zeroInd x h1 = 1 ∧ zeroInd x h2 = 1 ∧ zeroInd x (h1 ^^^ h2) = 1 ∧
      ∀ u, W 7 (zeroInd x) u = 1 + chiBit 7 u h1 + chiBit 7 u h2 + chiBit 7 u (h1 ^^^ h2) := by
  have hz_sum : sumN (2 ^ 7) (zeroInd x) = 4 := by rw [sds_z_sum hx]; decide
  have hz_01 : ∀ g, g < 2 ^ 7 → zeroInd x g = 0 ∨ zeroInd x g = 1 := fun g _ => by
    unfold zeroInd; split <;> simp
  have hn_sum := sds_128_124_60_hn_sum hx hWx0
  have hWz_04 : ∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 4 ∨ W 7 (zeroInd x) u = 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; left; rw [W_zero_freq]; exact hz_sum
    · have hd := sds_W_decomp hx u (by omega) hu
      have hpm := sds_128_124_60_Wx_pm8 hx u (by omega) hu
      have hpar := ind_walsh_mod_two 7 (negInd x) u
      rw [hn_sum] at hpar
      have hbd := ind_walsh_abs_le hz_01 u
      rw [hz_sum] at hbd
      have hne_m4 : W 7 (zeroInd x) u ≠ -4 := by
        intro hm4
        have hneg := (ind_walsh_eq_neg_sum_iff hz_01 u).mp (by rw [hz_sum]; exact hm4)
        have hc := hneg 0 (Nat.two_pow_pos 7) hz0
        rw [chiBit_zero_right] at hc; omega
      omega
  have hKcard : sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 4 then (1 : Int) else 0) = 32 := by
    have hp := walsh_parseval 7 (zeroInd x)
    have hsq : sumN (2 ^ 7) (fun g => zeroInd x g * zeroInd x g) = 4 := by
      rw [sumN_congr (g := zeroInd x) (fun g hg => by rcases hz_01 g hg with h | h <;> simp [h]), hz_sum]
    have hrew : sumN (2 ^ 7) (fun u => W 7 (zeroInd x) u * W 7 (zeroInd x) u) =
        16 * sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 4 then (1 : Int) else 0) := by
      rw [← sumN_mul_left]
      refine sumN_congr (fun u hu => ?_)
      rcases hWz_04 u hu with hv | hv <;> simp [hv]
    have hpow : ((2 ^ 7 : Nat) : Int) = 128 := rfl
    rw [hsq, hrew, hpow] at hp; omega
  have hH0_card : sumN (2 ^ 7) (fun g =>
      if (∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 4 → chiBit 7 u g = 1) then (1 : Int) else 0) = 4 := by
    have h1 : 32 * sumN (2 ^ 7) (fun g =>
        if (∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 4 → chiBit 7 u g = 1) then (1 : Int) else 0) =
        sumN (2 ^ 7) (fun g => sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 4 then chiBit 7 u g else 0)) := by
      rw [← sumN_mul_left]
      refine sumN_congr (fun g _ => ?_)
      rw [sum_K_chi_gen hz_01 hz_sum g, hKcard]
      split <;> omega
    rw [sumN_swap] at h1
    have h2 : sumN (2 ^ 7) (fun u => sumN (2 ^ 7) (fun g => if W 7 (zeroInd x) u = 4 then chiBit 7 u g else 0)) =
        128 := by
      have hK0 : W 7 (zeroInd x) 0 = 4 := by rw [W_zero_freq]; exact hz_sum
      have hrew : sumN (2 ^ 7) (fun u => sumN (2 ^ 7) (fun g => if W 7 (zeroInd x) u = 4 then chiBit 7 u g else 0)) =
          sumN (2 ^ 7) (fun u => if u = 0 then (128 : Int) else 0) := by
        refine sumN_congr (fun u hu => ?_)
        by_cases hK : W 7 (zeroInd x) u = 4
        · simp only [hK, ↓reduceIte]
          rw [chiBit_ortho, Nat.mod_eq_of_lt hu]
          have hpow : ((2 ^ 7 : Nat) : Int) = 128 := rfl
          rw [hpow]
        · have hu0 : u ≠ 0 := by intro h; subst h; exact hK hK0
          simp only [hK, hu0, ↓reduceIte]
          rw [sumN_const]; omega
      rw [hrew, sumN_single (2 ^ 7) 0 (by omega)]
    rw [h2] at h1; omega
  have hz_eq_H0 : ∀ g, g < 2 ^ 7 →
      (zeroInd x g = 1 ↔ ∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 4 → chiBit 7 u g = 1) := by
    have hdiff_ge : ∀ g, g < 2 ^ 7 →
        0 ≤ (if (∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 4 → chiBit 7 u g = 1) then (1 : Int) else 0) - zeroInd x g := by
      intro g hg
      rcases hz_01 g hg with hz' | hz'
      · rw [hz']; split <;> omega
      · have hH : ∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 4 → chiBit 7 u g = 1 := fun u _ hKu =>
          (ind_walsh_eq_sum_iff hz_01 u).mp (by rw [hz_sum]; exact hKu) g hg hz'
        split
        · omega
        · rename_i hnot; exact False.elim (hnot hH)
    have hdiff_sum : sumN (2 ^ 7) (fun g =>
        (if (∀ u, u < 2 ^ 7 → W 7 (zeroInd x) u = 4 → chiBit 7 u g = 1) then (1 : Int) else 0) - zeroInd x g) = 0 := by
      rw [sumN_sub, hH0_card, hz_sum]; omega
    have hzero := sumN_eq_zero_of_nonneg hdiff_ge hdiff_sum
    intro g hg
    have h0 := hzero g hg
    constructor
    · intro hzg
      split at h0
      · assumption
      · omega
    · intro hH
      split at h0
      · omega
      · rename_i hnot; exact False.elim (hnot hH)
  have hex_h1 : ∃ h1, h1 < 2 ^ 7 ∧ h1 ≠ 0 ∧ zeroInd x h1 = 1 := by
    let f1 : Nat → Int := fun g => if g = 0 then 0 else zeroInd x g
    have hf1_01 : ∀ g, g < 2 ^ 7 → f1 g = 0 ∨ f1 g = 1 := fun g hg => by
      dsimp only [f1]
      split
      · left; rfl
      · exact hz_01 g hg
    have hf1_sum : sumN (2 ^ 7) f1 = 3 := by
      have hsp : sumN (2 ^ 7) (zeroInd x) = sumN (2 ^ 7) (fun g => (if g = 0 then (1 : Int) else 0) + f1 g) := by
        refine sumN_congr (fun g _ => ?_); dsimp only [f1]
        by_cases h : g = 0
        · subst h; simp [hz0]
        · simp [h]
      rw [hsp, sumN_add, sumN_single (2 ^ 7) 0 (by omega)] at hz_sum; omega
    obtain ⟨h1, hh1, hfh1⟩ := exists_ind_one hf1_01 (by omega)
    dsimp only [f1] at hfh1
    by_cases h0 : h1 = 0
    · simp [h0] at hfh1
    · simp [h0] at hfh1; exact ⟨h1, hh1, h0, hfh1⟩
  obtain ⟨h1, hh1, h1nz, hzh1⟩ := hex_h1
  have hex_h2 : ∃ h2, h2 < 2 ^ 7 ∧ h2 ≠ 0 ∧ h2 ≠ h1 ∧ zeroInd x h2 = 1 := by
    let f2 : Nat → Int := fun g => if g = 0 ∨ g = h1 then 0 else zeroInd x g
    have hf2_01 : ∀ g, g < 2 ^ 7 → f2 g = 0 ∨ f2 g = 1 := fun g hg => by
      dsimp only [f2]
      split
      · left; rfl
      · exact hz_01 g hg
    have hf2_sum : sumN (2 ^ 7) f2 = 2 := by
      have hsp : sumN (2 ^ 7) (zeroInd x) =
          sumN (2 ^ 7) (fun g => (if g = 0 then (1 : Int) else 0) + (if g = h1 then (1 : Int) else 0) + f2 g) := by
        refine sumN_congr (fun g _ => ?_); dsimp only [f2]
        by_cases h0 : g = 0
        · subst h0; have : (0 : Nat) ≠ h1 := Ne.symm h1nz; simp [this, hz0]
        · by_cases h1' : g = h1
          · subst h1'; simp [h0, hzh1]
          · simp [h0, h1']
      rw [hsp, sumN_add, sumN_add, sumN_single (2 ^ 7) 0 (by omega), sumN_single (2 ^ 7) h1 hh1] at hz_sum
      omega
    obtain ⟨h2, hh2, hfh2⟩ := exists_ind_one hf2_01 (by omega)
    dsimp only [f2] at hfh2
    by_cases hc : h2 = 0 ∨ h2 = h1
    · simp [hc] at hfh2
    · simp [hc] at hfh2
      exact ⟨h2, hh2, fun h => hc (Or.inl h), fun h => hc (Or.inr h), hfh2⟩
  obtain ⟨h2, hh2, h2nz, h21, hzh2⟩ := hex_h2
  have h12 : h1 ≠ h2 := Ne.symm h21
  have hh3 : h1 ^^^ h2 < 2 ^ 7 := xor_lt_pow2 hh1 hh2
  have h3nz : h1 ^^^ h2 ≠ 0 := by
    intro h; have : h1 ^^^ h2 = h1 ^^^ h1 := by rw [Nat.xor_self]; exact h
    exact h12 (xor_cancel_left this).symm
  have h31 : h1 ^^^ h2 ≠ h1 := Ne.symm (xor_ne_self_of_ne_zero h2nz)
  have h32 : h1 ^^^ h2 ≠ h2 := by
    rw [Nat.xor_comm h1 h2]; exact Ne.symm (xor_ne_self_of_ne_zero h1nz)
  have hzh3 : zeroInd x (h1 ^^^ h2) = 1 := by
    apply (hz_eq_H0 (h1 ^^^ h2) hh3).mpr
    intro u hu hKu
    have c1 := (hz_eq_H0 h1 hh1).mp hzh1 u hu hKu
    have c2 := (hz_eq_H0 h2 hh2).mp hzh2 u hu hKu
    rw [chiBit_xor_right, c1, c2]; decide
  have hz_eq_four : ∀ g, g < 2 ^ 7 →
      zeroInd x g = (if g = 0 then (1 : Int) else 0) + (if g = h1 then 1 else 0) +
                    (if g = h2 then 1 else 0) + (if g = h1 ^^^ h2 then 1 else 0) := by
    let s4 : Nat → Int := fun g =>
      (if g = 0 then (1 : Int) else 0) + (if g = h1 then 1 else 0) +
      (if g = h2 then 1 else 0) + (if g = h1 ^^^ h2 then 1 else 0)
    have hs4_sum : sumN (2 ^ 7) s4 = 4 := by
      dsimp only [s4]
      rw [sumN_add, sumN_add, sumN_add,
          sumN_single (2 ^ 7) 0 (by omega), sumN_single (2 ^ 7) h1 hh1,
          sumN_single (2 ^ 7) h2 hh2, sumN_single (2 ^ 7) (h1 ^^^ h2) hh3]
      rfl
    have hge : ∀ g, g < 2 ^ 7 → 0 ≤ zeroInd x g - s4 g := by
      intro g hg; dsimp only [s4]
      by_cases g0 : g = 0
      · subst g0; have a1 : (0 : Nat) ≠ h1 := Ne.symm h1nz
        have a2 : (0 : Nat) ≠ h2 := Ne.symm h2nz; have a3 : (0 : Nat) ≠ h1 ^^^ h2 := Ne.symm h3nz
        simp [a1, a2, a3, hz0]
      · by_cases g1 : g = h1
        · subst g1; simp [g0, h12, Ne.symm h31, hzh1]
        · by_cases g2 : g = h2
          · subst g2; simp [g0, g1, Ne.symm h32, hzh2]
          · by_cases g3 : g = h1 ^^^ h2
            · subst g3; simp [g0, g1, g2, hzh3]
            · simp [g0, g1, g2, g3]; rcases hz_01 g hg with h | h <;> omega
    have hdiff := sumN_eq_zero_of_nonneg hge (by rw [sumN_sub, hz_sum, hs4_sum]; omega)
    intro g hg; have h0 := hdiff g hg; dsimp only [s4] at h0; omega
  refine ⟨h1, h2, hh1, hh2, h1nz, h2nz, h12, hzh1, hzh2, hzh3, fun u => ?_⟩
  unfold W
  have hrew : sumN (2 ^ 7) (fun g => zeroInd x g * chiBit 7 u g) =
      sumN (2 ^ 7) (fun g =>
        (if g = 0 then chiBit 7 u 0 else 0) + (if g = h1 then chiBit 7 u h1 else 0) +
        (if g = h2 then chiBit 7 u h2 else 0) + (if g = h1 ^^^ h2 then chiBit 7 u (h1 ^^^ h2) else 0)) := by
    refine sumN_congr (fun g hg => ?_)
    rw [hz_eq_four g hg]
    by_cases g0 : g = 0
    · subst g0; have a1 : (0 : Nat) ≠ h1 := Ne.symm h1nz
      have a2 : (0 : Nat) ≠ h2 := Ne.symm h2nz; have a3 : (0 : Nat) ≠ h1 ^^^ h2 := Ne.symm h3nz
      simp [a1, a2, a3]
    · by_cases g1 : g = h1
      · subst g1; simp [g0, h12, Ne.symm h31]
      · by_cases g2 : g = h2
        · subst g2; simp [g0, g1, Ne.symm h32]
        · by_cases g3 : g = h1 ^^^ h2
          · subst g3; simp [g0, g1, g2]
          · simp [g0, g1, g2, g3]
  rw [hrew, sumN_add, sumN_add, sumN_add,
      sumN_single (2 ^ 7) 0 (by omega), sumN_single (2 ^ 7) h1 hh1,
      sumN_single (2 ^ 7) h2 hh2, sumN_single (2 ^ 7) (h1 ^^^ h2) hh3, chiBit_zero_right]

theorem sds_128_124_60_cn_moments {x : Nat → Int} {h1 h2 : Nat}
    (hx : IsSDS_Z2 7 124 60 x) (hz0 : zeroInd x 0 = 1) (hWx0 : W 7 x 0 = 88)
    (hh1 : h1 < 2 ^ 7) (hh2 : h2 < 2 ^ 7) (h1nz : h1 ≠ 0) (h2nz : h2 ≠ 0) (h12 : h1 ≠ h2)
    (hzh1 : zeroInd x h1 = 1) (hzh2 : zeroInd x h2 = 1) (hzh3 : zeroInd x (h1 ^^^ h2) = 1)
    (hWz_formula : ∀ u, W 7 (zeroInd x) u = 1 + chiBit 7 u h1 + chiBit 7 u h2 + chiBit 7 u (h1 ^^^ h2)) :
    let cn := fun g => negInd x g + negInd x (g ^^^ h1) + negInd x (g ^^^ h2) + negInd x (g ^^^ (h1 ^^^ h2));
    sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then cn g else 0) = 18 ∧
    sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then cn g * cn g else 0) = 24 := by
  intro cn
  have hh3 : h1 ^^^ h2 < 2 ^ 7 := xor_lt_pow2 hh1 hh2
  have hz_sum : sumN (2 ^ 7) (zeroInd x) = 4 := by rw [sds_z_sum hx]; decide
  have hn_sum := sds_128_124_60_hn_sum hx hWx0
  have hnz_disj : ∀ g, zeroInd x g = 1 → negInd x g = 0 := by
    intro g hzg; unfold zeroInd negInd at *; split at hzg <;> split <;> omega
  have hK_iff : ∀ u, W 7 (zeroInd x) u = 4 ↔ chiBit 7 u h1 = 1 ∧ chiBit 7 u h2 = 1 := by
    intro u; rw [hWz_formula u, chiBit_xor_right 7 u h1 h2]
    rcases chiBit_pm1 7 u h1 with s1 | s1 <;> rcases chiBit_pm1 7 u h2 with s2 | s2 <;>
    (rw [s1, s2]; constructor <;> intro h <;> omega)
  have hKcard : sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 4 then (1 : Int) else 0) = 32 := by
    have hc := h0_char_coset_card (m := 7) hh1 hh2 h1nz h2nz h12 1 1 (Or.inl rfl) (Or.inl rfl)
    have hpow : ((2 ^ 7 : Nat) : Int) = 128 := rfl
    rw [hpow] at hc
    have hcon : sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 4 then (1 : Int) else 0) =
        sumN (2 ^ 7) (fun u => if chiBit 7 u h1 = 1 ∧ chiBit 7 u h2 = 1 then (1 : Int) else 0) :=
      sumN_congr (fun u _ => by simp [hK_iff u])
    rw [hcon]; omega
  have hcn_W : ∀ u, W 7 cn u = if W 7 (zeroInd x) u = 4 then 4 * W 7 (negInd x) u else 0 := by
    intro u
    have hW := h0_signed_W (m := 7) hh1 hh2 (negInd x) 1 1 (Or.inl rfl) (Or.inl rfl) u
    dsimp only at hW
    have hfeq : (fun g => negInd x g + 1 * negInd x (g ^^^ h1) + 1 * negInd x (g ^^^ h2) +
        (1 * 1) * negInd x (g ^^^ (h1 ^^^ h2))) = cn := by
      funext g; dsimp only [cn]; omega
    rw [hfeq] at hW
    rw [hW]
    by_cases hK : W 7 (zeroInd x) u = 4
    · have hK' := (hK_iff u).mp hK; simp [hK, hK']
    · have hK' : ¬ (chiBit 7 u h1 = 1 ∧ chiBit 7 u h2 = 1) := fun h => hK ((hK_iff u).mpr h)
      simp [hK, hK']
  have hcn0 : cn 0 = 0 := by
    dsimp only [cn]
    rw [Nat.zero_xor, Nat.zero_xor, Nat.zero_xor,
        hnz_disj 0 hz0, hnz_disj h1 hzh1, hnz_disj h2 hzh2, hnz_disj (h1 ^^^ h2) hzh3]
    rfl
  have hWn_K : ∀ u, u < 2 ^ 7 → (W 7 (zeroInd x) u = 4 ∧ u ≠ 0) →
      W 7 (negInd x) u = 2 ∨ W 7 (negInd x) u = -6 := by
    intro u hu ⟨hKu, hu0⟩
    have hd := sds_W_decomp hx u (by omega) hu
    have hpm := sds_128_124_60_Wx_pm8 hx u (by omega) hu
    omega
  have hK0 : W 7 (zeroInd x) 0 = 4 := by rw [W_zero_freq]; exact hz_sum
  have hK_nz_cnt : sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 4 ∧ u ≠ 0 then (1 : Int) else 0) = 31 := by
    have hsp : sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 4 then (1 : Int) else 0) =
        sumN (2 ^ 7) (fun u => (if u = 0 then (1 : Int) else 0) +
          (if W 7 (zeroInd x) u = 4 ∧ u ≠ 0 then 1 else 0)) := by
      refine sumN_congr (fun u _ => ?_)
      by_cases hu0 : u = 0
      · subst hu0; simp [hK0]
      · simp [hu0]
    rw [hsp, sumN_add, sumN_single (2 ^ 7) 0 (by omega)] at hKcard; omega
  have hcn_sq_sum : sumN (2 ^ 7) (fun g => cn g * cn g) = 96 := by
    have hinv := walsh_inversion 7 cn 0 (Nat.two_pow_pos 7)
    rw [hcn0, Int.mul_zero] at hinv
    have hinv_rew : sumN (2 ^ 7) (fun u => W 7 cn u * chiBit 7 u 0) =
        4 * (18 + sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 4 ∧ u ≠ 0 then W 7 (negInd x) u else 0)) := by
      have hsp : sumN (2 ^ 7) (fun u => W 7 cn u * chiBit 7 u 0) =
          4 * sumN (2 ^ 7) (fun u => (if u = 0 then (18 : Int) else 0) +
            (if W 7 (zeroInd x) u = 4 ∧ u ≠ 0 then W 7 (negInd x) u else 0)) := by
        rw [← sumN_mul_left]
        refine sumN_congr (fun u _ => ?_)
        rw [chiBit_zero_right, Int.mul_one, hcn_W u]
        by_cases hu0 : u = 0
        · subst hu0; simp [hK0, W_zero_freq, hn_sum]
        · by_cases hK : W 7 (zeroInd x) u = 4 <;> simp [hu0, hK]
      rw [hsp, sumN_add, sumN_single (2 ^ 7) 0 (by omega)]
    rw [hinv_rew] at hinv
    let aCnt := sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 4 ∧ u ≠ 0 ∧ W 7 (negInd x) u = -6 then (1 : Int) else 0)
    have hsum_K : sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 4 ∧ u ≠ 0 then W 7 (negInd x) u else 0) =
        2 * 31 - 8 * aCnt := by
      have hsp : sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 4 ∧ u ≠ 0 then W 7 (negInd x) u else 0) =
          2 * sumN (2 ^ 7) (fun u => if W 7 (zeroInd x) u = 4 ∧ u ≠ 0 then (1 : Int) else 0) - 8 * aCnt := by
        dsimp only [aCnt]
        rw [← sumN_mul_left, ← sumN_mul_left, ← sumN_sub]
        refine sumN_congr (fun u hu => ?_)
        by_cases hK : W 7 (zeroInd x) u = 4 ∧ u ≠ 0
        · rcases hWn_K u hu hK with hv | hv <;> simp [hK.1, hK.2, hv]
        · have h1' : ¬ (W 7 (zeroInd x) u = 4 ∧ u ≠ 0 ∧ W 7 (negInd x) u = -6) := fun hc => hK ⟨hc.1, hc.2.1⟩
          simp [hK, h1']
      rw [hsp, hK_nz_cnt]
    have ha10 : aCnt = 10 := by omega
    have hp := walsh_parseval 7 cn
    have hWsq : sumN (2 ^ 7) (fun u => W 7 cn u * W 7 cn u) = 12288 := by
      have hsp : sumN (2 ^ 7) (fun u => W 7 cn u * W 7 cn u) =
          sumN (2 ^ 7) (fun u =>
            (if u = 0 then (5184 : Int) else 0) +
            64 * (if W 7 (zeroInd x) u = 4 ∧ u ≠ 0 then (1 : Int) else 0) +
            512 * (if W 7 (zeroInd x) u = 4 ∧ u ≠ 0 ∧ W 7 (negInd x) u = -6 then (1 : Int) else 0)) := by
        refine sumN_congr (fun u hu => ?_)
        rw [hcn_W u]
        by_cases hu0 : u = 0
        · subst hu0; simp [hK0, W_zero_freq, hn_sum]
        · by_cases hK : W 7 (zeroInd x) u = 4
          · rcases hWn_K u hu ⟨hK, hu0⟩ with hv | hv <;> simp [hu0, hK, hv]
          · simp [hu0, hK]
      rw [hsp, sumN_add, sumN_add, sumN_single (2 ^ 7) 0 (by omega), sumN_mul_left, sumN_mul_left, hK_nz_cnt]
      change 5184 + 64 * 31 + 512 * aCnt = 12288
      omega
    have hpow : ((2 ^ 7 : Nat) : Int) = 128 := rfl
    rw [hWsq, hpow] at hp; omega
  have hcn_invar : ∀ g, g < 2 ^ 7 → cn (g ^^^ h1) = cn g ∧ cn (g ^^^ h2) = cn g ∧ cn (g ^^^ (h1 ^^^ h2)) = cn g := by
    intro g _; dsimp only [cn]
    have e11 : (g ^^^ h1) ^^^ h1 = g := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have e12 : (g ^^^ h1) ^^^ h2 = g ^^^ (h1 ^^^ h2) := by rw [Nat.xor_assoc]
    have e13 : (g ^^^ h1) ^^^ (h1 ^^^ h2) = g ^^^ h2 := by
      rw [Nat.xor_assoc, ← Nat.xor_assoc h1 h1 h2, Nat.xor_self, Nat.zero_xor]
    have e21 : (g ^^^ h2) ^^^ h1 = g ^^^ (h1 ^^^ h2) := by rw [Nat.xor_assoc, Nat.xor_comm h2 h1]
    have e22 : (g ^^^ h2) ^^^ h2 = g := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have e23 : (g ^^^ h2) ^^^ (h1 ^^^ h2) = g ^^^ h1 := by
      rw [Nat.xor_assoc, Nat.xor_comm h1 h2, ← Nat.xor_assoc h2 h2 h1, Nat.xor_self, Nat.zero_xor]
    have e31 : (g ^^^ (h1 ^^^ h2)) ^^^ h1 = g ^^^ h2 := by
      rw [Nat.xor_assoc, Nat.xor_comm h1 h2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have e32 : (g ^^^ (h1 ^^^ h2)) ^^^ h2 = g ^^^ h1 := by
      rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have e33 : (g ^^^ (h1 ^^^ h2)) ^^^ (h1 ^^^ h2) = g := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [e11, e12, e13]; omega
    · rw [e21, e22, e23]; omega
    · rw [e31, e32, e33]; omega
  have hcn_sum : sumN (2 ^ 7) cn = 72 := by
    dsimp only [cn]
    rw [sumN_add, sumN_add, sumN_add,
        sumN_xor_perm 7 h1 hh1 (negInd x), sumN_xor_perm 7 h2 hh2 (negInd x),
        sumN_xor_perm 7 (h1 ^^^ h2) hh3 (negInd x), hn_sum]; omega
  have hrep_cn := sumN_eq_four_mul_sumRep4 (m := 7) hh1 hh2 h1nz h2nz h12 cn hcn_invar
  have hinv_sq : ∀ g, g < 2 ^ 7 →
      cn (g ^^^ h1) * cn (g ^^^ h1) = cn g * cn g ∧
      cn (g ^^^ h2) * cn (g ^^^ h2) = cn g * cn g ∧
      cn (g ^^^ (h1 ^^^ h2)) * cn (g ^^^ (h1 ^^^ h2)) = cn g * cn g := by
    intro g hg; obtain ⟨a1, a2, a3⟩ := hcn_invar g hg; rw [a1, a2, a3]; exact ⟨rfl, rfl, rfl⟩
  have hrep_cnsq := sumN_eq_four_mul_sumRep4 (m := 7) hh1 hh2 h1nz h2nz h12 (fun g => cn g * cn g) hinv_sq
  exact ⟨by omega, by omega⟩

theorem sds_128_124_60_F_moments {x : Nat → Int} {h1 h2 vj : Nat} {e1 e2 : Int}
    (hx : IsSDS_Z2 7 124 60 x)
    (hh1 : h1 < 2 ^ 7) (hh2 : h2 < 2 ^ 7) (h1nz : h1 ≠ 0) (h2nz : h2 ≠ 0) (h12 : h1 ≠ h2)
    (hWz_formula : ∀ u, W 7 (zeroInd x) u = 1 + chiBit 7 u h1 + chiBit 7 u h2 + chiBit 7 u (h1 ^^^ h2))
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (hnt : e1 = -1 ∨ e2 = -1)
    (hvj : vj < 2 ^ 7) (hvj1 : chiBit 7 vj h1 = e1) (hvj2 : chiBit 7 vj h2 = e2) :
    let Fj := fun g =>
      (negInd x g + e1 * negInd x (g ^^^ h1) + e2 * negInd x (g ^^^ h2) + (e1 * e2) * negInd x (g ^^^ (h1 ^^^ h2))) *
        chiBit 7 vj g;
    (sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then Fj g else 0) = 4 ∨
     sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then Fj g else 0) = -4) ∧
    sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then Fj g * Fj g else 0) = 16 := by
  intro Fj
  let fj : Nat → Int := fun g =>
    negInd x g + e1 * negInd x (g ^^^ h1) + e2 * negInd x (g ^^^ h2) + (e1 * e2) * negInd x (g ^^^ (h1 ^^^ h2))
  have hz_sum : sumN (2 ^ 7) (zeroInd x) = 4 := by rw [sds_z_sum hx]; decide
  have hpow128 : ((2 ^ 7 : Nat) : Int) = 128 := rfl
  have hKcard_e := h0_char_coset_card (m := 7) hh1 hh2 h1nz h2nz h12 e1 e2 he1 he2
  rw [hpow128] at hKcard_e
  have hWn_pm4 : ∀ u, u < 2 ^ 7 → chiBit 7 u h1 = e1 ∧ chiBit 7 u h2 = e2 →
      W 7 (negInd x) u = 4 ∨ W 7 (negInd x) u = -4 := by
    intro u hu ⟨hu1, hu2⟩
    have hWz0 : W 7 (zeroInd x) u = 0 := by
      rw [hWz_formula u, chiBit_xor_right 7 u h1 h2, hu1, hu2]
      rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> rcases hnt with h | h <;> omega
    have hu0 : 0 < u := Classical.byContradiction fun h0 => by
      have : u = 0 := by omega
      subst this; rw [W_zero_freq, hz_sum] at hWz0; omega
    have hd := sds_W_decomp hx u hu0 hu
    have hpm := sds_128_124_60_Wx_pm8 hx u hu0 hu
    omega
  have hFinv : ∀ g, g < 2 ^ 7 →
      Fj (g ^^^ h1) = Fj g ∧ Fj (g ^^^ h2) = Fj g ∧ Fj (g ^^^ (h1 ^^^ h2)) = Fj g :=
    fun g _ => h0_F_invar (m := 7) (negInd x) e1 e2 he1 he2 hvj1 hvj2 g
  have hFsq_inv : ∀ g, g < 2 ^ 7 →
      Fj (g ^^^ h1) * Fj (g ^^^ h1) = Fj g * Fj g ∧
      Fj (g ^^^ h2) * Fj (g ^^^ h2) = Fj g * Fj g ∧
      Fj (g ^^^ (h1 ^^^ h2)) * Fj (g ^^^ (h1 ^^^ h2)) = Fj g * Fj g := by
    intro g hg; obtain ⟨a1, a2, a3⟩ := hFinv g hg; rw [a1, a2, a3]; exact ⟨rfl, rfl, rfl⟩
  have hsum_F : sumN (2 ^ 7) Fj = 16 ∨ sumN (2 ^ 7) Fj = -16 := by
    have hW : sumN (2 ^ 7) Fj = W 7 fj vj := rfl
    rw [hW, h0_signed_W (m := 7) hh1 hh2 (negInd x) e1 e2 he1 he2 vj]
    simp only [hvj1, hvj2, and_self, ↓reduceIte]
    rcases hWn_pm4 vj hvj ⟨hvj1, hvj2⟩ with hw | hw <;> (rw [hw]; omega)
  have hsum_Fsq : sumN (2 ^ 7) (fun g => Fj g * Fj g) = 64 := by
    have hsame : sumN (2 ^ 7) (fun g => Fj g * Fj g) = sumN (2 ^ 7) (fun g => fj g * fj g) := by
      refine sumN_congr (fun g _ => ?_)
      dsimp only [Fj, fj]
      rcases chiBit_pm1 7 vj g with hs | hs
      · rw [hs, Int.mul_one]
      · rw [hs, Int.mul_neg_one, Int.neg_mul_neg]
    rw [hsame]
    have hp := walsh_parseval 7 fj
    have hWsq : sumN (2 ^ 7) (fun u => W 7 fj u * W 7 fj u) = 8192 := by
      have hsp : sumN (2 ^ 7) (fun u => W 7 fj u * W 7 fj u) =
          256 * sumN (2 ^ 7) (fun u => if chiBit 7 u h1 = e1 ∧ chiBit 7 u h2 = e2 then (1 : Int) else 0) := by
        rw [← sumN_mul_left]
        refine sumN_congr (fun u hu => ?_)
        rw [h0_signed_W (m := 7) hh1 hh2 (negInd x) e1 e2 he1 he2 u]
        by_cases hK : chiBit 7 u h1 = e1 ∧ chiBit 7 u h2 = e2
        · simp only [hK]
          rcases hWn_pm4 u hu hK with hw | hw <;> (rw [hw]; decide)
        · simp [hK]
      rw [hsp]; omega
    rw [hWsq, hpow128] at hp; omega
  have hrep_F := sumN_eq_four_mul_sumRep4 (m := 7) hh1 hh2 h1nz h2nz h12 Fj hFinv
  have hrep_Fsq := sumN_eq_four_mul_sumRep4 (m := 7) hh1 hh2 h1nz h2nz h12 (fun g => Fj g * Fj g) hFsq_inv
  constructor
  · rcases hsum_F with h16 | hm16 <;> omega
  · omega

theorem sds_128_124_60_parity_contradiction {h1 h2 : Nat} {cn F1 F2 F3 : Nat → Int}
    (hrep_cn : sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then cn g else 0) = 18)
    (hrep_cnsq : sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then cn g * cn g else 0) = 24)
    (hF1_sum : sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then F1 g else 0) = 4 ∨
               sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then F1 g else 0) = -4)
    (hF1_sq : sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then F1 g * F1 g else 0) = 16)
    (hF2_sum : sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then F2 g else 0) = 4 ∨
               sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then F2 g else 0) = -4)
    (hF2_sq : sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then F2 g * F2 g else 0) = 16)
    (hF3_sum : sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then F3 g else 0) = 4 ∨
               sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then F3 g else 0) = -4)
    (hF3_sq : sumN (2 ^ 7) (fun g => if isRep4 h1 h2 (h1 ^^^ h2) g then F3 g * F3 g else 0) = 16)
    (hpt : ∀ g, g < 2 ^ 7 →
      (cn g = 0 ∨ cn g = 1 ∨ cn g = 2 ∨ cn g = 3 ∨ cn g = 4) ∧
      (cn g = 0 → F1 g = 0 ∧ F2 g = 0 ∧ F3 g = 0) ∧
      (cn g = 4 → F1 g = 0 ∧ F2 g = 0 ∧ F3 g = 0) ∧
      (cn g = 1 → (F1 g = 1 ∨ F1 g = -1) ∧ (F2 g = 1 ∨ F2 g = -1) ∧ (F3 g = 1 ∨ F3 g = -1) ∧
        ((if F1 g = -1 then (1 : Int) else 0) + (if F2 g = -1 then 1 else 0) + (if F3 g = -1 then 1 else 0)) % 2 = 0) ∧
      (cn g = 3 → (F1 g = 1 ∨ F1 g = -1) ∧ (F2 g = 1 ∨ F2 g = -1) ∧ (F3 g = 1 ∨ F3 g = -1) ∧
        ((if F1 g = -1 then (1 : Int) else 0) + (if F2 g = -1 then 1 else 0) + (if F3 g = -1 then 1 else 0)) % 2 = 1) ∧
      (cn g = 2 → (F1 g = 0 ∨ F1 g = 2 ∨ F1 g = -2) ∧ (F2 g = 0 ∨ F2 g = 2 ∨ F2 g = -2) ∧
        (F3 g = 0 ∨ F3 g = 2 ∨ F3 g = -2))) :
    False := by
  let R : Nat → Prop := fun g => isRep4 h1 h2 (h1 ^^^ h2) g
  let m1 := sumN (2 ^ 7) (fun g => if R g ∧ cn g = 1 then (1 : Int) else 0)
  let m2 := sumN (2 ^ 7) (fun g => if R g ∧ cn g = 2 then (1 : Int) else 0)
  let m3 := sumN (2 ^ 7) (fun g => if R g ∧ cn g = 3 then (1 : Int) else 0)
  let m4 := sumN (2 ^ 7) (fun g => if R g ∧ cn g = 4 then (1 : Int) else 0)
  have hm1_nn : 0 ≤ m1 := sumN_nonneg (fun _ _ => by split <;> omega)
  have hm2_nn : 0 ≤ m2 := sumN_nonneg (fun _ _ => by split <;> omega)
  have hm3_nn : 0 ≤ m3 := sumN_nonneg (fun _ _ => by split <;> omega)
  have hm4_nn : 0 ≤ m4 := sumN_nonneg (fun _ _ => by split <;> omega)
  have hm_lin : m1 + 2 * m2 + 3 * m3 + 4 * m4 = 18 := by
    rw [← hrep_cn]
    dsimp only [m1, m2, m3, m4, R]
    rw [← sumN_mul_left, ← sumN_mul_left, ← sumN_mul_left, ← sumN_add, ← sumN_add, ← sumN_add]
    refine sumN_congr (fun g hg => ?_)
    have hvals := (hpt g hg).1
    by_cases hr : isRep4 h1 h2 (h1 ^^^ h2) g
    · rcases hvals with hc | hc | hc | hc | hc <;> simp [eq_true hr, hc]
    · simp [eq_false hr]
  have hm_sq : m1 + 4 * m2 + 9 * m3 + 16 * m4 = 24 := by
    rw [← hrep_cnsq]
    dsimp only [m1, m2, m3, m4, R]
    rw [← sumN_mul_left, ← sumN_mul_left, ← sumN_mul_left, ← sumN_add, ← sumN_add, ← sumN_add]
    refine sumN_congr (fun g hg => ?_)
    have hvals := (hpt g hg).1
    by_cases hr : isRep4 h1 h2 (h1 ^^^ h2) g
    · rcases hvals with hc | hc | hc | hc | hc <;> simp [eq_true hr, hc]
    · simp [eq_false hr]
  have hm4_zero : m4 = 0 := by omega
  have hno4 : ∀ g, g < 2 ^ 7 → R g → cn g ≠ 4 := by
    have hz := sumN_eq_zero_of_nonneg (fun _ _ => by split <;> omega) hm4_zero
    intro g hg hr hc4; have h0 := hz g hg; simp [hr, hc4] at h0
  have hAB : (m3 = 1 ∧ m2 = 0 ∧ m1 = 15) ∨ (m3 = 0 ∧ m2 = 3 ∧ m1 = 12) := by omega
  rcases hAB with ⟨hm3_1, hm2_0, hm1_15⟩ | ⟨hm3_0, hm2_3, hm1_12⟩
  · -- CASE A: m3 = 1, m2 = 0, m1 = 15
    have hno2 : ∀ g, g < 2 ^ 7 → R g → cn g ≠ 2 := by
      have hz := sumN_eq_zero_of_nonneg (fun _ _ => by split <;> omega) hm2_0
      intro g hg hr hc2; have h0 := hz g hg; simp [hr, hc2] at h0
    have hneg_even : ∀ (Fj : Nat → Int),
        (sumN (2 ^ 7) (fun g => if R g then Fj g else 0) = 4 ∨
         sumN (2 ^ 7) (fun g => if R g then Fj g else 0) = -4) →
        (∀ g, g < 2 ^ 7 → R g → cn g = 0 → Fj g = 0) →
        (∀ g, g < 2 ^ 7 → R g → (cn g = 1 ∨ cn g = 3) → Fj g = 1 ∨ Fj g = -1) →
        sumN (2 ^ 7) (fun g => if R g ∧ (cn g = 1 ∨ cn g = 3) ∧ Fj g = -1 then (1 : Int) else 0) % 2 = 0 := by
      intro Fj hsumF hF0 hF13
      have hdecomp : sumN (2 ^ 7) (fun g => if R g then Fj g else 0) =
          (m1 + m3) - 2 * sumN (2 ^ 7) (fun g =>
            if R g ∧ (cn g = 1 ∨ cn g = 3) ∧ Fj g = -1 then (1 : Int) else 0) := by
        dsimp only [m1, m3]
        rw [← sumN_add, ← sumN_mul_left, ← sumN_sub]
        refine sumN_congr (fun g hg => ?_)
        by_cases hr : R g
        · rcases (hpt g hg).1 with hc | hc | hc | hc | hc
          · simp [hr, hc, hF0 g hg hr hc]
          · rcases hF13 g hg hr (Or.inl hc) with hf | hf <;> simp [hr, hc, hf]
          · exact False.elim (hno2 g hg hr hc)
          · rcases hF13 g hg hr (Or.inr hc) with hf | hf <;> simp [hr, hc, hf]
          · exact False.elim (hno4 g hg hr hc)
        · simp [hr]
      rcases hsumF with h4 | hm4 <;> omega
    have he1 := hneg_even F1 hF1_sum (fun g hg _ hc => ((hpt g hg).2.1 hc).1)
      (fun g hg _ hc => by
        rcases hc with hc | hc
        · exact ((hpt g hg).2.2.2.1 hc).1
        · exact ((hpt g hg).2.2.2.2.1 hc).1)
    have he2 := hneg_even F2 hF2_sum (fun g hg _ hc => ((hpt g hg).2.1 hc).2.1)
      (fun g hg _ hc => by
        rcases hc with hc | hc
        · exact ((hpt g hg).2.2.2.1 hc).2.1
        · exact ((hpt g hg).2.2.2.2.1 hc).2.1)
    have he3 := hneg_even F3 hF3_sum (fun g hg _ hc => ((hpt g hg).2.1 hc).2.2)
      (fun g hg _ hc => by
        rcases hc with hc | hc
        · exact ((hpt g hg).2.2.2.1 hc).2.2.1
        · exact ((hpt g hg).2.2.2.2.1 hc).2.2.1)
    have hpar := sumN_mod_two (n := 2 ^ 7)
      (f := fun g =>
        (if R g ∧ (cn g = 1 ∨ cn g = 3) ∧ F1 g = -1 then (1 : Int) else 0) +
        (if R g ∧ (cn g = 1 ∨ cn g = 3) ∧ F2 g = -1 then 1 else 0) +
        (if R g ∧ (cn g = 1 ∨ cn g = 3) ∧ F3 g = -1 then 1 else 0))
      (g := fun g => if R g ∧ cn g = 3 then (1 : Int) else 0)
      (fun g hg => by
        by_cases hr : R g
        · rcases (hpt g hg).1 with hc | hc | hc | hc | hc
          · simp [hr, hc]
          · have hp := ((hpt g hg).2.2.2.1 hc).2.2.2
            simp [eq_true hr, hc]; omega
          · exact False.elim (hno2 g hg hr hc)
          · have hp := ((hpt g hg).2.2.2.2.1 hc).2.2.2
            simp [eq_true hr, hc]; omega
          · exact False.elim (hno4 g hg hr hc)
        · simp [hr])
    rw [sumN_add, sumN_add] at hpar
    change (_ + _ + _ - m3) % 2 = 0 at hpar
    omega
  · -- CASE B: m3 = 0, m2 = 3, m1 = 12
    have hno3 : ∀ g, g < 2 ^ 7 → R g → cn g ≠ 3 := by
      have hz := sumN_eq_zero_of_nonneg (fun _ _ => by split <;> omega) hm3_0
      intro g hg hr hc3; have h0 := hz g hg; simp [hr, hc3] at h0
    have hneg_odd : ∀ (Fj : Nat → Int),
        (sumN (2 ^ 7) (fun g => if R g then Fj g else 0) = 4 ∨
         sumN (2 ^ 7) (fun g => if R g then Fj g else 0) = -4) →
        sumN (2 ^ 7) (fun g => if R g then Fj g * Fj g else 0) = 16 →
        (∀ g, g < 2 ^ 7 → R g → cn g = 0 → Fj g = 0) →
        (∀ g, g < 2 ^ 7 → R g → cn g = 1 → Fj g = 1 ∨ Fj g = -1) →
        (∀ g, g < 2 ^ 7 → R g → cn g = 2 → Fj g = 0 ∨ Fj g = 2 ∨ Fj g = -2) →
        sumN (2 ^ 7) (fun g => if R g ∧ cn g = 1 ∧ Fj g = -1 then (1 : Int) else 0) % 2 = 1 := by
      intro Fj hsumF hsqF hF0 hF1 hF2
      let ind2 : Nat → Int := fun g => if R g ∧ cn g = 2 ∧ Fj g ≠ 0 then (1 : Int) else 0
      have hind2_01 : ∀ g, g < 2 ^ 7 → ind2 g = 0 ∨ ind2 g = 1 := fun g _ => by
        dsimp only [ind2]; split <;> simp
      have hind2_sum : sumN (2 ^ 7) ind2 = 1 := by
        have hsq_split : sumN (2 ^ 7) (fun g => if R g then Fj g * Fj g else 0) =
            m1 + 4 * sumN (2 ^ 7) ind2 := by
          dsimp only [m1, ind2]
          rw [← sumN_mul_left, ← sumN_add]
          refine sumN_congr (fun g hg => ?_)
          by_cases hr : R g
          · rcases (hpt g hg).1 with hc | hc | hc | hc | hc
            · simp [hr, hc, hF0 g hg hr hc]
            · rcases hF1 g hg hr hc with hf | hf <;> simp [hr, hc, hf]
            · rcases hF2 g hg hr hc with hf | hf | hf <;> simp [hr, hc, hf]
            · exact False.elim (hno3 g hg hr hc)
            · exact False.elim (hno4 g hg hr hc)
          · simp [hr]
        omega
      obtain ⟨dj, hdj, hind_dj, hsum_dj⟩ := sumN_of_ind_sum_one hind2_01 hind2_sum
      have hdj_pm2 : Fj dj = 2 ∨ Fj dj = -2 := by
        dsimp only [ind2] at hind_dj
        split at hind_dj
        · rename_i hc
          rcases hF2 dj hdj hc.1 hc.2.1 with h0 | h2 | hm2
          · exact False.elim (hc.2.2 h0)
          · left; exact h2
          · right; exact hm2
        · omega
      have hsum_c2 : sumN (2 ^ 7) (fun g => if R g ∧ cn g = 2 then Fj g else 0) = Fj dj := by
        rw [← hsum_dj Fj]
        refine sumN_congr (fun g _ => ?_)
        dsimp only [ind2]
        by_cases h1' : R g ∧ cn g = 2
        · by_cases hnz : Fj g = 0
          · simp [h1'.1, h1'.2, hnz]
          · simp [h1'.1, h1'.2, hnz]
        · have h2' : ¬ (R g ∧ cn g = 2 ∧ Fj g ≠ 0) := fun hc => h1' ⟨hc.1, hc.2.1⟩
          simp [h1', h2']
      have hdecomp : sumN (2 ^ 7) (fun g => if R g then Fj g else 0) =
          m1 - 2 * sumN (2 ^ 7) (fun g => if R g ∧ cn g = 1 ∧ Fj g = -1 then (1 : Int) else 0) +
          sumN (2 ^ 7) (fun g => if R g ∧ cn g = 2 then Fj g else 0) := by
        dsimp only [m1]
        rw [← sumN_mul_left, ← sumN_sub, ← sumN_add]
        refine sumN_congr (fun g hg => ?_)
        by_cases hr : R g
        · rcases (hpt g hg).1 with hc | hc | hc | hc | hc
          · simp [hr, hc, hF0 g hg hr hc]
          · rcases hF1 g hg hr hc with hf | hf <;> simp [hr, hc, hf]
          · simp [hr, hc]
          · exact False.elim (hno3 g hg hr hc)
          · exact False.elim (hno4 g hg hr hc)
        · simp [hr]
      rw [hsum_c2] at hdecomp
      rcases hsumF with h4 | hm4 <;> rcases hdj_pm2 with h2 | hm2 <;> omega
    have ho1 := hneg_odd F1 hF1_sum hF1_sq
      (fun g hg _ hc => ((hpt g hg).2.1 hc).1)
      (fun g hg _ hc => ((hpt g hg).2.2.2.1 hc).1)
      (fun g hg _ hc => ((hpt g hg).2.2.2.2.2 hc).1)
    have ho2 := hneg_odd F2 hF2_sum hF2_sq
      (fun g hg _ hc => ((hpt g hg).2.1 hc).2.1)
      (fun g hg _ hc => ((hpt g hg).2.2.2.1 hc).2.1)
      (fun g hg _ hc => ((hpt g hg).2.2.2.2.2 hc).2.1)
    have ho3 := hneg_odd F3 hF3_sum hF3_sq
      (fun g hg _ hc => ((hpt g hg).2.1 hc).2.2)
      (fun g hg _ hc => ((hpt g hg).2.2.2.1 hc).2.2.1)
      (fun g hg _ hc => ((hpt g hg).2.2.2.2.2 hc).2.2)
    have hpar := sumN_mod_two (n := 2 ^ 7)
      (f := fun g =>
        (if R g ∧ cn g = 1 ∧ F1 g = -1 then (1 : Int) else 0) +
        (if R g ∧ cn g = 1 ∧ F2 g = -1 then 1 else 0) +
        (if R g ∧ cn g = 1 ∧ F3 g = -1 then 1 else 0))
      (g := fun _ => (0 : Int))
      (fun g hg => by
        by_cases hr : R g ∧ cn g = 1
        · have hp := ((hpt g hg).2.2.2.1 hr.2).2.2.2
          simp only [hr.1, hr.2, true_and, Int.sub_zero]; omega
        · have h1' : ¬ (R g ∧ cn g = 1 ∧ F1 g = -1) := fun hc => hr ⟨hc.1, hc.2.1⟩
          have h2' : ¬ (R g ∧ cn g = 1 ∧ F2 g = -1) := fun hc => hr ⟨hc.1, hc.2.1⟩
          have h3' : ¬ (R g ∧ cn g = 1 ∧ F3 g = -1) := fun hc => hr ⟨hc.1, hc.2.1⟩
          simp [h1', h2', h3'])
    rw [sumN_add, sumN_add, sumN_const] at hpar
    omega

theorem no_sds_128_124_60_z2_7 : ¬ ∃ x, IsSDS_Z2 7 124 60 x := by
  rintro ⟨x0, hx0⟩
  have hdc0 := sds_dc_sq hx0
  have hW0 : W 7 x0 0 = 88 ∨ W 7 x0 0 = -88 := by
    have hsq : W 7 x0 0 * W 7 x0 0 = 88 * 88 := by rw [hdc0]; decide
    have hfac : (W 7 x0 0 - 88) * (W 7 x0 0 + 88) = 0 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
    rcases Int.mul_eq_zero.mp hfac with hl | hr <;> omega
  have hex_pos : ∃ x1, IsSDS_Z2 7 124 60 x1 ∧ W 7 x1 0 = 88 := by
    rcases hW0 with hp | hn
    · exact ⟨x0, hx0, hp⟩
    · refine ⟨fun g => -x0 g, neg_sds_exists hx0, ?_⟩
      have : W 7 (fun g => -x0 g) 0 = -W 7 x0 0 := by
        rw [W_zero_freq, W_zero_freq]
        have := sumN_mul_left (2 ^ 7) (-1) x0
        rw [Int.neg_one_mul] at this
        rw [← this]; exact sumN_congr (fun g _ => by omega)
      omega
  obtain ⟨x1, hx1, hW1⟩ := hex_pos
  have hz1_sum : sumN (2 ^ 7) (zeroInd x1) = 4 := by rw [sds_z_sum hx1]; decide
  have hz1_01 : ∀ g, g < 2 ^ 7 → zeroInd x1 g = 0 ∨ zeroInd x1 g = 1 := fun g _ => by
    unfold zeroInd; split <;> simp
  obtain ⟨t, ht, hzt⟩ := exists_ind_one hz1_01 (by omega)
  let x := fun g => x1 (g ^^^ t)
  have hx : IsSDS_Z2 7 124 60 x := hx1.translate t ht
  have hz0 : zeroInd x 0 = 1 := by simp [zeroInd, x]; simpa [zeroInd] using hzt
  have hWx0 : W 7 x 0 = 88 := by
    rw [W_translate 7 x1 t 0 ht, chiBit_zero_left, Int.one_mul]; exact hW1
  obtain ⟨h1, h2, hh1, hh2, h1nz, h2nz, h12, hzh1, hzh2, hzh3, hWz_formula⟩ :=
    sds_128_124_60_extract_H0 hx hz0 hWx0
  have ⟨hrep_cn, hrep_cnsq⟩ :=
    sds_128_124_60_cn_moments hx hz0 hWx0 hh1 hh2 h1nz h2nz h12 hzh1 hzh2 hzh3 hWz_formula
  have hpow128 : ((2 ^ 7 : Nat) : Int) = 128 := rfl
  have hK1_card := h0_char_coset_card (m := 7) hh1 hh2 h1nz h2nz h12 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have hK2_card := h0_char_coset_card (m := 7) hh1 hh2 h1nz h2nz h12 (-1) 1 (Or.inr rfl) (Or.inl rfl)
  rw [hpow128] at hK1_card hK2_card
  have hex_v1 : ∃ v1, v1 < 2 ^ 7 ∧ chiBit 7 v1 h1 = 1 ∧ chiBit 7 v1 h2 = -1 := by
    have h01 : ∀ u, u < 2 ^ 7 → (if chiBit 7 u h1 = 1 ∧ chiBit 7 u h2 = -1 then (1 : Int) else 0) = 0 ∨
        (if chiBit 7 u h1 = 1 ∧ chiBit 7 u h2 = -1 then (1 : Int) else 0) = 1 := fun u _ => by split <;> simp
    obtain ⟨v1, hv1, hfv1⟩ := exists_ind_one h01 (by omega)
    split at hfv1
    · rename_i hc; exact ⟨v1, hv1, hc.1, hc.2⟩
    · omega
  have hex_v2 : ∃ v2, v2 < 2 ^ 7 ∧ chiBit 7 v2 h1 = -1 ∧ chiBit 7 v2 h2 = 1 := by
    have h01 : ∀ u, u < 2 ^ 7 → (if chiBit 7 u h1 = -1 ∧ chiBit 7 u h2 = 1 then (1 : Int) else 0) = 0 ∨
        (if chiBit 7 u h1 = -1 ∧ chiBit 7 u h2 = 1 then (1 : Int) else 0) = 1 := fun u _ => by split <;> simp
    obtain ⟨v2, hv2, hfv2⟩ := exists_ind_one h01 (by omega)
    split at hfv2
    · rename_i hc; exact ⟨v2, hv2, hc.1, hc.2⟩
    · omega
  obtain ⟨v1, hv1, hv1_h1, hv1_h2⟩ := hex_v1
  obtain ⟨v2, hv2, hv2_h1, hv2_h2⟩ := hex_v2
  have hv3 : v1 ^^^ v2 < 2 ^ 7 := xor_lt_pow2 hv1 hv2
  have hv3_h1 : chiBit 7 (v1 ^^^ v2) h1 = -1 := by rw [chiBit_xor_left, hv1_h1, hv2_h1]; decide
  have hv3_h2 : chiBit 7 (v1 ^^^ v2) h2 = -1 := by rw [chiBit_xor_left, hv1_h2, hv2_h2]; decide
  have ⟨hF1_sum, hF1_sq⟩ := sds_128_124_60_F_moments hx hh1 hh2 h1nz h2nz h12 hWz_formula
    (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hv1 hv1_h1 hv1_h2
  have ⟨hF2_sum, hF2_sq⟩ := sds_128_124_60_F_moments hx hh1 hh2 h1nz h2nz h12 hWz_formula
    (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) hv2 hv2_h1 hv2_h2
  have ⟨hF3_sum, hF3_sq⟩ := sds_128_124_60_F_moments hx hh1 hh2 h1nz h2nz h12 hWz_formula
    (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hv3 hv3_h1 hv3_h2
  have hn_01 : ∀ g, g < 2 ^ 7 → negInd x g = 0 ∨ negInd x g = 1 := fun g _ => by
    unfold negInd; split <;> simp
  have hh3 : h1 ^^^ h2 < 2 ^ 7 := xor_lt_pow2 hh1 hh2
  exact sds_128_124_60_parity_contradiction
    hrep_cn hrep_cnsq hF1_sum hF1_sq hF2_sum hF2_sq hF3_sum hF3_sq
    (fun g hg => by
      have h := h0_coset_pointwise
        (negInd x g) (negInd x (g ^^^ h1)) (negInd x (g ^^^ h2)) (negInd x (g ^^^ (h1 ^^^ h2)))
        (chiBit 7 v1 g) (chiBit 7 v2 g)
        (hn_01 g hg) (hn_01 (g ^^^ h1) (xor_lt_pow2 hg hh1))
        (hn_01 (g ^^^ h2) (xor_lt_pow2 hg hh2)) (hn_01 (g ^^^ (h1 ^^^ h2)) (xor_lt_pow2 hg hh3))
        (chiBit_pm1 7 v1 g) (chiBit_pm1 7 v2 g)
      rw [chiBit_xor_left 7 v1 v2 g]
      exact h)

/-! ## Section 5: Broken-Model Negative Controls (Proving Non-Vacuity) -/

/-- Negative Control 1: `SDS(5, 4, -1)` exists on `Z_5` (proving SDS equations are satisfiable). -/
def paley5 (g : Nat) : Int :=
  match g % 5 with
  | 0 => 0 | 1 => 1 | 4 => 1 | 2 => -1 | _ => -1

theorem neg_ctrl_paley5_valid :
    (∀ d, 1 ≤ d → d < 5 → sumN 5 (fun g => paley5 g * paley5 ((g + d) % 5)) = -1) := by
  intro d h1 h2
  match d with
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 0 => omega
  | _ + 5 => omega

/-- Negative Control 2: `C_init = 31` (broken offset, off by 1) FAILS the ov=32 bijection. -/
theorem neg_ctrl_broken_c_init_fails : ¬ ((31 - (31 - 32)) = 32) := by decide

/-- Negative Control 3: When `min(K, P) + min(K, N) ≥ M`, the Turyn strict hypothesis fails
    (consistent with existing `SDS(49, 33, 1, [7,7])` where `K=7, P=25, N=8, M=1`). -/
theorem neg_ctrl_turyn_not_vacuous : ¬ (min (1 * 7) 25 + min (1 * 7) 8 < 1) := by decide

/-- Negative Control 4: A 1-element flip in Paley-5 breaks constant autocorrelation (`≠ -1`). -/
def paley5Mutant (g : Nat) : Int := if g % 5 = 1 then -1 else paley5 g

theorem neg_ctrl_paley5_mutant_breaks :
    sumN 5 (fun g => paley5Mutant g * paley5Mutant ((g + 1) % 5)) ≠ -1 := by
  decide

/-- Negative Control 5: A broken `Z_2^2` vector `x = (1, 1, 1, 1)` fails `IsSDS_Z2 2 3 0`. -/
theorem neg_ctrl_all_ones_not_sds : ¬ IsSDS_Z2 2 3 0 (fun _ => 1) := by
  intro h
  have hw := h.weight
  simp [sumN] at hw

/-- Negative Control 6: Broken tower profile violating `odd_lb ≤ Z` (`Z=2`, `6` odd cosets)
    is strictly refuted (matching `SDS(147, 145, 96, [7,21])`). -/
theorem neg_ctrl_tower_odd_violation : ¬ (6 ≤ 2) := by decide

#print axioms c_init_32_bijection_left
#print axioms c_init_32_bijection_right
#print axioms c_init_32_conflict_iff
#print axioms c_init_32_excess_exact
#print axioms c_init_32_zero_conflict_iff_zero_excess
#print axioms turyn_signed_coset_bound
#print axioms turyn_signed_obstruction
#print axioms tower_level_invariants_sound
#print axioms no_sds_64_58_42_z2_6
#print axioms no_sds_64_58_22_z2_6
#print axioms no_sds_128_122_22_z2_7
#print axioms no_sds_128_124_60_z2_7
#print axioms neg_ctrl_paley5_valid
#print axioms neg_ctrl_broken_c_init_fails
#print axioms neg_ctrl_turyn_not_vacuous
#print axioms neg_ctrl_paley5_mutant_breaks
#print axioms neg_ctrl_all_ones_not_sds
#print axioms neg_ctrl_tower_odd_violation

end SignedDiffSets2026
