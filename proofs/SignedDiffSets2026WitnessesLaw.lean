/-!
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  SignedDiffSets2026WitnessesLaw.lean
  Standalone Lean 4.36.0 formalization (zero Mathlib imports, zero `sorry`, zero `native_decide`,
  standard core axioms only) proving:
    1. Exact finite abelian group arithmetic `Z_{m_0} × ... × Z_{m_{r-1}}` and `IsSDS_Abelian`.
    2. Soundness (`checkSDSBool_sound`) of a fast binary-split Kronecker convolution checker
       (`checkSDSBool`) reducing arbitrary rank-`r` abelian autocorrelation verification to
       carry-free base-`4096` `Nat` multiplication and dimension-by-dimension folding.
    3. Kernel-verified proofs of ALL 64 brand-new live 2026 "Open" Signed Difference Sets
       (18 cyclotomic `GF(p^m)` + 46 composite multiplier-orbit) directly from their
       expanded group-element sets `(P, N)` with `P ∩ N = ∅`, `|P| + |N| = k`, no duplicates,
       and exact constant autocorrelation `ac(d) = λ` for every `d ∈ G \ {0}`.
    4. Five broken-model negative controls (`neg_ctrl_witness_*`) proving non-vacuity.
-/

namespace SignedDiffSets2026Witnesses

/-! ## Section 1: Exact Finite Abelian Group `Z_{m_0} × ... × Z_{m_{r-1}}` & `IsSDS_Abelian` -/

def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumN_add (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih]; omega

theorem sumN_const (n : Nat) (c : Int) :
    sumN n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih, Int.add_mul]

theorem sumN_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumN_split (a b : Nat) (f : Nat → Int) :
    sumN (a + b) f = sumN a f + sumN b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumN]
  | succ k ih => rw [Nat.add_succ, sumN, ih, sumN]; omega

theorem sumN_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumN n (fun i => sumN m (fun j => f i j)) = sumN m (fun j => sumN n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumN]; rw [sumN_const]; omega
  | succ k ih => simp only [sumN]; rw [ih, ← sumN_add]

theorem sumN_mul_split (a b : Nat) (f : Nat → Int) :
    sumN (a * b) f = sumN a (fun i => sumN b (fun j => f (i + a * j))) := by
  have h1 : sumN (a * b) f = sumN b (fun j => sumN a (fun i => f (i + a * j))) := by
    induction b with
    | zero => simp [sumN]
    | succ k ih =>
      rw [Nat.mul_succ, sumN_split, ih, sumN]
      congr 1
      refine sumN_congr (fun i _ => ?_)
      rw [Nat.add_comm]
  rw [h1, sumN_swap]

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp [sumNat, ih]; omega

theorem sumNat_const (n c : Nat) :
    sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp [sumNat, ih, Nat.succ_mul]

theorem sumNat_mul_left (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp [sumNat, ih, Nat.mul_add]

theorem sumNat_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp [sumNat, ih, Nat.add_mul]

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumNat_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumNat_split (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumNat]
  | succ k ih => rw [Nat.add_succ, sumNat, ih, sumNat]; omega

theorem sumNat_swap (n m : Nat) (f : Nat → Nat → Nat) :
    sumNat n (fun i => sumNat m (fun j => f i j)) = sumNat m (fun j => sumNat n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumNat]; rw [sumNat_const]; omega
  | succ k ih => simp only [sumNat]; rw [ih, ← sumNat_add]

theorem sumNat_single (n a : Nat) (ha : a < n) (v : Nat) :
    sumNat n (fun i => if i = a then v else 0) = v := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumNat]
    by_cases hka : k = a
    · subst hka
      have hz : sumNat k (fun i => if i = k then v else 0) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun i hi => by simp [Nat.ne_of_lt hi]), sumNat_const]; omega
      simp [hz]
    · simp [hka, ih (by omega)]

theorem sumNat_mul_split (a b : Nat) (f : Nat → Nat) :
    sumNat (a * b) f = sumNat a (fun i => sumNat b (fun j => f (i + a * j))) := by
  have h1 : sumNat (a * b) f = sumNat b (fun j => sumNat a (fun i => f (i + a * j))) := by
    induction b with
    | zero => simp [sumNat]
    | succ k ih =>
      rw [Nat.mul_succ, sumNat_split, ih, sumNat]
      congr 1
      refine sumNat_congr (fun i _ => ?_)
      rw [Nat.add_comm]
  rw [h1, sumNat_swap]

theorem sumNat_cast (n : Nat) (f : Nat → Nat) :
    (sumNat n f : Int) = sumN n (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, sumN, Int.natCast_add, ih]

/-- Group order `v = ∏ m_i` of `Z_{m_0} × ... × Z_{m_{r-1}}`. -/
def grpOrder : List Nat → Nat
  | [] => 1
  | m :: ms => m * grpOrder ms

/-- Exact mixed-radix addition in `Z_{m_0} × ... × Z_{m_{r-1}}` (matching `sds_verify_any.om`). -/
def grpAdd : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | m :: ms, a, b => ((a % m + b % m) % m) + m * grpAdd ms (a / m) (b / m)

/-- Exact mixed-radix negation in `Z_{m_0} × ... × Z_{m_{r-1}}`. -/
def grpNeg : List Nat → Nat → Nat
  | [], _ => 0
  | m :: ms, a => ((m - a % m) % m) + m * grpNeg ms (a / m)

theorem grpOrder_pos (mods : List Nat) (hpos : ∀ m ∈ mods, 0 < m) : 0 < grpOrder mods := by
  induction mods with
  | nil => simp [grpOrder]
  | cons m ms ih =>
    simp only [grpOrder]
    have hm : 0 < m := hpos m (List.mem_cons_self ..)
    have hms : 0 < grpOrder ms := ih (fun x hx => hpos x (List.mem_cons_of_mem m hx))
    exact Nat.mul_pos hm hms

theorem grpAdd_lt (mods : List Nat) (hpos : ∀ m ∈ mods, 0 < m) (a b : Nat) :
    grpAdd mods a b < grpOrder mods := by
  induction mods generalizing a b with
  | nil => simp [grpAdd, grpOrder]
  | cons m ms ih =>
    simp only [grpAdd, grpOrder]
    have hm : 0 < m := hpos m (List.mem_cons_self ..)
    have h1 : (a % m + b % m) % m < m := Nat.mod_lt _ hm
    have h2 : grpAdd ms (a / m) (b / m) < grpOrder ms :=
      ih (fun x hx => hpos x (List.mem_cons_of_mem m hx)) (a / m) (b / m)
    have h3 : m * (grpAdd ms (a / m) (b / m) + 1) ≤ m * grpOrder ms :=
      Nat.mul_le_mul_left m h2
    rw [Nat.mul_add, Nat.mul_one] at h3
    omega

theorem grpNeg_lt (mods : List Nat) (hpos : ∀ m ∈ mods, 0 < m) (a : Nat) :
    grpNeg mods a < grpOrder mods := by
  induction mods generalizing a with
  | nil => simp [grpNeg, grpOrder]
  | cons m ms ih =>
    simp only [grpNeg, grpOrder]
    have hm : 0 < m := hpos m (List.mem_cons_self ..)
    have h1 : (m - a % m) % m < m := Nat.mod_lt _ hm
    have h2 : grpNeg ms (a / m) < grpOrder ms :=
      ih (fun x hx => hpos x (List.mem_cons_of_mem m hx)) (a / m)
    have h3 : m * (grpNeg ms (a / m) + 1) ≤ m * grpOrder ms := Nat.mul_le_mul_left m h2
    rw [Nat.mul_add, Nat.mul_one] at h3
    omega

theorem grpAdd_comm (mods : List Nat) (a b : Nat) : grpAdd mods a b = grpAdd mods b a := by
  induction mods generalizing a b with
  | nil => rfl
  | cons m ms ih =>
    simp only [grpAdd, Nat.add_comm (a % m) (b % m), ih (a / m) (b / m)]

theorem grpNeg_grpAdd (mods : List Nat) (hpos : ∀ m ∈ mods, 0 < m) (a b : Nat) :
    grpNeg mods (grpAdd mods a b) = grpAdd mods (grpNeg mods a) (grpNeg mods b) := by
  induction mods generalizing a b with
  | nil => rfl
  | cons m ms ih =>
    simp only [grpNeg, grpAdd]
    have hm : 0 < m := hpos m (List.mem_cons_self ..)
    have hlo : (a % m + b % m) % m < m := Nat.mod_lt _ hm
    have hmod_add : ((a % m + b % m) % m + m * grpAdd ms (a / m) (b / m)) % m = (a % m + b % m) % m := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
    have hdiv_add : ((a % m + b % m) % m + m * grpAdd ms (a / m) (b / m)) / m = grpAdd ms (a / m) (b / m) := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hlo, Nat.zero_add]
    have hloA : (m - a % m) % m < m := Nat.mod_lt _ hm
    have hloB : (m - b % m) % m < m := Nat.mod_lt _ hm
    have hmodA : ((m - a % m) % m + m * grpNeg ms (a / m)) % m = (m - a % m) % m := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hloA]
    have hdivA : ((m - a % m) % m + m * grpNeg ms (a / m)) / m = grpNeg ms (a / m) := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hloA, Nat.zero_add]
    have hmodB : ((m - b % m) % m + m * grpNeg ms (b / m)) % m = (m - b % m) % m := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hloB]
    have hdivB : ((m - b % m) % m + m * grpNeg ms (b / m)) / m = grpNeg ms (b / m) := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hloB, Nat.zero_add]
    rw [hmod_add, hdiv_add, hmodA, hdivA, hmodB, hdivB,
        ih (fun x hx => hpos x (List.mem_cons_of_mem m hx)) (a / m) (b / m)]
    congr 1
    have ha : a % m < m := Nat.mod_lt a hm
    have hb : b % m < m := Nat.mod_lt b hm
    have hcoord : (m - (a % m + b % m) % m) % m = ((m - a % m) % m + (m - b % m) % m) % m := by
      by_cases ha0 : a % m = 0
      · by_cases hb0 : b % m = 0
        · simp [ha0, hb0]
        · simp [ha0, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show m - b % m < m by omega)]
      · by_cases hb0 : b % m = 0
        · simp [hb0, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show m - a % m < m by omega)]
        · have h1 : (m - a % m) % m = m - a % m := Nat.mod_eq_of_lt (by omega)
          have h2 : (m - b % m) % m = m - b % m := Nat.mod_eq_of_lt (by omega)
          rw [h1, h2]
          by_cases hsum : a % m + b % m < m
          · rw [Nat.mod_eq_of_lt hsum]
            have h3 : (m - a % m) + (m - b % m) = (m - (a % m + b % m)) + m := by omega
            rw [h3, Nat.add_mod_right]
          · have hsub : (a % m + b % m) % m = a % m + b % m - m := by
              have heq : a % m + b % m = (a % m + b % m - m) + m := by omega
              calc (a % m + b % m) % m = ((a % m + b % m - m) + m) % m := congrArg (· % m) heq
                _ = (a % m + b % m - m) % m := Nat.add_mod_right _ m
                _ = a % m + b % m - m := Nat.mod_eq_of_lt (by omega)
            rw [hsub]
            have h3 : m - (a % m + b % m - m) = (m - a % m) + (m - b % m) := by omega
            rw [h3]
    exact hcoord

theorem grpNeg_invol (mods : List Nat) (hpos : ∀ m ∈ mods, 0 < m) (a : Nat) (ha : a < grpOrder mods) :
    grpNeg mods (grpNeg mods a) = a := by
  induction mods generalizing a with
  | nil => simp [grpOrder] at ha; simp [grpNeg]; omega
  | cons m ms ih =>
    simp only [grpNeg, grpOrder] at ha ⊢
    have hm : 0 < m := hpos m (List.mem_cons_self ..)
    have hlo : (m - a % m) % m < m := Nat.mod_lt _ hm
    have hmod : ((m - a % m) % m + m * grpNeg ms (a / m)) % m = (m - a % m) % m := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
    have hdiv : ((m - a % m) % m + m * grpNeg ms (a / m)) / m = grpNeg ms (a / m) := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hlo, Nat.zero_add]
    have hdiv_lt : a / m < grpOrder ms := by
      have := Nat.div_lt_of_lt_mul ha; exact this
    rw [hmod, hdiv, ih (fun x hx => hpos x (List.mem_cons_of_mem m hx)) (a / m) hdiv_lt]
    have hneg2 : (m - (m - a % m) % m) % m = a % m := by
      have ham : a % m < m := Nat.mod_lt a hm
      by_cases h0 : a % m = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (show m - a % m < m by omega)]
        have : m - (m - a % m) = a % m := by omega
        rw [this, Nat.mod_eq_of_lt ham]
    rw [hneg2]
    exact Nat.mod_add_div a m

theorem grpAdd_neg_cancel (mods : List Nat) (hpos : ∀ m ∈ mods, 0 < m) (a b : Nat) (ha : a < grpOrder mods) :
    grpAdd mods (grpAdd mods a b) (grpNeg mods b) = a := by
  induction mods generalizing a b with
  | nil => simp [grpOrder] at ha; simp [grpAdd]; omega
  | cons m ms ih =>
    simp only [grpAdd, grpNeg, grpOrder] at ha ⊢
    have hm : 0 < m := hpos m (List.mem_cons_self ..)
    have hlo1 : (a % m + b % m) % m < m := Nat.mod_lt _ hm
    have hlo2 : (m - b % m) % m < m := Nat.mod_lt _ hm
    have hm1 : ((a % m + b % m) % m + m * grpAdd ms (a / m) (b / m)) % m = (a % m + b % m) % m := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo1]
    have hd1 : ((a % m + b % m) % m + m * grpAdd ms (a / m) (b / m)) / m = grpAdd ms (a / m) (b / m) := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hlo1, Nat.zero_add]
    have hm2 : ((m - b % m) % m + m * grpNeg ms (b / m)) % m = (m - b % m) % m := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo2]
    have hd2 : ((m - b % m) % m + m * grpNeg ms (b / m)) / m = grpNeg ms (b / m) := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hlo2, Nat.zero_add]
    have hdiv_lt : a / m < grpOrder ms := Nat.div_lt_of_lt_mul ha
    rw [hm1, hd1, hm2, hd2, ih (fun x hx => hpos x (List.mem_cons_of_mem m hx)) (a / m) (b / m) hdiv_lt]
    have hcoord : ((a % m + b % m) % m + (m - b % m) % m) % m = a % m := by
      have ham : a % m < m := Nat.mod_lt a hm
      have hbm : b % m < m := Nat.mod_lt b hm
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have : a % m + b % m + (m - b % m) = a % m + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ham]
    rw [hcoord]
    exact Nat.mod_add_div a m

theorem sumN_mod_shift (m t : Nat) (hm : 0 < m) (f : Nat → Int) :
    sumN m (fun a => f ((a + t) % m)) = sumN m f := by
  let r := t % m
  have hr : r < m := Nat.mod_lt t hm
  have hm_eq : m = (m - r) + r := by omega
  have h1 : sumN m (fun a => f ((a + t) % m)) =
      sumN (m - r) (fun a => f (r + a)) + sumN r f := by
    have hsp : sumN m (fun a => f ((a + t) % m)) = sumN ((m - r) + r) (fun a => f ((a + t) % m)) :=
      congrArg (fun n => sumN n _) hm_eq
    rw [hsp, sumN_split]
    congr 1
    · refine sumN_congr (fun a ha => ?_)
      have hmod : (a + t) % m = r + a := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : a < m)]
        change (a + r) % m = r + a
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmod]
    · refine sumN_congr (fun j hj => ?_)
      have hmod : ((m - r) + j + t) % m = j := by
        rw [Nat.add_mod]
        have hstep : ((m - r) + j) % m + t % m = j + m := by
          have : (m - r) + j < m := by omega
          rw [Nat.mod_eq_of_lt this]; change m - r + j + r = j + m; omega
        rw [hstep, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
  have h2 : sumN m f = sumN r f + sumN (m - r) (fun a => f (r + a)) := by
    have hm_eq2 : m = r + (m - r) := by omega
    have hsp : sumN m f = sumN (r + (m - r)) f := congrArg (fun n => sumN n f) hm_eq2
    rw [hsp]
    exact sumN_split r (m - r) f
  omega

theorem sumN_grpAdd_perm (mods : List Nat) (hpos : ∀ m ∈ mods, 0 < m) (t : Nat) (f : Nat → Int) :
    sumN (grpOrder mods) (fun g => f (grpAdd mods g t)) = sumN (grpOrder mods) f := by
  induction mods generalizing t f with
  | nil => simp [grpOrder, grpAdd, sumN]
  | cons m ms ih =>
    have hm : 0 < m := hpos m (List.mem_cons_self ..)
    have hms : ∀ x ∈ ms, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem m hx)
    simp only [grpOrder]
    rw [sumN_mul_split, sumN_mul_split]
    have hrew : sumN m (fun a0 => sumN (grpOrder ms) (fun a' => f (grpAdd (m :: ms) (a0 + m * a') t))) =
        sumN m (fun a0 => sumN (grpOrder ms) (fun a' => f ((a0 + t % m) % m + m * grpAdd ms a' (t / m)))) := by
      refine sumN_congr (fun a0 ha0 => sumN_congr (fun a' _ => ?_))
      simp only [grpAdd]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0,
          Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ha0, Nat.zero_add]
    rw [hrew]
    have hinner : sumN m (fun a0 => sumN (grpOrder ms) (fun a' => f ((a0 + t % m) % m + m * grpAdd ms a' (t / m)))) =
        sumN m (fun a0 => sumN (grpOrder ms) (fun a' => f ((a0 + t % m) % m + m * a'))) := by
      refine sumN_congr (fun a0 _ => ?_)
      exact ih hms (t / m) (fun a' => f ((a0 + t % m) % m + m * a'))
    rw [hinner]
    exact sumN_mod_shift m (t % m) hm (fun a0 => sumN (grpOrder ms) (fun a' => f (a0 + m * a')))

/-- Exact definition of a Signed Difference Set on `Z_{m_0} × ... × Z_{m_{r-1}}`. -/
structure IsSDS_Abelian (mods : List Nat) (k : Nat) (lam : Int) (x : Nat → Int) : Prop where
  vals : ∀ g, g < grpOrder mods → x g = -1 ∨ x g = 0 ∨ x g = 1
  weight : sumN (grpOrder mods) (fun g => x g * x g) = (k : Int)
  autocorr : ∀ d, 0 < d → d < grpOrder mods →
    sumN (grpOrder mods) (fun g => x g * x (grpAdd mods g d)) = lam

/-! ## Section 2: Binary-Split Kronecker Convolution Checker & Zero-Sorry Soundness Proof -/

def natPowAux (base : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, e, acc =>
    if e == 0 then acc
    else natPowAux (base * base) fuel (e / 2) (if e % 2 == 1 then acc * base else acc)

def natPow (base e : Nat) : Nat := natPowAux base 20 e 1

theorem natPowAux_eq (base fuel e acc : Nat) (he : e < 2 ^ fuel) :
    natPowAux base fuel e acc = acc * base ^ e := by
  induction fuel generalizing base e acc with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0; simp [natPowAux]
  | succ k ih =>
    unfold natPowAux
    by_cases he0 : e = 0
    · subst he0; simp
    · have hne : (e == 0) = false := beq_false_of_ne he0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ k := by rw [Nat.pow_succ] at he; omega
      rw [ih (base * base) (e / 2) _ hhalf]
      have hsq : (base * base) ^ (e / 2) = base ^ (2 * (e / 2)) := by
        rw [← Nat.pow_two, ← Nat.pow_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · have hodd' : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hodd', ↓reduceIte]
        have heq : 2 * (e / 2) + 1 = e := by omega
        rw [Nat.mul_assoc, Nat.mul_comm base, ← Nat.pow_succ, Nat.succ_eq_add_one, heq]
      · have hev : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hev, Bool.false_eq_true, ↓reduceIte]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]

theorem natPow_eq (base e : Nat) (he : e < 2 ^ 20) : natPow base e = base ^ e := by
  unfold natPow; rw [natPowAux_eq base 20 e 1 he, Nat.one_mul]

def log2Ceil (m : Nat) : Nat :=
  if m ≤ 1 then 0 else if m ≤ 2 then 1 else if m ≤ 4 then 2 else if m ≤ 8 then 3
  else if m ≤ 16 then 4 else if m ≤ 32 then 5 else if m ≤ 64 then 6
  else if m ≤ 128 then 7 else if m ≤ 256 then 8 else 9

theorem log2Ceil_le_pow (m : Nat) (hm : m ≤ 512) : m ≤ 2 ^ log2Ceil m := by
  unfold log2Ceil
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem log2Ceil_le_9 (m : Nat) : log2Ceil m ≤ 9 := by
  unfold log2Ceil
  repeat (first | omega | split)

def span : List Nat → Nat
  | [] => 1
  | m :: ms => (2 * m - 1) * span ms

theorem span_pos (mods : List Nat) (hpos : ∀ m ∈ mods, 0 < m) : 0 < span mods := by
  induction mods with
  | nil => simp [span]
  | cons m ms ih =>
    simp only [span]
    have hm : 0 < m := hpos m (List.mem_cons_self ..)
    have hms : 0 < span ms := ih (fun x hx => hpos x (List.mem_cons_of_mem m hx))
    exact Nat.mul_pos (by omega) hms

theorem span_tail_le (m : Nat) (ms : List Nat) (hm : 0 < m) : span ms ≤ span (m :: ms) := by
  simp only [span]
  have h1 : 1 * span ms ≤ (2 * m - 1) * span ms := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Mathematical base-`R` polynomial sum `∑_{i < n} f(i) * R^i`. -/
def polyNat (R n : Nat) (f : Nat → Nat) : Nat :=
  sumNat n (fun i => f i * R ^ i)

theorem polyNat_congr {R n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    polyNat R n f = polyNat R n g :=
  sumNat_congr (fun i hi => by rw [h i hi])

theorem polyNat_add (R n : Nat) (f g : Nat → Nat) :
    polyNat R n (fun i => f i + g i) = polyNat R n f + polyNat R n g := by
  unfold polyNat
  rw [← sumNat_add]
  exact sumNat_congr (fun i _ => Nat.add_mul (f i) (g i) (R ^ i))

theorem polyNat_lt (R n : Nat) (_hR : 0 < R) (f : Nat → Nat) (hf : ∀ i, i < n → f i < R) :
    polyNat R n f < R ^ n := by
  induction n with
  | zero => simp [polyNat, sumNat]
  | succ k ih =>
    simp only [polyNat, sumNat]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    unfold polyNat at h1
    have h2 : f k + 1 ≤ R := hf k (Nat.lt_succ_self k)
    have h3 : (f k + 1) * R ^ k ≤ R * R ^ k := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm R, ← Nat.pow_succ, Nat.succ_eq_add_one] at h3
    omega

theorem polyNat_split (R a b : Nat) (f : Nat → Nat) :
    polyNat R (a + b) f = polyNat R a f + polyNat R b (fun i => f (a + i)) * R ^ a := by
  unfold polyNat
  rw [sumNat_split, ← sumNat_mul_right]
  congr 1
  refine sumNat_congr (fun i _ => ?_)
  rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (R ^ i) (R ^ a)]

theorem polyNat_div_mod (R a b : Nat) (hR : 0 < R) (f : Nat → Nat)
    (hf : ∀ i, i < a + b → f i < R) :
    polyNat R (a + b) f % R ^ a = polyNat R a f ∧
    polyNat R (a + b) f / R ^ a = polyNat R b (fun i => f (a + i)) := by
  have hsp := polyNat_split R a b f
  have hlt : polyNat R a f < R ^ a := polyNat_lt R a hR f (fun i hi => hf i (by omega))
  have hpow_pos : 0 < R ^ a := Nat.pow_pos hR
  constructor
  · rw [hsp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rw [hsp, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem polyNat_mul (R m : Nat) (hm : 0 < m) (f h : Nat → Nat) :
    polyNat R m f * polyNat R m h =
      polyNat R (2 * m - 1) (fun s =>
        sumNat m (fun a => if a ≤ s ∧ s - a < m then f a * h (s - a) else 0)) := by
  unfold polyNat
  have h1 : sumNat m (fun a => f a * R ^ a) * sumNat m (fun b => h b * R ^ b) =
      sumNat m (fun a => sumNat m (fun b => f a * h b * R ^ (a + b))) := by
    rw [← sumNat_mul_right]
    refine sumNat_congr (fun a _ => ?_)
    rw [← sumNat_mul_left]
    refine sumNat_congr (fun b _ => ?_)
    rw [Nat.pow_add, Nat.mul_assoc (f a), ← Nat.mul_assoc (R ^ a), Nat.mul_comm (R ^ a) (h b),
        Nat.mul_assoc (h b), ← Nat.mul_assoc (f a)]
  have h2 : sumNat (2 * m - 1) (fun s =>
      sumNat m (fun a => if a ≤ s ∧ s - a < m then f a * h (s - a) else 0) * R ^ s) =
      sumNat m (fun a => sumNat (2 * m - 1) (fun s =>
        if a ≤ s ∧ s - a < m then f a * h (s - a) * R ^ s else 0)) := by
    have ha : sumNat (2 * m - 1) (fun s =>
        sumNat m (fun a => if a ≤ s ∧ s - a < m then f a * h (s - a) else 0) * R ^ s) =
        sumNat (2 * m - 1) (fun s =>
          sumNat m (fun a => if a ≤ s ∧ s - a < m then f a * h (s - a) * R ^ s else 0)) := by
      refine sumNat_congr (fun s _ => ?_)
      rw [← sumNat_mul_right]
      exact sumNat_congr (fun a _ => by split <;> simp)
    rw [ha, sumNat_swap]
  rw [h1, h2]
  refine sumNat_congr (fun a ha => ?_)
  have hsplit : 2 * m - 1 = a + (m + (m - 1 - a)) := by omega
  rw [hsplit, sumNat_split, sumNat_split]
  have hz1 : sumNat a (fun s => if a ≤ s ∧ s - a < m then f a * h (s - a) * R ^ s else 0) = 0 := by
    rw [sumNat_congr (g := fun _ => 0) (fun s hs => by
      have hne : ¬ (a ≤ s ∧ s - a < m) := by omega
      simp [hne]), sumNat_const]; omega
  have hz2 : sumNat (m - 1 - a) (fun j =>
      if a ≤ a + (m + j) ∧ a + (m + j) - a < m then f a * h (a + (m + j) - a) * R ^ (a + (m + j)) else 0) = 0 := by
    rw [sumNat_congr (g := fun _ => 0) (fun j _ => by
      have hne : ¬ (m + j < m) := by omega
      simp [hne]), sumNat_const]; omega
  rw [hz1, hz2, Nat.zero_add, Nat.add_zero]
  refine sumNat_congr (fun b hb => ?_)
  split
  · rw [Nat.add_sub_cancel_left]
  · omega

theorem polyNat_fold (R m : Nat) (hR : 0 < R) (hm : 0 < m) (c : Nat → Nat)
    (hc : ∀ s, s < 2 * m - 1 → c s < R) :
    (polyNat R (2 * m - 1) c % R ^ m) + (polyNat R (2 * m - 1) c / R ^ m) =
      polyNat R m (fun d => c d + if d < m - 1 then c (m + d) else 0) := by
  have heq : 2 * m - 1 = m + (m - 1) := by omega
  have hdm := polyNat_div_mod R m (m - 1) hR c (fun i hi => hc i (by omega))
  rw [heq, hdm.1, hdm.2]
  have hhi : polyNat R (m - 1) (fun i => c (m + i)) =
      polyNat R m (fun d => if d < m - 1 then c (m + d) else 0) := by
    have hm1 : m = (m - 1) + 1 := by omega
    have hsp := polyNat_split R (m - 1) 1 (fun d => if d < m - 1 then c (m + d) else 0)
    rw [← hm1] at hsp
    rw [hsp]
    have hlast : polyNat R 1 (fun i => if m - 1 + i < m - 1 then c (m + (m - 1 + i)) else 0) = 0 := by
      simp [polyNat, sumNat]
    rw [hlast, Nat.zero_mul, Nat.add_zero]
    exact polyNat_congr (fun d hd => by simp [hd])
  rw [hhi, ← polyNat_add]

/-! ### Binary-Tree Builders & Checkers -/

def buildBin (step : Nat → Nat) (Bms : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, hi => if lo < hi then step lo else 0
  | k + 1, lo, hi =>
    let half := 2 ^ k
    let mid := lo + half
    if hi ≤ mid then buildBin step Bms k lo hi
    else buildBin step Bms k lo mid + buildBin step Bms k mid hi * natPow Bms half

theorem buildBin_eq_polyNat (step : Nat → Nat) (Bms k lo hi : Nat)
    (hk : k ≤ 9) (hle : lo ≤ hi) (hhi : hi ≤ lo + 2 ^ k) :
    buildBin step Bms k lo hi = polyNat Bms (hi - lo) (fun i => step (lo + i)) := by
  induction k generalizing lo hi with
  | zero =>
    unfold buildBin
    by_cases hlt : lo < hi
    · have hd : hi - lo = 1 := by omega
      simp [hlt, hd, polyNat, sumNat]
    · have hd : hi - lo = 0 := by omega
      simp [hlt, hd, polyNat, sumNat]
  | succ k ih =>
    unfold buildBin
    by_cases hmid : hi ≤ lo + 2 ^ k
    · simp only [hmid, ↓reduceIte]
      exact ih lo hi (by omega) hle hmid
    · simp only [hmid, ↓reduceIte]
      have h1 := ih lo (lo + 2 ^ k) (by omega) (by omega) (by omega)
      have h2 := ih (lo + 2 ^ k) hi (by omega) (by omega) (by rw [Nat.pow_succ] at hhi; omega)
      have hpow_lt : 2 ^ k < 2 ^ 20 := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [h1, h2, natPow_eq Bms (2 ^ k) hpow_lt]
      have hsp : hi - lo = 2 ^ k + (hi - (lo + 2 ^ k)) := by omega
      rw [hsp, polyNat_split, Nat.add_sub_cancel_left]
      congr 1
      congr 1
      exact polyNat_congr (fun i _ => by rw [Nat.add_assoc])

def buildPoly (B : Nat) : List Nat → (Nat → Nat) → Nat
  | [], f => f 0
  | m :: ms, f =>
    let Bms := natPow B (span ms)
    buildBin (fun c => buildPoly B ms (fun g' => f (c + m * g'))) Bms (log2Ceil m) 0 m

theorem buildPoly_cons (B m : Nat) (ms : List Nat) (f : Nat → Nat)
    (hm512 : m ≤ 512) (hsp : span ms < 2 ^ 20) :
    buildPoly B (m :: ms) f =
      polyNat (B ^ span ms) m (fun c => buildPoly B ms (fun g' => f (c + m * g'))) := by
  change buildBin (fun c => buildPoly B ms (fun g' => f (c + m * g')))
    (natPow B (span ms)) (log2Ceil m) 0 m = _
  rw [natPow_eq B (span ms) hsp,
      buildBin_eq_polyNat _ (B ^ span ms) (log2Ceil m) 0 m (log2Ceil_le_9 m) (Nat.zero_le m)
        (by rw [Nat.zero_add]; exact log2Ceil_le_pow m hm512)]
  simp only [Nat.sub_zero, Nat.zero_add]

def foldBin (chk : Nat → Nat → Bool) (Bms : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, lo, hi, cur => if lo < hi then chk lo (cur % Bms) else true
  | k + 1, lo, hi, cur =>
    let half := 2 ^ k
    let mid := lo + half
    if hi ≤ mid then foldBin chk Bms k lo hi cur
    else
      let Bhalf := natPow Bms half
      foldBin chk Bms k lo mid (cur % Bhalf) && foldBin chk Bms k mid hi (cur / Bhalf)

theorem foldBin_sound (chk : Nat → Nat → Bool) (Bms k lo hi : Nat) (f : Nat → Nat)
    (hB : 0 < Bms) (hk : k ≤ 9) (hle : lo ≤ hi) (hhi : hi ≤ lo + 2 ^ k)
    (hf : ∀ i, lo ≤ i → i < hi → f i < Bms)
    (hchk : foldBin chk Bms k lo hi (polyNat Bms (hi - lo) (fun i => f (lo + i))) = true) :
    ∀ d, lo ≤ d → d < hi → chk d (f d) = true := by
  induction k generalizing lo hi with
  | zero =>
    intro d hlo hd
    unfold foldBin at hchk
    have hlt : lo < hi := by omega
    have hdeq : d = lo := by omega
    have hdiff : hi - lo = 1 := by omega
    subst hdeq
    simp only [hlt, hdiff, ↓reduceIte, polyNat, sumNat, Nat.zero_add, Nat.add_zero, Nat.pow_zero, Nat.mul_one] at hchk
    rw [Nat.mod_eq_of_lt (hf d (Nat.le_refl d) hd)] at hchk
    exact hchk
  | succ k ih =>
    unfold foldBin at hchk
    by_cases hmid : hi ≤ lo + 2 ^ k
    · simp only [hmid, ↓reduceIte] at hchk
      exact ih lo hi (by omega) hle hmid hf hchk
    · simp only [hmid, ↓reduceIte, Bool.and_eq_true] at hchk
      have hpow_lt : 2 ^ k < 2 ^ 20 := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [natPow_eq Bms (2 ^ k) hpow_lt] at hchk
      have hsp : hi - lo = 2 ^ k + (hi - (lo + 2 ^ k)) := by omega
      rw [hsp] at hchk
      have hdm := polyNat_div_mod Bms (2 ^ k) (hi - (lo + 2 ^ k)) hB (fun i => f (lo + i))
        (fun i hi' => hf (lo + i) (by omega) (by omega))
      rw [hdm.1, hdm.2] at hchk
      have hlo_chk : foldBin chk Bms k lo (lo + 2 ^ k)
          (polyNat Bms (lo + 2 ^ k - lo) (fun i => f (lo + i))) = true := by
        rw [Nat.add_sub_cancel_left]; exact hchk.1
      have hhi_chk : foldBin chk Bms k (lo + 2 ^ k) hi
          (polyNat Bms (hi - (lo + 2 ^ k)) (fun i => f (lo + 2 ^ k + i))) = true := by
        have hrew : polyNat Bms (hi - (lo + 2 ^ k)) (fun i => f (lo + (2 ^ k + i))) =
            polyNat Bms (hi - (lo + 2 ^ k)) (fun i => f (lo + 2 ^ k + i)) :=
          polyNat_congr (fun i _ => by rw [Nat.add_assoc])
        rw [← hrew]; exact hchk.2
      intro d hlo hd
      by_cases hdm' : d < lo + 2 ^ k
      · exact ih lo (lo + 2 ^ k) (by omega) (by omega) (by omega)
          (fun i h1 h2 => hf i h1 (by omega)) hlo_chk d hlo hdm'
      · exact ih (lo + 2 ^ k) hi (by omega) (by omega) (by rw [Nat.pow_succ] at hhi; omega)
          (fun i h1 h2 => hf i (by omega) h2) hhi_chk d (by omega) hd

def foldCheck (B : Nat) : List Nat → Nat → Bool → Nat → Nat → Bool
  | [], p, isZero, t0, tNZ => p == (if isZero then t0 else tNZ)
  | m :: ms, p, isZero, t0, tNZ =>
    let Bms := natPow B (span ms)
    let Bm := natPow Bms m
    let q := (p % Bm) + (p / Bm)
    foldBin (fun d blk => foldCheck B ms blk (isZero && (d == 0)) t0 tNZ) Bms (log2Ceil m) 0 m q

/-! ### Main Inductive Soundness of `foldCheck` Over Arbitrary `mods : List Nat` -/

def polyPairSum (B : Nat) (mods : List Nat) : List ((Nat → Nat) × (Nat → Nat)) → Nat
  | [] => 0
  | (f, h) :: ps => buildPoly B mods f * buildPoly B mods h + polyPairSum B mods ps

def convPairSum (mods : List Nat) (pairs : List ((Nat → Nat) × (Nat → Nat))) (d : Nat) : Nat :=
  match pairs with
  | [] => 0
  | (f, h) :: ps =>
    sumNat (grpOrder mods) (fun a => f a * h (grpAdd mods d (grpNeg mods a))) + convPairSum mods ps d

def slicePairsOne (m s : Nat) (f h : Nat → Nat) : Nat → List ((Nat → Nat) × (Nat → Nat))
  | 0 => []
  | a + 1 =>
    let rest := slicePairsOne m s f h a
    if a ≤ s ∧ s - a < m then
      ((fun g' => f (a + m * g')), (fun g' => h ((s - a) + m * g'))) :: rest
    else rest

def slicePairs (m s : Nat) : List ((Nat → Nat) × (Nat → Nat)) → List ((Nat → Nat) × (Nat → Nat))
  | [] => []
  | (f, h) :: ps => slicePairsOne m s f h m ++ slicePairs m s ps

def foldPairsOne (m d0 : Nat) (f h : Nat → Nat) : Nat → List ((Nat → Nat) × (Nat → Nat))
  | 0 => []
  | a + 1 =>
    let b := (d0 + (m - a % m) % m) % m
    ((fun g' => f (a + m * g')), (fun g' => h (b + m * g'))) :: foldPairsOne m d0 f h a

def foldPairs (m d0 : Nat) : List ((Nat → Nat) × (Nat → Nat)) → List ((Nat → Nat) × (Nat → Nat))
  | [] => []
  | (f, h) :: ps => foldPairsOne m d0 f h m ++ foldPairs m d0 ps

theorem polyPairSum_append (B : Nat) (mods : List Nat) (p1 p2 : List ((Nat → Nat) × (Nat → Nat))) :
    polyPairSum B mods (p1 ++ p2) = polyPairSum B mods p1 + polyPairSum B mods p2 := by
  induction p1 with
  | nil => simp [polyPairSum]
  | cons x xs ih => cases x; simp [polyPairSum, ih]; omega

theorem convPairSum_append (mods : List Nat) (p1 p2 : List ((Nat → Nat) × (Nat → Nat))) (d : Nat) :
    convPairSum mods (p1 ++ p2) d = convPairSum mods p1 d + convPairSum mods p2 d := by
  induction p1 with
  | nil => simp [convPairSum]
  | cons x xs ih => cases x; simp [convPairSum, ih]; omega

theorem polyPairSum_sliceOne (B m s : Nat) (ms : List Nat) (f h : Nat → Nat) (n : Nat) :
    polyPairSum B ms (slicePairsOne m s f h n) =
      sumNat n (fun a => if a ≤ s ∧ s - a < m then
        buildPoly B ms (fun g' => f (a + m * g')) * buildPoly B ms (fun g' => h ((s - a) + m * g')) else 0) := by
  induction n with
  | zero => simp [slicePairsOne, polyPairSum, sumNat]
  | succ k ih =>
    simp only [slicePairsOne, sumNat]
    split
    · simp only [polyPairSum, ih]; omega
    · rw [ih, Nat.add_zero]

theorem convPairSum_sliceOne (m s : Nat) (ms : List Nat) (f h : Nat → Nat) (d' n : Nat) :
    convPairSum ms (slicePairsOne m s f h n) d' =
      sumNat n (fun a => if a ≤ s ∧ s - a < m then
        sumNat (grpOrder ms) (fun a' =>
          f (a + m * a') * h ((s - a) + m * grpAdd ms d' (grpNeg ms a'))) else 0) := by
  induction n with
  | zero => simp [slicePairsOne, convPairSum, sumNat]
  | succ k ih =>
    simp only [slicePairsOne, sumNat]
    split
    · simp only [convPairSum, ih]; omega
    · rw [ih, Nat.add_zero]

theorem polyPairSum_foldOne (B m d0 : Nat) (ms : List Nat) (f h : Nat → Nat) (n : Nat) :
    polyPairSum B ms (foldPairsOne m d0 f h n) =
      sumNat n (fun a =>
        buildPoly B ms (fun g' => f (a + m * g')) *
        buildPoly B ms (fun g' => h ((d0 + (m - a % m) % m) % m + m * g'))) := by
  induction n with
  | zero => simp [foldPairsOne, polyPairSum, sumNat]
  | succ k ih =>
    simp only [foldPairsOne, polyPairSum, sumNat, ih]; omega

theorem convPairSum_foldOne (m d0 : Nat) (ms : List Nat) (f h : Nat → Nat) (d' n : Nat) :
    convPairSum ms (foldPairsOne m d0 f h n) d' =
      sumNat n (fun a =>
        sumNat (grpOrder ms) (fun a' =>
          f (a + m * a') * h ((d0 + (m - a % m) % m) % m + m * grpAdd ms d' (grpNeg ms a')))) := by
  induction n with
  | zero => simp [foldPairsOne, convPairSum, sumNat]
  | succ k ih =>
    simp only [foldPairsOne, convPairSum, sumNat, ih]; omega

theorem sub_eq_mod_add_neg (m s a : Nat) (_hm : 0 < m) (ha : a < m) (h1 : a ≤ s) (h2 : s - a < m) :
    s - a = (s % m + (m - a % m) % m) % m := by
  rw [Nat.mod_eq_of_lt ha]
  by_cases ha0 : a = 0
  · subst ha0
    simp only [Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [Nat.mod_eq_of_lt (show m - a < m by omega)]
    by_cases hsm : s < m
    · rw [Nat.mod_eq_of_lt hsm]
      have : s + (m - a) = (s - a) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    · have hsmod : s % m = s - m := by
        have heq : s = (s - m) + m := by omega
        calc s % m = ((s - m) + m) % m := congrArg (· % m) heq
          _ = (s - m) % m := Nat.add_mod_right _ m
          _ = s - m := Nat.mod_eq_of_lt (by omega)
      rw [hsmod]
      have : s - m + (m - a) = s - a := by omega
      rw [this, Nat.mod_eq_of_lt h2]

theorem convPairSum_fold_eq (m d0 : Nat) (ms : List Nat)
    (hm : 0 < m) (hd0 : d0 < m) (pairs : List ((Nat → Nat) × (Nat → Nat))) (d' : Nat) :
    convPairSum ms (foldPairs m d0 pairs) d' = convPairSum (m :: ms) pairs (d0 + m * d') := by
  induction pairs with
  | nil => simp [foldPairs, convPairSum]
  | cons p ps ih =>
    cases p with
    | mk f h =>
      simp only [foldPairs, convPairSum_append, convPairSum, ih, convPairSum_foldOne]
      congr 1
      simp only [grpOrder]
      rw [sumNat_mul_split]
      refine sumNat_congr (fun a ha => sumNat_congr (fun a' _ => ?_))
      have hgrp : grpAdd (m :: ms) (d0 + m * d') (grpNeg (m :: ms) (a + m * a')) =
          (d0 + (m - a % m) % m) % m + m * grpAdd ms d' (grpNeg ms a') := by
        simp only [grpAdd, grpNeg]
        have hm_d : (d0 + m * d') % m = d0 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
        have hd_d : (d0 + m * d') / m = d' := by rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hd0, Nat.zero_add]
        have hm_a : (a + m * a') % m = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        have hd_a : (a + m * a') / m = a' := by rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ha, Nat.zero_add]
        rw [hm_d, hd_d, hm_a, hd_a]
        have hlo : (m - a) % m < m := Nat.mod_lt _ hm
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo,
            Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.mod_eq_of_lt ha]
      rw [hgrp]

theorem convPairSum_slice_le (m s : Nat) (ms : List Nat)
    (hm : 0 < m) (pairs : List ((Nat → Nat) × (Nat → Nat))) (d' : Nat) :
    convPairSum ms (slicePairs m s pairs) d' ≤ convPairSum (m :: ms) pairs (s % m + m * d') := by
  rw [← convPairSum_fold_eq m (s % m) ms hm (Nat.mod_lt s hm) pairs d']
  induction pairs with
  | nil => simp [slicePairs, foldPairs, convPairSum]
  | cons p ps ih =>
    cases p with
    | mk f h =>
      simp only [slicePairs, foldPairs, convPairSum_append, convPairSum_sliceOne, convPairSum_foldOne]
      have h1 : sumNat m (fun a => if a ≤ s ∧ s - a < m then
            sumNat (grpOrder ms) (fun a' => f (a + m * a') * h ((s - a) + m * grpAdd ms d' (grpNeg ms a'))) else 0) ≤
          sumNat m (fun a =>
            sumNat (grpOrder ms) (fun a' =>
              f (a + m * a') * h ((s % m + (m - a % m) % m) % m + m * grpAdd ms d' (grpNeg ms a')))) := by
        refine sumNat_le (fun a ha => ?_)
        by_cases hc : a ≤ s ∧ s - a < m
        · simp only [eq_true hc, ↓reduceIte]
          rw [sub_eq_mod_add_neg m s a hm ha hc.1 hc.2]
          exact Nat.le_refl _
        · simp [hc]
      omega

theorem polyPairSum_cons_eq (B m : Nat) (ms : List Nat)
    (hm : 0 < m) (hm512 : m ≤ 512) (hsp : span ms < 2 ^ 20)
    (pairs : List ((Nat → Nat) × (Nat → Nat))) :
    polyPairSum B (m :: ms) pairs =
      polyNat (B ^ span ms) (2 * m - 1) (fun s => polyPairSum B ms (slicePairs m s pairs)) := by
  induction pairs with
  | nil =>
    simp only [polyPairSum, slicePairs, polyNat]
    rw [sumNat_congr (g := fun _ => 0) (fun _ _ => by simp), sumNat_const]; omega
  | cons p ps ih =>
    cases p with
    | mk f h =>
      simp only [polyPairSum, slicePairs]
      rw [buildPoly_cons B m ms f hm512 hsp, buildPoly_cons B m ms h hm512 hsp,
          polyNat_mul (B ^ span ms) m hm, ih, ← polyNat_add]
      refine polyNat_congr (fun s _ => ?_)
      rw [polyPairSum_append, polyPairSum_sliceOne]

theorem slice_fold_poly_sum (B m d0 : Nat) (ms : List Nat)
    (hm : 0 < m) (hd0 : d0 < m) (pairs : List ((Nat → Nat) × (Nat → Nat))) :
    polyPairSum B ms (slicePairs m d0 pairs) +
      (if d0 < m - 1 then polyPairSum B ms (slicePairs m (m + d0) pairs) else 0) =
    polyPairSum B ms (foldPairs m d0 pairs) := by
  induction pairs with
  | nil => simp [slicePairs, foldPairs, polyPairSum]
  | cons p ps ih =>
    cases p with
    | mk f h =>
      simp only [slicePairs, foldPairs, polyPairSum_append, polyPairSum_sliceOne, polyPairSum_foldOne]
      have hpair :
          sumNat m (fun a => if a ≤ d0 ∧ d0 - a < m then
            buildPoly B ms (fun g' => f (a + m * g')) * buildPoly B ms (fun g' => h ((d0 - a) + m * g')) else 0) +
          (if d0 < m - 1 then
            sumNat m (fun a => if a ≤ m + d0 ∧ m + d0 - a < m then
              buildPoly B ms (fun g' => f (a + m * g')) * buildPoly B ms (fun g' => h ((m + d0 - a) + m * g')) else 0)
           else 0) =
          sumNat m (fun a =>
            buildPoly B ms (fun g' => f (a + m * g')) *
            buildPoly B ms (fun g' => h ((d0 + (m - a % m) % m) % m + m * g'))) := by
        have hif : (if d0 < m - 1 then
            sumNat m (fun a => if a ≤ m + d0 ∧ m + d0 - a < m then
              buildPoly B ms (fun g' => f (a + m * g')) * buildPoly B ms (fun g' => h ((m + d0 - a) + m * g')) else 0)
           else 0) =
          sumNat m (fun a => if d0 < m - 1 ∧ a ≤ m + d0 ∧ m + d0 - a < m then
              buildPoly B ms (fun g' => f (a + m * g')) * buildPoly B ms (fun g' => h ((m + d0 - a) + m * g')) else 0) := by
          by_cases hlt : d0 < m - 1
          · simp [hlt]
          · simp only [hlt, false_and, ↓reduceIte]; rw [sumNat_const]; omega
        rw [hif, ← sumNat_add]
        refine sumNat_congr (fun a ha => ?_)
        by_cases had : a ≤ d0
        · have hc1 : a ≤ d0 ∧ d0 - a < m := by omega
          have hc2 : ¬ (d0 < m - 1 ∧ a ≤ m + d0 ∧ m + d0 - a < m) := by omega
          simp only [eq_true hc1, eq_false hc2, ↓reduceIte, Nat.add_zero]
          have hsub := sub_eq_mod_add_neg m d0 a hm ha hc1.1 hc1.2
          rw [Nat.mod_eq_of_lt hd0] at hsub
          rw [hsub]
        · have hc1 : ¬ (a ≤ d0 ∧ d0 - a < m) := by omega
          have hc2 : d0 < m - 1 ∧ a ≤ m + d0 ∧ m + d0 - a < m := by omega
          simp only [eq_false hc1, eq_true hc2, ↓reduceIte, Nat.zero_add]
          have hsub := sub_eq_mod_add_neg m (m + d0) a hm ha hc2.2.1 hc2.2.2
          have hmod : (m + d0) % m = d0 := by
            rw [Nat.add_comm m d0, Nat.add_mod_right, Nat.mod_eq_of_lt hd0]
          rw [hmod] at hsub
          rw [hsub]
      by_cases hlt : d0 < m - 1 <;> (simp only [hlt, ↓reduceIte] at hpair ih ⊢; omega)

/-- Crown Jewel Inductive Soundness Theorem for `foldCheck` on arbitrary `mods : List Nat`. -/
theorem foldCheck_sound_aux (B : Nat) (hB : 0 < B) (mods : List Nat)
    (hpos : ∀ m ∈ mods, 0 < m ∧ m ≤ 512) (hsp : span mods < 2 ^ 20) :
    (∀ pairs, (∀ d, d < grpOrder mods → convPairSum mods pairs d < B) →
      polyPairSum B mods pairs < B ^ span mods) ∧
    (∀ pairs isZero t0 tNZ,
      (∀ d, d < grpOrder mods → convPairSum mods pairs d < B) →
      foldCheck B mods (polyPairSum B mods pairs) isZero t0 tNZ = true →
      ∀ d, d < grpOrder mods → convPairSum mods pairs d = if isZero && (d == 0) then t0 else tNZ) := by
  induction mods with
  | nil =>
    have heq_pc : ∀ pairs, polyPairSum B [] pairs = convPairSum [] pairs 0 := by
      intro pairs
      induction pairs with
      | nil => rfl
      | cons p ps ih =>
        cases p; simp [polyPairSum, convPairSum, buildPoly, grpOrder, grpAdd, sumNat, ih]
    constructor
    · intro pairs hbd
      rw [heq_pc, span, Nat.pow_one]
      exact hbd 0 (by simp [grpOrder])
    · intro pairs isZero t0 tNZ _ hchk d hd
      simp only [grpOrder] at hd
      have hd0 : d = 0 := by omega
      subst hd0
      unfold foldCheck at hchk
      rw [heq_pc] at hchk
      have hbeq := beq_iff_eq.mp hchk
      simp [hbeq]
  | cons m ms ih =>
    have hm : 0 < m := (hpos m (List.mem_cons_self ..)).1
    have hm512 : m ≤ 512 := (hpos m (List.mem_cons_self ..)).2
    have hms_pos : ∀ x ∈ ms, 0 < x ∧ x ≤ 512 := fun x hx => hpos x (List.mem_cons_of_mem m hx)
    have hsp_ms : span ms < 2 ^ 20 := Nat.lt_of_le_of_lt (span_tail_le m ms hm) hsp
    have ⟨ih_lt, ih_chk⟩ := ih hms_pos hsp_ms
    have hRpos : 0 < B ^ span ms := Nat.pow_pos hB
    constructor
    · intro pairs hbd
      rw [polyPairSum_cons_eq B m ms hm hm512 hsp_ms pairs]
      have hlt : polyNat (B ^ span ms) (2 * m - 1) (fun s => polyPairSum B ms (slicePairs m s pairs)) <
          (B ^ span ms) ^ (2 * m - 1) := by
        refine polyNat_lt (B ^ span ms) (2 * m - 1) hRpos _ (fun s _ => ?_)
        refine ih_lt (slicePairs m s pairs) (fun d' hd' => ?_)
        have hle := convPairSum_slice_le m s ms hm pairs d'
        have hlt_ord : s % m + m * d' < grpOrder (m :: ms) := by
          simp only [grpOrder]
          have h1 : s % m < m := Nat.mod_lt s hm
          have h2 : m * (d' + 1) ≤ m * grpOrder ms := Nat.mul_le_mul_left m hd'
          rw [Nat.mul_add, Nat.mul_one] at h2; omega
        exact Nat.lt_of_le_of_lt hle (hbd _ hlt_ord)
      rw [← Nat.pow_mul, Nat.mul_comm (span ms)] at hlt
      exact hlt
    · intro pairs isZero t0 tNZ hbd hchk d hd
      unfold foldCheck at hchk
      dsimp only at hchk
      rw [natPow_eq B (span ms) hsp_ms,
          natPow_eq (B ^ span ms) m (by omega : m < 2 ^ 20),
          polyPairSum_cons_eq B m ms hm hm512 hsp_ms pairs] at hchk
      have hslice_lt : ∀ s, s < 2 * m - 1 → polyPairSum B ms (slicePairs m s pairs) < B ^ span ms := by
        intro s _
        refine ih_lt (slicePairs m s pairs) (fun d' hd' => ?_)
        have hle := convPairSum_slice_le m s ms hm pairs d'
        have hlt_ord : s % m + m * d' < grpOrder (m :: ms) := by
          simp only [grpOrder]
          have h1 : s % m < m := Nat.mod_lt s hm
          have h2 : m * (d' + 1) ≤ m * grpOrder ms := Nat.mul_le_mul_left m hd'
          rw [Nat.mul_add, Nat.mul_one] at h2; omega
        exact Nat.lt_of_le_of_lt hle (hbd _ hlt_ord)
      rw [polyNat_fold (B ^ span ms) m hRpos hm _ hslice_lt] at hchk
      have hfold_eq : polyNat (B ^ span ms) m
          (fun d0 => polyPairSum B ms (slicePairs m d0 pairs) +
            if d0 < m - 1 then polyPairSum B ms (slicePairs m (m + d0) pairs) else 0) =
          polyNat (B ^ span ms) m (fun d0 => polyPairSum B ms (foldPairs m d0 pairs)) :=
        polyNat_congr (fun d0 hd0 => slice_fold_poly_sum B m d0 ms hm hd0 pairs)
      rw [hfold_eq] at hchk
      have hfold_lt : ∀ d0, 0 ≤ d0 → d0 < m → polyPairSum B ms (foldPairs m d0 pairs) < B ^ span ms := by
        intro d0 _ hd0
        refine ih_lt (foldPairs m d0 pairs) (fun d' hd' => ?_)
        rw [convPairSum_fold_eq m d0 ms hm hd0 pairs d']
        have hlt_ord : d0 + m * d' < grpOrder (m :: ms) := by
          simp only [grpOrder]
          have h2 : m * (d' + 1) ≤ m * grpOrder ms := Nat.mul_le_mul_left m hd'
          rw [Nat.mul_add, Nat.mul_one] at h2; omega
        exact hbd _ hlt_ord
      have hchk_rew : foldBin (fun d0 blk => foldCheck B ms blk (isZero && (d0 == 0)) t0 tNZ)
          (B ^ span ms) (log2Ceil m) 0 m
          (polyNat (B ^ span ms) (m - 0) (fun i => polyPairSum B ms (foldPairs m (0 + i) pairs))) = true := by
        simp only [Nat.sub_zero, Nat.zero_add]; exact hchk
      have hall := foldBin_sound
        (fun d0 blk => foldCheck B ms blk (isZero && (d0 == 0)) t0 tNZ)
        (B ^ span ms) (log2Ceil m) 0 m (fun d0 => polyPairSum B ms (foldPairs m d0 pairs))
        hRpos (log2Ceil_le_9 m) (Nat.zero_le m) (by rw [Nat.zero_add]; exact log2Ceil_le_pow m hm512)
        hfold_lt hchk_rew
      let d0 := d % m
      let d' := d / m
      have hd0 : d0 < m := Nat.mod_lt d hm
      have hd' : d' < grpOrder ms := by
        simp only [grpOrder] at hd; exact Nat.div_lt_of_lt_mul hd
      have hdeq : d0 + m * d' = d := Nat.mod_add_div d m
      have hsub_chk := hall d0 (Nat.zero_le d0) hd0
      have hsub_bd : ∀ y, y < grpOrder ms → convPairSum ms (foldPairs m d0 pairs) y < B := by
        intro y hy
        rw [convPairSum_fold_eq m d0 ms hm hd0 pairs y]
        have hlt_ord : d0 + m * y < grpOrder (m :: ms) := by
          simp only [grpOrder]
          have h2 : m * (y + 1) ≤ m * grpOrder ms := Nat.mul_le_mul_left m hy
          rw [Nat.mul_add, Nat.mul_one] at h2; omega
        exact hbd _ hlt_ord
      have hres := ih_chk (foldPairs m d0 pairs) (isZero && (d0 == 0)) t0 tNZ hsub_bd hsub_chk d' hd'
      rw [convPairSum_fold_eq m d0 ms hm hd0 pairs d', hdeq] at hres
      rw [hres]
      have hzero_eq : ((isZero && (d0 == 0)) && (d' == 0)) = (isZero && (d == 0)) := by
        cases isZero
        · rfl
        · simp only [Bool.true_and]
          by_cases hdz : d = 0
          · subst hdz; simp [d0, d']
          · have : d0 ≠ 0 ∨ d' ≠ 0 := by
              by_cases h0 : d0 = 0
              · right; intro h1; apply hdz; rw [← hdeq, h0, h1, Nat.mul_zero]
              · left; exact h0
            have hne : (d == 0) = false := beq_false_of_ne hdz
            rcases this with h0 | h1
            · simp [hne, beq_false_of_ne h0]
            · simp [hne, beq_false_of_ne h1]
      rw [hzero_eq]

/-! ### Sorted Lists, Bitmasks, Binary Sums, and `checkSDSBool` Soundness -/

def strictSorted (lo hi : Nat) : List Nat → Bool
  | [] => true
  | g :: gs => (lo ≤ g) && (g < hi) && strictSorted (g + 1) hi gs

def maskOfList : List Nat → Nat
  | [] => 0
  | g :: gs => natPow 2 g + maskOfList gs

def hasBit (m g : Nat) : Bool := (m / natPow 2 g) % 2 == 1

theorem strictSorted_mem_bounds {lo hi : Nat} {L : List Nat} (hs : strictSorted lo hi L = true) :
    ∀ g, g ∈ L → lo ≤ g ∧ g < hi := by
  induction L generalizing lo with
  | nil => intro g hg; cases hg
  | cons a as ih =>
    simp only [strictSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact hs.1
    · have := ih hs.2 g hmem; omega

theorem strictSorted_nodup {lo hi : Nat} {L : List Nat} (hs : strictSorted lo hi L = true) :
    L.Nodup := by
  induction L generalizing lo with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [strictSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    refine List.nodup_cons.mpr ⟨?_, ih hs.2⟩
    intro hmem
    have := strictSorted_mem_bounds hs.2 a hmem
    omega

theorem dvd_pow_maskOfList {lo hi : Nat} {L : List Nat}
    (hhi : hi ≤ 512) (hs : strictSorted lo hi L = true) :
    2 ^ lo ∣ maskOfList L := by
  induction L generalizing lo with
  | nil => simp [maskOfList]
  | cons a as ih =>
    simp only [strictSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [maskOfList]
    have ha20 : a < 2 ^ 20 := by omega
    rw [natPow_eq 2 a ha20]
    have h1 : 2 ^ lo ∣ 2 ^ a := Nat.pow_dvd_pow 2 hs.1.1
    have h2 : 2 ^ (a + 1) ∣ maskOfList as := ih hs.2
    have h3 : 2 ^ lo ∣ 2 ^ (a + 1) := Nat.pow_dvd_pow 2 (by omega)
    exact Nat.dvd_add h1 (Nat.dvd_trans h3 h2)

theorem hasBit_maskOfList_iff {lo hi : Nat} {L : List Nat}
    (hhi : hi ≤ 512) (hs : strictSorted lo hi L = true) (x : Nat) (hx : x < hi) :
    hasBit (maskOfList L) x = true ↔ x ∈ L := by
  induction L generalizing lo with
  | nil =>
    unfold hasBit maskOfList
    have hx20 : x < 2 ^ 20 := by omega
    rw [natPow_eq 2 x hx20, Nat.zero_div]; simp
  | cons a as ih =>
    simp only [strictSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    unfold hasBit maskOfList
    have ha20 : a < 2 ^ 20 := by omega
    have hx20 : x < 2 ^ 20 := by omega
    rw [natPow_eq 2 a ha20, natPow_eq 2 x hx20]
    obtain ⟨q, hq⟩ := dvd_pow_maskOfList hhi hs.2
    by_cases hxa : x = a
    · subst hxa
      rw [hq, Nat.pow_succ, Nat.mul_assoc]
      have hdiv : (2 ^ x + 2 ^ x * (2 * q)) / 2 ^ x = 1 + 2 * q := by
        have hrew : 2 ^ x + 2 ^ x * (2 * q) = 2 ^ x * (1 + 2 * q) := by
          rw [Nat.mul_add, Nat.mul_one]
        rw [hrew, Nat.mul_div_cancel_left _ (Nat.two_pow_pos x)]
      rw [hdiv]
      have hmod : (1 + 2 * q) % 2 = 1 := by omega
      simp [hmod]
    · by_cases hxlt : x < a
      · have hnot : x ∉ a :: as := by
          intro hm
          rcases List.mem_cons.mp hm with rfl | hmem
          · exact hxa rfl
          · have := strictSorted_mem_bounds hs.2 x hmem; omega
        have hdvd : 2 ^ (x + 1) ∣ 2 ^ a + maskOfList as := by
          have h1 : 2 ^ (x + 1) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
          have h2 : 2 ^ (x + 1) ∣ 2 ^ (a + 1) := Nat.pow_dvd_pow 2 (by omega)
          exact Nat.dvd_add h1 (Nat.dvd_trans h2 (dvd_pow_maskOfList hhi hs.2))
        obtain ⟨r, hr⟩ := hdvd
        rw [hr, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos x)]
        have hmod : (2 * r) % 2 = 0 := by omega
        simp [hmod, hnot]
      · have hgt : a < x := by omega
        have hmem_iff : x ∈ a :: as ↔ x ∈ as := by simp [hxa]
        rw [hmem_iff, ← ih hs.2]
        unfold hasBit
        rw [natPow_eq 2 x hx20]
        have hpow_split : 2 ^ x = 2 ^ (a + 1) * 2 ^ (x - (a + 1)) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hdiv_eq : (2 ^ a + maskOfList as) / 2 ^ x = maskOfList as / 2 ^ x := by
          rw [hq, hpow_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          congr 1
          have h1 : (2 ^ a + 2 ^ (a + 1) * q) / 2 ^ (a + 1) = q := by
            rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (a + 1))]
            have hlt' : 2 ^ a < 2 ^ (a + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos a; omega
            rw [Nat.div_eq_of_lt hlt', Nat.zero_add]
          rw [h1, Nat.mul_div_cancel_left _ (Nat.two_pow_pos (a + 1))]
        rw [hdiv_eq]

def sumBin (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, lo, hi => if lo < hi then f lo else 0
  | k + 1, lo, hi =>
    let half := 2 ^ k
    let mid := lo + half
    if hi ≤ mid then sumBin f k lo hi
    else sumBin f k lo mid + sumBin f k mid hi

theorem sumBin_eq_sumNat (f : Nat → Nat) (k lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ lo + 2 ^ k) :
    sumBin f k lo hi = sumNat (hi - lo) (fun i => f (lo + i)) := by
  induction k generalizing lo hi with
  | zero =>
    unfold sumBin
    by_cases hlt : lo < hi
    · have hd : hi - lo = 1 := by omega
      simp [hlt, hd, sumNat]
    · have hd : hi - lo = 0 := by omega
      simp [hlt, hd, sumNat]
  | succ k ih =>
    unfold sumBin
    by_cases hmid : hi ≤ lo + 2 ^ k
    · simp only [hmid, ↓reduceIte]; exact ih lo hi hle hmid
    · simp only [hmid, ↓reduceIte]
      rw [ih lo (lo + 2 ^ k) (by omega) (by omega),
          ih (lo + 2 ^ k) hi (by omega) (by rw [Nat.pow_succ] at hhi; omega)]
      have hsp : hi - lo = 2 ^ k + (hi - (lo + 2 ^ k)) := by omega
      rw [hsp, sumNat_split, Nat.add_sub_cancel_left]
      congr 1
      exact sumNat_congr (fun i _ => by rw [Nat.add_assoc])

def allBin (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, hi => if lo < hi then p lo else true
  | k + 1, lo, hi =>
    let half := 2 ^ k
    let mid := lo + half
    if hi ≤ mid then allBin p k lo hi
    else allBin p k lo mid && allBin p k mid hi

theorem allBin_sound (p : Nat → Bool) (k lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ lo + 2 ^ k)
    (h : allBin p k lo hi = true) : ∀ i, lo ≤ i → i < hi → p i = true := by
  induction k generalizing lo hi with
  | zero =>
    intro i h1 h2
    unfold allBin at h
    have hlt : lo < hi := by omega
    have heq : i = lo := by omega
    subst heq; simp [hlt] at h; exact h
  | succ k ih =>
    unfold allBin at h
    by_cases hmid : hi ≤ lo + 2 ^ k
    · simp only [hmid, ↓reduceIte] at h; exact ih lo hi hle hmid h
    · simp only [hmid, ↓reduceIte, Bool.and_eq_true] at h
      intro i h1 h2
      by_cases hi' : i < lo + 2 ^ k
      · exact ih lo (lo + 2 ^ k) (by omega) (by omega) h.1 i h1 hi'
      · exact ih (lo + 2 ^ k) hi (by omega) (by rw [Nat.pow_succ] at hhi; omega) h.2 i (by omega) h2

/-- Ternary indicator function defined directly from the expanded `(P, N)` lists. -/
def xOfLists (pList nList : List Nat) (g : Nat) : Int :=
  if hasBit (maskOfList pList) g then 1
  else if hasBit (maskOfList nList) g then -1
  else 0

def modsValid : List Nat → Bool
  | [] => true
  | m :: ms => (0 < m) && (m ≤ 512) && modsValid ms

theorem modsValid_sound {mods : List Nat} (h : modsValid mods = true) :
    ∀ m ∈ mods, 0 < m ∧ m ≤ 512 := by
  induction mods with
  | nil => intro _ hm; cases hm
  | cons m ms ih =>
    simp only [modsValid, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

/-- Complete executable kernel checker for arbitrary abelian `SDS(v, k, λ, mods)`. -/
def checkSDSBool (mods : List Nat) (k : Nat) (lam : Int) (pList nList : List Nat) : Bool :=
  let v := grpOrder mods
  if !modsValid mods || !(v ≤ 512) || !(span mods < 1048576) then false
  else if !strictSorted 0 v pList || !strictSorted 0 v nList then false
  else
    let pMask := maskOfList pList
    let nMask := maskOfList nList
    let disj := allBin (fun g => !(hasBit pMask g && hasBit nMask g)) 9 0 v
    let pCnt := sumBin (fun g => if hasBit pMask g then 1 else 0) 9 0 v
    let nCnt := sumBin (fun g => if hasBit nMask g then 1 else 0) 9 0 v
    let t0Int : Int := (k : Int) + 2 * ((pCnt : Int) - (nCnt : Int)) + (v : Int)
    let tNZInt : Int := lam + 2 * ((pCnt : Int) - (nCnt : Int)) + (v : Int)
    if !disj || !(pCnt + nCnt == k) || !(pList.length + nList.length == k) ||
       !(0 ≤ t0Int) || !(0 ≤ tNZInt) then false
    else
      let u : Nat → Nat := fun g =>
        if hasBit pMask g then 2 else if hasBit nMask g then 0 else 1
      let uRev : Nat → Nat := fun g => u (grpNeg mods g)
      let prod := buildPoly 4096 mods u * buildPoly 4096 mods uRev
      foldCheck 4096 mods prod true t0Int.toNat tNZInt.toNat

/-- Master Soundness Theorem: `checkSDSBool mods k lam pList nList = true` kernel-certifies
    `IsSDS_Abelian mods k lam (xOfLists pList nList)` plus exact `(P, N)` membership,
    disjointness, duplicate-freedom, bounds, and cardinality `|P| + |N| = k`. -/
theorem checkSDSBool_sound (mods : List Nat) (k : Nat) (lam : Int) (pList nList : List Nat)
    (hchk : checkSDSBool mods k lam pList nList = true) :
    IsSDS_Abelian mods k lam (xOfLists pList nList) ∧
    (∀ g, g < grpOrder mods → (xOfLists pList nList g = 1 ↔ g ∈ pList)) ∧
    (∀ g, g < grpOrder mods → (xOfLists pList nList g = -1 ↔ g ∈ nList)) ∧
    (∀ g, g ∈ pList → g ∉ nList) ∧
    pList.Nodup ∧ nList.Nodup ∧ pList.length + nList.length = k := by
  unfold checkSDSBool at hchk
  dsimp only at hchk
  split at hchk
  · contradiction
  rename_i hpre1
  split at hchk
  · contradiction
  rename_i hpre2
  split at hchk
  · contradiction
  rename_i hpre3
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hpre1 hpre2 hpre3
  have hmv : modsValid mods = true := by
    cases hm : modsValid mods
    · exact False.elim (hpre1.1.1 hm)
    · rfl
  have hv512 : grpOrder mods ≤ 512 := Classical.byContradiction hpre1.1.2
  have hsp20 : span mods < 2 ^ 20 := Classical.byContradiction hpre1.2
  have hspP : strictSorted 0 (grpOrder mods) pList = true := by
    cases hs : strictSorted 0 (grpOrder mods) pList
    · exact False.elim (hpre2.1 hs)
    · rfl
  have hspN : strictSorted 0 (grpOrder mods) nList = true := by
    cases hs : strictSorted 0 (grpOrder mods) nList
    · exact False.elim (hpre2.2 hs)
    · rfl
  have hmods_pos_le := modsValid_sound hmv
  have hmods_pos : ∀ m ∈ mods, 0 < m := fun m hm => (hmods_pos_le m hm).1
  let v := grpOrder mods
  let pMask := maskOfList pList
  let nMask := maskOfList nList
  have hdisj_b : allBin (fun g => !(hasBit pMask g && hasBit nMask g)) 9 0 v = true := by
    cases hd : allBin (fun g => !(hasBit pMask g && hasBit nMask g)) 9 0 v
    · exact False.elim (hpre3.1.1.1.1 hd)
    · rfl
  have hdisj_all : ∀ g, g < v → !(hasBit pMask g && hasBit nMask g) = true :=
    fun g hg => allBin_sound _ 9 0 v (Nat.zero_le v) (by omega) hdisj_b g (Nat.zero_le g) hg
  have hpCnt_eq : sumBin (fun g => if hasBit pMask g then 1 else 0) 9 0 v =
      sumNat v (fun g => if hasBit pMask g then 1 else 0) := by
    rw [sumBin_eq_sumNat _ 9 0 v (Nat.zero_le v) (by omega)]
    simp only [Nat.sub_zero, Nat.zero_add]
  have hnCnt_eq : sumBin (fun g => if hasBit nMask g then 1 else 0) 9 0 v =
      sumNat v (fun g => if hasBit nMask g then 1 else 0) := by
    rw [sumBin_eq_sumNat _ 9 0 v (Nat.zero_le v) (by omega)]
    simp only [Nat.sub_zero, Nat.zero_add]
  have hcard_cnt : sumBin (fun g => if hasBit pMask g then 1 else 0) 9 0 v +
      sumBin (fun g => if hasBit nMask g then 1 else 0) 9 0 v = k := by
    cases hc : (sumBin (fun g => if hasBit pMask g then 1 else 0) 9 0 v +
        sumBin (fun g => if hasBit nMask g then 1 else 0) 9 0 v == k)
    · exact False.elim (hpre3.1.1.1.2 hc)
    · exact beq_iff_eq.mp hc
  have hcard_len : pList.length + nList.length = k := by
    cases hc : (pList.length + nList.length == k)
    · exact False.elim (hpre3.1.1.2 hc)
    · exact beq_iff_eq.mp hc
  have ht0_nn : 0 ≤ (k : Int) + 2 * ((sumBin (fun g => if hasBit pMask g then 1 else 0) 9 0 v : Int) -
      (sumBin (fun g => if hasBit nMask g then 1 else 0) 9 0 v : Int)) + (v : Int) :=
    Classical.byContradiction hpre3.1.2
  have htNZ_nn : 0 ≤ lam + 2 * ((sumBin (fun g => if hasBit pMask g then 1 else 0) 9 0 v : Int) -
      (sumBin (fun g => if hasBit nMask g then 1 else 0) 9 0 v : Int)) + (v : Int) :=
    Classical.byContradiction hpre3.2
  -- Properties of x := xOfLists pList nList
  let x := xOfLists pList nList
  have hvals : ∀ g, g < v → x g = -1 ∨ x g = 0 ∨ x g = 1 := by
    intro g _; unfold x xOfLists
    cases hasBit pMask g <;> cases hasBit nMask g <;> simp
  have hweight : sumN v (fun g => x g * x g) = (k : Int) := by
    have hrew : sumN v (fun g => x g * x g) =
        ((sumNat v (fun g => if hasBit pMask g then 1 else 0) +
          sumNat v (fun g => if hasBit nMask g then 1 else 0) : Nat) : Int) := by
      rw [Int.natCast_add, sumNat_cast, sumNat_cast, ← sumN_add]
      refine sumN_congr (fun g hg => ?_)
      have hd := hdisj_all g hg
      unfold x xOfLists
      change (if hasBit pMask g then (1 : Int) else if hasBit nMask g then -1 else 0) *
          (if hasBit pMask g then 1 else if hasBit nMask g then -1 else 0) = _
      cases hp : hasBit pMask g <;> cases hn : hasBit nMask g <;> simp_all
    rw [hrew, ← hpCnt_eq, ← hnCnt_eq, hcard_cnt]
  have hdc_sum : sumN v x =
      (sumBin (fun g => if hasBit pMask g then 1 else 0) 9 0 v : Int) -
      (sumBin (fun g => if hasBit nMask g then 1 else 0) 9 0 v : Int) := by
    rw [hpCnt_eq, hnCnt_eq, sumNat_cast, sumNat_cast]
    have hrew : sumN v x + sumN v (fun g => ((if hasBit nMask g then 1 else 0 : Nat) : Int)) =
        sumN v (fun g => ((if hasBit pMask g then 1 else 0 : Nat) : Int)) := by
      rw [← sumN_add]
      refine sumN_congr (fun g hg => ?_)
      have hd := hdisj_all g hg
      unfold x xOfLists
      change (if hasBit pMask g then (1 : Int) else if hasBit nMask g then -1 else 0) + _ = _
      cases hp : hasBit pMask g <;> cases hn : hasBit nMask g <;> simp_all
    omega
  -- Apply foldCheck_sound_aux to pairs = [(u, uRev)]
  let u : Nat → Nat := fun g => if hasBit pMask g then 2 else if hasBit nMask g then 0 else 1
  let uRev : Nat → Nat := fun g => u (grpNeg mods g)
  have hu_le : ∀ g, u g ≤ 2 := by
    intro g; dsimp only [u]
    split
    · omega
    · split <;> omega
  have hconv_bd : ∀ d, d < v → convPairSum mods [(u, uRev)] d < 4096 := by
    intro d _
    simp only [convPairSum, Nat.add_zero]
    have hle : sumNat (grpOrder mods) (fun a => u a * uRev (grpAdd mods d (grpNeg mods a))) ≤
        sumNat (grpOrder mods) (fun _ => 4) := by
      refine sumNat_le (fun a _ => ?_)
      have h1 : u a ≤ 2 := hu_le a
      have h2 : uRev (grpAdd mods d (grpNeg mods a)) ≤ 2 := hu_le _
      exact Nat.mul_le_mul h1 h2
    rw [sumNat_const] at hle; omega
  have hfc_pair : foldCheck 4096 mods (polyPairSum 4096 mods [(u, uRev)]) true
      ((k : Int) + 2 * ((sumBin (fun g => if hasBit pMask g then 1 else 0) 9 0 v : Int) -
        (sumBin (fun g => if hasBit nMask g then 1 else 0) 9 0 v : Int)) + (v : Int)).toNat
      (lam + 2 * ((sumBin (fun g => if hasBit pMask g then 1 else 0) 9 0 v : Int) -
        (sumBin (fun g => if hasBit nMask g then 1 else 0) 9 0 v : Int)) + (v : Int)).toNat = true := by
    simp only [polyPairSum, Nat.add_zero]
    exact hchk
  have hconv_eq := (foldCheck_sound_aux 4096 (by omega) mods hmods_pos_le hsp20).2
    [(u, uRev)] true _ _ hconv_bd hfc_pair
  have hautocorr : ∀ d, 0 < d → d < v → sumN v (fun g => x g * x (grpAdd mods g d)) = lam := by
    intro d hd0 hdv
    have hcd := hconv_eq d hdv
    have hdne : (d == 0) = false := beq_false_of_ne (by omega)
    simp only [convPairSum, Nat.add_zero, hdne, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hcd
    have hcd_int : (sumNat v (fun a => u a * uRev (grpAdd mods d (grpNeg mods a))) : Int) =
        lam + 2 * ((sumBin (fun g => if hasBit pMask g then 1 else 0) 9 0 v : Int) -
          (sumBin (fun g => if hasBit nMask g then 1 else 0) 9 0 v : Int)) + (v : Int) := by
      dsimp only [v]
      rw [hcd, Int.toNat_of_nonneg htNZ_nn]
    rw [sumNat_cast] at hcd_int
    -- Rewrite u a * uRev (d - a) = (x a + 1) * (x (a - d) + 1)
    have hterm_eq : sumN v (fun a => ((u a * uRev (grpAdd mods d (grpNeg mods a)) : Nat) : Int)) =
        sumN v (fun a => (x a + 1) * (x (grpAdd mods a (grpNeg mods d)) + 1)) := by
      refine sumN_congr (fun a ha => ?_)
      have harg : grpNeg mods (grpAdd mods d (grpNeg mods a)) = grpAdd mods a (grpNeg mods d) := by
        rw [grpNeg_grpAdd mods hmods_pos d (grpNeg mods a), grpNeg_invol mods hmods_pos a ha, grpAdd_comm]
      have hu_cast : ∀ y, (u y : Int) = x y + 1 := fun y => by
        dsimp only [u, x, xOfLists]
        cases hasBit pMask y <;> cases hasBit nMask y <;> decide
      rw [Int.natCast_mul, hu_cast a]
      dsimp only [uRev]
      rw [harg, hu_cast]
    rw [hterm_eq] at hcd_int
    -- Change of variable a = grpAdd mods g d
    have hshift : sumN v (fun a => (x a + 1) * (x (grpAdd mods a (grpNeg mods d)) + 1)) =
        sumN v (fun g => (x (grpAdd mods g d) + 1) * (x g + 1)) := by
      rw [← sumN_grpAdd_perm mods hmods_pos d (fun a => (x a + 1) * (x (grpAdd mods a (grpNeg mods d)) + 1))]
      refine sumN_congr (fun g hg => ?_)
      rw [grpAdd_neg_cancel mods hmods_pos g d hg]
    rw [hshift] at hcd_int
    have hexp : sumN v (fun g => (x (grpAdd mods g d) + 1) * (x g + 1)) =
        sumN v (fun g => x g * x (grpAdd mods g d)) +
        sumN v (fun g => x (grpAdd mods g d)) + sumN v x + (v : Int) := by
      have h1 : sumN v (fun g => (x (grpAdd mods g d) + 1) * (x g + 1)) =
          sumN v (fun g => (x g * x (grpAdd mods g d) + x (grpAdd mods g d)) + (x g + 1)) := by
        refine sumN_congr (fun g _ => ?_)
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_comm (x (grpAdd mods g d)) (x g)]
        omega
      rw [h1, sumN_add, sumN_add, sumN_add, sumN_const, Int.mul_one]; omega
    rw [hexp, sumN_grpAdd_perm mods hmods_pos d x, hdc_sum] at hcd_int
    omega
  refine ⟨⟨hvals, hweight, hautocorr⟩, ?_, ?_, ?_, strictSorted_nodup hspP, strictSorted_nodup hspN, hcard_len⟩
  · intro g hg
    have hmP := hasBit_maskOfList_iff hv512 hspP g hg
    unfold xOfLists
    change (if hasBit pMask g then (1 : Int) else if hasBit nMask g then -1 else 0) = 1 ↔ g ∈ pList
    cases hp : hasBit pMask g
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : g ∉ pList := fun h => by rw [hmP.mpr h] at hp; cases hp
      cases hasBit nMask g <;> simp [hne]
    · simp [hmP.mp hp]
  · intro g hg
    have hmN := hasBit_maskOfList_iff hv512 hspN g hg
    have hd := hdisj_all g hg
    unfold xOfLists
    change (if hasBit pMask g then (1 : Int) else if hasBit nMask g then -1 else 0) = -1 ↔ g ∈ nList
    cases hp : hasBit pMask g
    · cases hn : hasBit nMask g
      · have hne : g ∉ nList := fun h => by rw [hmN.mpr h] at hn; cases hn
        simp [hne]
      · simp [hmN.mp hn]
    · have hnF : hasBit nMask g = false := by simp [hp] at hd; exact hd
      have hne : g ∉ nList := fun h => by rw [hmN.mpr h] at hnF; cases hnF
      simp [hne]
  · intro g hgP hgN
    have hlt := (strictSorted_mem_bounds hspP g hgP).2
    have hbP := (hasBit_maskOfList_iff hv512 hspP g hlt).mpr hgP
    have hbN := (hasBit_maskOfList_iff hv512 hspN g hlt).mpr hgN
    have hd := hdisj_all g hlt
    dsimp only [pMask, nMask] at hd
    simp [hbP, hbN] at hd

/-! ### Depth-Bounded Chunked Checker (`List (List Nat)`, max recursion depth `≤ 33`) -/

def flatChunks : List (List Nat) → List Nat
  | [] => []
  | c :: cs => c ++ flatChunks cs

def strictSortedEnd (lo hi : Nat) : List Nat → Option Nat
  | [] => some lo
  | g :: gs =>
    if (lo ≤ g) && (g < hi) then strictSortedEnd (g + 1) hi gs else none

def strictSortedChunks (lo hi : Nat) : List (List Nat) → Bool
  | [] => true
  | c :: cs =>
    match strictSortedEnd lo hi c with
    | some nextLo => strictSortedChunks nextLo hi cs
    | none => false

def maskOfChunks : List (List Nat) → Nat
  | [] => 0
  | c :: cs => maskOfList c + maskOfChunks cs

def lenChunks : List (List Nat) → Nat
  | [] => 0
  | c :: cs => c.length + lenChunks cs

theorem strictSorted_append_of_end {lo mid hi : Nat} {c rest : List Nat}
    (hc : strictSortedEnd lo hi c = some mid)
    (hr : strictSorted mid hi rest = true) :
    strictSorted lo hi (c ++ rest) = true := by
  induction c generalizing lo with
  | nil =>
    unfold strictSortedEnd at hc
    cases hc
    exact hr
  | cons g gs ih =>
    unfold strictSortedEnd at hc
    split at hc
    · rename_i hcond
      simp only [List.cons_append, strictSorted, Bool.and_eq_true]
      simp only [Bool.and_eq_true] at hcond
      exact ⟨hcond, ih hc⟩
    · cases hc

theorem strictSortedChunks_sound {lo hi : Nat} {cs : List (List Nat)}
    (h : strictSortedChunks lo hi cs = true) :
    strictSorted lo hi (flatChunks cs) = true := by
  induction cs generalizing lo with
  | nil => rfl
  | cons c rest ih =>
    unfold strictSortedChunks at h
    cases hc : strictSortedEnd lo hi c with
    | none => rw [hc] at h; cases h
    | some nextLo =>
      rw [hc] at h
      exact strictSorted_append_of_end hc (ih h)

theorem maskOfList_append (a b : List Nat) :
    maskOfList (a ++ b) = maskOfList a + maskOfList b := by
  induction a with
  | nil => simp [maskOfList]
  | cons x xs ih => simp [maskOfList, ih, Nat.add_assoc]

theorem maskOfChunks_eq (cs : List (List Nat)) :
    maskOfChunks cs = maskOfList (flatChunks cs) := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [maskOfChunks, flatChunks, maskOfList_append, ih]

theorem lenChunks_eq (cs : List (List Nat)) :
    lenChunks cs = (flatChunks cs).length := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [lenChunks, flatChunks, List.length_append, ih]

/-- Depth-bounded chunked checker identical in semantics to `checkSDSBool` on `flatChunks`. -/
def checkSDSChunksBool (mods : List Nat) (k : Nat) (lam : Int)
    (pChunks nChunks : List (List Nat)) : Bool :=
  let v := grpOrder mods
  if !modsValid mods || !(v ≤ 512) || !(span mods < 1048576) then false
  else if !strictSortedChunks 0 v pChunks || !strictSortedChunks 0 v nChunks then false
  else
    let pMask := maskOfChunks pChunks
    let nMask := maskOfChunks nChunks
    let disj := allBin (fun g => !(hasBit pMask g && hasBit nMask g)) 9 0 v
    let pCnt := sumBin (fun g => if hasBit pMask g then 1 else 0) 9 0 v
    let nCnt := sumBin (fun g => if hasBit nMask g then 1 else 0) 9 0 v
    let t0Int : Int := (k : Int) + 2 * ((pCnt : Int) - (nCnt : Int)) + (v : Int)
    let tNZInt : Int := lam + 2 * ((pCnt : Int) - (nCnt : Int)) + (v : Int)
    if !disj || !(pCnt + nCnt == k) || !(lenChunks pChunks + lenChunks nChunks == k) ||
       !(0 ≤ t0Int) || !(0 ≤ tNZInt) then false
    else
      let u : Nat → Nat := fun g =>
        if hasBit pMask g then 2 else if hasBit nMask g then 0 else 1
      let uRev : Nat → Nat := fun g => u (grpNeg mods g)
      let prod := buildPoly 4096 mods u * buildPoly 4096 mods uRev
      foldCheck 4096 mods prod true t0Int.toNat tNZInt.toNat

theorem checkSDSChunksBool_imp_flat (mods : List Nat) (k : Nat) (lam : Int)
    (pChunks nChunks : List (List Nat))
    (h : checkSDSChunksBool mods k lam pChunks nChunks = true) :
    checkSDSBool mods k lam (flatChunks pChunks) (flatChunks nChunks) = true := by
  unfold checkSDSChunksBool at h
  unfold checkSDSBool
  dsimp only at h ⊢
  split at h
  · contradiction
  rename_i hpre1
  rw [ite_eq_right (fun h_abs => False.elim (hpre1 h_abs))]
  split at h
  · contradiction
  rename_i hpre2
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hpre2
  have hspP : strictSorted 0 (grpOrder mods) (flatChunks pChunks) = true := by
    apply strictSortedChunks_sound
    cases hc : strictSortedChunks 0 (grpOrder mods) pChunks
    · exact False.elim (hpre2.1 hc)
    · rfl
  have hspN : strictSorted 0 (grpOrder mods) (flatChunks nChunks) = true := by
    apply strictSortedChunks_sound
    cases hc : strictSortedChunks 0 (grpOrder mods) nChunks
    · exact False.elim (hpre2.2 hc)
    · rfl
  have hnot2 : (!strictSorted 0 (grpOrder mods) (flatChunks pChunks) ||
      !strictSorted 0 (grpOrder mods) (flatChunks nChunks)) ≠ true := by
    simp [hspP, hspN]
  rw [ite_eq_right (fun h_abs => False.elim (hnot2 h_abs))]
  rw [maskOfChunks_eq pChunks, maskOfChunks_eq nChunks,
      lenChunks_eq pChunks, lenChunks_eq nChunks] at h
  exact h

/-! ## Section 3: Kernel-Verified Proofs of All 64 Brand-New Live 2026 "Open" SDS -/

/-- Helper abbreviation for the complete certified witness property of `(P, N)` on `mods`. -/
abbrev CertifiedSDSWitness (mods : List Nat) (k : Nat) (lam : Int) (pList nList : List Nat) : Prop :=
  IsSDS_Abelian mods k lam (xOfLists pList nList) ∧
  (∀ g, g < grpOrder mods → (xOfLists pList nList g = 1 ↔ g ∈ pList)) ∧
  (∀ g, g < grpOrder mods → (xOfLists pList nList g = -1 ↔ g ∈ nList)) ∧
  (∀ g, g ∈ pList → g ∉ nList) ∧
  pList.Nodup ∧ nList.Nodup ∧ pList.length + nList.length = k

/-- Soundness of the depth-bounded chunked checker on the exact flattened `(P, N)` sets. -/
theorem checkSDSChunksBool_sound (mods : List Nat) (k : Nat) (lam : Int)
    (pChunks nChunks : List (List Nat))
    (h : checkSDSChunksBool mods k lam pChunks nChunks = true) :
    CertifiedSDSWitness mods k lam (flatChunks pChunks) (flatChunks nChunks) :=
  checkSDSBool_sound mods k lam (flatChunks pChunks) (flatChunks nChunks)
    (checkSDSChunksBool_imp_flat mods k lam pChunks nChunks h)

/-- Witness 01/64 (mult_orbit): `SDS(39,30,3,[39])` from `records/MULT_SDS_39_30_3__39____E15.log` (`|P|=21, |N|=9`). -/
def w01_P_chunks : List (List Nat) := [[0, 2, 5, 7, 8, 11, 12, 13, 14, 20, 21, 24, 26, 29, 30, 32], [33, 34, 35, 36, 37]]
def w01_N_chunks : List (List Nat) := [[3, 6, 9, 15, 17, 18, 23, 27, 38]]
theorem witness_01_sds_39_30_3_g_39 :
    CertifiedSDSWitness [39] 30 3 (flatChunks w01_P_chunks) (flatChunks w01_N_chunks) :=
  checkSDSChunksBool_sound [39] 30 3 w01_P_chunks w01_N_chunks (by decide)

/-- Witness 02/64 (mult_orbit): `SDS(42,18,2,[42])` from `records/MULT_SDS_42_18_2__42____E12.log` (`|P|=14, |N|=4`). -/
def w02_P_chunks : List (List Nat) := [[6, 7, 9, 12, 14, 15, 18, 21, 24, 28, 30, 35, 36, 39]]
def w02_N_chunks : List (List Nat) := [[0, 3, 27, 33]]
theorem witness_02_sds_42_18_2_g_42 :
    CertifiedSDSWitness [42] 18 2 (flatChunks w02_P_chunks) (flatChunks w02_N_chunks) :=
  checkSDSChunksBool_sound [42] 18 2 w02_P_chunks w02_N_chunks (by decide)

/-- Witness 03/64 (mult_orbit): `SDS(45,37,1,[3,15])` from `records/MULT_SDS_45_37_1__3_15____E10.log` (`|P|=23, |N|=14`). -/
def w03_P_chunks : List (List Nat) := [[0, 4, 5, 7, 8, 10, 11, 13, 14, 15, 19, 20, 21, 25, 26, 28], [29, 30, 33, 37, 38, 39, 42]]
def w03_N_chunks : List (List Nat) := [[1, 2, 16, 17, 22, 23, 31, 32, 34, 35, 40, 41, 43, 44]]
theorem witness_03_sds_45_37_1_g_3_15 :
    CertifiedSDSWitness [3, 15] 37 1 (flatChunks w03_P_chunks) (flatChunks w03_N_chunks) :=
  checkSDSChunksBool_sound [3, 15] 37 1 w03_P_chunks w03_N_chunks (by decide)

/-- Witness 04/64 (cyclotomic): `SDS(49,33,1,[7,7])` from `records/CYCLO_SDS_49_33_1__7_7___e16.log` (`|P|=21, |N|=12`). -/
def w04_P_chunks : List (List Nat) := [[7, 8, 11, 13, 14, 15, 16, 19, 21, 24, 25, 28, 30, 31, 32, 35], [37, 40, 42, 43, 48]]
def w04_N_chunks : List (List Nat) := [[1, 2, 4, 12, 17, 23, 27, 34, 36, 38, 46, 47]]
theorem witness_04_sds_49_33_1_g_7_7 :
    CertifiedSDSWitness [7, 7] 33 1 (flatChunks w04_P_chunks) (flatChunks w04_N_chunks) :=
  checkSDSChunksBool_sound [7, 7] 33 1 w04_P_chunks w04_N_chunks (by decide)

/-- Witness 05/64 (mult_orbit): `SDS(50,29,4,[5,10])` from `records/MULT_SDS_50_29_4__5_10___E30.log` (`|P|=22, |N|=7`). -/
def w05_P_chunks : List (List Nat) := [[0, 1, 4, 6, 9, 11, 12, 13, 14, 17, 18, 27, 28, 30, 32, 33], [36, 39, 40, 42, 43, 45]]
def w05_N_chunks : List (List Nat) := [[5, 10, 15, 22, 23, 25, 35]]
theorem witness_05_sds_50_29_4_g_5_10 :
    CertifiedSDSWitness [5, 10] 29 4 (flatChunks w05_P_chunks) (flatChunks w05_N_chunks) :=
  checkSDSChunksBool_sound [5, 10] 29 4 w05_P_chunks w05_N_chunks (by decide)

/-- Witness 06/64 (mult_orbit): `SDS(54,38,2,[3,3,6])` from `records/MULT_SDS_54_38_2__3_3_6___E36.log` (`|P|=25, |N|=13`). -/
def w06_P_chunks : List (List Nat) := [[0, 1, 3, 6, 9, 13, 14, 16, 17, 18, 19, 20, 23, 26, 28, 29], [30, 33, 41, 44, 45, 49, 50, 52, 53]]
def w06_N_chunks : List (List Nat) := [[2, 10, 11, 22, 25, 27, 36, 37, 38, 40, 43, 46, 47]]
theorem witness_06_sds_54_38_2_g_3_3_6 :
    CertifiedSDSWitness [3, 3, 6] 38 2 (flatChunks w06_P_chunks) (flatChunks w06_N_chunks) :=
  checkSDSChunksBool_sound [3, 3, 6] 38 2 w06_P_chunks w06_N_chunks (by decide)

/-- Witness 07/64 (mult_orbit): `SDS(63,47,11,[3,21])` from `records/MULT_SDS_63_47_11__3_21____E12.log` (`|P|=37, |N|=10`). -/
def w07_P_chunks : List (List Nat) := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 21], [24, 25, 26, 31, 32, 33, 34, 35, 36, 40, 41, 42, 48, 49, 50, 52], [53, 58, 59, 61, 62]]
def w07_N_chunks : List (List Nat) := [[15, 22, 23, 30, 39, 43, 44, 51, 57, 60]]
theorem witness_07_sds_63_47_11_g_3_21 :
    CertifiedSDSWitness [3, 21] 47 11 (flatChunks w07_P_chunks) (flatChunks w07_N_chunks) :=
  checkSDSChunksBool_sound [3, 21] 47 11 w07_P_chunks w07_N_chunks (by decide)

/-- Witness 08/64 (mult_orbit): `SDS(64,46,10,[8,8])` from `records/MULT_SDS_64_46_10__8_8___E21.log` (`|P|=36, |N|=10`). -/
def w08_P_chunks : List (List Nat) := [[1, 3, 4, 5, 7, 8, 13, 14, 15, 19, 20, 23, 24, 26, 29, 31], [32, 34, 37, 38, 39, 40, 41, 43, 44, 46, 47, 49, 52, 53, 56, 57], [58, 59, 60, 61]]
def w08_N_chunks : List (List Nat) := [[11, 12, 18, 22, 25, 28, 33, 35, 50, 54]]
theorem witness_08_sds_64_46_10_g_8_8 :
    CertifiedSDSWitness [8, 8] 46 10 (flatChunks w08_P_chunks) (flatChunks w08_N_chunks) :=
  checkSDSChunksBool_sound [8, 8] 46 10 w08_P_chunks w08_N_chunks (by decide)

/-- Witness 09/64 (mult_orbit): `SDS(72,40,4,[2,6,6])` from `records/MULT_SDS_72_40_4__2_6_6____E26.log` (`|P|=29, |N|=11`). -/
def w09_P_chunks : List (List Nat) := [[1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 17, 24, 25], [27, 28, 36, 42, 43, 48, 49, 56, 59, 60, 61, 69, 71]]
def w09_N_chunks : List (List Nat) := [[0, 7, 14, 22, 29, 32, 37, 52, 57, 62, 70]]
theorem witness_09_sds_72_40_4_g_2_6_6 :
    CertifiedSDSWitness [2, 6, 6] 40 4 (flatChunks w09_P_chunks) (flatChunks w09_N_chunks) :=
  checkSDSChunksBool_sound [2, 6, 6] 40 4 w09_P_chunks w09_N_chunks (by decide)

/-- Witness 10/64 (mult_orbit): `SDS(72,40,4,[6,12])` from `records/MULT_SDS_72_40_4__6_12____E30.log` (`|P|=29, |N|=11`). -/
def w10_P_chunks : List (List Nat) := [[0, 1, 5, 7, 8, 11, 14, 18, 24, 27, 28, 31, 34, 35, 36, 38], [39, 40, 43, 44, 47, 48, 50, 51, 54, 64, 67, 70, 71]]
def w10_N_chunks : List (List Nat) := [[2, 3, 4, 12, 15, 21, 37, 41, 57, 60, 63]]
theorem witness_10_sds_72_40_4_g_6_12 :
    CertifiedSDSWitness [6, 12] 40 4 (flatChunks w10_P_chunks) (flatChunks w10_N_chunks) :=
  checkSDSChunksBool_sound [6, 12] 40 4 w10_P_chunks w10_N_chunks (by decide)

/-- Witness 11/64 (mult_orbit): `SDS(72,48,12,[2,6,6])` from `records/MULT_SDS_72_48_12__2_6_6___E42.log` (`|P|=39, |N|=9`). -/
def w11_P_chunks : List (List Nat) := [[2, 4, 6, 7, 8, 11, 12, 14, 15, 16, 18, 19, 20, 21, 24, 26], [29, 30, 32, 33, 36, 37, 38, 39, 40, 42, 44, 47, 48, 50, 51, 52], [53, 54, 59, 61, 67, 69, 71]]
def w11_N_chunks : List (List Nat) := [[0, 9, 28, 35, 49, 56, 57, 65, 70]]
theorem witness_11_sds_72_48_12_g_2_6_6 :
    CertifiedSDSWitness [2, 6, 6] 48 12 (flatChunks w11_P_chunks) (flatChunks w11_N_chunks) :=
  checkSDSChunksBool_sound [2, 6, 6] 48 12 w11_P_chunks w11_N_chunks (by decide)

/-- Witness 12/64 (mult_orbit): `SDS(72,48,12,[6,12])` from `records/MULT_SDS_72_48_12__6_12___E42.log` (`|P|=39, |N|=9`). -/
def w12_P_chunks : List (List Nat) := [[3, 5, 7, 8, 10, 11, 12, 13, 18, 20, 23, 24, 26, 27, 28, 29], [30, 31, 34, 38, 39, 40, 42, 43, 46, 48, 50, 51, 52, 53, 54, 56], [59, 60, 61, 67, 68, 70, 71]]
def w12_N_chunks : List (List Nat) := [[0, 2, 4, 9, 15, 36, 41, 63, 69]]
theorem witness_12_sds_72_48_12_g_6_12 :
    CertifiedSDSWitness [6, 12] 48 12 (flatChunks w12_P_chunks) (flatChunks w12_N_chunks) :=
  checkSDSChunksBool_sound [6, 12] 48 12 w12_P_chunks w12_N_chunks (by decide)

/-- Witness 13/64 (mult_orbit): `SDS(75,26,1,[5,15])` from `records/MULT_SDS_75_26_1__5_15___E20.log` (`|P|=18, |N|=8`). -/
def w13_P_chunks : List (List Nat) := [[8, 14, 17, 18, 22, 25, 31, 34, 36, 41, 46, 49, 50, 57, 62, 63], [69, 73]]
def w13_N_chunks : List (List Nat) := [[1, 2, 3, 4, 15, 30, 45, 60]]
theorem witness_13_sds_75_26_1_g_5_15 :
    CertifiedSDSWitness [5, 15] 26 1 (flatChunks w13_P_chunks) (flatChunks w13_N_chunks) :=
  checkSDSChunksBool_sound [5, 15] 26 1 w13_P_chunks w13_N_chunks (by decide)

/-- Witness 14/64 (mult_orbit): `SDS(80,50,14,[4,20])` from `records/MULT_SDS_80_50_14__4_20___E26.log` (`|P|=42, |N|=8`). -/
def w14_P_chunks : List (List Nat) := [[4, 6, 7, 11, 12, 13, 14, 16, 17, 18, 20, 21, 25, 28, 29, 30], [32, 34, 35, 36, 38, 39, 40, 42, 45, 46, 48, 50, 51, 54, 55, 57], [60, 63, 64, 65, 66, 70, 71, 75, 77, 78]]
def w14_N_chunks : List (List Nat) := [[1, 3, 41, 43, 44, 52, 68, 76]]
theorem witness_14_sds_80_50_14_g_4_20 :
    CertifiedSDSWitness [4, 20] 50 14 (flatChunks w14_P_chunks) (flatChunks w14_N_chunks) :=
  checkSDSChunksBool_sound [4, 20] 50 14 w14_P_chunks w14_N_chunks (by decide)

/-- Witness 15/64 (mult_orbit): `SDS(84,68,4,[2,42])` from `records/MULT_SDS_84_68_4__2_42___E36.log` (`|P|=44, |N|=24`). -/
def w15_P_chunks : List (List Nat) := [[1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 18, 21, 24], [25, 26, 30, 32, 34, 35, 36, 38, 43, 44, 48, 49, 51, 54, 55, 60], [62, 64, 65, 66, 67, 69, 72, 75, 78, 81, 82, 83]]
def w15_N_chunks : List (List Nat) := [[0, 15, 19, 20, 27, 28, 29, 31, 37, 39, 40, 41, 42, 52, 53, 56], [61, 63, 68, 73, 76, 77, 79, 80]]
theorem witness_15_sds_84_68_4_g_2_42 :
    CertifiedSDSWitness [2, 42] 68 4 (flatChunks w15_P_chunks) (flatChunks w15_N_chunks) :=
  checkSDSChunksBool_sound [2, 42] 68 4 w15_P_chunks w15_N_chunks (by decide)

/-- Witness 16/64 (mult_orbit): `SDS(90,42,6,[3,30])` from `records/MULT_SDS_90_42_6__3_30___E28.log` (`|P|=33, |N|=9`). -/
def w16_P_chunks : List (List Nat) := [[0, 4, 6, 7, 8, 10, 12, 13, 14, 16, 17, 21, 24, 25, 26, 29], [31, 33, 39, 46, 47, 48, 49, 50, 53, 58, 62, 65, 71, 76, 77, 82], [87]]
def w16_N_chunks : List (List Nat) := [[1, 2, 15, 30, 32, 45, 60, 61, 75]]
theorem witness_16_sds_90_42_6_g_3_30 :
    CertifiedSDSWitness [3, 30] 42 6 (flatChunks w16_P_chunks) (flatChunks w16_N_chunks) :=
  checkSDSChunksBool_sound [3, 30] 42 6 w16_P_chunks w16_N_chunks (by decide)

/-- Witness 17/64 (mult_orbit): `SDS(90,50,14,[3,30])` from `records/MULT_SDS_90_50_14__3_30____E20.log` (`|P|=43, |N|=7`). -/
def w17_P_chunks : List (List Nat) := [[0, 1, 2, 6, 12, 16, 17, 18, 21, 22, 23, 24, 30, 31, 32, 33], [34, 35, 36, 39, 40, 41, 43, 44, 46, 47, 48, 54, 60, 61, 62, 67], [68, 72, 76, 77, 79, 80, 85, 86, 87, 88, 89]]
def w17_N_chunks : List (List Nat) := [[15, 42, 45, 66, 75, 78, 84]]
theorem witness_17_sds_90_50_14_g_3_30 :
    CertifiedSDSWitness [3, 30] 50 14 (flatChunks w17_P_chunks) (flatChunks w17_N_chunks) :=
  checkSDSChunksBool_sound [3, 30] 50 14 w17_P_chunks w17_N_chunks (by decide)

/-- Witness 18/64 (mult_orbit): `SDS(100,27,2,[10,10])` from `records/MULT_SDS_100_27_2__10_10___E32.log` (`|P|=21, |N|=6`). -/
def w18_P_chunks : List (List Nat) := [[5, 13, 17, 25, 31, 35, 39, 45, 50, 52, 54, 55, 56, 58, 65, 73], [75, 77, 85, 91, 99]]
def w18_N_chunks : List (List Nat) := [[15, 33, 37, 71, 79, 95]]
theorem witness_18_sds_100_27_2_g_10_10 :
    CertifiedSDSWitness [10, 10] 27 2 (flatChunks w18_P_chunks) (flatChunks w18_N_chunks) :=
  checkSDSChunksBool_sound [10, 10] 27 2 w18_P_chunks w18_N_chunks (by decide)

/-- Witness 19/64 (mult_orbit): `SDS(108,44,8,[3,6,6])` from `records/MULT_SDS_108_44_8__3_6_6___E39.log` (`|P|=37, |N|=7`). -/
def w19_P_chunks : List (List Nat) := [[0, 4, 7, 13, 16, 19, 23, 25, 26, 27, 31, 33, 34, 37, 40, 41], [44, 45, 52, 57, 60, 66, 69, 73, 76, 81, 86, 88, 89, 91, 93, 94], [97, 99, 103, 104, 107]]
def w19_N_chunks : List (List Nat) := [[10, 48, 49, 55, 63, 78, 79]]
theorem witness_19_sds_108_44_8_g_3_6_6 :
    CertifiedSDSWitness [3, 6, 6] 44 8 (flatChunks w19_P_chunks) (flatChunks w19_N_chunks) :=
  checkSDSChunksBool_sound [3, 6, 6] 44 8 w19_P_chunks w19_N_chunks (by decide)

/-- Witness 20/64 (mult_orbit): `SDS(108,87,6,[3,3,12])` from `records/MULT_SDS_108_87_6__3_3_12___E40.log` (`|P|=57, |N|=30`). -/
def w20_P_chunks : List (List Nat) := [[0, 1, 2, 3, 6, 11, 14, 15, 16, 20, 23, 24, 25, 26, 27, 31], [35, 36, 37, 38, 39, 42, 46, 48, 50, 52, 54, 55, 56, 57, 60, 64], [65, 66, 68, 69, 70, 72, 73, 74, 75, 78, 82, 83, 84, 87, 91, 93], [94, 95, 97, 100, 101, 102, 104, 105, 106]]
def w20_N_chunks : List (List Nat) := [[5, 7, 9, 10, 12, 13, 19, 21, 28, 29, 30, 32, 33, 34, 41, 43], [45, 47, 51, 53, 59, 61, 77, 79, 85, 86, 88, 89, 92, 96]]
theorem witness_20_sds_108_87_6_g_3_3_12 :
    CertifiedSDSWitness [3, 3, 12] 87 6 (flatChunks w20_P_chunks) (flatChunks w20_N_chunks) :=
  checkSDSChunksBool_sound [3, 3, 12] 87 6 w20_P_chunks w20_N_chunks (by decide)

/-- Witness 21/64 (mult_orbit): `SDS(108,87,6,[3,6,6])` from `records/MULT_SDS_108_87_6__3_6_6___E34.log` (`|P|=57, |N|=30`). -/
def w21_P_chunks : List (List Nat) := [[0, 1, 2, 3, 4, 8, 9, 13, 15, 17, 18, 19, 25, 26, 27, 28], [30, 32, 34, 35, 38, 40, 41, 43, 46, 48, 49, 50, 51, 52, 54, 57], [58, 61, 68, 69, 71, 73, 75, 77, 78, 79, 80, 83, 86, 88, 89, 90], [92, 94, 95, 96, 97, 99, 101, 103, 104]]
def w21_N_chunks : List (List Nat) := [[6, 10, 11, 12, 21, 23, 29, 33, 36, 42, 45, 47, 55, 56, 59, 60], [62, 64, 65, 66, 67, 70, 72, 81, 82, 84, 93, 100, 105, 106]]
theorem witness_21_sds_108_87_6_g_3_6_6 :
    CertifiedSDSWitness [3, 6, 6] 87 6 (flatChunks w21_P_chunks) (flatChunks w21_N_chunks) :=
  checkSDSChunksBool_sound [3, 6, 6] 87 6 w21_P_chunks w21_N_chunks (by decide)

/-- Witness 22/64 (mult_orbit): `SDS(125,97,72,[5,5,5])` from `records/MULT_SDS_125_97_72__5_5_5____E9.log` (`|P|=96, |N|=1`). -/
def w22_P_chunks : List (List Nat) := [[6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24], [26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 42, 43, 44], [45, 46, 47, 49, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64], [65, 66, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84], [85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 101, 102, 103, 104], [105, 106, 107, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 123, 124]]
def w22_N_chunks : List (List Nat) := [[0]]
theorem witness_22_sds_125_97_72_g_5_5_5 :
    CertifiedSDSWitness [5, 5, 5] 97 72 (flatChunks w22_P_chunks) (flatChunks w22_N_chunks) :=
  checkSDSChunksBool_sound [5, 5, 5] 97 72 w22_P_chunks w22_N_chunks (by decide)

/-- Witness 23/64 (mult_orbit): `SDS(126,46,10,[3,42])` from `records/MULT_SDS_126_46_10__3_42___E36.log` (`|P|=41, |N|=5`). -/
def w23_P_chunks : List (List Nat) := [[0, 1, 3, 8, 9, 10, 11, 14, 22, 23, 26, 28, 29, 33, 42, 43], [46, 47, 50, 56, 63, 68, 69, 75, 81, 82, 83, 84, 85, 87, 92, 98], [99, 100, 101, 106, 107, 110, 111, 118, 119]]
def w23_N_chunks : List (List Nat) := [[27, 45, 64, 65, 117]]
theorem witness_23_sds_126_46_10_g_3_42 :
    CertifiedSDSWitness [3, 42] 46 10 (flatChunks w23_P_chunks) (flatChunks w23_N_chunks) :=
  checkSDSChunksBool_sound [3, 42] 46 10 w23_P_chunks w23_N_chunks (by decide)

/-- Witness 24/64 (mult_orbit): `SDS(128,68,4,[2,4,4,4])` from `records/MULT_SDS_128_68_4__2_4_4_4___E48.log` (`|P|=46, |N|=22`). -/
def w24_P_chunks : List (List Nat) := [[0, 4, 5, 14, 15, 16, 17, 20, 26, 27, 33, 36, 39, 43, 44, 48], [50, 52, 55, 57, 61, 63, 65, 69, 76, 77, 81, 82, 83, 85, 86, 87], [92, 93, 97, 99, 100, 105, 107, 109, 112, 115, 116, 118, 124, 127]]
def w24_N_chunks : List (List Nat) := [[1, 21, 32, 53, 54, 60, 66, 67, 70, 71, 72, 73, 74, 79, 88, 89], [91, 94, 96, 108, 114, 117]]
theorem witness_24_sds_128_68_4_g_2_4_4_4 :
    CertifiedSDSWitness [2, 4, 4, 4] 68 4 (flatChunks w24_P_chunks) (flatChunks w24_N_chunks) :=
  checkSDSChunksBool_sound [2, 4, 4, 4] 68 4 w24_P_chunks w24_N_chunks (by decide)

/-- Witness 25/64 (mult_orbit): `SDS(128,68,4,[2,8,8])` from `records/MULT_SDS_128_68_4__2_8_8___E42.log` (`|P|=46, |N|=22`). -/
def w25_P_chunks : List (List Nat) := [[2, 6, 9, 10, 14, 16, 23, 25, 27, 28, 38, 40, 41, 44, 46, 48], [51, 52, 57, 63, 65, 67, 68, 69, 71, 72, 73, 75, 76, 77, 79, 80], [83, 89, 92, 95, 98, 100, 104, 105, 106, 112, 116, 119, 121, 123]]
def w25_N_chunks : List (List Nat) := [[0, 1, 8, 19, 20, 30, 34, 42, 45, 55, 58, 60, 64, 84, 86, 91], [101, 102, 110, 114, 124, 127]]
theorem witness_25_sds_128_68_4_g_2_8_8 :
    CertifiedSDSWitness [2, 8, 8] 68 4 (flatChunks w25_P_chunks) (flatChunks w25_N_chunks) :=
  checkSDSChunksBool_sound [2, 8, 8] 68 4 w25_P_chunks w25_N_chunks (by decide)

/-- Witness 26/64 (mult_orbit): `SDS(128,68,4,[8,16])` from `records/MULT_SDS_128_68_4__8_16____E30.log` (`|P|=46, |N|=22`). -/
def w26_P_chunks : List (List Nat) := [[1, 3, 5, 7, 13, 14, 17, 20, 22, 23, 26, 31, 34, 35, 36, 38], [39, 41, 46, 50, 51, 52, 53, 58, 59, 77, 78, 83, 84, 85, 86, 90], [95, 97, 98, 100, 101, 102, 105, 110, 113, 114, 116, 119, 122, 123]]
def w26_N_chunks : List (List Nat) := [[2, 6, 19, 21, 32, 33, 37, 49, 55, 65, 66, 67, 69, 70, 71, 81], [87, 96, 99, 103, 115, 117]]
theorem witness_26_sds_128_68_4_g_8_16 :
    CertifiedSDSWitness [8, 16] 68 4 (flatChunks w26_P_chunks) (flatChunks w26_N_chunks) :=
  checkSDSChunksBool_sound [8, 16] 68 4 w26_P_chunks w26_N_chunks (by decide)

/-- Witness 27/64 (mult_orbit): `SDS(128,76,12,[2,4,4,4])` from `records/MULT_SDS_128_76_12__2_4_4_4___E48.log` (`|P|=58, |N|=18`). -/
def w27_P_chunks : List (List Nat) := [[0, 5, 10, 12, 13, 17, 18, 19, 22, 23, 28, 29, 30, 33, 34, 35], [37, 39, 40, 41, 43, 46, 49, 54, 57, 58, 60, 62, 64, 67, 68, 71], [73, 74, 75, 78, 79, 80, 89, 90, 91, 94, 95, 97, 99, 101, 102, 103], [105, 106, 108, 110, 113, 114, 120, 121, 122, 127]]
def w27_N_chunks : List (List Nat) := [[2, 4, 6, 8, 14, 16, 20, 24, 26, 42, 53, 63, 65, 84, 85, 107], [117, 126]]
theorem witness_27_sds_128_76_12_g_2_4_4_4 :
    CertifiedSDSWitness [2, 4, 4, 4] 76 12 (flatChunks w27_P_chunks) (flatChunks w27_N_chunks) :=
  checkSDSChunksBool_sound [2, 4, 4, 4] 76 12 w27_P_chunks w27_N_chunks (by decide)

/-- Witness 28/64 (mult_orbit): `SDS(128,76,12,[2,8,8])` from `records/MULT_SDS_128_76_12__2_8_8___E42.log` (`|P|=58, |N|=18`). -/
def w28_P_chunks : List (List Nat) := [[3, 4, 5, 7, 9, 11, 12, 13, 15, 17, 19, 20, 22, 23, 26, 27], [29, 32, 33, 34, 39, 42, 44, 47, 49, 50, 51, 53, 55, 60, 62, 63], [65, 72, 73, 81, 82, 83, 84, 91, 93, 94, 95, 96, 97, 99, 100, 102], [107, 110, 113, 117, 118, 119, 122, 123, 124, 127]]
def w28_N_chunks : List (List Nat) := [[0, 1, 8, 18, 25, 45, 54, 57, 64, 67, 71, 75, 79, 89, 90, 101], [121, 126]]
theorem witness_28_sds_128_76_12_g_2_8_8 :
    CertifiedSDSWitness [2, 8, 8] 76 12 (flatChunks w28_P_chunks) (flatChunks w28_N_chunks) :=
  checkSDSChunksBool_sound [2, 8, 8] 76 12 w28_P_chunks w28_N_chunks (by decide)

/-- Witness 29/64 (mult_orbit): `SDS(128,88,24,[2,4,4,4])` from `records/MULT_SDS_128_88_24__2_4_4_4___E48.log` (`|P|=72, |N|=16`). -/
def w29_P_chunks : List (List Nat) := [[2, 3, 6, 7, 10, 13, 15, 19, 20, 23, 27, 29, 30, 34, 37, 39], [40, 41, 42, 43, 45, 48, 50, 51, 52, 53, 55, 56, 58, 59, 60, 62], [63, 67, 68, 71, 72, 74, 75, 76, 77, 79, 81, 83, 85, 87, 88, 91], [92, 93, 94, 95, 99, 101, 102, 104, 106, 107, 108, 110, 111, 112, 115, 116], [117, 118, 119, 120, 121, 125, 126, 127]]
def w29_N_chunks : List (List Nat) := [[1, 5, 11, 16, 31, 35, 44, 46, 47, 64, 82, 86, 103, 122, 123, 124]]
theorem witness_29_sds_128_88_24_g_2_4_4_4 :
    CertifiedSDSWitness [2, 4, 4, 4] 88 24 (flatChunks w29_P_chunks) (flatChunks w29_N_chunks) :=
  checkSDSChunksBool_sound [2, 4, 4, 4] 88 24 w29_P_chunks w29_N_chunks (by decide)

/-- Witness 30/64 (mult_orbit): `SDS(128,88,24,[2,8,8])` from `records/MULT_SDS_128_88_24__2_8_8___E44.log` (`|P|=72, |N|=16`). -/
def w30_P_chunks : List (List Nat) := [[0, 1, 2, 4, 5, 6, 10, 12, 13, 14, 16, 18, 19, 23, 25, 28], [29, 30, 32, 33, 34, 35, 36, 39, 41, 42, 43, 44, 45, 47, 48, 51], [52, 53, 54, 55, 57, 58, 65, 68, 69, 72, 76, 77, 80, 86, 89, 90], [91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 105, 107, 108, 110, 111], [112, 114, 116, 117, 121, 123, 126, 127]]
def w30_N_chunks : List (List Nat) := [[8, 9, 37, 38, 40, 46, 64, 66, 70, 73, 74, 78, 98, 104, 106, 109]]
theorem witness_30_sds_128_88_24_g_2_8_8 :
    CertifiedSDSWitness [2, 8, 8] 88 24 (flatChunks w30_P_chunks) (flatChunks w30_N_chunks) :=
  checkSDSChunksBool_sound [2, 8, 8] 88 24 w30_P_chunks w30_N_chunks (by decide)

/-- Witness 31/64 (mult_orbit): `SDS(128,104,40,[2,4,4,4])` from `records/MULT_SDS_128_104_40__2_4_4_4___E48.log` (`|P|=88, |N|=16`). -/
def w31_P_chunks : List (List Nat) := [[1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 23], [24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 38, 39, 40, 42, 43], [46, 48, 49, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 65, 67], [68, 69, 71, 73, 75, 76, 78, 79, 80, 81, 82, 86, 89, 90, 91, 92], [95, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 112, 113], [114, 115, 116, 117, 120, 122, 126, 127]]
def w31_N_chunks : List (List Nat) := [[4, 16, 21, 32, 44, 50, 74, 77, 83, 85, 87, 93, 94, 96, 118, 124]]
theorem witness_31_sds_128_104_40_g_2_4_4_4 :
    CertifiedSDSWitness [2, 4, 4, 4] 104 40 (flatChunks w31_P_chunks) (flatChunks w31_N_chunks) :=
  checkSDSChunksBool_sound [2, 4, 4, 4] 104 40 w31_P_chunks w31_N_chunks (by decide)

/-- Witness 32/64 (mult_orbit): `SDS(162,93,12,[3,3,3,6])` from `records/MULT_SDS_162_93_12__3_3_3_6____E30.log` (`|P|=69, |N|=24`). -/
def w32_P_chunks : List (List Nat) := [[0, 13, 14, 16, 17, 22, 23, 25, 26, 28, 29, 30, 33, 36, 40, 44], [45, 50, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69], [72, 73, 74, 75, 78, 82, 83, 84, 87, 90, 94, 98, 99, 104, 106, 109], [110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 123, 126, 127, 128, 129], [132, 149, 151, 157, 161]]
def w32_N_chunks : List (List Nat) := [[27, 54, 67, 68, 70, 71, 76, 77, 79, 80, 81, 108, 121, 122, 124, 125], [130, 131, 133, 134, 148, 152, 158, 160]]
theorem witness_32_sds_162_93_12_g_3_3_3_6 :
    CertifiedSDSWitness [3, 3, 3, 6] 93 12 (flatChunks w32_P_chunks) (flatChunks w32_N_chunks) :=
  checkSDSChunksBool_sound [3, 3, 3, 6] 93 12 w32_P_chunks w32_N_chunks (by decide)

/-- Witness 33/64 (mult_orbit): `SDS(162,105,24,[3,3,3,6])` from `records/MULT_SDS_162_105_24__3_3_3_6____E30.log` (`|P|=84, |N|=21`). -/
def w33_P_chunks : List (List Nat) := [[0, 4, 5, 7, 8, 10, 11, 12, 15, 19, 20, 21, 24, 27, 40, 41], [43, 44, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 78, 80, 82, 83, 84, 85], [86, 87, 88, 89, 90, 91, 92, 93, 96, 99, 100, 101, 102, 105, 108, 112], [113, 115, 116, 118, 119, 120, 123, 127, 128, 129, 132, 135, 148, 149, 151, 152], [157, 158, 160, 161]]
def w33_N_chunks : List (List Nat) := [[14, 16, 22, 26, 67, 71, 77, 79, 81, 94, 95, 97, 98, 103, 104, 106], [107, 122, 124, 130, 134]]
theorem witness_33_sds_162_105_24_g_3_3_3_6 :
    CertifiedSDSWitness [3, 3, 3, 6] 105 24 (flatChunks w33_P_chunks) (flatChunks w33_N_chunks) :=
  checkSDSChunksBool_sound [3, 3, 3, 6] 105 24 w33_P_chunks w33_N_chunks (by decide)

/-- Witness 34/64 (mult_orbit): `SDS(216,99,18,[6,6,6])` from `records/MULT_SDS_216_99_18__6_6_6___E40.log` (`|P|=81, |N|=18`). -/
def w34_P_chunks : List (List Nat) := [[3, 8, 9, 15, 17, 18, 20, 21, 22, 25, 27, 33, 34, 40, 43, 44], [48, 49, 51, 53, 54, 59, 62, 69, 70, 73, 75, 79, 82, 87, 90, 91], [92, 94, 99, 101, 102, 103, 108, 109, 110, 111, 112, 113, 116, 119, 120, 122], [124, 126, 129, 132, 134, 136, 139, 142, 147, 149, 150, 155, 157, 159, 162, 164], [166, 167, 171, 176, 179, 182, 188, 189, 196, 198, 199, 204, 205, 207, 209, 214], [215]]
def w34_N_chunks : List (List Nat) := [[1, 5, 6, 30, 36, 50, 64, 80, 85, 89, 104, 154, 169, 173, 178, 180], [194, 208]]
theorem witness_34_sds_216_99_18_g_6_6_6 :
    CertifiedSDSWitness [6, 6, 6] 99 18 (flatChunks w34_P_chunks) (flatChunks w34_N_chunks) :=
  checkSDSChunksBool_sound [6, 6, 6] 99 18 w34_P_chunks w34_N_chunks (by decide)

/-- Witness 35/64 (mult_orbit): `SDS(225,161,17,[15,15])` from `records/MULT_SDS_225_161_17__15_15____E15.log` (`|P|=112, |N|=49`). -/
def w35_P_chunks : List (List Nat) := [[3, 6, 7, 9, 11, 12, 13, 14, 18, 21, 22, 24, 26, 27, 28, 29], [33, 36, 37, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 53, 55, 63], [66, 67, 69, 71, 72, 73, 74, 78, 81, 82, 84, 86, 87, 88, 89, 90], [91, 92, 94, 95, 98, 100, 105, 106, 107, 109, 110, 113, 115, 123, 126, 127], [129, 131, 132, 133, 134, 135, 136, 137, 139, 140, 143, 145, 153, 156, 157, 159], [161, 162, 163, 164, 165, 166, 167, 169, 170, 173, 175, 180, 181, 182, 184, 185], [188, 190, 195, 196, 197, 199, 200, 203, 205, 210, 211, 212, 214, 215, 218, 220]]
def w35_N_chunks : List (List Nat) := [[0, 1, 2, 4, 5, 8, 10, 15, 16, 17, 19, 20, 23, 25, 30, 31], [32, 34, 35, 38, 40, 60, 61, 62, 64, 65, 68, 70, 75, 76, 77, 79], [80, 83, 85, 120, 121, 122, 124, 125, 128, 130, 150, 151, 152, 154, 155, 158], [160]]
theorem witness_35_sds_225_161_17_g_15_15 :
    CertifiedSDSWitness [15, 15] 161 17 (flatChunks w35_P_chunks) (flatChunks w35_N_chunks) :=
  checkSDSChunksBool_sound [15, 15] 161 17 w35_P_chunks w35_N_chunks (by decide)

/-- Witness 36/64 (mult_orbit): `SDS(243,82,1,[3,9,9])` from `records/MULT_SDS_243_82_1__3_9_9___E33.log` (`|P|=50, |N|=32`). -/
def w36_P_chunks : List (List Nat) := [[0, 2, 11, 20, 32, 33, 38, 42, 45, 57, 62, 63, 66, 74, 83, 86], [87, 95, 96, 99, 104, 105, 114, 119, 122, 126, 132, 138, 144, 152, 155, 156], [164, 165, 170, 171, 174, 179, 183, 188, 200, 204, 207, 212, 213, 225, 228, 236], [237, 242]]
def w36_N_chunks : List (List Nat) := [[3, 6, 12, 15, 21, 24, 27, 41, 50, 51, 54, 71, 75, 80, 92, 108], [113, 123, 131, 135, 143, 147, 161, 182, 189, 194, 195, 203, 216, 219, 224, 233]]
theorem witness_36_sds_243_82_1_g_3_9_9 :
    CertifiedSDSWitness [3, 9, 9] 82 1 (flatChunks w36_P_chunks) (flatChunks w36_N_chunks) :=
  checkSDSChunksBool_sound [3, 9, 9] 82 1 w36_P_chunks w36_N_chunks (by decide)

/-- Witness 37/64 (mult_orbit): `SDS(243,86,5,[3,9,9])` from `records/MULT_SDS_243_86_5__3_9_9___E38.log` (`|P|=61, |N|=25`). -/
def w37_P_chunks : List (List Nat) := [[0, 3, 6, 9, 12, 15, 21, 24, 27, 31, 32, 43, 44, 45, 51, 54], [63, 67, 68, 69, 75, 78, 81, 87, 96, 100, 101, 105, 108, 115, 116, 121], [122, 123, 126, 135, 139, 140, 141, 144, 147, 159, 165, 172, 173, 174, 183, 189], [195, 207, 211, 212, 214, 215, 216, 219, 222, 225, 231, 238, 239]]
def w37_N_chunks : List (List Nat) := [[30, 36, 60, 72, 84, 90, 91, 92, 93, 99, 102, 117, 120, 150, 153, 168], [171, 177, 181, 182, 186, 198, 210, 234, 240]]
theorem witness_37_sds_243_86_5_g_3_9_9 :
    CertifiedSDSWitness [3, 9, 9] 86 5 (flatChunks w37_P_chunks) (flatChunks w37_N_chunks) :=
  checkSDSChunksBool_sound [3, 9, 9] 86 5 w37_P_chunks w37_N_chunks (by decide)

/-- Witness 38/64 (cyclotomic): `SDS(243,89,8,[3,3,3,3,3])` from `records/CYCLO_SDS_243_89_8__3_3_3_3_3___e22.log` (`|P|=67, |N|=22`). -/
def w38_P_chunks : List (List Nat) := [[0, 5, 6, 12, 15, 23, 26, 27, 29, 41, 42, 43, 44, 46, 49, 50], [51, 52, 57, 59, 60, 62, 67, 69, 73, 84, 99, 107, 109, 110, 120, 125], [127, 137, 145, 146, 148, 150, 152, 161, 166, 169, 172, 179, 181, 182, 183, 185], [186, 189, 191, 192, 194, 196, 197, 199, 201, 203, 212, 213, 216, 220, 222, 224], [233, 241, 242]]
def w38_N_chunks : List (List Nat) := [[4, 39, 40, 58, 63, 64, 74, 85, 88, 98, 114, 119, 144, 162, 176, 188], [195, 198, 228, 230, 231, 237]]
theorem witness_38_sds_243_89_8_g_3_3_3_3_3 :
    CertifiedSDSWitness [3, 3, 3, 3, 3] 89 8 (flatChunks w38_P_chunks) (flatChunks w38_N_chunks) :=
  checkSDSChunksBool_sound [3, 3, 3, 3, 3] 89 8 w38_P_chunks w38_N_chunks (by decide)

/-- Witness 39/64 (mult_orbit): `SDS(243,102,21,[3,9,9])` from `records/MULT_SDS_243_102_21__3_9_9___E38.log` (`|P|=87, |N|=15`). -/
def w39_P_chunks : List (List Nat) := [[0, 6, 15, 24, 30, 34, 35, 36, 37, 38, 40, 41, 42, 49, 50, 54], [58, 59, 60, 63, 66, 69, 73, 74, 78, 84, 85, 86, 87, 93, 94, 95], [96, 99, 102, 103, 104, 105, 112, 113, 114, 117, 118, 119, 120, 130, 131, 133], [134, 135, 138, 141, 144, 150, 154, 155, 157, 158, 159, 169, 170, 171, 178, 179], [187, 188, 193, 194, 198, 199, 200, 202, 203, 205, 206, 210, 213, 216, 222, 225], [229, 230, 231, 235, 236, 237, 240]]
def w39_N_chunks : List (List Nat) := [[18, 31, 32, 72, 90, 121, 122, 153, 162, 168, 177, 186, 211, 212, 234]]
theorem witness_39_sds_243_102_21_g_3_9_9 :
    CertifiedSDSWitness [3, 9, 9] 102 21 (flatChunks w39_P_chunks) (flatChunks w39_N_chunks) :=
  checkSDSChunksBool_sound [3, 9, 9] 102 21 w39_P_chunks w39_N_chunks (by decide)

/-- Witness 40/64 (mult_orbit): `SDS(243,114,33,[3,9,9])` from `records/MULT_SDS_243_114_33__3_9_9___E38.log` (`|P|=102, |N|=12`). -/
def w40_P_chunks : List (List Nat) := [[6, 10, 11, 15, 18, 24, 30, 33, 36, 37, 38, 40, 41, 49, 50, 52], [53, 54, 57, 61, 62, 63, 70, 71, 73, 74, 76, 77, 79, 80, 82, 83], [84, 85, 86, 87, 90, 93, 94, 95, 96, 102, 103, 104, 105, 112, 113, 117], [118, 119, 120, 124, 125, 130, 131, 132, 135, 142, 143, 144, 148, 149, 151, 152], [154, 155, 156, 160, 161, 162, 169, 170, 178, 179, 181, 182, 187, 188, 193, 194], [196, 197, 198, 199, 200, 202, 203, 204, 210, 216, 220, 221, 223, 224, 225, 228], [232, 233, 235, 236, 241, 242]]
def w40_N_chunks : List (List Nat) := [[31, 32, 72, 121, 122, 153, 168, 177, 186, 211, 212, 234]]
theorem witness_40_sds_243_114_33_g_3_9_9 :
    CertifiedSDSWitness [3, 9, 9] 114 33 (flatChunks w40_P_chunks) (flatChunks w40_N_chunks) :=
  checkSDSChunksBool_sound [3, 9, 9] 114 33 w40_P_chunks w40_N_chunks (by decide)

/-- Witness 41/64 (cyclotomic): `SDS(243,121,40,[3,3,3,3,3])` from `records/CYCLO_SDS_243_121_40__3_3_3_3_3___e22.log` (`|P|=110, |N|=11`). -/
def w41_P_chunks : List (List Nat) := [[3, 4, 5, 7, 13, 15, 16, 18, 22, 23, 30, 31, 33, 34, 35, 40], [41, 43, 49, 50, 53, 54, 57, 62, 63, 64, 65, 66, 67, 68, 69, 70], [71, 73, 74, 75, 76, 78, 81, 82, 84, 86, 89, 92, 96, 97, 99, 101], [103, 106, 107, 108, 112, 114, 119, 121, 125, 126, 130, 132, 133, 136, 137, 138], [140, 142, 144, 147, 148, 150, 151, 152, 153, 155, 156, 160, 161, 166, 167, 168], [170, 171, 175, 177, 180, 181, 184, 186, 188, 191, 193, 194, 199, 201, 203, 208], [211, 212, 213, 214, 215, 217, 218, 220, 226, 231, 232, 237, 238, 242]]
def w41_N_chunks : List (List Nat) := [[39, 58, 85, 88, 98, 162, 176, 195, 198, 228, 230]]
theorem witness_41_sds_243_121_40_g_3_3_3_3_3 :
    CertifiedSDSWitness [3, 3, 3, 3, 3] 121 40 (flatChunks w41_P_chunks) (flatChunks w41_N_chunks) :=
  checkSDSChunksBool_sound [3, 3, 3, 3, 3] 121 40 w41_P_chunks w41_N_chunks (by decide)

/-- Witness 42/64 (cyclotomic): `SDS(243,166,85,[3,3,3,3,3])` from `records/CYCLO_SDS_243_166_85__3_3_3_3_3___e22.log` (`|P|=155, |N|=11`). -/
def w42_P_chunks : List (List Nat) := [[0, 1, 2, 4, 5, 9, 10, 12, 13, 14, 17, 20, 21, 23, 24, 25], [26, 27, 29, 32, 33, 35, 36, 38, 39, 40, 44, 46, 48, 49, 50, 51], [54, 55, 57, 58, 61, 62, 63, 64, 65, 66, 67, 71, 72, 74, 76, 77], [78, 79, 81, 84, 85, 86, 87, 88, 89, 90, 91, 93, 98, 99, 100, 102], [106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 119, 120, 121, 122, 125, 127], [128, 130, 131, 132, 133, 135, 136, 138, 139, 141, 142, 143, 144, 145, 146, 148], [149, 151, 152, 153, 154, 155, 157, 159, 162, 164, 165, 166, 167, 168, 169, 170], [173, 176, 181, 182, 184, 188, 189, 190, 191, 192, 194, 195, 197, 198, 199, 200], [202, 203, 204, 206, 208, 209, 210, 211, 212, 213, 217, 218, 221, 222, 223, 224], [225, 227, 228, 230, 231, 233, 237, 238, 240, 241, 242]]
def w42_N_chunks : List (List Nat) := [[6, 42, 52, 59, 60, 172, 179, 183, 185, 196, 216]]
theorem witness_42_sds_243_166_85_g_3_3_3_3_3 :
    CertifiedSDSWitness [3, 3, 3, 3, 3] 166 85 (flatChunks w42_P_chunks) (flatChunks w42_N_chunks) :=
  checkSDSChunksBool_sound [3, 3, 3, 3, 3] 166 85 w42_P_chunks w42_N_chunks (by decide)

/-- Witness 43/64 (cyclotomic): `SDS(243,177,96,[3,3,3,3,3])` from `records/CYCLO_SDS_243_177_96__3_3_3_3_3___e22.log` (`|P|=165, |N|=12`). -/
def w43_P_chunks : List (List Nat) := [[2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 20], [21, 22, 23, 29, 30, 31, 33, 34, 35, 37, 38, 40, 41, 42, 43, 45], [47, 48, 50, 52, 53, 54, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68], [69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 86, 89], [90, 92, 93, 94, 96, 97, 99, 101, 102, 103, 106, 107, 108, 112, 113, 114], [115, 116, 119, 120, 121, 123, 126, 127, 128, 129, 130, 131, 132, 133, 136, 137], [138, 140, 142, 143, 144, 145, 147, 148, 149, 150, 151, 153, 154, 155, 156, 159], [160, 161, 164, 165, 167, 168, 170, 171, 172, 173, 175, 177, 179, 180, 181, 182], [183, 184, 185, 186, 188, 189, 190, 192, 193, 196, 197, 201, 202, 203, 204, 206], [207, 208, 210, 211, 213, 214, 215, 216, 217, 218, 219, 220, 222, 225, 226, 231], [232, 235, 237, 238, 241]]
def w43_N_chunks : List (List Nat) := [[0, 19, 28, 95, 104, 117, 118, 124, 134, 163, 174, 205]]
theorem witness_43_sds_243_177_96_g_3_3_3_3_3 :
    CertifiedSDSWitness [3, 3, 3, 3, 3] 177 96 (flatChunks w43_P_chunks) (flatChunks w43_N_chunks) :=
  checkSDSChunksBool_sound [3, 3, 3, 3, 3] 177 96 w43_P_chunks w43_N_chunks (by decide)

/-- Witness 44/64 (cyclotomic): `SDS(256,66,2,[2,2,2,2,2,2,2,2])` from `records/CYCLO_SDS_256_66_2__2_2_2_2_2_2_2_2___e51.log` (`|P|=45, |N|=21`). -/
def w44_P_chunks : List (List Nat) := [[1, 14, 15, 23, 24, 34, 46, 49, 51, 73, 75, 77, 80, 81, 85, 94], [99, 103, 116, 120, 123, 128, 129, 136, 139, 140, 150, 158, 159, 180, 184, 187], [189, 192, 198, 205, 213, 220, 226, 230, 239, 244, 246, 247, 248]]
def w44_N_chunks : List (List Nat) := [[0, 25, 27, 37, 45, 55, 56, 57, 61, 72, 104, 111, 121, 141, 153, 162], [165, 194, 196, 201, 235]]
theorem witness_44_sds_256_66_2_g_2_2_2_2_2_2_2_2 :
    CertifiedSDSWitness [2, 2, 2, 2, 2, 2, 2, 2] 66 2 (flatChunks w44_P_chunks) (flatChunks w44_N_chunks) :=
  checkSDSChunksBool_sound [2, 2, 2, 2, 2, 2, 2, 2] 66 2 w44_P_chunks w44_N_chunks (by decide)

/-- Witness 45/64 (mult_orbit): `SDS(256,66,2,[4,4,4,4])` from `records/MULT_SDS_256_66_2__4_4_4_4____E24.log` (`|P|=45, |N|=21`). -/
def w45_P_chunks : List (List Nat) := [[0, 1, 3, 4, 10, 12, 16, 26, 38, 40, 46, 48, 58, 64, 98, 102], [104, 106, 110, 130, 134, 137, 139, 142, 152, 153, 154, 155, 160, 161, 163, 166], [169, 171, 174, 184, 185, 186, 187, 192, 226, 230, 232, 234, 238]]
def w45_N_chunks : List (List Nat) := [[6, 14, 18, 24, 33, 35, 42, 50, 56, 72, 96, 129, 131, 132, 138, 140], [162, 168, 170, 200, 224]]
theorem witness_45_sds_256_66_2_g_4_4_4_4 :
    CertifiedSDSWitness [4, 4, 4, 4] 66 2 (flatChunks w45_P_chunks) (flatChunks w45_N_chunks) :=
  checkSDSChunksBool_sound [4, 4, 4, 4] 66 2 w45_P_chunks w45_N_chunks (by decide)

/-- Witness 46/64 (cyclotomic): `SDS(256,70,6,[2,2,2,2,2,2,2,2])` from `records/CYCLO_SDS_256_70_6__2_2_2_2_2_2_2_2___e51.log` (`|P|=55, |N|=15`). -/
def w46_P_chunks : List (List Nat) := [[3, 10, 13, 15, 16, 18, 24, 26, 33, 39, 41, 42, 43, 46, 59, 66], [76, 82, 83, 87, 88, 91, 101, 107, 108, 114, 116, 117, 127, 129, 130, 131], [135, 140, 148, 151, 155, 159, 169, 182, 185, 198, 203, 208, 211, 215, 218, 221], [224, 233, 236, 239, 242, 246, 255]]
def w46_N_chunks : List (List Nat) := [[7, 19, 36, 68, 113, 142, 143, 146, 160, 163, 166, 174, 178, 193, 238]]
theorem witness_46_sds_256_70_6_g_2_2_2_2_2_2_2_2 :
    CertifiedSDSWitness [2, 2, 2, 2, 2, 2, 2, 2] 70 6 (flatChunks w46_P_chunks) (flatChunks w46_N_chunks) :=
  checkSDSChunksBool_sound [2, 2, 2, 2, 2, 2, 2, 2] 70 6 w46_P_chunks w46_N_chunks (by decide)

/-- Witness 47/64 (mult_orbit): `SDS(256,70,6,[16,16])` from `records/MULT_SDS_256_70_6__16_16____E29.log` (`|P|=55, |N|=15`). -/
def w47_P_chunks : List (List Nat) := [[2, 4, 6, 10, 12, 14, 23, 30, 32, 38, 39, 42, 44, 47, 53, 58], [64, 70, 76, 78, 83, 86, 96, 98, 100, 101, 109, 110, 113, 114, 136, 158], [159, 160, 162, 163, 171, 172, 174, 186, 189, 192, 194, 196, 202, 214, 219, 224], [225, 228, 230, 233, 234, 242, 249]]
def w47_N_chunks : List (List Nat) := [[0, 8, 34, 40, 102, 104, 128, 130, 134, 138, 142, 168, 170, 232, 238]]
theorem witness_47_sds_256_70_6_g_16_16 :
    CertifiedSDSWitness [16, 16] 70 6 (flatChunks w47_P_chunks) (flatChunks w47_N_chunks) :=
  checkSDSChunksBool_sound [16, 16] 70 6 w47_P_chunks w47_N_chunks (by decide)

/-- Witness 48/64 (cyclotomic): `SDS(256,76,12,[2,2,2,2,2,2,2,2])` from `records/CYCLO_SDS_256_76_12__2_2_2_2_2_2_2_2___e51.log` (`|P|=66, |N|=10`). -/
def w48_P_chunks : List (List Nat) := [[0, 1, 4, 9, 13, 19, 22, 33, 41, 46, 59, 62, 63, 69, 71, 77], [79, 84, 86, 89, 92, 95, 100, 103, 106, 107, 108, 114, 115, 119, 129, 130], [131, 134, 135, 142, 145, 147, 148, 150, 152, 155, 157, 159, 177, 178, 183, 186], [189, 193, 197, 198, 199, 204, 208, 216, 217, 224, 225, 237, 238, 242, 246, 250], [252, 253]]
def w48_N_chunks : List (List Nat) := [[5, 8, 17, 40, 44, 64, 138, 156, 171, 229]]
theorem witness_48_sds_256_76_12_g_2_2_2_2_2_2_2_2 :
    CertifiedSDSWitness [2, 2, 2, 2, 2, 2, 2, 2] 76 12 (flatChunks w48_P_chunks) (flatChunks w48_N_chunks) :=
  checkSDSChunksBool_sound [2, 2, 2, 2, 2, 2, 2, 2] 76 12 w48_P_chunks w48_N_chunks (by decide)

/-- Witness 49/64 (mult_orbit): `SDS(256,76,12,[4,4,4,4])` from `records/MULT_SDS_256_76_12__4_4_4_4___E40.log` (`|P|=66, |N|=10`). -/
def w49_P_chunks : List (List Nat) := [[0, 6, 10, 14, 17, 24, 31, 37, 38, 40, 46, 47, 51, 53, 56, 68], [73, 77, 82, 83, 86, 89, 90, 96, 98, 101, 102, 105, 110, 124, 129, 130], [131, 137, 139, 148, 149, 150, 152, 153, 155, 160, 165, 170, 175, 184, 185, 187], [188, 190, 191, 199, 203, 204, 212, 224, 226, 230, 235, 238, 239, 241, 242, 250], [251, 254]]
def w49_N_chunks : List (List Nat) := [[19, 34, 49, 76, 95, 125, 136, 196, 215, 245]]
theorem witness_49_sds_256_76_12_g_4_4_4_4 :
    CertifiedSDSWitness [4, 4, 4, 4] 76 12 (flatChunks w49_P_chunks) (flatChunks w49_N_chunks) :=
  checkSDSChunksBool_sound [4, 4, 4, 4] 76 12 w49_P_chunks w49_N_chunks (by decide)

/-- Witness 50/64 (mult_orbit): `SDS(256,84,20,[4,4,4,4])` from `records/MULT_SDS_256_84_20__4_4_4_4___E40.log` (`|P|=78, |N|=6`). -/
def w50_P_chunks : List (List Nat) := [[1, 2, 3, 4, 8, 9, 11, 12, 16, 23, 25, 27, 30, 32, 34, 36], [44, 48, 54, 57, 59, 61, 64, 66, 70, 78, 79, 87, 92, 93, 99, 100], [103, 107, 108, 113, 117, 118, 120, 122, 123, 127, 128, 135, 136, 141, 144, 145], [147, 157, 158, 167, 173, 176, 177, 179, 182, 183, 192, 194, 197, 198, 206, 211], [213, 216, 217, 218, 222, 223, 225, 228, 233, 236, 237, 244, 247, 253]]
def w50_N_chunks : List (List Nat) := [[0, 42, 138, 162, 168, 170]]
theorem witness_50_sds_256_84_20_g_4_4_4_4 :
    CertifiedSDSWitness [4, 4, 4, 4] 84 20 (flatChunks w50_P_chunks) (flatChunks w50_N_chunks) :=
  checkSDSChunksBool_sound [4, 4, 4, 4] 84 20 w50_P_chunks w50_N_chunks (by decide)

/-- Witness 51/64 (mult_orbit): `SDS(256,106,42,[4,4,4,4])` from `records/MULT_SDS_256_106_42__4_4_4_4___E40.log` (`|P|=105, |N|=1`). -/
def w51_P_chunks : List (List Nat) := [[2, 8, 10, 18, 19, 21, 22, 26, 30, 32, 33, 35, 37, 39, 40, 41], [43, 45, 47, 49, 50, 54, 58, 62, 63, 69, 72, 73, 74, 75, 76, 81], [82, 84, 85, 88, 95, 97, 99, 102, 103, 104, 106, 114, 118, 119, 120, 123], [125, 128, 130, 132, 133, 134, 135, 140, 141, 142, 143, 146, 148, 153, 154, 156], [157, 160, 161, 163, 164, 166, 169, 170, 171, 172, 174, 178, 180, 183, 186, 187], [188, 196, 200, 201, 202, 203, 207, 210, 215, 216, 217, 221, 222, 225, 227, 232], [234, 237, 238, 242, 243, 245, 248, 252, 255]]
def w51_N_chunks : List (List Nat) := [[0]]
theorem witness_51_sds_256_106_42_g_4_4_4_4 :
    CertifiedSDSWitness [4, 4, 4, 4] 106 42 (flatChunks w51_P_chunks) (flatChunks w51_N_chunks) :=
  checkSDSChunksBool_sound [4, 4, 4, 4] 106 42 w51_P_chunks w51_N_chunks (by decide)

/-- Witness 52/64 (cyclotomic): `SDS(256,154,90,[2,2,2,2,2,2,2,2])` from `records/CYCLO_SDS_256_154_90__2_2_2_2_2_2_2_2___e5.log` (`|P|=153, |N|=1`). -/
def w52_P_chunks : List (List Nat) := [[2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 19, 21, 23, 26, 27, 28], [31, 33, 36, 37, 38, 39, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54], [56, 57, 58, 61, 62, 64, 66, 68, 69, 71, 72, 75, 76, 77, 78, 80], [85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99, 100, 102, 103, 104], [105, 106, 107, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124], [125, 128, 130, 131, 134, 135, 136, 137, 139, 140, 141, 142, 143, 145, 149, 151], [154, 155, 156, 157, 159, 160, 162, 164, 167, 168, 169, 170, 172, 174, 175, 176], [178, 186, 187, 189, 191, 192, 195, 197, 199, 200, 201, 202, 204, 205, 206, 210], [211, 214, 215, 220, 223, 229, 230, 231, 232, 233, 234, 235, 236, 240, 241, 242], [243, 244, 246, 247, 249, 250, 251, 252, 255]]
def w52_N_chunks : List (List Nat) := [[0]]
theorem witness_52_sds_256_154_90_g_2_2_2_2_2_2_2_2 :
    CertifiedSDSWitness [2, 2, 2, 2, 2, 2, 2, 2] 154 90 (flatChunks w52_P_chunks) (flatChunks w52_N_chunks) :=
  checkSDSChunksBool_sound [2, 2, 2, 2, 2, 2, 2, 2] 154 90 w52_P_chunks w52_N_chunks (by decide)

/-- Witness 53/64 (cyclotomic): `SDS(256,196,132,[2,2,2,2,2,2,2,2])` from `records/CYCLO_SDS_256_196_132__2_2_2_2_2_2_2_2___e51.log` (`|P|=190, |N|=6`). -/
def w53_P_chunks : List (List Nat) := [[1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21], [22, 23, 24, 25, 26, 29, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41], [42, 43, 45, 46, 47, 48, 49, 52, 54, 55, 58, 59, 60, 61, 62, 64], [65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83], [85, 87, 88, 90, 91, 92, 96, 99, 101, 102, 103, 105, 107, 109, 110, 111], [112, 113, 114, 115, 116, 117, 118, 122, 123, 125, 126, 127, 128, 129, 130, 132], [135, 136, 139, 140, 142, 143, 144, 145, 146, 147, 149, 150, 151, 153, 156, 157], [158, 159, 160, 161, 162, 163, 164, 166, 168, 169, 172, 173, 174, 175, 178, 180], [182, 184, 185, 186, 187, 188, 189, 190, 191, 193, 198, 199, 200, 201, 203, 204], [205, 207, 208, 209, 210, 211, 212, 214, 215, 217, 218, 219, 220, 221, 222, 223], [225, 226, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241], [242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]]
def w53_N_chunks : List (List Nat) := [[0, 20, 32, 78, 176, 202]]
theorem witness_53_sds_256_196_132_g_2_2_2_2_2_2_2_2 :
    CertifiedSDSWitness [2, 2, 2, 2, 2, 2, 2, 2] 196 132 (flatChunks w53_P_chunks) (flatChunks w53_N_chunks) :=
  checkSDSChunksBool_sound [2, 2, 2, 2, 2, 2, 2, 2] 196 132 w53_P_chunks w53_N_chunks (by decide)

/-- Witness 54/64 (mult_orbit): `SDS(256,196,132,[4,4,4,4])` from `records/MULT_SDS_256_196_132__4_4_4_4___E40.log` (`|P|=190, |N|=6`). -/
def w54_P_chunks : List (List Nat) := [[5, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 25, 26, 27, 29, 30], [31, 33, 34, 35, 36, 37, 38, 40, 41, 43, 44, 46, 47, 49, 50, 51], [53, 54, 55, 57, 58, 59, 60, 62, 63, 65, 66, 68, 69, 70, 71, 72], [73, 74, 76, 77, 78, 80, 81, 82, 83, 84, 87, 88, 90, 91, 93, 94], [95, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 111, 115, 116], [117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 130, 132, 133, 134, 135, 136], [137, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153, 154], [157, 158, 159, 160, 161, 163, 164, 165, 166, 167, 169, 171, 172, 173, 174, 175], [176, 177, 178, 179, 181, 182, 183, 184, 186, 187, 188, 189, 190, 194, 195, 196], [198, 199, 200, 202, 203, 204, 205, 206, 207, 209, 212, 213, 214, 215, 216, 217], [218, 219, 220, 222, 223, 225, 226, 227, 228, 229, 231, 232, 233, 234, 235, 236], [237, 238, 240, 241, 242, 243, 245, 246, 247, 248, 249, 250, 252, 253]]
def w54_N_chunks : List (List Nat) := [[0, 110, 155, 170, 185, 230]]
theorem witness_54_sds_256_196_132_g_4_4_4_4 :
    CertifiedSDSWitness [4, 4, 4, 4] 196 132 (flatChunks w54_P_chunks) (flatChunks w54_N_chunks) :=
  checkSDSChunksBool_sound [4, 4, 4, 4] 196 132 w54_P_chunks w54_N_chunks (by decide)

/-- Witness 55/64 (cyclotomic): `SDS(256,220,156,[2,2,2,2,2,2,2,2])` from `records/CYCLO_SDS_256_220_156__2_2_2_2_2_2_2_2___e51.log` (`|P|=210, |N|=10`). -/
def w55_P_chunks : List (List Nat) := [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18], [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36], [37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 49, 50, 53, 54, 56, 57], [60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 78, 79], [80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97], [98, 99, 100, 101, 102, 104, 106, 108, 109, 110, 112, 113, 115, 116, 117, 118], [119, 121, 122, 123, 124, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138], [139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155], [156, 157, 158, 159, 160, 161, 162, 163, 165, 166, 167, 168, 169, 170, 171, 172], [173, 174, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 188, 190, 193], [194, 195, 196, 197, 198, 199, 201, 202, 203, 204, 206, 209, 210, 211, 214, 215], [216, 217, 218, 219, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 233], [235, 236, 237, 238, 239, 240, 241, 243, 245, 246, 247, 248, 249, 250, 251, 252], [253, 255]]
def w55_N_chunks : List (List Nat) := [[30, 48, 51, 94, 105, 120, 175, 192, 213, 232]]
theorem witness_55_sds_256_220_156_g_2_2_2_2_2_2_2_2 :
    CertifiedSDSWitness [2, 2, 2, 2, 2, 2, 2, 2] 220 156 (flatChunks w55_P_chunks) (flatChunks w55_N_chunks) :=
  checkSDSChunksBool_sound [2, 2, 2, 2, 2, 2, 2, 2] 220 156 w55_P_chunks w55_N_chunks (by decide)

/-- Witness 56/64 (mult_orbit): `SDS(285,213,17,[285])` from `records/MULT_SDS_285_213_17__285____E15.log` (`|P|=142, |N|=71`). -/
def w56_P_chunks : List (List Nat) := [[0, 1, 4, 5, 6, 9, 13, 14, 16, 17, 20, 22, 23, 24, 25, 29], [30, 35, 36, 37, 39, 41, 42, 45, 47, 49, 52, 54, 55, 56, 59, 61], [62, 63, 64, 66, 67, 68, 71, 77, 80, 81, 83, 85, 86, 87, 88, 89], [92, 93, 95, 96, 97, 99, 100, 102, 103, 106, 111, 115, 116, 120, 121, 123], [125, 127, 130, 133, 137, 138, 139, 140, 144, 146, 148, 150, 153, 156, 158, 159], [164, 168, 169, 175, 177, 179, 180, 182, 188, 190, 193, 195, 196, 197, 199, 201], [202, 207, 208, 209, 210, 213, 214, 215, 216, 217, 218, 220, 221, 223, 224, 225], [226, 229, 233, 234, 235, 236, 237, 238, 244, 245, 247, 248, 252, 256, 258, 262], [263, 264, 266, 267, 268, 269, 270, 271, 272, 273, 275, 281, 282, 284]]
def w56_N_chunks : List (List Nat) := [[7, 10, 11, 15, 19, 26, 28, 38, 40, 43, 44, 50, 57, 58, 60, 65], [70, 73, 74, 75, 76, 82, 90, 101, 104, 105, 110, 112, 114, 118, 119, 131], [134, 135, 142, 145, 149, 152, 155, 157, 160, 161, 163, 165, 170, 171, 172, 176], [178, 185, 187, 191, 194, 200, 205, 206, 228, 230, 232, 239, 240, 250, 251, 253], [254, 255, 260, 265, 277, 280, 283]]
theorem witness_56_sds_285_213_17_g_285 :
    CertifiedSDSWitness [285] 213 17 (flatChunks w56_P_chunks) (flatChunks w56_N_chunks) :=
  checkSDSChunksBool_sound [285] 213 17 w56_P_chunks w56_N_chunks (by decide)

/-- Witness 57/64 (cyclotomic): `SDS(343,58,9,[7,7,7])` from `records/CYCLO_SDS_343_58_9__7_7_7___e18.log` (`|P|=57, |N|=1`). -/
def w57_P_chunks : List (List Nat) := [[1, 15, 18, 22, 31, 36, 40, 42, 49, 57, 60, 73, 82, 89, 96, 106], [112, 121, 132, 139, 140, 141, 148, 149, 159, 160, 167, 175, 185, 197, 200, 207], [213, 215, 218, 219, 220, 221, 225, 230, 235, 237, 238, 251, 254, 275, 281, 282], [287, 290, 295, 312, 329, 330, 331, 332, 334]]
def w57_N_chunks : List (List Nat) := [[0]]
theorem witness_57_sds_343_58_9_g_7_7_7 :
    CertifiedSDSWitness [7, 7, 7] 58 9 (flatChunks w57_P_chunks) (flatChunks w57_N_chunks) :=
  checkSDSChunksBool_sound [7, 7, 7] 58 9 w57_P_chunks w57_N_chunks (by decide)

/-- Witness 58/64 (cyclotomic): `SDS(343,115,17,[7,7,7])` from `records/CYCLO_SDS_343_115_17__7_7_7___e18.log` (`|P|=96, |N|=19`). -/
def w58_P_chunks : List (List Nat) := [[0, 3, 6, 8, 16, 27, 29, 38, 41, 45, 59, 63, 65, 67, 68, 72], [76, 84, 87, 90, 91, 92, 93, 95, 98, 104, 107, 109, 113, 114, 117, 118], [120, 122, 124, 127, 130, 145, 150, 154, 157, 161, 162, 164, 166, 169, 172, 174], [178, 180, 181, 186, 188, 191, 192, 201, 203, 208, 209, 211, 214, 217, 227, 231], [232, 233, 240, 242, 243, 245, 250, 252, 256, 257, 258, 267, 269, 271, 272, 277], [278, 283, 284, 285, 286, 289, 294, 301, 304, 306, 307, 308, 310, 327, 339, 342]]
def w58_N_chunks : List (List Nat) := [[1, 15, 40, 149, 159, 185, 200, 207, 213, 225, 230, 235, 237, 254, 275, 281], [312, 329, 331]]
theorem witness_58_sds_343_115_17_g_7_7_7 :
    CertifiedSDSWitness [7, 7, 7] 115 17 (flatChunks w58_P_chunks) (flatChunks w58_N_chunks) :=
  checkSDSChunksBool_sound [7, 7, 7] 115 17 w58_P_chunks w58_N_chunks (by decide)

/-- Witness 59/64 (cyclotomic): `SDS(343,199,3,[7,7,7])` from `records/CYCLO_SDS_343_199_3__7_7_7___e38.log` (`|P|=117, |N|=82`). -/
def w59_P_chunks : List (List Nat) := [[1, 2, 4, 7, 11, 12, 14, 15, 17, 26, 28, 30, 34, 41, 45, 49], [53, 55, 59, 60, 62, 63, 68, 69, 71, 73, 78, 85, 88, 92, 97, 98], [99, 103, 107, 113, 117, 118, 120, 121, 126, 129, 131, 135, 138, 142, 146, 147], [148, 151, 152, 154, 156, 157, 160, 161, 170, 172, 175, 177, 179, 180, 190, 191], [192, 196, 198, 199, 203, 206, 209, 214, 220, 221, 226, 227, 229, 235, 236, 240], [242, 245, 247, 249, 251, 252, 259, 260, 261, 265, 267, 270, 271, 273, 274, 276], [278, 281, 282, 294, 295, 296, 297, 301, 302, 304, 305, 308, 312, 313, 314, 322], [331, 333, 335, 337, 340]]
def w59_N_chunks : List (List Nat) := [[0, 8, 9, 10, 16, 18, 20, 23, 24, 25, 27, 29, 32, 33, 36, 37], [38, 40, 43, 46, 47, 48, 50, 52, 65, 75, 76, 77, 80, 89, 96, 100], [104, 105, 111, 122, 130, 136, 143, 145, 153, 155, 162, 165, 166, 167, 171, 176], [182, 186, 195, 200, 201, 204, 210, 215, 223, 234, 237, 244, 248, 254, 255, 256], [258, 263, 269, 277, 285, 287, 289, 299, 303, 310, 315, 316, 323, 324, 325, 327], [334, 342]]
theorem witness_59_sds_343_199_3_g_7_7_7 :
    CertifiedSDSWitness [7, 7, 7] 199 3 (flatChunks w59_P_chunks) (flatChunks w59_N_chunks) :=
  checkSDSChunksBool_sound [7, 7, 7] 199 3 w59_P_chunks w59_N_chunks (by decide)

/-- Witness 60/64 (cyclotomic): `SDS(343,207,11,[7,7,7])` from `records/CYCLO_SDS_343_207_11__7_7_7___e38.log` (`|P|=135, |N|=72`). -/
def w60_P_chunks : List (List Nat) := [[3, 5, 6, 8, 16, 24, 26, 32, 40, 41, 45, 48, 50, 53, 54, 55], [56, 58, 60, 61, 62, 65, 68, 71, 72, 73, 76, 77, 79, 80, 82, 86], [87, 89, 91, 96, 99, 100, 101, 103, 105, 108, 109, 111, 112, 113, 115, 116], [117, 122, 123, 125, 129, 130, 133, 136, 142, 144, 145, 146, 147, 150, 155, 163], [164, 165, 167, 173, 174, 176, 178, 182, 183, 184, 188, 194, 195, 198, 199, 200], [202, 204, 209, 210, 211, 215, 216, 217, 223, 224, 225, 226, 227, 230, 232, 234], [235, 236, 239, 243, 244, 245, 250, 253, 254, 255, 257, 263, 264, 269, 272, 277], [283, 286, 287, 288, 290, 291, 294, 300, 303, 307, 310, 315, 317, 319, 320, 323], [326, 327, 328, 332, 334, 339, 341]]
def w60_N_chunks : List (List Nat) := [[7, 10, 14, 20, 22, 27, 28, 33, 38, 39, 44, 47, 63, 64, 69, 78], [84, 85, 90, 94, 95, 97, 107, 119, 121, 124, 126, 128, 131, 134, 138, 139], [154, 159, 161, 162, 170, 177, 181, 187, 191, 192, 203, 206, 207, 214, 219, 220], [222, 238, 241, 242, 252, 256, 260, 262, 267, 271, 273, 279, 281, 293, 305, 306], [308, 311, 318, 322, 324, 333, 335, 340]]
theorem witness_60_sds_343_207_11_g_7_7_7 :
    CertifiedSDSWitness [7, 7, 7] 207 11 (flatChunks w60_P_chunks) (flatChunks w60_N_chunks) :=
  checkSDSChunksBool_sound [7, 7, 7] 207 11 w60_P_chunks w60_N_chunks (by decide)

/-- Witness 61/64 (cyclotomic): `SDS(343,247,51,[7,7,7])` from `records/CYCLO_SDS_343_247_51__7_7_7___e18.log` (`|P|=190, |N|=57`). -/
def w61_P_chunks : List (List Nat) := [[3, 5, 6, 7, 8, 9, 16, 18, 20, 25, 26, 27, 29, 32, 34, 38], [41, 45, 47, 49, 52, 55, 57, 59, 60, 62, 63, 65, 66, 67, 68, 69], [70, 72, 74, 76, 78, 79, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95], [98, 99, 104, 105, 107, 109, 113, 114, 117, 118, 119, 120, 121, 122, 124, 125], [126, 127, 129, 130, 132, 133, 134, 135, 137, 140, 141, 144, 145, 147, 150, 153], [154, 155, 157, 161, 162, 164, 166, 167, 169, 171, 172, 173, 174, 175, 178, 179], [180, 181, 184, 186, 188, 191, 192, 194, 195, 196, 201, 202, 203, 204, 205, 208], [209, 211, 214, 217, 218, 219, 221, 226, 227, 228, 229, 231, 232, 233, 234, 238], [239, 240, 241, 242, 243, 244, 245, 250, 252, 255, 256, 257, 258, 259, 260, 262], [264, 265, 267, 269, 271, 272, 273, 277, 278, 280, 282, 283, 284, 285, 286, 289], [290, 293, 294, 300, 301, 303, 304, 306, 307, 308, 310, 314, 316, 317, 320, 322], [324, 325, 326, 327, 328, 332, 333, 334, 335, 337, 338, 339, 341, 342]]
def w61_N_chunks : List (List Nat) := [[12, 13, 14, 19, 21, 23, 33, 35, 39, 43, 44, 46, 51, 54, 56, 80], [81, 86, 94, 97, 102, 103, 108, 111, 131, 136, 138, 146, 151, 152, 168, 177], [182, 187, 193, 198, 210, 212, 216, 222, 223, 224, 236, 247, 249, 253, 263, 268], [276, 291, 296, 297, 299, 302, 313, 315, 319]]
theorem witness_61_sds_343_247_51_g_7_7_7 :
    CertifiedSDSWitness [7, 7, 7] 247 51 (flatChunks w61_P_chunks) (flatChunks w61_N_chunks) :=
  checkSDSChunksBool_sound [7, 7, 7] 247 51 w61_P_chunks w61_N_chunks (by decide)

/-- Witness 62/64 (cyclotomic): `SDS(361,316,141,[19,19])` from `records/CYCLO_SDS_361_316_141__19_19___e8.log` (`|P|=271, |N|=45`). -/
def w62_P_chunks : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 20, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], [38, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 57], [58, 59, 60, 61, 62, 63, 64, 66, 69, 70, 72, 73, 74, 75, 78, 79], [80, 82, 83, 85, 86, 87, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100], [102, 103, 104, 107, 108, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122], [123, 124, 128, 129, 130, 134, 136, 138, 139, 140, 141, 142, 143, 144, 146, 148], [150, 151, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 163, 165, 168, 169], [170, 172, 173, 174, 175, 176, 177, 180, 182, 183, 184, 185, 186, 188, 190, 191], [192, 193, 194, 196, 197, 199, 200, 201, 202, 203, 206, 207, 208, 210, 211, 213], [214, 215, 216, 219, 220, 221, 222, 224, 225, 227, 228, 229, 231, 232, 233, 235], [236, 237, 238, 239, 240, 242, 243, 244, 245, 247, 248, 249, 251, 252, 253, 254], [255, 256, 258, 259, 260, 261, 262, 264, 266, 267, 269, 270, 271, 272, 274, 275], [276, 277, 279, 280, 282, 283, 284, 285, 286, 288, 289, 290, 291, 292, 293, 294], [295, 296, 299, 300, 301, 303, 306, 309, 310, 311, 312, 313, 315, 316, 318, 319], [320, 321, 322, 324, 326, 327, 328, 329, 331, 333, 334, 335, 337, 339, 340, 341], [342, 343, 344, 346, 347, 348, 349, 353, 354, 355, 356, 357, 358, 359, 360]]
def w62_N_chunks : List (List Nat) := [[19, 22, 24, 25, 51, 67, 76, 77, 81, 88, 95, 101, 106, 110, 114, 125], [131, 132, 133, 135, 137, 149, 166, 171, 178, 179, 187, 198, 209, 218, 223, 226], [230, 265, 281, 297, 304, 305, 308, 314, 323, 330, 332, 336, 345]]
theorem witness_62_sds_361_316_141_g_19_19 :
    CertifiedSDSWitness [19, 19] 316 141 (flatChunks w62_P_chunks) (flatChunks w62_N_chunks) :=
  checkSDSChunksBool_sound [19, 19] 316 141 w62_P_chunks w62_N_chunks (by decide)

/-- Witness 63/64 (cyclotomic): `SDS(421,316,25,[421])` from `records/CYCLO_SDS_421_316_25__421___e4.log` (`|P|=210, |N|=106`). -/
def w63_P_chunks : List (List Nat) := [[1, 3, 4, 5, 7, 9, 11, 12, 15, 16, 17, 20, 21, 25, 26, 27], [28, 31, 33, 35, 36, 38, 44, 45, 46, 48, 49, 51, 55, 58, 60, 63], [64, 67, 68, 74, 75, 77, 78, 79, 80, 81, 82, 84, 85, 86, 93, 94], [97, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 112, 113, 114, 118, 119], [121, 122, 124, 125, 130, 131, 132, 135, 138, 139, 140, 142, 144, 146, 147, 149], [152, 153, 155, 163, 165, 166, 167, 169, 174, 175, 176, 178, 180, 181, 182, 184], [187, 189, 190, 191, 192, 196, 199, 201, 204, 217, 220, 222, 225, 229, 230, 231], [232, 234, 237, 239, 240, 241, 243, 245, 246, 247, 252, 254, 255, 256, 258, 266], [268, 269, 272, 274, 275, 277, 279, 281, 282, 283, 286, 289, 290, 291, 296, 297], [299, 300, 302, 303, 307, 308, 309, 312, 313, 314, 315, 316, 317, 318, 320, 321], [322, 324, 327, 328, 335, 336, 337, 339, 340, 341, 342, 343, 344, 346, 347, 353], [354, 357, 358, 361, 363, 366, 370, 372, 373, 375, 376, 377, 383, 385, 386, 388], [390, 393, 394, 395, 396, 400, 401, 404, 405, 406, 409, 410, 412, 414, 416, 417], [418, 420]]
def w63_N_chunks : List (List Nat) := [[0, 2, 6, 18, 19, 22, 29, 32, 37, 40, 43, 47, 50, 52, 53, 54], [56, 57, 62, 65, 66, 70, 71, 73, 83, 87, 89, 91, 92, 96, 98, 111], [115, 120, 129, 136, 137, 141, 150, 151, 156, 157, 158, 159, 161, 162, 164, 168], [170, 171, 173, 186, 193, 194, 195, 197, 198, 205, 206, 209, 210, 213, 214, 218], [219, 221, 233, 236, 238, 242, 244, 249, 261, 267, 273, 276, 278, 287, 288, 293], [294, 295, 298, 304, 305, 311, 319, 326, 331, 333, 345, 349, 352, 360, 362, 379], [380, 382, 387, 391, 397, 398, 407, 408, 411, 413]]
theorem witness_63_sds_421_316_25_g_421 :
    CertifiedSDSWitness [421] 316 25 (flatChunks w63_P_chunks) (flatChunks w63_N_chunks) :=
  checkSDSChunksBool_sound [421] 316 25 w63_P_chunks w63_N_chunks (by decide)

/-- Witness 64/64 (mult_orbit): `SDS(441,185,41,[21,21])` from `records/MULT_SDS_441_185_41__21_21____E21.log` (`|P|=160, |N|=25`). -/
def w64_P_chunks : List (List Nat) := [[1, 2, 3, 4, 6, 7, 8, 11, 12, 14, 16, 21, 28, 35, 42, 49], [56, 63, 68, 72, 73, 76, 78, 80, 81, 82, 83, 84, 91, 98, 108, 111], [112, 114, 117, 119, 120, 123, 126, 131, 135, 136, 139, 141, 143, 144, 145, 146], [147, 148, 149, 151, 152, 155, 157, 158, 160, 163, 164, 166, 167, 168, 175, 182], [192, 194, 195, 199, 201, 202, 206, 208, 209, 213, 216, 217, 219, 222, 224, 225], [228, 231, 238, 245, 252, 257, 261, 262, 265, 267, 269, 270, 271, 272, 276, 279], [280, 282, 285, 287, 288, 291, 294, 295, 296, 298, 299, 302, 304, 305, 307, 310], [311, 313, 314, 318, 320, 321, 325, 327, 328, 332, 334, 335, 336, 343, 350, 360], [363, 364, 366, 369, 371, 372, 375, 381, 383, 384, 388, 390, 391, 395, 397, 398], [402, 405, 406, 408, 411, 413, 414, 417, 423, 426, 427, 429, 432, 434, 435, 438]]
def w64_N_chunks : List (List Nat) := [[5, 10, 13, 17, 19, 20, 66, 69, 75, 105, 129, 132, 138, 154, 161, 210], [255, 258, 264, 273, 301, 308, 357, 399, 420]]
theorem witness_64_sds_441_185_41_g_21_21 :
    CertifiedSDSWitness [21, 21] 185 41 (flatChunks w64_P_chunks) (flatChunks w64_N_chunks) :=
  checkSDSChunksBool_sound [21, 21] 185 41 w64_P_chunks w64_N_chunks (by decide)

/-- Master Conjunction Theorem: All 64 brand-new live 2026 "Open" Signed Difference Sets exist
    (18 cyclotomic GF(p^m) + 46 composite multiplier-orbit), kernel-certified with zero `sorry`
    and zero `native_decide`. -/
theorem all_64_live_2026_open_sds_exist :
    (∃ x, IsSDS_Abelian [39] 30 3 x) ∧
    (∃ x, IsSDS_Abelian [42] 18 2 x) ∧
    (∃ x, IsSDS_Abelian [3, 15] 37 1 x) ∧
    (∃ x, IsSDS_Abelian [7, 7] 33 1 x) ∧
    (∃ x, IsSDS_Abelian [5, 10] 29 4 x) ∧
    (∃ x, IsSDS_Abelian [3, 3, 6] 38 2 x) ∧
    (∃ x, IsSDS_Abelian [3, 21] 47 11 x) ∧
    (∃ x, IsSDS_Abelian [8, 8] 46 10 x) ∧
    (∃ x, IsSDS_Abelian [2, 6, 6] 40 4 x) ∧
    (∃ x, IsSDS_Abelian [6, 12] 40 4 x) ∧
    (∃ x, IsSDS_Abelian [2, 6, 6] 48 12 x) ∧
    (∃ x, IsSDS_Abelian [6, 12] 48 12 x) ∧
    (∃ x, IsSDS_Abelian [5, 15] 26 1 x) ∧
    (∃ x, IsSDS_Abelian [4, 20] 50 14 x) ∧
    (∃ x, IsSDS_Abelian [2, 42] 68 4 x) ∧
    (∃ x, IsSDS_Abelian [3, 30] 42 6 x) ∧
    (∃ x, IsSDS_Abelian [3, 30] 50 14 x) ∧
    (∃ x, IsSDS_Abelian [10, 10] 27 2 x) ∧
    (∃ x, IsSDS_Abelian [3, 6, 6] 44 8 x) ∧
    (∃ x, IsSDS_Abelian [3, 3, 12] 87 6 x) ∧
    (∃ x, IsSDS_Abelian [3, 6, 6] 87 6 x) ∧
    (∃ x, IsSDS_Abelian [5, 5, 5] 97 72 x) ∧
    (∃ x, IsSDS_Abelian [3, 42] 46 10 x) ∧
    (∃ x, IsSDS_Abelian [2, 4, 4, 4] 68 4 x) ∧
    (∃ x, IsSDS_Abelian [2, 8, 8] 68 4 x) ∧
    (∃ x, IsSDS_Abelian [8, 16] 68 4 x) ∧
    (∃ x, IsSDS_Abelian [2, 4, 4, 4] 76 12 x) ∧
    (∃ x, IsSDS_Abelian [2, 8, 8] 76 12 x) ∧
    (∃ x, IsSDS_Abelian [2, 4, 4, 4] 88 24 x) ∧
    (∃ x, IsSDS_Abelian [2, 8, 8] 88 24 x) ∧
    (∃ x, IsSDS_Abelian [2, 4, 4, 4] 104 40 x) ∧
    (∃ x, IsSDS_Abelian [3, 3, 3, 6] 93 12 x) ∧
    (∃ x, IsSDS_Abelian [3, 3, 3, 6] 105 24 x) ∧
    (∃ x, IsSDS_Abelian [6, 6, 6] 99 18 x) ∧
    (∃ x, IsSDS_Abelian [15, 15] 161 17 x) ∧
    (∃ x, IsSDS_Abelian [3, 9, 9] 82 1 x) ∧
    (∃ x, IsSDS_Abelian [3, 9, 9] 86 5 x) ∧
    (∃ x, IsSDS_Abelian [3, 3, 3, 3, 3] 89 8 x) ∧
    (∃ x, IsSDS_Abelian [3, 9, 9] 102 21 x) ∧
    (∃ x, IsSDS_Abelian [3, 9, 9] 114 33 x) ∧
    (∃ x, IsSDS_Abelian [3, 3, 3, 3, 3] 121 40 x) ∧
    (∃ x, IsSDS_Abelian [3, 3, 3, 3, 3] 166 85 x) ∧
    (∃ x, IsSDS_Abelian [3, 3, 3, 3, 3] 177 96 x) ∧
    (∃ x, IsSDS_Abelian [2, 2, 2, 2, 2, 2, 2, 2] 66 2 x) ∧
    (∃ x, IsSDS_Abelian [4, 4, 4, 4] 66 2 x) ∧
    (∃ x, IsSDS_Abelian [2, 2, 2, 2, 2, 2, 2, 2] 70 6 x) ∧
    (∃ x, IsSDS_Abelian [16, 16] 70 6 x) ∧
    (∃ x, IsSDS_Abelian [2, 2, 2, 2, 2, 2, 2, 2] 76 12 x) ∧
    (∃ x, IsSDS_Abelian [4, 4, 4, 4] 76 12 x) ∧
    (∃ x, IsSDS_Abelian [4, 4, 4, 4] 84 20 x) ∧
    (∃ x, IsSDS_Abelian [4, 4, 4, 4] 106 42 x) ∧
    (∃ x, IsSDS_Abelian [2, 2, 2, 2, 2, 2, 2, 2] 154 90 x) ∧
    (∃ x, IsSDS_Abelian [2, 2, 2, 2, 2, 2, 2, 2] 196 132 x) ∧
    (∃ x, IsSDS_Abelian [4, 4, 4, 4] 196 132 x) ∧
    (∃ x, IsSDS_Abelian [2, 2, 2, 2, 2, 2, 2, 2] 220 156 x) ∧
    (∃ x, IsSDS_Abelian [285] 213 17 x) ∧
    (∃ x, IsSDS_Abelian [7, 7, 7] 58 9 x) ∧
    (∃ x, IsSDS_Abelian [7, 7, 7] 115 17 x) ∧
    (∃ x, IsSDS_Abelian [7, 7, 7] 199 3 x) ∧
    (∃ x, IsSDS_Abelian [7, 7, 7] 207 11 x) ∧
    (∃ x, IsSDS_Abelian [7, 7, 7] 247 51 x) ∧
    (∃ x, IsSDS_Abelian [19, 19] 316 141 x) ∧
    (∃ x, IsSDS_Abelian [421] 316 25 x) ∧
    (∃ x, IsSDS_Abelian [21, 21] 185 41 x) :=
  ⟨⟨xOfLists (flatChunks w01_P_chunks) (flatChunks w01_N_chunks), witness_01_sds_39_30_3_g_39.1⟩,
   ⟨xOfLists (flatChunks w02_P_chunks) (flatChunks w02_N_chunks), witness_02_sds_42_18_2_g_42.1⟩,
   ⟨xOfLists (flatChunks w03_P_chunks) (flatChunks w03_N_chunks), witness_03_sds_45_37_1_g_3_15.1⟩,
   ⟨xOfLists (flatChunks w04_P_chunks) (flatChunks w04_N_chunks), witness_04_sds_49_33_1_g_7_7.1⟩,
   ⟨xOfLists (flatChunks w05_P_chunks) (flatChunks w05_N_chunks), witness_05_sds_50_29_4_g_5_10.1⟩,
   ⟨xOfLists (flatChunks w06_P_chunks) (flatChunks w06_N_chunks), witness_06_sds_54_38_2_g_3_3_6.1⟩,
   ⟨xOfLists (flatChunks w07_P_chunks) (flatChunks w07_N_chunks), witness_07_sds_63_47_11_g_3_21.1⟩,
   ⟨xOfLists (flatChunks w08_P_chunks) (flatChunks w08_N_chunks), witness_08_sds_64_46_10_g_8_8.1⟩,
   ⟨xOfLists (flatChunks w09_P_chunks) (flatChunks w09_N_chunks), witness_09_sds_72_40_4_g_2_6_6.1⟩,
   ⟨xOfLists (flatChunks w10_P_chunks) (flatChunks w10_N_chunks), witness_10_sds_72_40_4_g_6_12.1⟩,
   ⟨xOfLists (flatChunks w11_P_chunks) (flatChunks w11_N_chunks), witness_11_sds_72_48_12_g_2_6_6.1⟩,
   ⟨xOfLists (flatChunks w12_P_chunks) (flatChunks w12_N_chunks), witness_12_sds_72_48_12_g_6_12.1⟩,
   ⟨xOfLists (flatChunks w13_P_chunks) (flatChunks w13_N_chunks), witness_13_sds_75_26_1_g_5_15.1⟩,
   ⟨xOfLists (flatChunks w14_P_chunks) (flatChunks w14_N_chunks), witness_14_sds_80_50_14_g_4_20.1⟩,
   ⟨xOfLists (flatChunks w15_P_chunks) (flatChunks w15_N_chunks), witness_15_sds_84_68_4_g_2_42.1⟩,
   ⟨xOfLists (flatChunks w16_P_chunks) (flatChunks w16_N_chunks), witness_16_sds_90_42_6_g_3_30.1⟩,
   ⟨xOfLists (flatChunks w17_P_chunks) (flatChunks w17_N_chunks), witness_17_sds_90_50_14_g_3_30.1⟩,
   ⟨xOfLists (flatChunks w18_P_chunks) (flatChunks w18_N_chunks), witness_18_sds_100_27_2_g_10_10.1⟩,
   ⟨xOfLists (flatChunks w19_P_chunks) (flatChunks w19_N_chunks), witness_19_sds_108_44_8_g_3_6_6.1⟩,
   ⟨xOfLists (flatChunks w20_P_chunks) (flatChunks w20_N_chunks), witness_20_sds_108_87_6_g_3_3_12.1⟩,
   ⟨xOfLists (flatChunks w21_P_chunks) (flatChunks w21_N_chunks), witness_21_sds_108_87_6_g_3_6_6.1⟩,
   ⟨xOfLists (flatChunks w22_P_chunks) (flatChunks w22_N_chunks), witness_22_sds_125_97_72_g_5_5_5.1⟩,
   ⟨xOfLists (flatChunks w23_P_chunks) (flatChunks w23_N_chunks), witness_23_sds_126_46_10_g_3_42.1⟩,
   ⟨xOfLists (flatChunks w24_P_chunks) (flatChunks w24_N_chunks), witness_24_sds_128_68_4_g_2_4_4_4.1⟩,
   ⟨xOfLists (flatChunks w25_P_chunks) (flatChunks w25_N_chunks), witness_25_sds_128_68_4_g_2_8_8.1⟩,
   ⟨xOfLists (flatChunks w26_P_chunks) (flatChunks w26_N_chunks), witness_26_sds_128_68_4_g_8_16.1⟩,
   ⟨xOfLists (flatChunks w27_P_chunks) (flatChunks w27_N_chunks), witness_27_sds_128_76_12_g_2_4_4_4.1⟩,
   ⟨xOfLists (flatChunks w28_P_chunks) (flatChunks w28_N_chunks), witness_28_sds_128_76_12_g_2_8_8.1⟩,
   ⟨xOfLists (flatChunks w29_P_chunks) (flatChunks w29_N_chunks), witness_29_sds_128_88_24_g_2_4_4_4.1⟩,
   ⟨xOfLists (flatChunks w30_P_chunks) (flatChunks w30_N_chunks), witness_30_sds_128_88_24_g_2_8_8.1⟩,
   ⟨xOfLists (flatChunks w31_P_chunks) (flatChunks w31_N_chunks), witness_31_sds_128_104_40_g_2_4_4_4.1⟩,
   ⟨xOfLists (flatChunks w32_P_chunks) (flatChunks w32_N_chunks), witness_32_sds_162_93_12_g_3_3_3_6.1⟩,
   ⟨xOfLists (flatChunks w33_P_chunks) (flatChunks w33_N_chunks), witness_33_sds_162_105_24_g_3_3_3_6.1⟩,
   ⟨xOfLists (flatChunks w34_P_chunks) (flatChunks w34_N_chunks), witness_34_sds_216_99_18_g_6_6_6.1⟩,
   ⟨xOfLists (flatChunks w35_P_chunks) (flatChunks w35_N_chunks), witness_35_sds_225_161_17_g_15_15.1⟩,
   ⟨xOfLists (flatChunks w36_P_chunks) (flatChunks w36_N_chunks), witness_36_sds_243_82_1_g_3_9_9.1⟩,
   ⟨xOfLists (flatChunks w37_P_chunks) (flatChunks w37_N_chunks), witness_37_sds_243_86_5_g_3_9_9.1⟩,
   ⟨xOfLists (flatChunks w38_P_chunks) (flatChunks w38_N_chunks), witness_38_sds_243_89_8_g_3_3_3_3_3.1⟩,
   ⟨xOfLists (flatChunks w39_P_chunks) (flatChunks w39_N_chunks), witness_39_sds_243_102_21_g_3_9_9.1⟩,
   ⟨xOfLists (flatChunks w40_P_chunks) (flatChunks w40_N_chunks), witness_40_sds_243_114_33_g_3_9_9.1⟩,
   ⟨xOfLists (flatChunks w41_P_chunks) (flatChunks w41_N_chunks), witness_41_sds_243_121_40_g_3_3_3_3_3.1⟩,
   ⟨xOfLists (flatChunks w42_P_chunks) (flatChunks w42_N_chunks), witness_42_sds_243_166_85_g_3_3_3_3_3.1⟩,
   ⟨xOfLists (flatChunks w43_P_chunks) (flatChunks w43_N_chunks), witness_43_sds_243_177_96_g_3_3_3_3_3.1⟩,
   ⟨xOfLists (flatChunks w44_P_chunks) (flatChunks w44_N_chunks), witness_44_sds_256_66_2_g_2_2_2_2_2_2_2_2.1⟩,
   ⟨xOfLists (flatChunks w45_P_chunks) (flatChunks w45_N_chunks), witness_45_sds_256_66_2_g_4_4_4_4.1⟩,
   ⟨xOfLists (flatChunks w46_P_chunks) (flatChunks w46_N_chunks), witness_46_sds_256_70_6_g_2_2_2_2_2_2_2_2.1⟩,
   ⟨xOfLists (flatChunks w47_P_chunks) (flatChunks w47_N_chunks), witness_47_sds_256_70_6_g_16_16.1⟩,
   ⟨xOfLists (flatChunks w48_P_chunks) (flatChunks w48_N_chunks), witness_48_sds_256_76_12_g_2_2_2_2_2_2_2_2.1⟩,
   ⟨xOfLists (flatChunks w49_P_chunks) (flatChunks w49_N_chunks), witness_49_sds_256_76_12_g_4_4_4_4.1⟩,
   ⟨xOfLists (flatChunks w50_P_chunks) (flatChunks w50_N_chunks), witness_50_sds_256_84_20_g_4_4_4_4.1⟩,
   ⟨xOfLists (flatChunks w51_P_chunks) (flatChunks w51_N_chunks), witness_51_sds_256_106_42_g_4_4_4_4.1⟩,
   ⟨xOfLists (flatChunks w52_P_chunks) (flatChunks w52_N_chunks), witness_52_sds_256_154_90_g_2_2_2_2_2_2_2_2.1⟩,
   ⟨xOfLists (flatChunks w53_P_chunks) (flatChunks w53_N_chunks), witness_53_sds_256_196_132_g_2_2_2_2_2_2_2_2.1⟩,
   ⟨xOfLists (flatChunks w54_P_chunks) (flatChunks w54_N_chunks), witness_54_sds_256_196_132_g_4_4_4_4.1⟩,
   ⟨xOfLists (flatChunks w55_P_chunks) (flatChunks w55_N_chunks), witness_55_sds_256_220_156_g_2_2_2_2_2_2_2_2.1⟩,
   ⟨xOfLists (flatChunks w56_P_chunks) (flatChunks w56_N_chunks), witness_56_sds_285_213_17_g_285.1⟩,
   ⟨xOfLists (flatChunks w57_P_chunks) (flatChunks w57_N_chunks), witness_57_sds_343_58_9_g_7_7_7.1⟩,
   ⟨xOfLists (flatChunks w58_P_chunks) (flatChunks w58_N_chunks), witness_58_sds_343_115_17_g_7_7_7.1⟩,
   ⟨xOfLists (flatChunks w59_P_chunks) (flatChunks w59_N_chunks), witness_59_sds_343_199_3_g_7_7_7.1⟩,
   ⟨xOfLists (flatChunks w60_P_chunks) (flatChunks w60_N_chunks), witness_60_sds_343_207_11_g_7_7_7.1⟩,
   ⟨xOfLists (flatChunks w61_P_chunks) (flatChunks w61_N_chunks), witness_61_sds_343_247_51_g_7_7_7.1⟩,
   ⟨xOfLists (flatChunks w62_P_chunks) (flatChunks w62_N_chunks), witness_62_sds_361_316_141_g_19_19.1⟩,
   ⟨xOfLists (flatChunks w63_P_chunks) (flatChunks w63_N_chunks), witness_63_sds_421_316_25_g_421.1⟩,
   ⟨xOfLists (flatChunks w64_P_chunks) (flatChunks w64_N_chunks), witness_64_sds_441_185_41_g_21_21.1⟩⟩

/-! ## Section 4: Broken-Model Negative Controls (Proving Non-Vacuity) -/

/-- Negative Control 1: 1-element sign flip on `SDS(39, 30, 3, Z_39)` breaks constant autocorrelation. -/
theorem neg_ctrl_witness_flip_fails :
    checkSDSBool [39] 30 3
      [2, 5, 7, 8, 11, 12, 13, 14, 20, 21, 24, 26, 29, 30, 32, 33, 34, 35, 36, 37]
      [0, 3, 6, 9, 15, 17, 18, 23, 27, 38] = false := by decide

/-- Negative Control 2: Overlapping `P ∩ N ≠ ∅` (`0 ∈ P ∩ N`) is strictly rejected. -/
theorem neg_ctrl_witness_overlap_fails :
    checkSDSBool [5] 4 (-1) [0, 1, 4] [0, 2, 3] = false := by decide

/-- Negative Control 3: Duplicate entry in `P` (`[1, 1, 4]`) is strictly rejected. -/
theorem neg_ctrl_witness_dup_fails :
    checkSDSBool [5] 4 (-1) [1, 1, 4] [2, 3] = false := by decide

/-- Negative Control 4: Wrong target `λ` (`λ = 0` instead of `-1` on Paley-5) is strictly rejected. -/
theorem neg_ctrl_witness_wrong_lam_fails :
    checkSDSBool [5] 4 0 [1, 4] [2, 3] = false := by decide

/-- Negative Control 5: Cross-chunk monotonicity violation (`[[4], [1]]`) is strictly rejected by `checkSDSChunksBool`. -/
theorem neg_ctrl_witness_chunk_boundary_fails :
    checkSDSChunksBool [5] 4 (-1) [[4], [1]] [[2, 3]] = false := by decide

/-- Positive smoke check: Paley-5 `SDS(5, 4, -1, Z_5)` passes `checkSDSBool`. -/
theorem smoke_paley5_passes :
    IsSDS_Abelian [5] 4 (-1) (xOfLists [1, 4] [2, 3]) :=
  (checkSDSBool_sound [5] 4 (-1) [1, 4] [2, 3] (by decide)).1

#print axioms checkSDSBool_sound
#print axioms checkSDSChunksBool_sound
#print axioms all_64_live_2026_open_sds_exist
#print axioms witness_01_sds_39_30_3_g_39
#print axioms witness_04_sds_49_33_1_g_7_7
#print axioms witness_22_sds_125_97_72_g_5_5_5
#print axioms witness_52_sds_256_154_90_g_2_2_2_2_2_2_2_2
#print axioms witness_62_sds_361_316_141_g_19_19
#print axioms witness_63_sds_421_316_25_g_421
#print axioms witness_64_sds_441_185_41_g_21_21
#print axioms smoke_paley5_passes
#print axioms neg_ctrl_witness_flip_fails
#print axioms neg_ctrl_witness_overlap_fails
#print axioms neg_ctrl_witness_dup_fails
#print axioms neg_ctrl_witness_wrong_lam_fails
#print axioms neg_ctrl_witness_chunk_boundary_fails

end SignedDiffSets2026Witnesses
