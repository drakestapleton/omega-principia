/-
  Standalone Zero-Mathlib Lean 4.36.0 Formal Proof:
  Legendre Pair of Open Length l = 195 and Two-Circulant-Core Hadamard Matrix H_392.

  Discovered by Pure Seeded OM-2 Orbit-Space Steepest-Descent Tabu Collider
  under order-12 multiplier subgroup H = <14, 94> <= (Z/195Z)* (M = 30 orbits, K = 17 lags).
  Zero sorry, zero native_decide, zero Classical.choice.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

abbrev L : Nat := 195
abbrev N : Nat := 392

def A_BITS : Nat := 0x7f8ea83e8421eae4d2719d36e48a9874ba51784233d3171bf
def B_BITS : Nat := 0x4545fa36a5a3c136f9ce6f813b7730f64a7c5a5484de2a61

def seqA (i : Nat) : Int :=
  if A_BITS.testBit (i % L) then 1 else -1

def seqB (i : Nat) : Int :=
  if B_BITS.testBit (i % L) then 1 else -1

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def seqSum (l : Nat) (f : Nat → Int) : Int :=
  sumRange l f

def paf (l : Nat) (f : Nat → Int) (s : Nat) : Int :=
  sumRange l (fun i => f i * f ((i + s) % l))

/-! ## Elementary Sum-Range Algebra (Zero Mathlib, Pure Induction, Zero Classical.choice) -/

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_neg (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => -f i) = -sumRange n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_const (n : Nat) (c : Int) :
    sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

theorem sumRange_append (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    simp only [sumRange, ih]
    omega

theorem sumRange_shift {l d : Nat} (hd : d < l) (f : Nat → Int) :
    sumRange l (fun i => f ((i + d) % l)) = sumRange l f := by
  have hl1 : l = (l - d) + d := by omega
  have hl2 : l = d + (l - d) := by omega
  have hL : sumRange l (fun i => f ((i + d) % l)) =
            sumRange ((l - d) + d) (fun i => f ((i + d) % l)) :=
    congrArg (fun n => sumRange n (fun i => f ((i + d) % l))) hl1
  have hR : sumRange l f = sumRange (d + (l - d)) f :=
    congrArg (fun n => sumRange n f) hl2
  rw [hL, sumRange_append, hR, sumRange_append]
  have hpart1 : sumRange (l - d) (fun i => f ((i + d) % l)) =
                sumRange (l - d) (fun i => f (d + i)) := by
    apply sumRange_congr
    intro i hi
    have hlt : i + d < l := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : i + d = d + i := by omega
    rw [heq]
  have hpart2 : sumRange d (fun i => f (((l - d) + i + d) % l)) =
                sumRange d f := by
    apply sumRange_congr
    intro i hi
    have heq : (l - d) + i + d = i + l := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hpart1, hpart2]
  omega

theorem sumRange_rev (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => f (n - 1 - i)) = sumRange n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : k + 1 = 1 + k := by omega
    have hL : sumRange (k + 1) (fun i => f (k + 1 - 1 - i)) =
              sumRange (1 + k) (fun i => f (k + 1 - 1 - i)) :=
      congrArg (fun m => sumRange m (fun i => f (k + 1 - 1 - i))) h1
    rw [hL, sumRange_append]
    have h0 : sumRange 1 (fun i => f (k + 1 - 1 - i)) = f k := by
      simp [sumRange]
    have htail : sumRange k (fun i => f (k + 1 - 1 - (1 + i))) =
                 sumRange k (fun i => f (k - 1 - i)) := by
      apply sumRange_congr
      intro i _
      have heq : k + 1 - 1 - (1 + i) = k - 1 - i := by omega
      rw [heq]
    rw [h0, htail, ih]
    simp only [sumRange]
    omega

theorem sumRange_neg_index {l c : Nat} (hc : c < l) (f : Nat → Int) :
    sumRange l (fun i => f ((c + l - i) % l)) = sumRange l f := by
  have hl : l > 0 := by omega
  have hrev := sumRange_rev l (fun i => f ((c + l - i) % l))
  rw [← hrev]
  have h1 : sumRange l (fun i => f ((c + l - (l - 1 - i)) % l)) =
            sumRange l (fun i => f ((i + ((c + 1) % l)) % l)) := by
    apply sumRange_congr
    intro i hi
    have hsub : c + l - (l - 1 - i) = i + (c + 1) := by omega
    rw [hsub]
    have hmod : (i + (c + 1)) % l = (i + (c + 1) % l) % l := by
      rw [Nat.add_mod, Nat.add_mod i ((c + 1) % l) l, Nat.mod_mod]
    rw [hmod]
  rw [h1]
  exact sumRange_shift (Nat.mod_lt (c + 1) hl) f

theorem sumRange_sq_pm1 {l : Nat} {f : Nat → Int} (hpm : ∀ i, i < l → f i = 1 ∨ f i = -1) :
    sumRange l (fun i => f i * f i) = (l : Int) := by
  have h1 : sumRange l (fun i => f i * f i) = sumRange l (fun _ => 1) := by
    apply sumRange_congr
    intro i hi
    rcases hpm i hi with h | h <;> rw [h] <;> decide
  rw [h1, sumRange_const]
  omega

theorem paf_symm {l s : Nat} (hs : s < l) (f : Nat → Int) :
    paf l f (l - s) = paf l f s := by
  unfold paf
  have hsh := sumRange_shift hs (fun i => f i * f ((i + (l - s)) % l))
  rw [← hsh]
  apply sumRange_congr
  intro i hi
  have h1 : ((i + s) % l + (l - s)) % l = i := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i + s + (l - s) = i + l := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  rw [h1, Int.mul_comm]

/-! ## Circulant Inner-Product Identities -/

theorem mod_add_cancel {l a b c : Nat} (hb : b < l) (hc : c < l) :
    ((a + l - b) % l + (b + l - c) % l) % l = (a + l - c) % l := by
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : (a + l - b) + (b + l - c) = (a + l - c) + l := by omega
  rw [h1, Nat.add_mod_right]

theorem mod_rev_shift {l i1 i2 j : Nat} (hi1 : i1 < l) (hi2 : i2 < l) (hj : j < l) :
    (((i1 + i2) % l + l - j) % l + l - i1) % l = (i2 + l - j) % l := by
  have hstep : (((i1 + i2) % l + l - j) % l + l - i1) % l =
               (((i1 + i2) % l + l - j) % l + (l - i1)) % l := by
    have : ((i1 + i2) % l + l - j) % l + l - i1 =
           ((i1 + i2) % l + l - j) % l + (l - i1) := by omega
    rw [this]
  rw [hstep, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : (i1 + i2) % l + l - j + (l - i1) =
            (i1 + i2) % l + (2 * l - i1 - j) := by omega
  rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h3 : i1 + i2 + (2 * l - i1 - j) = (i2 + l - j) + l := by omega
  rw [h3, Nat.add_mod_right]

theorem mod_rev_shift2 {l i1 i2 j : Nat} (hi1 : i1 < l) (hi2 : i2 < l) (hj : j < l) :
    (i2 + l - ((i1 + i2) % l + l - j) % l) % l = (j + l - i1) % l := by
  have hl : l > 0 := by omega
  let d := ((i1 + i2) % l + l - j) % l
  let e := (j + l - i1) % l
  have hd : d < l := Nat.mod_lt _ hl
  have he : e < l := Nat.mod_lt _ hl
  have hsum : (d + e) % l = i2 := by
    show (((i1 + i2) % l + l - j) % l + (j + l - i1) % l) % l = i2
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : (i1 + i2) % l + l - j + (j + l - i1) =
              (i1 + i2) % l + (2 * l - i1) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : i1 + i2 + (2 * l - i1) = (i2 + l) + l := by omega
    rw [h2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hi2]
  have hcases : d + e = i2 ∨ d + e = i2 + l := by
    have hlt : d + e < 2 * l := by omega
    rcases Nat.lt_or_ge (d + e) l with h | h
    · left
      rw [Nat.mod_eq_of_lt h] at hsum
      exact hsum
    · right
      have hsub : d + e = (d + e - l) + l := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsum
      omega
  rcases hcases with h | h
  · have h1 : i2 + l - d = e + l := by omega
    show (i2 + l - d) % l = e
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt he]
  · have h1 : i2 + l - d = e := by omega
    show (i2 + l - d) % l = e
    rw [h1, Nat.mod_eq_of_lt he]

theorem circ_dot_self {l i1 i2 : Nat} (hi1 : i1 < l) (hi2 : i2 < l) (f : Nat → Int) :
    sumRange l (fun j => f ((j + l - i1) % l) * f ((j + l - i2) % l)) =
    paf l f ((i1 + l - i2) % l) := by
  have hl : l > 0 := by omega
  unfold paf
  have hsh := sumRange_shift (Nat.mod_lt (l - i1) hl)
                (fun k => f k * f ((k + (i1 + l - i2) % l) % l))
  rw [← hsh]
  apply sumRange_congr
  intro j _
  have h1 : (j + (l - i1) % l) % l = (j + l - i1) % l := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : j + (l - i1) = j + l - i1 := by omega
    rw [this]
  rw [h1, mod_add_cancel hi1 hi2]

theorem circT_dot_self {l i1 i2 : Nat} (hi1 : i1 < l) (hi2 : i2 < l) (f : Nat → Int) :
    sumRange l (fun j => f ((i1 + l - j) % l) * f ((i2 + l - j) % l)) =
    paf l f ((i2 + l - i1) % l) := by
  unfold paf
  have hneg := sumRange_neg_index hi1
                 (fun k => f k * f ((k + (i2 + l - i1) % l) % l))
  rw [← hneg]
  apply sumRange_congr
  intro j _
  have h1 : ((i1 + l - j) % l + (i2 + l - i1) % l) % l = (i2 + l - j) % l := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have : (i1 + l - j) + (i2 + l - i1) = (i2 + l - j) + l := by omega
    rw [this, Nat.add_mod_right]
  rw [h1]

theorem circ_cross_comm {l i1 i2 : Nat} (hi1 : i1 < l) (hi2 : i2 < l) (A B : Nat → Int) :
    sumRange l (fun j => A ((j + l - i1) % l) * B ((i2 + l - j) % l)) =
    sumRange l (fun j => B ((j + l - i1) % l) * A ((i2 + l - j) % l)) := by
  have hl : l > 0 := by omega
  have hneg := sumRange_neg_index (Nat.mod_lt (i1 + i2) hl)
                 (fun j => A ((j + l - i1) % l) * B ((i2 + l - j) % l))
  rw [← hneg]
  apply sumRange_congr
  intro j hj
  rw [mod_rev_shift hi1 hi2 hj, mod_rev_shift2 hi1 hi2 hj, Int.mul_comm]

/-! ## Two-Circulant-Core Hadamard Matrix Construction -/

def hEntry (l : Nat) (A B : Nat → Int) (r c : Nat) : Int :=
  if r = 0 then
    if c < 2 then -1 else 1
  else if r = 1 then
    if c = 0 then -1
    else if c = 1 then 1
    else if c < 2 + l then 1
    else -1
  else if r < 2 + l then
    let i := r - 2
    if c < 2 then 1
    else if c < 2 + l then A ((c - 2 + l - i) % l)
    else B ((c - (2 + l) + l - i) % l)
  else
    let i := r - (2 + l)
    if c = 0 then 1
    else if c = 1 then -1
    else if c < 2 + l then B ((i + l - (c - 2)) % l)
    else -A ((i + l - (c - (2 + l))) % l)

def hDot (l : Nat) (A B : Nat → Int) (r1 r2 : Nat) : Int :=
  sumRange (2 * l + 2) (fun c => hEntry l A B r1 c * hEntry l A B r2 c)

theorem hEntry_pm1 {l : Nat} {A B : Nat → Int}
    (hA : ∀ i, i < l → A i = 1 ∨ A i = -1)
    (hB : ∀ i, i < l → B i = 1 ∨ B i = -1)
    (hl : l > 0) (r c : Nat) :
    hEntry l A B r c = 1 ∨ hEntry l A B r c = -1 := by
  unfold hEntry
  split
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · split
    · split
      · exact Or.inr rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · exact Or.inr rfl
    · split
      · split
        · exact Or.inl rfl
        · split
          · exact hA _ (Nat.mod_lt _ hl)
          · exact hB _ (Nat.mod_lt _ hl)
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inr rfl
          · split
            · exact hB _ (Nat.mod_lt _ hl)
            · dsimp only
              rcases hA _ (Nat.mod_lt _ hl) with h | h <;> rw [h]
              · exact Or.inr rfl
              · exact Or.inl rfl

theorem hDot_split (l : Nat) (A B : Nat → Int) (r1 r2 : Nat) :
    hDot l A B r1 r2 =
      hEntry l A B r1 0 * hEntry l A B r2 0 +
      hEntry l A B r1 1 * hEntry l A B r2 1 +
      sumRange l (fun j => hEntry l A B r1 (2 + j) * hEntry l A B r2 (2 + j)) +
      sumRange l (fun j => hEntry l A B r1 (2 + l + j) * hEntry l A B r2 (2 + l + j)) := by
  unfold hDot
  have hlen : 2 * l + 2 = (2 + l) + l := by omega
  rw [hlen, sumRange_append, sumRange_append]
  simp only [sumRange]
  omega

theorem hDot_symm (l : Nat) (A B : Nat → Int) (r1 r2 : Nat) :
    hDot l A B r1 r2 = hDot l A B r2 r1 := by
  unfold hDot
  apply sumRange_congr
  intro c _
  exact Int.mul_comm _ _

theorem paf_zero_pm1 {l : Nat} {f : Nat → Int} (hpm : ∀ i, i < l → f i = 1 ∨ f i = -1) :
    paf l f 0 = (l : Int) := by
  unfold paf
  have h1 : sumRange l (fun i => f i * f ((i + 0) % l)) = sumRange l (fun i => f i * f i) := by
    apply sumRange_congr
    intro i hi
    simp [Nat.mod_eq_of_lt hi]
  rw [h1]
  exact sumRange_sq_pm1 hpm

theorem sum_circ_row {l i : Nat} (hi : i < l) (f : Nat → Int) :
    sumRange l (fun j => f ((j + l - i) % l)) = seqSum l f := by
  have hl : l > 0 := by omega
  unfold seqSum
  have hsh := sumRange_shift (Nat.mod_lt (l - i) hl) f
  rw [← hsh]
  apply sumRange_congr
  intro j _
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : j + (l - i) = j + l - i := by omega
  rw [this]

theorem sum_circT_row {l i : Nat} (hi : i < l) (f : Nat → Int) :
    sumRange l (fun j => f ((i + l - j) % l)) = seqSum l f := by
  unfold seqSum
  exact sumRange_neg_index hi f

theorem mod_diff_pos {l a b : Nat} (ha : a < l) (hb : b < l) (hne : a ≠ b) :
    1 ≤ (a + l - b) % l := by
  rcases Nat.lt_or_ge a b with h | h
  · have hlt : a + l - b < l := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hge : a + l - b = (a - b) + l := by omega
    rw [hge, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem hDot_eval {l : Nat} {A B : Nat → Int} {r1 r2 : Nat} {v0 v1 s1 s2 : Int}
    (h0 : hEntry l A B r1 0 * hEntry l A B r2 0 = v0)
    (h1 : hEntry l A B r1 1 * hEntry l A B r2 1 = v1)
    (hs1 : sumRange l (fun j => hEntry l A B r1 (2 + j) * hEntry l A B r2 (2 + j)) = s1)
    (hs2 : sumRange l (fun j => hEntry l A B r1 (2 + l + j) * hEntry l A B r2 (2 + l + j)) = s2) :
    hDot l A B r1 r2 = v0 + v1 + s1 + s2 := by
  rw [hDot_split, h0, h1, hs1, hs2]

theorem two_circulant_hadamard {l : Nat} {A B : Nat → Int}
    (hl : l > 0)
    (hApm : ∀ i, i < l → A i = 1 ∨ A i = -1)
    (hBpm : ∀ i, i < l → B i = 1 ∨ B i = -1)
    (hAsum : seqSum l A = 1)
    (hBsum : seqSum l B = 1)
    (hPaf : ∀ s, 1 ≤ s → s < l → paf l A s + paf l B s = -2) :
    ∀ r1 r2, r1 < 2 * l + 2 → r2 < 2 * l + 2 →
      hDot l A B r1 r2 = if r1 = r2 then (2 * l + 2 : Int) else 0 := by
  intro r1 r2 hr1 hr2
  have he0_0 : hEntry l A B 0 0 = -1 := by simp [hEntry]
  have he0_1 : hEntry l A B 0 1 = -1 := by simp [hEntry]
  have he0_2 : ∀ j, j < l → hEntry l A B 0 (2 + j) = 1 := by
    intro j _; simp [hEntry]
  have he0_3 : ∀ j, j < l → hEntry l A B 0 (2 + l + j) = 1 := by
    intro j _; simp [hEntry]; omega
  have he1_0 : hEntry l A B 1 0 = -1 := by simp [hEntry]
  have he1_1 : hEntry l A B 1 1 = 1 := by simp [hEntry]
  have he1_2 : ∀ j, j < l → hEntry l A B 1 (2 + j) = 1 := by
    intro j hj; unfold hEntry
    simp [show 2 + j ≠ 1 by omega, show 2 + j < 2 + l by omega]
  have he1_3 : ∀ j, j < l → hEntry l A B 1 (2 + l + j) = -1 := by
    intro j hj; unfold hEntry
    simp [show 2 + l + j ≠ 1 by omega, show ¬(2 + l + j < 2 + l) by omega]
  have he2_0 : ∀ r, 2 ≤ r → r < 2 + l → hEntry l A B r 0 = 1 := by
    intro r h1 h2; unfold hEntry
    simp [show r ≠ 0 by omega, show r ≠ 1 by omega, h2]
  have he2_1 : ∀ r, 2 ≤ r → r < 2 + l → hEntry l A B r 1 = 1 := by
    intro r h1 h2; unfold hEntry
    simp [show r ≠ 0 by omega, show r ≠ 1 by omega, h2]
  have he2_2 : ∀ r j, 2 ≤ r → r < 2 + l → j < l →
      hEntry l A B r (2 + j) = A ((j + l - (r - 2)) % l) := by
    intro r j h1 h2 hj; unfold hEntry
    simp [show r ≠ 0 by omega, show r ≠ 1 by omega, h2, show ¬(2 + j < 2) by omega,
          show 2 + j < 2 + l by omega]
  have he2_3 : ∀ r j, 2 ≤ r → r < 2 + l → j < l →
      hEntry l A B r (2 + l + j) = B ((j + l - (r - 2)) % l) := by
    intro r j h1 h2 hj; unfold hEntry
    simp [show r ≠ 0 by omega, show r ≠ 1 by omega, h2, show ¬(2 + l + j < 2) by omega,
          show ¬(2 + l + j < 2 + l) by omega]
  have he3_0 : ∀ r, 2 + l ≤ r → hEntry l A B r 0 = 1 := by
    intro r h1; unfold hEntry
    simp [show r ≠ 0 by omega, show r ≠ 1 by omega, show ¬(r < 2 + l) by omega]
  have he3_1 : ∀ r, 2 + l ≤ r → hEntry l A B r 1 = -1 := by
    intro r h1; unfold hEntry
    simp [show r ≠ 0 by omega, show r ≠ 1 by omega, show ¬(r < 2 + l) by omega]
  have he3_2 : ∀ r j, 2 + l ≤ r → j < l →
      hEntry l A B r (2 + j) = B (((r - (2 + l)) + l - j) % l) := by
    intro r j h1 hj; unfold hEntry
    simp [show r ≠ 0 by omega, show r ≠ 1 by omega, show ¬(r < 2 + l) by omega,
          show 2 + j ≠ 0 by omega, show 2 + j ≠ 1 by omega, show 2 + j < 2 + l by omega]
  have he3_3 : ∀ r j, 2 + l ≤ r → j < l →
      hEntry l A B r (2 + l + j) = -A (((r - (2 + l)) + l - j) % l) := by
    intro r j h1 hj; unfold hEntry
    simp [show r ≠ 0 by omega, show r ≠ 1 by omega, show ¬(r < 2 + l) by omega,
          show 2 + l + j ≠ 0 by omega, show 2 + l + j ≠ 1 by omega,
          show ¬(2 + l + j < 2 + l) by omega]

  -- Block dot-product lemmas (clean, zero metavariable ambiguity)
  have h00 : hDot l A B 0 0 = 2 * l + 2 := by
    rw [hDot_eval (by rw [he0_0]) (by rw [he0_1])
          (by rw [sumRange_congr (fun j hj => by rw [he0_2 j hj]), sumRange_const])
          (by rw [sumRange_congr (fun j hj => by rw [he0_3 j hj]), sumRange_const])]
    omega
  have h01 : hDot l A B 0 1 = 0 := by
    rw [hDot_eval (by rw [he0_0, he1_0]) (by rw [he0_1, he1_1])
          (by rw [sumRange_congr (fun j hj => by rw [he0_2 j hj, he1_2 j hj]), sumRange_const])
          (by rw [sumRange_congr (fun j hj => by rw [he0_3 j hj, he1_3 j hj]), sumRange_const])]
    omega
  have h11 : hDot l A B 1 1 = 2 * l + 2 := by
    rw [hDot_eval (by rw [he1_0]) (by rw [he1_1])
          (by rw [sumRange_congr (fun j hj => by rw [he1_2 j hj]), sumRange_const])
          (by rw [sumRange_congr (fun j hj => by rw [he1_3 j hj]), sumRange_const])]
    omega
  have h02 : ∀ r, 2 ≤ r → r < 2 + l → hDot l A B 0 r = 0 := by
    intro r h1 h2
    rw [hDot_eval (by rw [he0_0, he2_0 r h1 h2]) (by rw [he0_1, he2_1 r h1 h2])
          (by rw [sumRange_congr (fun j hj => by rw [he0_2 j hj, he2_2 r j h1 h2 hj, Int.one_mul]),
                  sum_circ_row (by omega) A, hAsum])
          (by rw [sumRange_congr (fun j hj => by rw [he0_3 j hj, he2_3 r j h1 h2 hj, Int.one_mul]),
                  sum_circ_row (by omega) B, hBsum])]
    omega
  have h03 : ∀ r, 2 + l ≤ r → r < 2 * l + 2 → hDot l A B 0 r = 0 := by
    intro r h1 h2
    rw [hDot_eval (by rw [he0_0, he3_0 r h1]) (by rw [he0_1, he3_1 r h1])
          (by rw [sumRange_congr (fun j hj => by rw [he0_2 j hj, he3_2 r j h1 hj, Int.one_mul]),
                  sum_circT_row (by omega) B, hBsum])
          (by rw [sumRange_congr (fun j hj => by rw [he0_3 j hj, he3_3 r j h1 hj, Int.one_mul]),
                  sumRange_neg, sum_circT_row (by omega) A, hAsum])]
    omega
  have h12 : ∀ r, 2 ≤ r → r < 2 + l → hDot l A B 1 r = 0 := by
    intro r h1 h2
    rw [hDot_eval (by rw [he1_0, he2_0 r h1 h2]) (by rw [he1_1, he2_1 r h1 h2])
          (by rw [sumRange_congr (fun j hj => by rw [he1_2 j hj, he2_2 r j h1 h2 hj, Int.one_mul]),
                  sum_circ_row (by omega) A, hAsum])
          (by rw [sumRange_congr (fun j hj => by rw [he1_3 j hj, he2_3 r j h1 h2 hj, Int.neg_mul, Int.one_mul]),
                  sumRange_neg, sum_circ_row (by omega) B, hBsum])]
    omega
  have h13 : ∀ r, 2 + l ≤ r → r < 2 * l + 2 → hDot l A B 1 r = 0 := by
    intro r h1 h2
    rw [hDot_eval (by rw [he1_0, he3_0 r h1]) (by rw [he1_1, he3_1 r h1])
          (by rw [sumRange_congr (fun j hj => by rw [he1_2 j hj, he3_2 r j h1 hj, Int.one_mul]),
                  sum_circT_row (by omega) B, hBsum])
          (by rw [sumRange_congr (fun j hj => by rw [he1_3 j hj, he3_3 r j h1 hj, Int.neg_mul_neg, Int.one_mul]),
                  sum_circT_row (by omega) A, hAsum])]
    omega
  have h23 : ∀ r1 r2, 2 ≤ r1 → r1 < 2 + l → 2 + l ≤ r2 → r2 < 2 * l + 2 → hDot l A B r1 r2 = 0 := by
    intro r1 r2 h1a h1b h2a h2b
    rw [hDot_eval (by rw [he2_0 r1 h1a h1b, he3_0 r2 h2a]) (by rw [he2_1 r1 h1a h1b, he3_1 r2 h2a])
          (by rw [sumRange_congr (fun j hj => by rw [he2_2 r1 j h1a h1b hj, he3_2 r2 j h2a hj])])
          (by rw [sumRange_congr (fun j hj => by rw [he2_3 r1 j h1a h1b hj, he3_3 r2 j h2a hj, Int.mul_neg]),
                  sumRange_neg, circ_cross_comm (by omega) (by omega) B A])]
    omega
  have h22 : ∀ r1 r2, 2 ≤ r1 → r1 < 2 + l → 2 ≤ r2 → r2 < 2 + l →
      hDot l A B r1 r2 = if r1 = r2 then (2 * l + 2 : Int) else 0 := by
    intro r1 r2 h1a h1b h2a h2b
    rw [hDot_eval (by rw [he2_0 r1 h1a h1b, he2_0 r2 h2a h2b]) (by rw [he2_1 r1 h1a h1b, he2_1 r2 h2a h2b])
          (by rw [sumRange_congr (fun j hj => by rw [he2_2 r1 j h1a h1b hj, he2_2 r2 j h2a h2b hj]),
                  circ_dot_self (by omega) (by omega) A])
          (by rw [sumRange_congr (fun j hj => by rw [he2_3 r1 j h1a h1b hj, he2_3 r2 j h2a h2b hj]),
                  circ_dot_self (by omega) (by omega) B])]
    if heq : r1 = r2 then
      subst heq
      have hmod0 : ((r1 - 2) + l - (r1 - 2)) % l = 0 := by
        have : (r1 - 2) + l - (r1 - 2) = l := by omega
        rw [this, Nat.mod_self]
      rw [hmod0, paf_zero_pm1 hApm, paf_zero_pm1 hBpm]
      simp; omega
    else
      have hspos : 1 ≤ ((r1 - 2) + l - (r2 - 2)) % l :=
        mod_diff_pos (by omega) (by omega) (by omega)
      have hslt : ((r1 - 2) + l - (r2 - 2)) % l < l := Nat.mod_lt _ hl
      have hp := hPaf _ hspos hslt
      simp [heq]; omega
  have h33 : ∀ r1 r2, 2 + l ≤ r1 → r1 < 2 * l + 2 → 2 + l ≤ r2 → r2 < 2 * l + 2 →
      hDot l A B r1 r2 = if r1 = r2 then (2 * l + 2 : Int) else 0 := by
    intro r1 r2 h1a h1b h2a h2b
    rw [hDot_eval (by rw [he3_0 r1 h1a, he3_0 r2 h2a]) (by rw [he3_1 r1 h1a, he3_1 r2 h2a])
          (by rw [sumRange_congr (fun j hj => by rw [he3_2 r1 j h1a hj, he3_2 r2 j h2a hj]),
                  circT_dot_self (by omega) (by omega) B])
          (by rw [sumRange_congr (fun j hj => by rw [he3_3 r1 j h1a hj, he3_3 r2 j h2a hj, Int.neg_mul_neg]),
                  circT_dot_self (by omega) (by omega) A])]
    if heq : r1 = r2 then
      subst heq
      have hmod0 : ((r1 - (2 + l)) + l - (r1 - (2 + l))) % l = 0 := by
        have : (r1 - (2 + l)) + l - (r1 - (2 + l)) = l := by omega
        rw [this, Nat.mod_self]
      rw [hmod0, paf_zero_pm1 hBpm, paf_zero_pm1 hApm]
      simp; omega
    else
      have hspos : 1 ≤ ((r2 - (2 + l)) + l - (r1 - (2 + l))) % l :=
        mod_diff_pos (by omega) (by omega) (by omega)
      have hslt : ((r2 - (2 + l)) + l - (r1 - (2 + l))) % l < l := Nat.mod_lt _ hl
      have hp := hPaf _ hspos hslt
      simp [heq]; omega

  if c10 : r1 = 0 then
    subst c10
    if c20 : r2 = 0 then subst c20; simp [h00]
    else if c21 : r2 = 1 then subst c21; simp [h01]
    else if c22 : r2 < 2 + l then rw [h02 r2 (by omega) c22, ite_eq_right (fun h => absurd h.symm c20)]
    else rw [h03 r2 (by omega) hr2, ite_eq_right (fun h => absurd h.symm c20)]
  else if c11 : r1 = 1 then
    subst c11
    if c20 : r2 = 0 then subst c20; rw [hDot_symm, h01]; simp
    else if c21 : r2 = 1 then subst c21; simp [h11]
    else if c22 : r2 < 2 + l then rw [h12 r2 (by omega) c22, ite_eq_right (fun h => absurd h.symm c21)]
    else rw [h13 r2 (by omega) hr2, ite_eq_right (fun h => absurd h.symm c21)]
  else if c12 : r1 < 2 + l then
    if c20 : r2 = 0 then subst c20; rw [hDot_symm, h02 r1 (by omega) c12, ite_eq_right (fun h => absurd h c10)]
    else if c21 : r2 = 1 then subst c21; rw [hDot_symm, h12 r1 (by omega) c12, ite_eq_right (fun h => absurd h c11)]
    else if c22 : r2 < 2 + l then exact h22 r1 r2 (by omega) c12 (by omega) c22
    else rw [h23 r1 r2 (by omega) c12 (by omega) hr2, ite_eq_right (fun h => by omega)]
  else
    if c20 : r2 = 0 then subst c20; rw [hDot_symm, h03 r1 (by omega) hr1, ite_eq_right (fun h => absurd h c10)]
    else if c21 : r2 = 1 then subst c21; rw [hDot_symm, h13 r1 (by omega) hr1, ite_eq_right (fun h => absurd h c11)]
    else if c22 : r2 < 2 + l then rw [hDot_symm, h23 r2 r1 (by omega) c22 (by omega) hr1, ite_eq_right (fun h => by omega)]
    else exact h33 r1 r2 (by omega) hr1 (by omega) hr2

/-! ## Concrete Kernel Verification for Open Length L = 195 (Zero native_decide!) -/

theorem seqA_pm1 : ∀ i, i < L → seqA i = 1 ∨ seqA i = -1 := by
  intro i _
  unfold seqA
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem seqB_pm1 : ∀ i, i < L → seqB i = 1 ∨ seqB i = -1 := by
  intro i _
  unfold seqB
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem lp195_sum_a : seqSum L seqA = 1 := by decide
theorem lp195_sum_b : seqSum L seqB = 1 := by decide

def intEqBool : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

theorem intEqBool_sound {a b : Int} (h : intEqBool a b = true) : a = b := by
  cases a with
  | ofNat n =>
    cases b with
    | ofNat m =>
      simp only [intEqBool] at h
      exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
    | negSucc m => simp [intEqBool] at h
  | negSucc n =>
    cases b with
    | ofNat m => simp [intEqBool] at h
    | negSucc m =>
      simp only [intEqBool] at h
      exact congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)

def checkPafRange (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if intEqBool (paf L seqA (lo + k) + paf L seqB (lo + k)) (-2) then
      checkPafRange lo k
    else false

theorem checkPafRange_sound (lo count : Nat) (h : checkPafRange lo count = true) :
    ∀ s, lo ≤ s → s < lo + count → paf L seqA s + paf L seqB s = -2 := by
  induction count with
  | zero => intro s h1 h2; omega
  | succ k ih =>
    unfold checkPafRange at h
    cases hb : intEqBool (paf L seqA (lo + k) + paf L seqB (lo + k)) (-2) with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      intro s h1 h2
      if hsk : s = lo + k then
        subst hsk; exact intEqBool_sound hb
      else
        exact ih h s h1 (by omega)

theorem lp195_paf_1_25 : checkPafRange 1 25 = true := by decide
theorem lp195_paf_26_50 : checkPafRange 26 25 = true := by decide
theorem lp195_paf_51_75 : checkPafRange 51 25 = true := by decide
theorem lp195_paf_76_97 : checkPafRange 76 22 = true := by decide

theorem lp195_paf_half : ∀ s, 1 ≤ s → s ≤ 97 → paf L seqA s + paf L seqB s = -2 := by
  intro s h1 h2
  if c1 : s < 26 then
    exact checkPafRange_sound 1 25 lp195_paf_1_25 s h1 c1
  else if c2 : s < 51 then
    exact checkPafRange_sound 26 25 lp195_paf_26_50 s (by omega) c2
  else if c3 : s < 76 then
    exact checkPafRange_sound 51 25 lp195_paf_51_75 s (by omega) c3
  else
    exact checkPafRange_sound 76 22 lp195_paf_76_97 s (by omega) (by omega)

theorem lp195_paf_exact : ∀ s, 1 ≤ s → s < L → paf L seqA s + paf L seqB s = -2 := by
  intro s h1 h2
  have h2' : s < 195 := h2
  if hle : s ≤ 97 then
    exact lp195_paf_half s h1 hle
  else
    have hs' : 195 - s < 195 := by omega
    have hsymA := paf_symm hs' seqA
    have hsymB := paf_symm hs' seqB
    have hsub : 195 - (195 - s) = s := by omega
    rw [hsub] at hsymA hsymB
    change paf 195 seqA s + paf 195 seqB s = -2
    rw [hsymA, hsymB]
    exact lp195_paf_half (195 - s) (by omega) (by omega)

theorem lp195_legendre_pair :
    seqSum L seqA = 1 ∧ seqSum L seqB = 1 ∧
    (∀ s, 1 ≤ s → s < L → paf L seqA s + paf L seqB s = -2) :=
  ⟨lp195_sum_a, lp195_sum_b, lp195_paf_exact⟩

theorem hadamard392_entries_pm1 :
    ∀ r c, hEntry L seqA seqB r c = 1 ∨ hEntry L seqA seqB r c = -1 :=
  hEntry_pm1 seqA_pm1 seqB_pm1 (by decide)

theorem hadamard392_orthogonal :
    ∀ r1 r2, r1 < N → r2 < N →
      hDot L seqA seqB r1 r2 = if r1 = r2 then (392 : Int) else 0 :=
  two_circulant_hadamard (by decide) seqA_pm1 seqB_pm1 lp195_sum_a lp195_sum_b lp195_paf_exact

/-! ## Broken-Model Negative Controls (5 Literal neg_ctrl_* Theorems) -/

def seqA_flip0 (i : Nat) : Int :=
  if i % L = 0 then -seqA i else seqA i

def seqB_flip0 (i : Nat) : Int :=
  if i % L = 0 then -seqB i else seqB i

def seqA_swap09 (i : Nat) : Int :=
  if i % L = 0 then seqA 9 else if i % L = 9 then seqA 0 else seqA i

theorem neg_ctrl_flip_a0_breaks_sum : seqSum L seqA_flip0 ≠ 1 := by decide

theorem neg_ctrl_flip_b0_breaks_sum : seqSum L seqB_flip0 ≠ 1 := by decide

theorem neg_ctrl_swap_a09_preserves_sum_but_breaks_paf :
    seqSum L seqA_swap09 = 1 ∧ paf L seqA_swap09 1 + paf L seqB 1 ≠ -2 := by decide

theorem neg_ctrl_wrong_paf_target : paf L seqA 1 + paf L seqB 1 ≠ 0 := by decide

theorem neg_ctrl_wrong_hadamard_diag : hDot L seqA seqB 0 0 ≠ 390 := by
  have h := hadamard392_orthogonal 0 0 (by decide) (by decide)
  simp at h
  omega

#print axioms lp195_legendre_pair
#print axioms hadamard392_entries_pm1
#print axioms hadamard392_orthogonal
#print axioms neg_ctrl_flip_a0_breaks_sum
#print axioms neg_ctrl_flip_b0_breaks_sum
#print axioms neg_ctrl_swap_a09_preserves_sum_but_breaks_paf
#print axioms neg_ctrl_wrong_paf_target
#print axioms neg_ctrl_wrong_hadamard_diag
