/-
  MatMulUBSoundness.lean
  Standalone Official Lean 4.36.0 (Zero Mathlib, Pure Kernel Checked, Standard Core Axioms Only).
  Proves:
    1. Exact textbook equivalence: Integer-scaled Brent equations `IsBrentDecompZ` (with D != 0)
       ==> Exact Bilinear Matrix Multiplication over Int (`IsBilinearMatMulZ`)
       ==> Exact Bilinear Matrix Multiplication over Rat (`IsBilinearMatMulQ`, zero semantic gap!).
    2. Universal Compositional Preservation Theorems:
       - `rot_cyclic_sound`: Cyclic invariance <m,n,p:R> -> <n,p,m:R>
       - `transpose_sound`: Transposition invariance <m,n,p:R> -> <p,n,m:R>
       - `kronecker_sound`: Exact Kronecker product <m1,n1,p1:R1> x <m2,n2,p2:R2> -> <m1*m2,n1*n2,p1*p2:R1*R2>
       - `oblique_proj_sound`: Oblique Hyperplane Projection Deletion (E, Pi with Pi*E = dPi*I)
       - `kr_nullspace_elim_sound`: Khatri-Rao Nullspace Shift + Pivot-Exchange Zero-Term Elimination
    3. Pure-kernel Boolean checker bridges (`checkAllFin_sound`, `checkBrentZ_sound`).
    4. Three genuine broken-model negative controls (`neg_ctrl_1..3`).
-/

namespace MatMulUB

/-! ## 1. Finite Sums over `Int` and `Rat` & Arithmetic Helpers -/

theorem div_lt_of_lt_mul_right {a b c : Nat} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm b c ▸ h)

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def sumFinQ : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumFinQ n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFinQ_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    sumFinQ n f = sumFinQ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinQ]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_cast {a b : Nat} (h : a = b) (f : Fin a → Int) :
    sumFin a f = sumFin b (fun x => f ⟨x.val, h ▸ x.isLt⟩) := by
  subst h
  rfl

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFinQ_zero (n : Nat) : sumFinQ n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinQ]
    rw [ih, Rat.zero_add]

theorem sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFinQ_add (n : Nat) (f g : Fin n → Rat) :
    sumFinQ n (fun i => f i + g i) = sumFinQ n f + sumFinQ n g := by
  induction n with
  | zero => simp [sumFinQ, Rat.zero_add]
  | succ n ih =>
    simp only [sumFinQ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Rat.add_assoc, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc (sumFinQ n (fun i => g i.castSucc)),
        Rat.add_comm (sumFinQ n (fun i => g i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩),
        Rat.add_assoc]

theorem sumFin_sub (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    c * sumFin n f = sumFin n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [Int.mul_add, ih]

theorem sumFin_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFin n f * c = sumFin n (fun i => f i * c) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [Int.add_mul, ih]

theorem sumFinQ_mul_left (n : Nat) (c : Rat) (f : Fin n → Rat) :
    c * sumFinQ n f = sumFinQ n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumFinQ]
  | succ n ih =>
    simp only [sumFinQ]
    rw [Rat.mul_add, ih]

theorem sumFinQ_mul_right (n : Nat) (f : Fin n → Rat) (c : Rat) :
    sumFinQ n f * c = sumFinQ n (fun i => f i * c) := by
  induction n with
  | zero => simp [sumFinQ]
  | succ n ih =>
    simp only [sumFinQ]
    rw [Rat.add_mul, ih]

theorem sumFin_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem sumFinQ_comm (m n : Nat) (f : Fin m → Fin n → Rat) :
    sumFinQ m (fun i => sumFinQ n (fun j => f i j)) =
    sumFinQ n (fun j => sumFinQ m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinQ]
    exact (sumFinQ_zero n).symm
  | succ m ih =>
    simp only [sumFinQ]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFinQ_add]

theorem sumFin_delta_left {n : Nat} (a : Fin n) (f : Fin n → Int) :
    sumFin n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [sumFin]
    by_cases h : a.val < n
    · have ha : a = (⟨a.val, h⟩ : Fin n).castSucc := Fin.ext rfl
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := by
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
        omega
      simp only [hne, ite_false, Int.add_zero]
      have hcongr : ∀ i : Fin n,
          (if i.castSucc = a then f i.castSucc else 0) =
          (if i = ⟨a.val, h⟩ then f i.castSucc else 0) := by
        intro i
        by_cases hi : i = ⟨a.val, h⟩
        · subst hi
          have h1 : (⟨a.val, h⟩ : Fin n).castSucc = a := ha.symm
          simp only [h1, ite_true]
        · have h1 : i.castSucc ≠ a := fun heq => hi (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val heq))
          simp only [h1, hi, ite_false]
      rw [sumFin_congr hcongr, ih ⟨a.val, h⟩ (fun i => f i.castSucc), ← ha]
    · have ha : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp; omega)
      have h0 : ∀ i : Fin n, (if i.castSucc = a then f i.castSucc else 0) = 0 := by
        intro i
        have hne : i.castSucc ≠ a := by
          intro heq
          have hv := congrArg Fin.val heq
          have hi := i.isLt
          rw [ha] at hv
          simp [Fin.castSucc] at hv
          omega
        simp only [hne, ite_false]
      rw [sumFin_congr h0, sumFin_zero, Int.zero_add, ha]
      simp only [ite_true]

theorem sumFinQ_delta_left {n : Nat} (a : Fin n) (f : Fin n → Rat) :
    sumFinQ n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [sumFinQ]
    by_cases h : a.val < n
    · have ha : a = (⟨a.val, h⟩ : Fin n).castSucc := Fin.ext rfl
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := by
        intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
      simp only [hne, ite_false, Rat.add_zero]
      have hcongr : ∀ i : Fin n,
          (if i.castSucc = a then f i.castSucc else 0) =
          (if i = ⟨a.val, h⟩ then f i.castSucc else 0) := by
        intro i
        by_cases hi : i = ⟨a.val, h⟩
        · subst hi
          have h1 : (⟨a.val, h⟩ : Fin n).castSucc = a := ha.symm
          simp only [h1, ite_true]
        · have h1 : i.castSucc ≠ a := fun heq => hi (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val heq))
          simp only [h1, hi, ite_false]
      rw [sumFinQ_congr hcongr, ih ⟨a.val, h⟩ (fun i => f i.castSucc), ← ha]
    · have ha : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp; omega)
      have h0 : ∀ i : Fin n, (if i.castSucc = a then f i.castSucc else 0) = 0 := by
        intro i
        have hne : i.castSucc ≠ a := by
          intro heq; have hv := congrArg Fin.val heq; have hi := i.isLt
          rw [ha] at hv; simp [Fin.castSucc] at hv; omega
        simp only [hne, ite_false]
      rw [sumFinQ_congr h0, sumFinQ_zero, Rat.zero_add, ha]
      simp only [ite_true]

theorem sumFin_add_split (a b : Nat) (f : Fin (a + b) → Int) :
    sumFin (a + b) f =
    sumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
    sumFin b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp only [sumFin, Int.add_zero]
    exact sumFin_congr (fun _ => rfl)
  | succ b ih =>
    have hstep : sumFin (a + (b + 1)) f =
        sumFin (a + b) (fun x => f x.castSucc) + f ⟨a + b, Nat.lt_succ_self (a + b)⟩ := rfl
    rw [hstep, ih (fun x => f x.castSucc)]
    simp only [sumFin]
    rw [Int.add_assoc]
    congr 1

theorem sumFin_mul_split (m n : Nat) (hn : 0 < n) (f : Fin m → Fin n → Int) :
    sumFin (m * n) (fun x =>
      f ⟨x.val / n, div_lt_of_lt_mul_right x.isLt⟩
        ⟨x.val % n, Nat.mod_lt x.val hn⟩) =
    sumFin m (fun i => sumFin n (fun j => f i j)) := by
  induction m with
  | zero =>
    rw [sumFin_cast (Nat.zero_mul n)]
    rfl
  | succ m ih =>
    rw [sumFin_cast (Nat.succ_mul m n)]
    rw [sumFin_add_split (m * n) n]
    simp only [sumFin]
    congr 1
    · rw [← ih (fun i j => f i.castSucc j)]
      apply sumFin_congr
      intro x
      rfl
    · apply sumFin_congr
      intro j
      have hd : (m * n + j.val) / n = m := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hm : (m * n + j.val) % n = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      congr 1
      · exact Fin.ext hd
      · exact Fin.ext hm

theorem sumFin_intCastQ (n : Nat) (f : Fin n → Int) :
    ((sumFin n f : Int) : Rat) = sumFinQ n (fun i => (f i : Rat)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, sumFinQ]
    rw [Rat.intCast_add, ih]

theorem sumFin_kept_eq {R R' : Nat} (kept : Fin R' → Fin R)
    (idxOf : Fin R → Option (Fin R'))
    (hLeft : ∀ a : Fin R', idxOf (kept a) = some a)
    (hRight : ∀ (r : Fin R) (a : Fin R'), idxOf r = some a → kept a = r)
    (f : Fin R → Int)
    (hZero : ∀ r : Fin R, idxOf r = none → f r = 0) :
    sumFin R' (fun a => f (kept a)) = sumFin R f := by
  have h1 : sumFin R' (fun a => f (kept a)) =
      sumFin R' (fun a => sumFin R (fun r => if r = kept a then f r else 0)) := by
    apply sumFin_congr
    intro a
    exact (sumFin_delta_left (kept a) f).symm
  rw [h1, sumFin_comm]
  apply sumFin_congr
  intro r
  cases hr : idxOf r with
  | none =>
    have hne : ∀ a : Fin R', (if r = kept a then f r else 0) = 0 := by
      intro a
      have hneq : r ≠ kept a := by
        intro heq
        rw [heq, hLeft a] at hr
        contradiction
      simp only [hneq, ite_false]
    rw [sumFin_congr hne, sumFin_zero, hZero r hr]
  | some a0 =>
    have hcongr : ∀ a : Fin R',
        (if r = kept a then f r else 0) = (if a = a0 then f r else 0) := by
      intro a
      by_cases ha : a = a0
      · subst ha
        have hka : r = kept a := (hRight r a hr).symm
        simp only [hka, ite_true]
      · have hneq : r ≠ kept a := by
          intro heq
          rw [heq, hLeft a] at hr
          exact ha (Option.some.inj hr)
        simp only [hneq, ha, ite_false]
    rw [sumFin_congr hcongr, sumFin_delta_left a0 (fun _ => f r)]

/-! ## Ring Rearrangement Helpers (Int and Rat) -/

private theorem int_rearr_brent (u a v b w : Int) :
    u * a * (v * b) * w = u * v * w * (a * b) := by
  have h1 : u * a * (v * b) = (u * v) * (a * b) := by
    rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc a v b, Int.mul_comm a v, Int.mul_assoc]
  rw [h1, Int.mul_assoc, Int.mul_comm (a * b) w, ← Int.mul_assoc]

private theorem rat_rearr_brent (u a v b w d : Rat) :
    u * a * (v * b) * (w * d) = (u * v * w) * (d * (a * b)) := by
  have h1 : u * a * (v * b) = (u * v) * (a * b) := by
    rw [Rat.mul_assoc, Rat.mul_assoc, ← Rat.mul_assoc a v b, Rat.mul_comm a v, Rat.mul_assoc]
  rw [h1, Rat.mul_assoc, ← Rat.mul_assoc (a * b) w d, Rat.mul_comm (a * b) w,
      Rat.mul_assoc w (a * b) d, Rat.mul_comm (a * b) d, ← Rat.mul_assoc (u * v) w]

private theorem int_rearr_kron (u1 u2 v1 v2 w1 w2 : Int) :
    (u1 * u2) * (v1 * v2) * (w1 * w2) = (u1 * v1 * w1) * (u2 * v2 * w2) := by
  have h1 : (u1 * u2) * (v1 * v2) = (u1 * v1) * (u2 * v2) := by
    rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc u2 v1 v2, Int.mul_comm u2 v1, Int.mul_assoc]
  rw [h1, Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (u2 * v2) w1 w2,
      Int.mul_comm (u2 * v2) w1, Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]

private theorem int_rearr_oblique (e u v w p : Int) :
    (e * u) * v * (w * p) = (p * e) * (u * v * w) := by
  rw [Int.mul_assoc e u v, ← Int.mul_assoc (e * (u * v)) w p, Int.mul_comm _ p,
      Int.mul_assoc e (u * v) w, Int.mul_assoc p e]

private theorem int_rearr_null (u v n x : Int) :
    u * v * (n * x) = n * (u * v) * x := by
  rw [← Int.mul_assoc, Int.mul_comm (u * v) n]

/-! ## 2. Textbook Matrix Multiplication Tensor Rank Definitions & Exact Bridge -/

def IsBrentDecompZ (m n p R : Nat) (D : Int)
    (U : Fin R → Fin m → Fin n → Int)
    (V : Fin R → Fin n → Fin p → Int)
    (W : Fin R → Fin p → Fin m → Int) : Prop :=
  ∀ (i1 i2 : Fin m) (j1 j2 : Fin n) (k1 k2 : Fin p),
    sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k2 i2) =
    if i1 = i2 ∧ j1 = j2 ∧ k1 = k2 then D else 0

def IsBilinearMatMulZ (m n p R : Nat) (D : Int)
    (U : Fin R → Fin m → Fin n → Int)
    (V : Fin R → Fin n → Fin p → Int)
    (W : Fin R → Fin p → Fin m → Int) : Prop :=
  ∀ (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) (i : Fin m) (k : Fin p),
    sumFin R (fun r =>
      (sumFin m (fun i' => sumFin n (fun j' => U r i' j' * A i' j'))) *
      (sumFin n (fun j' => sumFin p (fun k' => V r j' k' * B j' k'))) *
      W r k i) =
    D * sumFin n (fun j => A i j * B j k)

def IsBilinearMatMulQ (m n p R : Nat)
    (U : Fin R → Fin m → Fin n → Rat)
    (V : Fin R → Fin n → Fin p → Rat)
    (W : Fin R → Fin p → Fin m → Rat) : Prop :=
  ∀ (A : Fin m → Fin n → Rat) (B : Fin n → Fin p → Rat) (i : Fin m) (k : Fin p),
    sumFinQ R (fun r =>
      (sumFinQ m (fun i' => sumFinQ n (fun j' => U r i' j' * A i' j'))) *
      (sumFinQ n (fun j' => sumFinQ p (fun k' => V r j' k' * B j' k'))) *
      W r k i) =
    sumFinQ n (fun j => A i j * B j k)

theorem brentZ_implies_bilinearZ {m n p R : Nat} {D : Int}
    {U : Fin R → Fin m → Fin n → Int}
    {V : Fin R → Fin n → Fin p → Int}
    {W : Fin R → Fin p → Fin m → Int}
    (hB : IsBrentDecompZ m n p R D U V W) :
    IsBilinearMatMulZ m n p R D U V W := by
  intro A B i k
  have hexp : ∀ r : Fin R,
      (sumFin m (fun i1 => sumFin n (fun j1 => U r i1 j1 * A i1 j1))) *
      (sumFin n (fun j2 => sumFin p (fun k1 => V r j2 k1 * B j2 k1))) * W r k i =
      sumFin m (fun i1 => sumFin n (fun j1 => sumFin n (fun j2 => sumFin p (fun k1 =>
        (U r i1 j1 * V r j2 k1 * W r k i) * (A i1 j1 * B j2 k1))))) := by
    intro r
    rw [sumFin_mul_right, sumFin_mul_right]
    apply sumFin_congr; intro i1
    rw [sumFin_mul_right, sumFin_mul_right]
    apply sumFin_congr; intro j1
    rw [sumFin_mul_left, sumFin_mul_right]
    apply sumFin_congr; intro j2
    rw [sumFin_mul_left, sumFin_mul_right]
    apply sumFin_congr; intro k1
    exact int_rearr_brent _ _ _ _ _
  rw [sumFin_congr hexp, sumFin_comm R m]
  have hswap1 : ∀ i1 : Fin m,
      sumFin R (fun r => sumFin n (fun j1 => sumFin n (fun j2 => sumFin p (fun k1 =>
        (U r i1 j1 * V r j2 k1 * W r k i) * (A i1 j1 * B j2 k1))))) =
      sumFin n (fun j1 => sumFin n (fun j2 => sumFin p (fun k1 =>
        (sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k i)) * (A i1 j1 * B j2 k1)))) := by
    intro i1
    rw [sumFin_comm R n]
    apply sumFin_congr; intro j1
    rw [sumFin_comm R n]
    apply sumFin_congr; intro j2
    rw [sumFin_comm R p]
    apply sumFin_congr; intro k1
    rw [sumFin_mul_right]
  rw [sumFin_congr hswap1]
  have hsub : ∀ i1 : Fin m,
      sumFin n (fun j1 => sumFin n (fun j2 => sumFin p (fun k1 =>
        (sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k i)) * (A i1 j1 * B j2 k1)))) =
      if i1 = i then D * sumFin n (fun j => A i1 j * B j k) else 0 := by
    intro i1
    by_cases hi : i1 = i
    · simp only [hi, ite_true, sumFin_mul_left]
      apply sumFin_congr; intro j1
      have hj : ∀ j2 : Fin n,
          sumFin p (fun k1 => (sumFin R (fun r => U r i j1 * V r j2 k1 * W r k i)) * (A i j1 * B j2 k1)) =
          if j2 = j1 then D * (A i j1 * B j2 k) else 0 := by
        intro j2
        by_cases hj2 : j2 = j1
        · simp only [hj2, ite_true]
          have hk : ∀ k1 : Fin p,
              (sumFin R (fun r => U r i j1 * V r j1 k1 * W r k i)) * (A i j1 * B j1 k1) =
              if k1 = k then D * (A i j1 * B j1 k1) else 0 := by
            intro k1
            rw [hB i i j1 j1 k1 k]
            by_cases hk1 : k1 = k
            · simp only [hk1, and_self, ite_true]
            · simp only [hk1, and_false, ite_false, Int.zero_mul]
          rw [sumFin_congr hk, sumFin_delta_left k (fun k1 => D * (A i j1 * B j1 k1))]
        · simp only [hj2, ite_false]
          have h0 : ∀ k1 : Fin p,
              (sumFin R (fun r => U r i j1 * V r j2 k1 * W r k i)) * (A i j1 * B j2 k1) = 0 := by
            intro k1
            have hjne : j1 ≠ j2 := fun h => hj2 h.symm
            rw [hB i i j1 j2 k1 k]
            simp only [hjne, false_and, and_false, ite_false, Int.zero_mul]
          rw [sumFin_congr h0, sumFin_zero]
      rw [sumFin_congr hj, sumFin_delta_left j1 (fun j2 => D * (A i j1 * B j2 k))]
    · simp only [hi, ite_false]
      have h0 : ∀ j1 : Fin n,
          sumFin n (fun j2 => sumFin p (fun k1 =>
            (sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k i)) * (A i1 j1 * B j2 k1))) = 0 := by
        intro j1
        have h0' : ∀ j2 : Fin n,
            sumFin p (fun k1 =>
              (sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k i)) * (A i1 j1 * B j2 k1)) = 0 := by
          intro j2
          have h0'' : ∀ k1 : Fin p,
              (sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k i)) * (A i1 j1 * B j2 k1) = 0 := by
            intro k1
            rw [hB i1 i j1 j2 k1 k]
            simp only [hi, false_and, ite_false, Int.zero_mul]
          rw [sumFin_congr h0'', sumFin_zero]
        rw [sumFin_congr h0', sumFin_zero]
      rw [sumFin_congr h0, sumFin_zero]
  rw [sumFin_congr hsub, sumFin_delta_left i (fun i1 => D * sumFin n (fun j => A i1 j * B j k))]

theorem brentZ_implies_bilinearQ {m n p R : Nat} {D : Int} (hD : D ≠ 0)
    {U : Fin R → Fin m → Fin n → Int}
    {V : Fin R → Fin n → Fin p → Int}
    {W : Fin R → Fin p → Fin m → Int}
    (hB : IsBrentDecompZ m n p R D U V W) :
    IsBilinearMatMulQ m n p R
      (fun r i j => (U r i j : Rat))
      (fun r j k => (V r j k : Rat))
      (fun r k i => (W r k i : Rat) * ((D : Rat)⁻¹)) := by
  intro A B i k
  have hDQ : (D : Rat) ≠ 0 := by
    intro h0
    apply hD
    have hcast : ((D : Int) : Rat) = ((0 : Int) : Rat) := h0
    exact Rat.intCast_inj.mp hcast
  have hexp : ∀ r : Fin R,
      (sumFinQ m (fun i1 => sumFinQ n (fun j1 => (U r i1 j1 : Rat) * A i1 j1))) *
      (sumFinQ n (fun j2 => sumFinQ p (fun k1 => (V r j2 k1 : Rat) * B j2 k1))) *
      ((W r k i : Rat) * (D : Rat)⁻¹) =
      sumFinQ m (fun i1 => sumFinQ n (fun j1 => sumFinQ n (fun j2 => sumFinQ p (fun k1 =>
        (((U r i1 j1 * V r j2 k1 * W r k i : Int) : Rat) * ((D : Rat)⁻¹ * (A i1 j1 * B j2 k1))))))) := by
    intro r
    rw [sumFinQ_mul_right, sumFinQ_mul_right]
    apply sumFinQ_congr; intro i1
    rw [sumFinQ_mul_right, sumFinQ_mul_right]
    apply sumFinQ_congr; intro j1
    rw [sumFinQ_mul_left, sumFinQ_mul_right]
    apply sumFinQ_congr; intro j2
    rw [sumFinQ_mul_left, sumFinQ_mul_right]
    apply sumFinQ_congr; intro k1
    rw [Rat.intCast_mul, Rat.intCast_mul]
    exact rat_rearr_brent _ _ _ _ _ _
  rw [sumFinQ_congr hexp, sumFinQ_comm R m]
  have hswap : ∀ i1 : Fin m,
      sumFinQ R (fun r => sumFinQ n (fun j1 => sumFinQ n (fun j2 => sumFinQ p (fun k1 =>
        (((U r i1 j1 * V r j2 k1 * W r k i : Int) : Rat) * ((D : Rat)⁻¹ * (A i1 j1 * B j2 k1))))))) =
      sumFinQ n (fun j1 => sumFinQ n (fun j2 => sumFinQ p (fun k1 =>
        ((sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k i) : Int) : Rat) *
        ((D : Rat)⁻¹ * (A i1 j1 * B j2 k1))))) := by
    intro i1
    rw [sumFinQ_comm R n]
    apply sumFinQ_congr; intro j1
    rw [sumFinQ_comm R n]
    apply sumFinQ_congr; intro j2
    rw [sumFinQ_comm R p]
    apply sumFinQ_congr; intro k1
    rw [← sumFinQ_mul_right, ← sumFin_intCastQ]
  rw [sumFinQ_congr hswap]
  have hsub : ∀ i1 : Fin m,
      sumFinQ n (fun j1 => sumFinQ n (fun j2 => sumFinQ p (fun k1 =>
        ((sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k i) : Int) : Rat) *
        ((D : Rat)⁻¹ * (A i1 j1 * B j2 k1))))) =
      if i1 = i then sumFinQ n (fun j => A i1 j * B j k) else 0 := by
    intro i1
    by_cases hi : i1 = i
    · simp only [hi, ite_true]
      apply sumFinQ_congr; intro j1
      have hj : ∀ j2 : Fin n,
          sumFinQ p (fun k1 =>
            ((sumFin R (fun r => U r i j1 * V r j2 k1 * W r k i) : Int) : Rat) *
            ((D : Rat)⁻¹ * (A i j1 * B j2 k1))) =
          if j2 = j1 then A i j1 * B j2 k else 0 := by
        intro j2
        by_cases hj2 : j2 = j1
        · simp only [hj2, ite_true]
          have hk : ∀ k1 : Fin p,
              ((sumFin R (fun r => U r i j1 * V r j1 k1 * W r k i) : Int) : Rat) *
              ((D : Rat)⁻¹ * (A i j1 * B j1 k1)) =
              if k1 = k then A i j1 * B j1 k1 else 0 := by
            intro k1
            rw [hB i i j1 j1 k1 k]
            by_cases hk1 : k1 = k
            · simp only [hk1, and_self, ite_true]
              rw [← Rat.mul_assoc, Rat.mul_inv_cancel (D : Rat) hDQ, Rat.one_mul]
            · simp only [hk1, and_false, ite_false, Rat.intCast_zero, Rat.zero_mul]
          rw [sumFinQ_congr hk, sumFinQ_delta_left k (fun k1 => A i j1 * B j1 k1)]
        · simp only [hj2, ite_false]
          have h0 : ∀ k1 : Fin p,
              ((sumFin R (fun r => U r i j1 * V r j2 k1 * W r k i) : Int) : Rat) *
              ((D : Rat)⁻¹ * (A i j1 * B j2 k1)) = 0 := by
            intro k1
            have hjne : j1 ≠ j2 := fun h => hj2 h.symm
            rw [hB i i j1 j2 k1 k]
            simp only [hjne, false_and, and_false, ite_false, Rat.intCast_zero, Rat.zero_mul]
          rw [sumFinQ_congr h0, sumFinQ_zero]
      rw [sumFinQ_congr hj, sumFinQ_delta_left j1 (fun j2 => A i j1 * B j2 k)]
    · simp only [hi, ite_false]
      have h0 : ∀ j1 : Fin n,
          sumFinQ n (fun j2 => sumFinQ p (fun k1 =>
            ((sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k i) : Int) : Rat) *
            ((D : Rat)⁻¹ * (A i1 j1 * B j2 k1)))) = 0 := by
        intro j1
        have h0' : ∀ j2 : Fin n,
            sumFinQ p (fun k1 =>
              ((sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k i) : Int) : Rat) *
              ((D : Rat)⁻¹ * (A i1 j1 * B j2 k1))) = 0 := by
          intro j2
          have h0'' : ∀ k1 : Fin p,
              ((sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k i) : Int) : Rat) *
              ((D : Rat)⁻¹ * (A i1 j1 * B j2 k1)) = 0 := by
            intro k1
            rw [hB i1 i j1 j2 k1 k]
            simp only [hi, false_and, ite_false, Rat.intCast_zero, Rat.zero_mul]
          rw [sumFinQ_congr h0'', sumFinQ_zero]
        rw [sumFinQ_congr h0', sumFinQ_zero]
      rw [sumFinQ_congr h0, sumFinQ_zero]
  rw [sumFinQ_congr hsub, sumFinQ_delta_left i (fun i1 => sumFinQ n (fun j => A i1 j * B j k))]

/-! ## 3. Universal Compositional Preservation Theorems -/

theorem rot_cyclic_sound {m n p R : Nat} {D : Int}
    {U : Fin R → Fin m → Fin n → Int}
    {V : Fin R → Fin n → Fin p → Int}
    {W : Fin R → Fin p → Fin m → Int}
    (hB : IsBrentDecompZ m n p R D U V W) :
    IsBrentDecompZ n p m R D V W U := by
  intro j1 j2 k1 k2 i1 i2
  have hcongr : ∀ r : Fin R,
      V r j1 k1 * W r k2 i1 * U r i2 j2 =
      U r i2 j2 * V r j1 k1 * W r k2 i1 := by
    intro r
    rw [Int.mul_comm (V r j1 k1 * W r k2 i1) (U r i2 j2), ← Int.mul_assoc]
  rw [sumFin_congr hcongr, hB i2 i1 j2 j1 k1 k2]
  by_cases h : j1 = j2 ∧ k1 = k2 ∧ i1 = i2
  · rcases h with ⟨hj, hk, hi⟩
    subst hj; subst hk; subst hi
    simp only [and_self, ite_true]
  · have h' : ¬ (i2 = i1 ∧ j2 = j1 ∧ k1 = k2) := fun x => h ⟨x.2.1.symm, x.2.2, x.1.symm⟩
    simp only [h, h', ite_false]

theorem transpose_sound {m n p R : Nat} {D : Int}
    {U : Fin R → Fin m → Fin n → Int}
    {V : Fin R → Fin n → Fin p → Int}
    {W : Fin R → Fin p → Fin m → Int}
    (hB : IsBrentDecompZ m n p R D U V W) :
    IsBrentDecompZ p n m R D
      (fun r k j => V r j k)
      (fun r j i => U r i j)
      (fun r i k => W r k i) := by
  intro k1 k2 j1 j2 i1 i2
  have hcongr : ∀ r : Fin R,
      V r j1 k1 * U r i1 j2 * W r k2 i2 =
      U r i1 j2 * V r j1 k1 * W r k2 i2 := by
    intro r
    rw [Int.mul_comm (V r j1 k1) (U r i1 j2)]
  rw [sumFin_congr hcongr, hB i1 i2 j2 j1 k1 k2]
  by_cases h : k1 = k2 ∧ j1 = j2 ∧ i1 = i2
  · rcases h with ⟨hk, hj, hi⟩
    subst hk; subst hj; subst hi
    simp only [and_self, ite_true]
  · have h' : ¬ (i1 = i2 ∧ j2 = j1 ∧ k1 = k2) := fun x => h ⟨x.2.2, x.2.1.symm, x.1⟩
    simp only [h, h', ite_false]

theorem kronecker_sound
    {m1 n1 p1 R1 m2 n2 p2 R2 : Nat} {D1 D2 : Int}
    (hm2 : 0 < m2) (hn2 : 0 < n2) (hp2 : 0 < p2) (hR2 : 0 < R2)
    {U1 : Fin R1 → Fin m1 → Fin n1 → Int}
    {V1 : Fin R1 → Fin n1 → Fin p1 → Int}
    {W1 : Fin R1 → Fin p1 → Fin m1 → Int}
    {U2 : Fin R2 → Fin m2 → Fin n2 → Int}
    {V2 : Fin R2 → Fin n2 → Fin p2 → Int}
    {W2 : Fin R2 → Fin p2 → Fin m2 → Int}
    (h1 : IsBrentDecompZ m1 n1 p1 R1 D1 U1 V1 W1)
    (h2 : IsBrentDecompZ m2 n2 p2 R2 D2 U2 V2 W2) :
    IsBrentDecompZ (m1 * m2) (n1 * n2) (p1 * p2) (R1 * R2) (D1 * D2)
      (fun r i j =>
        U1 ⟨r.val / R2, div_lt_of_lt_mul_right r.isLt⟩
           ⟨i.val / m2, div_lt_of_lt_mul_right i.isLt⟩
           ⟨j.val / n2, div_lt_of_lt_mul_right j.isLt⟩ *
        U2 ⟨r.val % R2, Nat.mod_lt r.val hR2⟩
           ⟨i.val % m2, Nat.mod_lt i.val hm2⟩
           ⟨j.val % n2, Nat.mod_lt j.val hn2⟩)
      (fun r j k =>
        V1 ⟨r.val / R2, div_lt_of_lt_mul_right r.isLt⟩
           ⟨j.val / n2, div_lt_of_lt_mul_right j.isLt⟩
           ⟨k.val / p2, div_lt_of_lt_mul_right k.isLt⟩ *
        V2 ⟨r.val % R2, Nat.mod_lt r.val hR2⟩
           ⟨j.val % n2, Nat.mod_lt j.val hn2⟩
           ⟨k.val % p2, Nat.mod_lt k.val hp2⟩)
      (fun r k i =>
        W1 ⟨r.val / R2, div_lt_of_lt_mul_right r.isLt⟩
           ⟨k.val / p2, div_lt_of_lt_mul_right k.isLt⟩
           ⟨i.val / m2, div_lt_of_lt_mul_right i.isLt⟩ *
        W2 ⟨r.val % R2, Nat.mod_lt r.val hR2⟩
           ⟨k.val % p2, Nat.mod_lt k.val hp2⟩
           ⟨i.val % m2, Nat.mod_lt i.val hm2⟩) := by
  intro i1 i2 j1 j2 k1 k2
  let i1a : Fin m1 := ⟨i1.val / m2, div_lt_of_lt_mul_right i1.isLt⟩
  let i1b : Fin m2 := ⟨i1.val % m2, Nat.mod_lt i1.val hm2⟩
  let i2a : Fin m1 := ⟨i2.val / m2, div_lt_of_lt_mul_right i2.isLt⟩
  let i2b : Fin m2 := ⟨i2.val % m2, Nat.mod_lt i2.val hm2⟩
  let j1a : Fin n1 := ⟨j1.val / n2, div_lt_of_lt_mul_right j1.isLt⟩
  let j1b : Fin n2 := ⟨j1.val % n2, Nat.mod_lt j1.val hn2⟩
  let j2a : Fin n1 := ⟨j2.val / n2, div_lt_of_lt_mul_right j2.isLt⟩
  let j2b : Fin n2 := ⟨j2.val % n2, Nat.mod_lt j2.val hn2⟩
  let k1a : Fin p1 := ⟨k1.val / p2, div_lt_of_lt_mul_right k1.isLt⟩
  let k1b : Fin p2 := ⟨k1.val % p2, Nat.mod_lt k1.val hp2⟩
  let k2a : Fin p1 := ⟨k2.val / p2, div_lt_of_lt_mul_right k2.isLt⟩
  let k2b : Fin p2 := ⟨k2.val % p2, Nat.mod_lt k2.val hp2⟩
  have hsplit := sumFin_mul_split R1 R2 hR2 (fun r1 r2 =>
    (U1 r1 i1a j1a * U2 r2 i1b j1b) * (V1 r1 j2a k1a * V2 r2 j2b k1b) * (W1 r1 k2a i2a * W2 r2 k2b i2b))
  rw [hsplit]
  have hfac : ∀ r1 : Fin R1,
      sumFin R2 (fun r2 =>
        (U1 r1 i1a j1a * U2 r2 i1b j1b) * (V1 r1 j2a k1a * V2 r2 j2b k1b) * (W1 r1 k2a i2a * W2 r2 k2b i2b)) =
      (U1 r1 i1a j1a * V1 r1 j2a k1a * W1 r1 k2a i2a) *
      sumFin R2 (fun r2 => U2 r2 i1b j1b * V2 r2 j2b k1b * W2 r2 k2b i2b) := by
    intro r1
    rw [sumFin_mul_left]
    apply sumFin_congr; intro r2
    exact int_rearr_kron _ _ _ _ _ _
  rw [sumFin_congr hfac, ← sumFin_mul_right, h1 i1a i2a j1a j2a k1a k2a, h2 i1b i2b j1b j2b k1b k2b]
  have eq_div_mod : ∀ {d : Nat} (x y : Nat), (x / d = y / d ∧ x % d = y % d) → x = y := by
    intro d x y ⟨hd, hm⟩
    have hx := Nat.div_add_mod x d
    have hy := Nat.div_add_mod y d
    rw [← hx, ← hy, hd, hm]
  by_cases h : i1 = i2 ∧ j1 = j2 ∧ k1 = k2
  · rcases h with ⟨hi, hj, hk⟩
    subst hi; subst hj; subst hk
    simp only [i1a, i2a, i1b, i2b, j1a, j2a, j1b, j2b, k1a, k2a, k1b, k2b, and_self, ite_true]
  · simp only [h, ite_false]
    by_cases h1c : i1a = i2a ∧ j1a = j2a ∧ k1a = k2a
    · by_cases h2c : i1b = i2b ∧ j1b = j2b ∧ k1b = k2b
      · exfalso; apply h
        refine ⟨Fin.ext (eq_div_mod i1.val i2.val ⟨congrArg Fin.val h1c.1, congrArg Fin.val h2c.1⟩),
                Fin.ext (eq_div_mod j1.val j2.val ⟨congrArg Fin.val h1c.2.1, congrArg Fin.val h2c.2.1⟩),
                Fin.ext (eq_div_mod k1.val k2.val ⟨congrArg Fin.val h1c.2.2, congrArg Fin.val h2c.2.2⟩)⟩
      · simp only [h1c, h2c, ite_false, Int.mul_zero]
    · simp only [h1c, ite_false, Int.zero_mul]

theorem oblique_proj_sound {m m' n p R : Nat} {D dPi : Int}
    {U : Fin R → Fin m → Fin n → Int}
    {V : Fin R → Fin n → Fin p → Int}
    {W : Fin R → Fin p → Fin m → Int}
    (E : Fin m → Fin m' → Int)
    (Pi : Fin m' → Fin m → Int)
    (hB : IsBrentDecompZ m n p R D U V W)
    (hPiE : ∀ a b : Fin m', sumFin m (fun i => Pi a i * E i b) = if a = b then dPi else 0) :
    IsBrentDecompZ m' n p R (D * dPi)
      (fun r a j => sumFin m (fun i => E i a * U r i j))
      V
      (fun r k b => sumFin m (fun i => W r k i * Pi b i)) := by
  intro a1 a2 j1 j2 k1 k2
  have hexp : ∀ r : Fin R,
      (sumFin m (fun i1 => E i1 a1 * U r i1 j1)) * V r j2 k1 *
      (sumFin m (fun i2 => W r k2 i2 * Pi a2 i2)) =
      sumFin m (fun i1 => sumFin m (fun i2 =>
        (Pi a2 i2 * E i1 a1) * (U r i1 j1 * V r j2 k1 * W r k2 i2))) := by
    intro r
    rw [sumFin_mul_right, sumFin_mul_right]
    apply sumFin_congr; intro i1
    rw [sumFin_mul_left]
    apply sumFin_congr; intro i2
    exact int_rearr_oblique _ _ _ _ _
  rw [sumFin_congr hexp, sumFin_comm R m]
  have hswap : ∀ i1 : Fin m,
      sumFin R (fun r => sumFin m (fun i2 =>
        (Pi a2 i2 * E i1 a1) * (U r i1 j1 * V r j2 k1 * W r k2 i2))) =
      sumFin m (fun i2 =>
        (Pi a2 i2 * E i1 a1) * sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k2 i2)) := by
    intro i1
    rw [sumFin_comm R m]
    apply sumFin_congr; intro i2
    rw [sumFin_mul_left]
  rw [sumFin_congr hswap]
  by_cases hjk : j1 = j2 ∧ k1 = k2
  · rcases hjk with ⟨hj, hk⟩
    subst hj; subst hk
    have hi1 : ∀ i1 : Fin m,
        sumFin m (fun i2 => (Pi a2 i2 * E i1 a1) * sumFin R (fun r => U r i1 j1 * V r j1 k1 * W r k1 i2)) =
        (Pi a2 i1 * E i1 a1) * D := by
      intro i1
      have hi2 : ∀ i2 : Fin m,
          (Pi a2 i2 * E i1 a1) * sumFin R (fun r => U r i1 j1 * V r j1 k1 * W r k1 i2) =
          if i2 = i1 then (Pi a2 i2 * E i1 a1) * D else 0 := by
        intro i2
        rw [hB i1 i2 j1 j1 k1 k1]
        by_cases he : i2 = i1
        · subst he; simp only [and_self, ite_true]
        · have hne : i1 ≠ i2 := fun h => he h.symm
          simp only [hne, he, false_and, ite_false, Int.mul_zero]
      rw [sumFin_congr hi2, sumFin_delta_left i1 (fun i2 => (Pi a2 i2 * E i1 a1) * D)]
    rw [sumFin_congr hi1, ← sumFin_mul_right, hPiE a2 a1]
    by_cases ha : a1 = a2
    · subst ha; simp only [and_self, ite_true, Int.mul_comm]
    · have hne : a2 ≠ a1 := fun h => ha h.symm
      simp only [ha, hne, false_and, ite_false, Int.zero_mul]
  · have hneg : ¬ (a1 = a2 ∧ j1 = j2 ∧ k1 = k2) := fun h => hjk ⟨h.2.1, h.2.2⟩
    simp only [hneg, ite_false]
    have h0 : ∀ i1 : Fin m,
        sumFin m (fun i2 => (Pi a2 i2 * E i1 a1) * sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k2 i2)) = 0 := by
      intro i1
      have h0' : ∀ i2 : Fin m,
          (Pi a2 i2 * E i1 a1) * sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k2 i2) = 0 := by
        intro i2
        have hneg2 : ¬ (i1 = i2 ∧ j1 = j2 ∧ k1 = k2) := fun h => hjk ⟨h.2.1, h.2.2⟩
        rw [hB i1 i2 j1 j2 k1 k2]
        simp only [hneg2, ite_false, Int.mul_zero]
      rw [sumFin_congr h0', sumFin_zero]
    rw [sumFin_congr h0, sumFin_zero]

theorem kr_nullspace_elim_sound {m n p R R' nu : Nat} {D dX : Int}
    {U : Fin R → Fin m → Fin n → Int}
    {V : Fin R → Fin n → Fin p → Int}
    {W : Fin R → Fin p → Fin m → Int}
    (N : Fin nu → Fin R → Int)
    (X : Fin nu → Fin p → Fin m → Int)
    (kept : Fin R' → Fin R)
    (idxOf : Fin R → Option (Fin R'))
    (hB : IsBrentDecompZ m n p R D U V W)
    (hN : ∀ (s : Fin nu) (i1 : Fin m) (j1 j2 : Fin n) (k1 : Fin p),
            sumFin R (fun r => N s r * (U r i1 j1 * V r j2 k1)) = 0)
    (hLeft : ∀ a : Fin R', idxOf (kept a) = some a)
    (hRight : ∀ (r : Fin R) (a : Fin R'), idxOf r = some a → kept a = r)
    (hZero : ∀ (r : Fin R), idxOf r = none → ∀ k i,
               dX * W r k i - sumFin nu (fun s => N s r * X s k i) = 0) :
    IsBrentDecompZ m n p R' (D * dX)
      (fun a => U (kept a))
      (fun a => V (kept a))
      (fun a k i => dX * W (kept a) k i - sumFin nu (fun s => N s (kept a) * X s k i)) := by
  intro i1 i2 j1 j2 k1 k2
  let W' : Fin R → Fin p → Fin m → Int := fun r k i =>
    dX * W r k i - sumFin nu (fun s => N s r * X s k i)
  have hdrop := sumFin_kept_eq kept idxOf hLeft hRight
    (fun r => U r i1 j1 * V r j2 k1 * W' r k2 i2)
    (fun r hr => by simp only [W']; rw [hZero r hr k2 i2, Int.mul_zero])
  rw [hdrop]
  have hsplit : ∀ r : Fin R,
      U r i1 j1 * V r j2 k1 * W' r k2 i2 =
      (U r i1 j1 * V r j2 k1 * W r k2 i2) * dX -
      sumFin nu (fun s => (N s r * (U r i1 j1 * V r j2 k1)) * X s k2 i2) := by
    intro r
    simp only [W']
    rw [Int.mul_sub, sumFin_mul_left]
    congr 1
    · rw [Int.mul_comm dX (W r k2 i2), ← Int.mul_assoc]
    · apply sumFin_congr; intro s
      exact int_rearr_null _ _ _ _
  rw [sumFin_congr hsplit, sumFin_sub, ← sumFin_mul_right, sumFin_comm R nu]
  have hnull : ∀ s : Fin nu,
      sumFin R (fun r => (N s r * (U r i1 j1 * V r j2 k1)) * X s k2 i2) = 0 := by
    intro s
    rw [← sumFin_mul_right, hN s i1 j1 j2 k1, Int.zero_mul]
  rw [sumFin_congr hnull, sumFin_zero, Int.sub_zero, hB i1 i2 j1 j2 k1 k2]
  by_cases h : i1 = i2 ∧ j1 = j2 ∧ k1 = k2
  · rcases h with ⟨hi, hj, hk⟩
    subst hi; subst hj; subst hk
    simp only [and_self, ite_true]
  · simp only [h, ite_false, Int.zero_mul]

/-! ## 4. Pure-Kernel Boolean Checker Bridges -/

def checkAllFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => checkAllFin n (fun i => p i.castSucc) && p ⟨n, Nat.lt_succ_self n⟩

theorem checkAllFin_sound {n : Nat} {p : Fin n → Bool} (h : checkAllFin n p = true) :
    ∀ i : Fin n, p i = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [checkAllFin, Bool.and_eq_true] at h
    intro i
    by_cases hi : i.val < n
    · exact ih h.1 ⟨i.val, hi⟩
    · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp; omega)
      rw [heq]; exact h.2

def checkBrentZ (m n p R : Nat) (D : Int)
    (U : Fin R → Fin m → Fin n → Int)
    (V : Fin R → Fin n → Fin p → Int)
    (W : Fin R → Fin p → Fin m → Int) : Bool :=
  checkAllFin m fun i1 =>
  checkAllFin m fun i2 =>
  checkAllFin n fun j1 =>
  checkAllFin n fun j2 =>
  checkAllFin p fun k1 =>
  checkAllFin p fun k2 =>
    decide (sumFin R (fun r => U r i1 j1 * V r j2 k1 * W r k2 i2) =
            if i1 = i2 ∧ j1 = j2 ∧ k1 = k2 then D else 0)

theorem checkBrentZ_sound {m n p R : Nat} {D : Int}
    {U : Fin R → Fin m → Fin n → Int}
    {V : Fin R → Fin n → Fin p → Int}
    {W : Fin R → Fin p → Fin m → Int}
    (h : checkBrentZ m n p R D U V W = true) :
    IsBrentDecompZ m n p R D U V W := by
  intro i1 i2 j1 j2 k1 k2
  have h1 := checkAllFin_sound h i1
  have h2 := checkAllFin_sound h1 i2
  have h3 := checkAllFin_sound h2 j1
  have h4 := checkAllFin_sound h3 j2
  have h5 := checkAllFin_sound h4 k1
  have h6 := checkAllFin_sound h5 k2
  exact of_decide_eq_true h6

/-! ## 5. Three Universal Broken-Model Negative Controls -/

theorem neg_ctrl_1_dropped_term_fails :
    ¬ IsBrentDecompZ 2 2 2 7 1
        (fun r i j => if i.val * 4 + j.val * 2 + (r.val % 2) = r.val then 1 else 0)
        (fun r j k => if j.val * 2 + k.val = r.val % 4 then 1 else 0)
        (fun r k i => if i.val * 4 + k.val = r.val then 1 else 0) := by
  intro h
  have h1 := h ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩
  have h0 : sumFin 7 (fun r =>
      (if 1 * 4 + 1 * 2 + r.val % 2 = r.val then (1 : Int) else 0) *
      (if 1 * 2 + 1 = r.val % 4 then (1 : Int) else 0) *
      (if 1 * 4 + 1 = r.val then (1 : Int) else 0)) = 0 := rfl
  simp only [and_self, ite_true] at h1
  rw [h0] at h1
  omega

theorem neg_ctrl_2_corrupted_entry_fails :
    ¬ IsBrentDecompZ 1 1 1 1 1
        (fun _ _ _ => 2)
        (fun _ _ _ => 1)
        (fun _ _ _ => 1) := by
  intro h
  have h1 := h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
  simp [sumFin] at h1

theorem neg_ctrl_3_singular_oblique_fails :
    ¬ (∀ a b : Fin 1, sumFin 2 (fun i => (0 : Int) * (if i.val = 0 then 1 else -1)) = if a = b then 2 else 0) := by
  intro h
  have h1 := h ⟨0, by omega⟩ ⟨0, by omega⟩
  simp [sumFin] at h1

#print axioms brentZ_implies_bilinearZ
#print axioms brentZ_implies_bilinearQ
#print axioms rot_cyclic_sound
#print axioms transpose_sound
#print axioms kronecker_sound
#print axioms oblique_proj_sound
#print axioms kr_nullspace_elim_sound
#print axioms checkBrentZ_sound
#print axioms neg_ctrl_1_dropped_term_fails
#print axioms neg_ctrl_2_corrupted_entry_fails
#print axioms neg_ctrl_3_singular_oblique_fails

end MatMulUB
