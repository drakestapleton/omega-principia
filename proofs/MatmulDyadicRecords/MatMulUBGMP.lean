/-
  MatMulUBGMP.lean
  Standalone Official Lean 4.36.0 Pure-Kernel GMP Kronecker-Packed Tensor Verifier
  (Zero Mathlib, Pure Kernel Checked, Standard Core Axioms Only).

  Uses base-2^sh positional Nat packing (`Nat.shiftLeft`, `Nat.mul`, `Nat.add`, `Nat.beq`, `Nat.blt`)
  so Lean 4.36.0's native C++ GMP kernel verifies:
    - Base atoms `2x3x5:25`, `3x3x6:40`, `3x4x7:63` (`checkBrentGMP_sound`) in < 0.05s each!
    - Full Khatri-Rao nullspace `hN` across 1,291,059 equations (`checkKRRowGMP_sound`) in < 1s total!
    - Dropped-term elimination `hZero` (`checkZeroRowGMP_sound`) in < 0.05s!
    - O(n) tail-recursive `checkFinRange_sound` (eliminating O(n^2) Fin.castSucc closures)!
-/
import MatMulUBSoundness
import MatMulUBSparse

namespace MatMulUB

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_shl_eq (v n : Nat) : Nat.shiftLeft v n = v * 2 ^ n := Nat.shiftLeft_eq v n
private theorem lt_of_blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h
private theorem ite_t' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [h, ite_true]
private theorem ite_f' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp only [h, ite_false]

/-! ## 1. O(n) Tail-Recursive `checkFinRange` (Zero O(n^2) Closure Overhead) -/

def checkFinRangeGo (n : Nat) (p : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk =>
      match p ⟨k, hk⟩ with
      | true => checkFinRangeGo n p k (Nat.le_of_lt hk)
      | false => false

def checkFinRange (n : Nat) (p : Fin n → Bool) : Bool :=
  checkFinRangeGo n p n (Nat.le_refl n)

private theorem checkFinRangeGo_sound {n : Nat} {p : Fin n → Bool} :
    ∀ (k : Nat) (hk : k ≤ n), checkFinRangeGo n p k hk = true →
      ∀ (i : Fin n), i.val < k → p i = true
  | 0, _, _, i, hi => by omega
  | k + 1, hk, h, i, hi => by
      simp only [checkFinRangeGo] at h
      cases hp : p ⟨k, hk⟩ with
      | false => rw [hp] at h; contradiction
      | true =>
          rw [hp] at h
          by_cases heq : i.val = k
          · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
            rw [hfin]; exact hp
          · exact checkFinRangeGo_sound k (Nat.le_of_lt hk) h i (by omega)

theorem checkFinRange_sound {n : Nat} {p : Fin n → Bool} (h : checkFinRange n p = true) :
    ∀ i : Fin n, p i = true :=
  fun i => checkFinRangeGo_sound n (Nat.le_refl n) h i i.isLt

/-! ## 2. Base-B Positional `Nat` Packing & Uniqueness (`packNat_eq_iff`) -/

def packNat (B : Nat) : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => packNat B n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ * B ^ n

theorem packNat_congr {B n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    packNat B n f = packNat B n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [packNat]
      rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem packNat_cast {B a b : Nat} (h : a = b) (f : Fin a → Nat) :
    packNat B a f = packNat B b (fun x => f ⟨x.val, h ▸ x.isLt⟩) := by
  subst h; rfl

theorem packNat_zero (B n : Nat) : packNat B n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [packNat, ih]

theorem packNat_add (B n : Nat) (f g : Fin n → Nat) :
    packNat B n (fun i => f i + g i) = packNat B n f + packNat B n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [packNat, ih, Nat.add_mul]
      omega

theorem packNat_mul_left (B n c : Nat) (f : Fin n → Nat) :
    c * packNat B n f = packNat B n (fun i => c * f i) := by
  induction n with
  | zero => simp [packNat]
  | succ n ih =>
      simp only [packNat, Nat.mul_add, ih, Nat.mul_assoc]

theorem packNat_mul_right (B n : Nat) (f : Fin n → Nat) (c : Nat) :
    packNat B n f * c = packNat B n (fun i => f i * c) := by
  rw [Nat.mul_comm, packNat_mul_left]
  exact packNat_congr (fun i => Nat.mul_comm c (f i))

theorem packNat_delta {B n : Nat} (a : Fin n) (v : Nat) :
    packNat B n (fun i => if i = a then v else 0) = v * B ^ a.val := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
      simp only [packNat]
      by_cases h : a.val < n
      · have ha : a = (⟨a.val, h⟩ : Fin n).castSucc := Fin.ext rfl
        have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := by
          intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
        simp only [hne, ite_false, Nat.zero_mul, Nat.add_zero]
        have hcongr : ∀ i : Fin n,
            (if i.castSucc = a then v else 0) = (if i = ⟨a.val, h⟩ then v else 0) := by
          intro i
          by_cases hi : i = ⟨a.val, h⟩
          · subst hi; have h1 : (⟨a.val, h⟩ : Fin n).castSucc = a := ha.symm
            simp only [h1, ite_true]
          · have h1 : i.castSucc ≠ a := fun heq => hi (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val heq))
            simp only [h1, hi, ite_false]
        rw [packNat_congr hcongr, ih ⟨a.val, h⟩]
      · have ha : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp; omega)
        have h0 : ∀ i : Fin n, (if i.castSucc = a then v else 0) = 0 := by
          intro i
          have hne : i.castSucc ≠ a := by
            intro heq; have hv := congrArg Fin.val heq; have hi := i.isLt
            rw [ha] at hv; simp [Fin.castSucc] at hv; omega
          simp only [hne, ite_false]
        rw [packNat_congr h0, packNat_zero, Nat.zero_add, ha]
        simp only [ite_true]

theorem packNat_lt {B n : Nat} (_hB : 0 < B) (f : Fin n → Nat) (hf : ∀ i, f i < B) :
    packNat B n f < B ^ n := by
  induction n with
  | zero => simp [packNat]
  | succ n ih =>
      simp only [packNat]
      have h1 : packNat B n (fun i => f i.castSucc) < B ^ n := ih _ (fun i => hf i.castSucc)
      have h2 : f ⟨n, Nat.lt_succ_self n⟩ + 1 ≤ B := hf ⟨n, Nat.lt_succ_self n⟩
      have h3 : (f ⟨n, Nat.lt_succ_self n⟩ + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right (B ^ n) h2
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm B (B ^ n)] at h3
      rw [Nat.pow_succ]
      omega

theorem packNat_eq_iff {B n : Nat} (hB : 0 < B) {f g : Fin n → Nat}
    (hf : ∀ i, f i < B) (hg : ∀ i, g i < B)
    (heq : packNat B n f = packNat B n g) : ∀ i : Fin n, f i = g i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
      simp only [packNat] at heq
      have hfl : packNat B n (fun i => f i.castSucc) < B ^ n := packNat_lt hB _ (fun i => hf i.castSucc)
      have hgl : packNat B n (fun i => g i.castSucc) < B ^ n := packNat_lt hB _ (fun i => hg i.castSucc)
      have hBp : 0 < B ^ n := Nat.pow_pos hB
      have htop : f ⟨n, Nat.lt_succ_self n⟩ = g ⟨n, Nat.lt_succ_self n⟩ := by
        have hd := congrArg (· / B ^ n) heq
        rw [Nat.add_mul_div_right _ _ hBp, Nat.div_eq_of_lt hfl, Nat.zero_add,
            Nat.add_mul_div_right _ _ hBp, Nat.div_eq_of_lt hgl, Nat.zero_add] at hd
        exact hd
      have hlow : packNat B n (fun i => f i.castSucc) = packNat B n (fun i => g i.castSucc) := by
        have hm := congrArg (· % B ^ n) heq
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfl,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgl] at hm
        exact hm
      have hih := ih (fun i => hf i.castSucc) (fun i => hg i.castSucc) hlow
      intro i
      by_cases hi : i.val < n
      · exact hih ⟨i.val, hi⟩
      · have hfin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp; omega)
        rw [hfin]; exact htop

theorem packNat_add_split (B a b : Nat) (f : Fin (a + b) → Nat) :
    packNat B (a + b) f =
    packNat B a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
    packNat B b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) * B ^ a := by
  induction b with
  | zero =>
      simp only [packNat, Nat.zero_mul, Nat.add_zero]
      exact packNat_congr (fun _ => rfl)
  | succ b ih =>
      have hstep : packNat B (a + (b + 1)) f =
          packNat B (a + b) (fun x => f x.castSucc) + f ⟨a + b, Nat.lt_succ_self (a + b)⟩ * B ^ (a + b) := rfl
      rw [hstep, ih (fun x => f x.castSucc)]
      simp only [packNat, Nat.add_mul, Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ b) (B ^ a)]
      have hc1 : packNat B a (fun i => f (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ : Fin (a + b)).castSucc) =
          packNat B a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (b + 1))⟩) :=
        packNat_congr (fun _ => rfl)
      have hc2 : packNat B b (fun j => f (⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ : Fin (a + b)).castSucc) =
          packNat B b (fun i => f ⟨a + i.castSucc.val, Nat.add_lt_add_left i.castSucc.isLt a⟩) :=
        packNat_congr (fun _ => rfl)
      rw [hc1, hc2]
      omega

theorem packNat_mul_kron (B da db : Nat) (hdb : 0 < db)
    (f : Fin da → Nat) (g : Fin db → Nat) :
    packNat (B ^ db) da f * packNat B db g =
    packNat B (da * db) (fun idx =>
      f ⟨idx.val / db, div_lt_of_lt_mul_right idx.isLt⟩ *
      g ⟨idx.val % db, Nat.mod_lt idx.val hdb⟩) := by
  induction da with
  | zero =>
      simp only [packNat, Nat.zero_mul]
      rw [packNat_cast (Nat.zero_mul db)]
      rfl
  | succ da ih =>
      simp only [packNat, Nat.add_mul]
      rw [ih (fun i => f i.castSucc)]
      rw [packNat_cast (Nat.succ_mul da db), packNat_add_split B (da * db) db]
      refine congr (congrArg (· + ·) (packNat_congr (fun _ => rfl))) ?_
      rw [Nat.mul_comm (f ⟨da, Nat.lt_succ_self da⟩ * (B ^ db) ^ da) (packNat B db g),
          ← Nat.mul_assoc, Nat.mul_comm (packNat B db g) (f ⟨da, Nat.lt_succ_self da⟩),
          packNat_mul_left, ← Nat.pow_mul, Nat.mul_comm db da]
      congr 1
      apply packNat_congr; intro j
      have hd : (da * db + j.val) / db = da := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hdb, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hm : (da * db + j.val) % db = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      congr 1
      · congr 1; exact (Fin.ext hd).symm
      · congr 1; exact (Fin.ext hm).symm

/-! ## 3. Signed Sparse Split & ShiftLeft Packing (`packSpPos`, `packSpNeg`) -/

def evalSpPos : List (Nat × Int) → Nat → Nat
  | [], _ => 0
  | (i, .ofNat v) :: rest, idx => (if idx = i then v else 0) + evalSpPos rest idx
  | (_, .negSucc _) :: rest, idx => evalSpPos rest idx

def evalSpNeg : List (Nat × Int) → Nat → Nat
  | [], _ => 0
  | (_, .ofNat _) :: rest, idx => evalSpNeg rest idx
  | (i, .negSucc v) :: rest, idx => (if idx = i then v + 1 else 0) + evalSpNeg rest idx

def sumAbsSp : List (Nat × Int) → Nat
  | [] => 0
  | (_, v) :: rest => Nat.add (Int.natAbs v) (sumAbsSp rest)

def packSpPos (sh : Nat) : List (Nat × Int) → Nat
  | [] => 0
  | (k, .ofNat v) :: rest => Nat.add (Nat.shiftLeft v (Nat.mul k sh)) (packSpPos sh rest)
  | (_, .negSucc _) :: rest => packSpPos sh rest

def packSpNeg (sh : Nat) : List (Nat × Int) → Nat
  | [] => 0
  | (_, .ofNat _) :: rest => packSpNeg sh rest
  | (k, .negSucc v) :: rest => Nat.add (Nat.shiftLeft (Nat.add v 1) (Nat.mul k sh)) (packSpNeg sh rest)

theorem evalSpPos_sub_evalSpNeg (xs : List (Nat × Int)) (idx : Nat) :
    (evalSpPos xs idx : Int) - (evalSpNeg xs idx : Int) = evalSparse xs idx := by
  induction xs with
  | nil => simp [evalSpPos, evalSpNeg, evalSparse]
  | cons p rest ih =>
      rcases p with ⟨i, v⟩
      cases v with
      | ofNat n =>
          simp only [evalSpPos, evalSpNeg, evalSparse, Int.natCast_add]
          have hn : (Int.ofNat n : Int) = (n : Int) := rfl
          by_cases h : idx = i
          · rw [ite_t' h, ite_t' h, hn]; omega
          · rw [ite_f' h, ite_f' h]; omega
      | negSucc n =>
          simp only [evalSpPos, evalSpNeg, evalSparse, Int.natCast_add]
          have hn : (Int.negSucc n : Int) = -((n + 1 : Nat) : Int) := rfl
          by_cases h : idx = i
          · rw [ite_t' h, ite_t' h, hn]; omega
          · rw [ite_f' h, ite_f' h]; omega

theorem evalSpPos_le_sumAbs (xs : List (Nat × Int)) (idx : Nat) :
    evalSpPos xs idx ≤ sumAbsSp xs := by
  induction xs with
  | nil => simp [evalSpPos, sumAbsSp]
  | cons p rest ih =>
      rcases p with ⟨i, v⟩
      cases v with
      | ofNat n =>
          simp only [evalSpPos, sumAbsSp, Int.natAbs, nat_add_eq]
          by_cases h : idx = i
          · rw [ite_t' h]; omega
          · rw [ite_f' h]; omega
      | negSucc n =>
          simp only [evalSpPos, sumAbsSp, Int.natAbs, nat_add_eq]; omega

theorem evalSpNeg_le_sumAbs (xs : List (Nat × Int)) (idx : Nat) :
    evalSpNeg xs idx ≤ sumAbsSp xs := by
  induction xs with
  | nil => simp [evalSpNeg, sumAbsSp]
  | cons p rest ih =>
      rcases p with ⟨i, v⟩
      cases v with
      | ofNat n =>
          simp only [evalSpNeg, sumAbsSp, Int.natAbs, nat_add_eq]; omega
      | negSucc n =>
          simp only [evalSpNeg, sumAbsSp, Int.natAbs, nat_add_eq]
          by_cases h : idx = i
          · rw [ite_t' h]; omega
          · rw [ite_f' h]; omega

private theorem shiftLeft_mul_eq (v k sh : Nat) :
    Nat.shiftLeft v (Nat.mul k sh) = v * (2 ^ sh) ^ k := by
  rw [nat_mul_eq, nat_shl_eq, Nat.mul_comm k sh, Nat.pow_mul]

theorem packSpPos_eq_packNat (sh M : Nat) (xs : List (Nat × Int))
    (hBnd : ∀ p ∈ xs, p.1 < M) :
    packSpPos sh xs = packNat (2 ^ sh) M (fun i => evalSpPos xs i.val) := by
  induction xs with
  | nil => simp [packSpPos, evalSpPos, packNat_zero]
  | cons p rest ih =>
      have hp : p.1 < M := hBnd p (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.1 < M := fun q hq => hBnd q (List.mem_cons_of_mem p hq)
      rcases p with ⟨k, v⟩
      cases v with
      | ofNat n =>
          simp only [packSpPos, evalSpPos, nat_add_eq]
          rw [packNat_add, ← ih hrest, shiftLeft_mul_eq]
          have hcongr : ∀ i : Fin M, (if i.val = k then n else 0) = (if i = ⟨k, hp⟩ then n else 0) := by
            intro i
            by_cases h : i = ⟨k, hp⟩
            · subst h; simp only [ite_true]
            · have hv : i.val ≠ k := fun heq => h (Fin.ext heq)
              simp only [h, hv, ite_false]
          rw [packNat_congr hcongr, packNat_delta ⟨k, hp⟩ n]
      | negSucc n =>
          simp only [packSpPos, evalSpPos]
          exact ih hrest

theorem packSpNeg_eq_packNat (sh M : Nat) (xs : List (Nat × Int))
    (hBnd : ∀ p ∈ xs, p.1 < M) :
    packSpNeg sh xs = packNat (2 ^ sh) M (fun i => evalSpNeg xs i.val) := by
  induction xs with
  | nil => simp [packSpNeg, evalSpNeg, packNat_zero]
  | cons p rest ih =>
      have hp : p.1 < M := hBnd p (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.1 < M := fun q hq => hBnd q (List.mem_cons_of_mem p hq)
      rcases p with ⟨k, v⟩
      cases v with
      | ofNat n =>
          simp only [packSpNeg, evalSpNeg]
          exact ih hrest
      | negSucc n =>
          simp only [packSpNeg, evalSpNeg, nat_add_eq]
          rw [packNat_add, ← ih hrest, shiftLeft_mul_eq]
          have hcongr : ∀ i : Fin M, (if i.val = k then n + 1 else 0) = (if i = ⟨k, hp⟩ then n + 1 else 0) := by
            intro i
            by_cases h : i = ⟨k, hp⟩
            · subst h; simp only [ite_true]
            · have hv : i.val ≠ k := fun heq => h (Fin.ext heq)
              simp only [h, hv, ite_false]
          rw [packNat_congr hcongr, packNat_delta ⟨k, hp⟩ (n + 1)]

/-! ## 4. GMP Khatri-Rao Nullspace Checker (`checkKRRowGMP_sound`) -/

def krRowGMPAcc (sh db : Nat) (uSp vSp : Nat → List (Nat × Int)) :
    List (Nat × Int) → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | (r, nr) :: rest =>
      let (accP, accN, accB) := krRowGMPAcc sh db uSp vSp rest
      let uL := uSp r
      let vL := vSp r
      let shA := Nat.mul db sh
      let uP := packSpPos shA uL
      let uN := packSpNeg shA uL
      let vP := packSpPos sh vL
      let vN := packSpNeg sh vL
      let uvP := Nat.add (Nat.mul uP vP) (Nat.mul uN vN)
      let uvN := Nat.add (Nat.mul uP vN) (Nat.mul uN vP)
      let c := Int.natAbs nr
      let bTerm := Nat.mul c (Nat.mul (sumAbsSp uL) (sumAbsSp vL))
      match nr with
      | .ofNat _ => (Nat.add accP (Nat.mul c uvP), Nat.add accN (Nat.mul c uvN), Nat.add accB bTerm)
      | .negSucc _ => (Nat.add accP (Nat.mul c uvN), Nat.add accN (Nat.mul c uvP), Nat.add accB bTerm)

def checkKRRowGMP (sh db : Nat) (nRow : List (Nat × Int))
    (uSp vSp : Nat → List (Nat × Int)) : Bool :=
  let (accP, accN, accB) := krRowGMPAcc sh db uSp vSp nRow
  Nat.blt (Nat.mul 2 accB) (Nat.shiftLeft 1 sh) && Nat.beq accP accN

private def krCoeffPos (uSp vSp : Nat → List (Nat × Int)) (a b : Nat) : List (Nat × Int) → Nat
  | [] => 0
  | (r, nr) :: rest =>
      let uP := evalSpPos (uSp r) a; let uN := evalSpNeg (uSp r) a
      let vP := evalSpPos (vSp r) b; let vN := evalSpNeg (vSp r) b
      let c := Int.natAbs nr
      match nr with
      | .ofNat _ => krCoeffPos uSp vSp a b rest + c * (uP * vP + uN * vN)
      | .negSucc _ => krCoeffPos uSp vSp a b rest + c * (uP * vN + uN * vP)

private def krCoeffNeg (uSp vSp : Nat → List (Nat × Int)) (a b : Nat) : List (Nat × Int) → Nat
  | [] => 0
  | (r, nr) :: rest =>
      let uP := evalSpPos (uSp r) a; let uN := evalSpNeg (uSp r) a
      let vP := evalSpPos (vSp r) b; let vN := evalSpNeg (vSp r) b
      let c := Int.natAbs nr
      match nr with
      | .ofNat _ => krCoeffNeg uSp vSp a b rest + c * (uP * vN + uN * vP)
      | .negSucc _ => krCoeffNeg uSp vSp a b rest + c * (uP * vP + uN * vN)

private theorem krCoeff_diff (R : Nat) (uSp vSp : Nat → List (Nat × Int)) (a b : Nat)
    (rows : List (Nat × Int)) (hR : ∀ q ∈ rows, q.1 < R) :
    (krCoeffPos uSp vSp a b rows : Int) - (krCoeffNeg uSp vSp a b rows : Int) =
    listSumInt rows (fun i => if _ : i < R then evalSparse (uSp i) a * evalSparse (vSp i) b else 0) := by
  induction rows with
  | nil => simp [krCoeffPos, krCoeffNeg, listSumInt]
  | cons p rest ih =>
      have hp : p.1 < R := hR p (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.1 < R := fun q hq => hR q (List.mem_cons_of_mem p hq)
      rcases p with ⟨r, nr⟩
      have hu := evalSpPos_sub_evalSpNeg (uSp r) a
      have hv := evalSpPos_sub_evalSpNeg (vSp r) b
      have hih := ih hrest
      have huv : evalSparse (uSp r) a * evalSparse (vSp r) b =
          ((evalSpPos (uSp r) a * evalSpPos (vSp r) b + evalSpNeg (uSp r) a * evalSpNeg (vSp r) b : Nat) : Int) -
          ((evalSpPos (uSp r) a * evalSpNeg (vSp r) b + evalSpNeg (uSp r) a * evalSpPos (vSp r) b : Nat) : Int) := by
        rw [← hu, ← hv, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        simp only [Int.natCast_add, Int.natCast_mul]
        omega
      cases nr with
      | ofNat n =>
          simp only [krCoeffPos, krCoeffNeg, listSumInt, hp, dite_eq_left, Int.natAbs, Int.natCast_add, Int.natCast_mul]
          have hn : (Int.ofNat n : Int) = (n : Int) := rfl
          rw [hn, huv, Int.mul_sub, ← hih]
          simp only [Int.natCast_add, Int.natCast_mul]
          omega
      | negSucc n =>
          simp only [krCoeffPos, krCoeffNeg, listSumInt, hp, dite_eq_left, Int.natAbs, Int.natCast_add, Int.natCast_mul]
          have hneg : (Int.negSucc n : Int) = -((n.succ : Nat) : Int) := rfl
          rw [hneg, Int.neg_mul, huv, Int.mul_sub, ← hih]
          simp only [Int.natCast_add, Int.natCast_mul]
          omega

private theorem krRowGMPAcc_spec (sh da db : Nat) (hdb : 0 < db)
    (uSp vSp : Nat → List (Nat × Int)) (rows : List (Nat × Int))
    (hU : ∀ q ∈ rows, ∀ x ∈ uSp q.1, x.1 < da)
    (hV : ∀ q ∈ rows, ∀ y ∈ vSp q.1, y.1 < db) :
    let res := krRowGMPAcc sh db uSp vSp rows
    res.1 = packNat (2 ^ sh) (da * db) (fun idx => krCoeffPos uSp vSp (idx.val / db) (idx.val % db) rows) ∧
    res.2.1 = packNat (2 ^ sh) (da * db) (fun idx => krCoeffNeg uSp vSp (idx.val / db) (idx.val % db) rows) ∧
    (∀ a b, krCoeffPos uSp vSp a b rows ≤ 2 * res.2.2 ∧ krCoeffNeg uSp vSp a b rows ≤ 2 * res.2.2) := by
  induction rows with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · simp [krRowGMPAcc, krCoeffPos, packNat_zero]
      · simp [krRowGMPAcc, krCoeffNeg, packNat_zero]
      · intro a b; simp [krRowGMPAcc, krCoeffPos, krCoeffNeg]
  | cons p rest ih =>
      have hpU := hU p (List.mem_cons_self ..)
      have hpV := hV p (List.mem_cons_self ..)
      have hrestU : ∀ q ∈ rest, ∀ x ∈ uSp q.1, x.1 < da := fun q hq => hU q (List.mem_cons_of_mem p hq)
      have hrestV : ∀ q ∈ rest, ∀ y ∈ vSp q.1, y.1 < db := fun q hq => hV q (List.mem_cons_of_mem p hq)
      obtain ⟨ihP, ihN, ihB⟩ := ih hrestU hrestV
      rcases p with ⟨r, nr⟩
      have hpow : 2 ^ (db * sh) = (2 ^ sh) ^ db := by rw [Nat.mul_comm, Nat.pow_mul]
      have huP : packSpPos (db * sh) (uSp r) = packNat ((2 ^ sh) ^ db) da (fun i => evalSpPos (uSp r) i.val) := by
        rw [packSpPos_eq_packNat (db * sh) da (uSp r) hpU, hpow]
      have huN : packSpNeg (db * sh) (uSp r) = packNat ((2 ^ sh) ^ db) da (fun i => evalSpNeg (uSp r) i.val) := by
        rw [packSpNeg_eq_packNat (db * sh) da (uSp r) hpU, hpow]
      have hvP : packSpPos sh (vSp r) = packNat (2 ^ sh) db (fun j => evalSpPos (vSp r) j.val) :=
        packSpPos_eq_packNat sh db (vSp r) hpV
      have hvN : packSpNeg sh (vSp r) = packNat (2 ^ sh) db (fun j => evalSpNeg (vSp r) j.val) :=
        packSpNeg_eq_packNat sh db (vSp r) hpV
      have huvP : packSpPos (db * sh) (uSp r) * packSpPos sh (vSp r) +
                  packSpNeg (db * sh) (uSp r) * packSpNeg sh (vSp r) =
                  packNat (2 ^ sh) (da * db) (fun idx =>
                    evalSpPos (uSp r) (idx.val / db) * evalSpPos (vSp r) (idx.val % db) +
                    evalSpNeg (uSp r) (idx.val / db) * evalSpNeg (vSp r) (idx.val % db)) := by
        rw [huP, huN, hvP, hvN, packNat_mul_kron (2 ^ sh) da db hdb, packNat_mul_kron (2 ^ sh) da db hdb, ← packNat_add]
      have huvN : packSpPos (db * sh) (uSp r) * packSpNeg sh (vSp r) +
                  packSpNeg (db * sh) (uSp r) * packSpPos sh (vSp r) =
                  packNat (2 ^ sh) (da * db) (fun idx =>
                    evalSpPos (uSp r) (idx.val / db) * evalSpNeg (vSp r) (idx.val % db) +
                    evalSpNeg (uSp r) (idx.val / db) * evalSpPos (vSp r) (idx.val % db)) := by
        rw [huP, huN, hvP, hvN, packNat_mul_kron (2 ^ sh) da db hdb, packNat_mul_kron (2 ^ sh) da db hdb, ← packNat_add]
      have htermB : ∀ a b,
          evalSpPos (uSp r) a * evalSpPos (vSp r) b + evalSpNeg (uSp r) a * evalSpNeg (vSp r) b ≤
            2 * (sumAbsSp (uSp r) * sumAbsSp (vSp r)) ∧
          evalSpPos (uSp r) a * evalSpNeg (vSp r) b + evalSpNeg (uSp r) a * evalSpPos (vSp r) b ≤
            2 * (sumAbsSp (uSp r) * sumAbsSp (vSp r)) := by
        intro a b
        have h1 := Nat.mul_le_mul (evalSpPos_le_sumAbs (uSp r) a) (evalSpPos_le_sumAbs (vSp r) b)
        have h2 := Nat.mul_le_mul (evalSpNeg_le_sumAbs (uSp r) a) (evalSpNeg_le_sumAbs (vSp r) b)
        have h3 := Nat.mul_le_mul (evalSpPos_le_sumAbs (uSp r) a) (evalSpNeg_le_sumAbs (vSp r) b)
        have h4 := Nat.mul_le_mul (evalSpNeg_le_sumAbs (uSp r) a) (evalSpPos_le_sumAbs (vSp r) b)
        exact ⟨by omega, by omega⟩
      cases nr with
      | ofNat n =>
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [krRowGMPAcc, krCoeffPos]; simp only [nat_add_eq, nat_mul_eq]
            rw [ihP, huvP, packNat_mul_left, ← packNat_add]
          · dsimp only [krRowGMPAcc, krCoeffNeg]; simp only [nat_add_eq, nat_mul_eq]
            rw [ihN, huvN, packNat_mul_left, ← packNat_add]
          · intro a b
            obtain ⟨hb1, hb2⟩ := ihB a b
            obtain ⟨ht1, ht2⟩ := htermB a b
            dsimp only [krRowGMPAcc, krCoeffPos, krCoeffNeg]; simp only [nat_add_eq, nat_mul_eq]
            have hm1 := Nat.mul_le_mul_left (Int.natAbs (Int.ofNat n)) ht1
            have hm2 := Nat.mul_le_mul_left (Int.natAbs (Int.ofNat n)) ht2
            rw [← Nat.mul_assoc, Nat.mul_comm (Int.natAbs (Int.ofNat n)) 2, Nat.mul_assoc] at hm1 hm2
            have ha1 := Nat.add_le_add hb1 hm1; have ha2 := Nat.add_le_add hb2 hm2
            rw [← Nat.mul_add] at ha1 ha2
            exact ⟨ha1, ha2⟩
      | negSucc n =>
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [krRowGMPAcc, krCoeffPos]; simp only [nat_add_eq, nat_mul_eq]
            rw [ihP, huvN, packNat_mul_left, ← packNat_add]
          · dsimp only [krRowGMPAcc, krCoeffNeg]; simp only [nat_add_eq, nat_mul_eq]
            rw [ihN, huvP, packNat_mul_left, ← packNat_add]
          · intro a b
            obtain ⟨hb1, hb2⟩ := ihB a b
            obtain ⟨ht1, ht2⟩ := htermB a b
            dsimp only [krRowGMPAcc, krCoeffPos, krCoeffNeg]; simp only [nat_add_eq, nat_mul_eq]
            have hm1 := Nat.mul_le_mul_left (Int.natAbs (Int.negSucc n)) ht2
            have hm2 := Nat.mul_le_mul_left (Int.natAbs (Int.negSucc n)) ht1
            rw [← Nat.mul_assoc, Nat.mul_comm (Int.natAbs (Int.negSucc n)) 2, Nat.mul_assoc] at hm1 hm2
            have ha1 := Nat.add_le_add hb1 hm1; have ha2 := Nat.add_le_add hb2 hm2
            rw [← Nat.mul_add] at ha1 ha2
            exact ⟨ha1, ha2⟩

theorem checkKRRowGMP_sound {R m n p sh : Nat}
    (hn : 0 < n) (hp : 0 < p)
    (nRow : List (Nat × Int)) (uSp vSp : Nat → List (Nat × Int))
    (hN : ∀ q ∈ nRow, q.1 < R)
    (hU : ∀ q ∈ nRow, ∀ x ∈ uSp q.1, x.1 < m * n)
    (hV : ∀ q ∈ nRow, ∀ y ∈ vSp q.1, y.1 < n * p)
    (hChk : checkKRRowGMP sh (n * p) nRow uSp vSp = true) :
    ∀ (i1 : Fin m) (j1 j2 : Fin n) (k1 : Fin p),
      sumFin R (fun r => evalSparse nRow r.val *
        (evalSparse (uSp r.val) (i1.val * n + j1.val) *
         evalSparse (vSp r.val) (j2.val * p + k1.val))) = 0 := by
  have hdb : 0 < n * p := Nat.mul_pos hn hp
  simp only [checkKRRowGMP, Bool.and_eq_true] at hChk
  have hBndLt : 2 * (krRowGMPAcc sh (n * p) uSp vSp nRow).2.2 < 2 ^ sh := by
    have h1 := lt_of_blt_true hChk.1
    rw [nat_mul_eq, nat_shl_eq, Nat.one_mul] at h1
    exact h1
  have hEqPack : (krRowGMPAcc sh (n * p) uSp vSp nRow).1 = (krRowGMPAcc sh (n * p) uSp vSp nRow).2.1 :=
    Nat.eq_of_beq_eq_true hChk.2
  obtain ⟨hP, hNeg, hB⟩ := krRowGMPAcc_spec sh (m * n) (n * p) hdb uSp vSp nRow hU hV
  rw [hP, hNeg] at hEqPack
  have hAll := packNat_eq_iff (Nat.pow_pos (by omega : 0 < 2))
    (fun idx => Nat.lt_of_le_of_lt (hB (idx.val / (n * p)) (idx.val % (n * p))).1 hBndLt)
    (fun idx => Nat.lt_of_le_of_lt (hB (idx.val / (n * p)) (idx.val % (n * p))).2 hBndLt)
    hEqPack
  intro i1 j1 j2 k1
  let a := i1.val * n + j1.val
  let b := j2.val * p + k1.val
  have ha : a < m * n := by
    have hle : (i1.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n i1.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle; have := j1.isLt; omega
  have hb : b < n * p := by
    have hle : (j2.val + 1) * p ≤ n * p := Nat.mul_le_mul_right p j2.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle; have := k1.isLt; omega
  have hab : a * (n * p) + b < (m * n) * (n * p) := by
    have hle : (a + 1) * (n * p) ≤ (m * n) * (n * p) := Nat.mul_le_mul_right (n * p) ha
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have hEq := hAll ⟨a * (n * p) + b, hab⟩
  have hdiv : (a * (n * p) + b) / (n * p) = a := by
    rw [Nat.mul_comm a (n * p), Nat.mul_add_div hdb, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hmod : (a * (n * p) + b) % (n * p) = b := by
    rw [Nat.mul_comm a (n * p), Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  simp only [hdiv, hmod] at hEq
  rw [sumFin_evalSparse_mul nRow (fun r => evalSparse (uSp r.val) a * evalSparse (vSp r.val) b) hN]
  rw [← krCoeff_diff R uSp vSp a b nRow hN, hEq]
  omega

/-! ## 5. GMP 1D Zero-Elimination Checker (`checkZeroRowGMP_sound`) -/

def zeroRowGMPAcc (sh : Nat) (xSp : Nat → List (Nat × Int)) :
    List (Nat × Int) → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | (s, ns) :: rest =>
      let (accP, accN, accB) := zeroRowGMPAcc sh xSp rest
      let xL := xSp s
      let xP := packSpPos sh xL
      let xN := packSpNeg sh xL
      let c := Int.natAbs ns
      let bTerm := Nat.mul c (sumAbsSp xL)
      match ns with
      | .ofNat _ => (Nat.add accP (Nat.mul c xN), Nat.add accN (Nat.mul c xP), Nat.add accB bTerm)
      | .negSucc _ => (Nat.add accP (Nat.mul c xP), Nat.add accN (Nat.mul c xN), Nat.add accB bTerm)

def checkZeroRowGMP (sh : Nat) (dX : Int) (wR : List (Nat × Int))
    (nCol : List (Nat × Int)) (xSp : Nat → List (Nat × Int)) : Bool :=
  let (cP, cN, cB) := zeroRowGMPAcc sh xSp nCol
  let wP := packSpPos sh wR
  let wN := packSpNeg sh wR
  let cd := Int.natAbs dX
  let totB := Nat.add cB (Nat.mul cd (sumAbsSp wR))
  let (totP, totN) := match dX with
    | .ofNat _ => (Nat.add cP (Nat.mul cd wP), Nat.add cN (Nat.mul cd wN))
    | .negSucc _ => (Nat.add cP (Nat.mul cd wN), Nat.add cN (Nat.mul cd wP))
  Nat.blt totB (Nat.shiftLeft 1 sh) && Nat.beq totP totN

private def zrCoeffPos (xSp : Nat → List (Nat × Int)) (c : Nat) : List (Nat × Int) → Nat
  | [] => 0
  | (s, ns) :: rest =>
      match ns with
      | .ofNat _ => zrCoeffPos xSp c rest + Int.natAbs ns * evalSpNeg (xSp s) c
      | .negSucc _ => zrCoeffPos xSp c rest + Int.natAbs ns * evalSpPos (xSp s) c

private def zrCoeffNeg (xSp : Nat → List (Nat × Int)) (c : Nat) : List (Nat × Int) → Nat
  | [] => 0
  | (s, ns) :: rest =>
      match ns with
      | .ofNat _ => zrCoeffNeg xSp c rest + Int.natAbs ns * evalSpPos (xSp s) c
      | .negSucc _ => zrCoeffNeg xSp c rest + Int.natAbs ns * evalSpNeg (xSp s) c

private theorem zrCoeff_diff (nu : Nat) (xSp : Nat → List (Nat × Int)) (c : Nat)
    (col : List (Nat × Int)) (hCol : ∀ q ∈ col, q.1 < nu) :
    (zrCoeffPos xSp c col : Int) - (zrCoeffNeg xSp c col : Int) =
    - listSumInt col (fun s => if _ : s < nu then evalSparse (xSp s) c else 0) := by
  induction col with
  | nil => simp [zrCoeffPos, zrCoeffNeg, listSumInt]
  | cons p rest ih =>
      have hp : p.1 < nu := hCol p (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.1 < nu := fun q hq => hCol q (List.mem_cons_of_mem p hq)
      rcases p with ⟨s, ns⟩
      have hx := evalSpPos_sub_evalSpNeg (xSp s) c
      have hih := ih hrest
      cases ns with
      | ofNat n =>
          simp only [zrCoeffPos, zrCoeffNeg, listSumInt, hp, dite_eq_left, Int.natAbs, Int.natCast_add, Int.natCast_mul]
          have hn : (Int.ofNat n : Int) = (n : Int) := rfl
          rw [hn, ← hx, Int.mul_sub]
          omega
      | negSucc n =>
          simp only [zrCoeffPos, zrCoeffNeg, listSumInt, hp, dite_eq_left, Int.natAbs, Int.natCast_add, Int.natCast_mul]
          have hneg : (Int.negSucc n : Int) = -((n.succ : Nat) : Int) := rfl
          rw [hneg, Int.neg_mul, ← hx, Int.mul_sub]
          omega

private theorem zeroRowGMPAcc_spec (sh dc : Nat) (xSp : Nat → List (Nat × Int)) (col : List (Nat × Int))
    (hX : ∀ q ∈ col, ∀ y ∈ xSp q.1, y.1 < dc) :
    let res := zeroRowGMPAcc sh xSp col
    res.1 = packNat (2 ^ sh) dc (fun c => zrCoeffPos xSp c.val col) ∧
    res.2.1 = packNat (2 ^ sh) dc (fun c => zrCoeffNeg xSp c.val col) ∧
    (∀ c, zrCoeffPos xSp c col ≤ res.2.2 ∧ zrCoeffNeg xSp c col ≤ res.2.2) := by
  induction col with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · simp [zeroRowGMPAcc, zrCoeffPos, packNat_zero]
      · simp [zeroRowGMPAcc, zrCoeffNeg, packNat_zero]
      · intro c; simp [zeroRowGMPAcc, zrCoeffPos, zrCoeffNeg]
  | cons p rest ih =>
      have hpX := hX p (List.mem_cons_self ..)
      have hrestX : ∀ q ∈ rest, ∀ y ∈ xSp q.1, y.1 < dc := fun q hq => hX q (List.mem_cons_of_mem p hq)
      obtain ⟨ihP, ihN, ihB⟩ := ih hrestX
      rcases p with ⟨s, ns⟩
      have hxP := packSpPos_eq_packNat sh dc (xSp s) hpX
      have hxN := packSpNeg_eq_packNat sh dc (xSp s) hpX
      cases ns with
      | ofNat n =>
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [zeroRowGMPAcc, zrCoeffPos]; simp only [nat_add_eq, nat_mul_eq]
            rw [ihP, hxN, packNat_mul_left, ← packNat_add]
          · dsimp only [zeroRowGMPAcc, zrCoeffNeg]; simp only [nat_add_eq, nat_mul_eq]
            rw [ihN, hxP, packNat_mul_left, ← packNat_add]
          · intro c; obtain ⟨hb1, hb2⟩ := ihB c
            dsimp only [zeroRowGMPAcc, zrCoeffPos, zrCoeffNeg]; simp only [nat_add_eq, nat_mul_eq]
            have hm1 := Nat.mul_le_mul_left (Int.natAbs (Int.ofNat n)) (evalSpNeg_le_sumAbs (xSp s) c)
            have hm2 := Nat.mul_le_mul_left (Int.natAbs (Int.ofNat n)) (evalSpPos_le_sumAbs (xSp s) c)
            exact ⟨Nat.add_le_add hb1 hm1, Nat.add_le_add hb2 hm2⟩
      | negSucc n =>
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [zeroRowGMPAcc, zrCoeffPos]; simp only [nat_add_eq, nat_mul_eq]
            rw [ihP, hxP, packNat_mul_left, ← packNat_add]
          · dsimp only [zeroRowGMPAcc, zrCoeffNeg]; simp only [nat_add_eq, nat_mul_eq]
            rw [ihN, hxN, packNat_mul_left, ← packNat_add]
          · intro c; obtain ⟨hb1, hb2⟩ := ihB c
            dsimp only [zeroRowGMPAcc, zrCoeffPos, zrCoeffNeg]; simp only [nat_add_eq, nat_mul_eq]
            have hm1 := Nat.mul_le_mul_left (Int.natAbs (Int.negSucc n)) (evalSpPos_le_sumAbs (xSp s) c)
            have hm2 := Nat.mul_le_mul_left (Int.natAbs (Int.negSucc n)) (evalSpNeg_le_sumAbs (xSp s) c)
            exact ⟨Nat.add_le_add hb1 hm1, Nat.add_le_add hb2 hm2⟩

theorem checkZeroRowGMP_sound {nu p m sh : Nat} {dX : Int}
    (wR : List (Nat × Int)) (nCol : List (Nat × Int)) (xSp : Nat → List (Nat × Int))
    (N_fn : Fin nu → Int)
    (hMatch : ∀ s : Fin nu, N_fn s = evalSparse nCol s.val)
    (hCol : ∀ q ∈ nCol, q.1 < nu)
    (hWR : ∀ q ∈ wR, q.1 < p * m)
    (hX : ∀ q ∈ nCol, ∀ y ∈ xSp q.1, y.1 < p * m)
    (hChk : checkZeroRowGMP sh dX wR nCol xSp = true) :
    ∀ (k : Fin p) (i : Fin m),
      dX * evalSparse wR (k.val * m + i.val) -
      sumFin nu (fun s => N_fn s * evalSparse (xSp s.val) (k.val * m + i.val)) = 0 := by
  obtain ⟨hP, hNeg, hB⟩ := zeroRowGMPAcc_spec sh (p * m) xSp nCol hX
  have hwP := packSpPos_eq_packNat sh (p * m) wR hWR
  have hwN := packSpNeg_eq_packNat sh (p * m) wR hWR
  intro k i
  let c := k.val * m + i.val
  have hc : c < p * m := by
    have hle : (k.val + 1) * m ≤ p * m := Nat.mul_le_mul_right m k.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle; have := i.isLt; omega
  have hcongr : ∀ s : Fin nu, N_fn s * evalSparse (xSp s.val) c =
      evalSparse nCol s.val * evalSparse (xSp s.val) c := fun s => by rw [hMatch s]
  rw [sumFin_congr hcongr, sumFin_evalSparse_mul nCol (fun s => evalSparse (xSp s.val) c) hCol]
  have hzd := zrCoeff_diff nu xSp c nCol hCol
  have hwd := evalSpPos_sub_evalSpNeg wR c
  cases dX with
  | ofNat n =>
      simp only [checkZeroRowGMP, Bool.and_eq_true] at hChk
      have hBndLt : (zeroRowGMPAcc sh xSp nCol).2.2 + Int.natAbs (Int.ofNat n) * sumAbsSp wR < 2 ^ sh := by
        have h1 := lt_of_blt_true hChk.1
        rw [nat_add_eq, nat_mul_eq, nat_shl_eq, Nat.one_mul] at h1; exact h1
      have hEqPack := Nat.eq_of_beq_eq_true hChk.2
      simp only [nat_add_eq, nat_mul_eq] at hEqPack
      rw [hP, hNeg, hwP, hwN, packNat_mul_left, packNat_mul_left, ← packNat_add, ← packNat_add] at hEqPack
      have hAll := packNat_eq_iff (Nat.pow_pos (by omega : 0 < 2))
        (fun x => by
          have hb1 := (hB x.val).1
          have hm1 := Nat.mul_le_mul_left (Int.natAbs (Int.ofNat n)) (evalSpPos_le_sumAbs wR x.val)
          omega)
        (fun x => by
          have hb2 := (hB x.val).2
          have hm2 := Nat.mul_le_mul_left (Int.natAbs (Int.ofNat n)) (evalSpNeg_le_sumAbs wR x.val)
          omega)
        hEqPack
      have hEq := hAll ⟨c, hc⟩
      simp only [Int.natAbs] at hEq
      have hn : (Int.ofNat n : Int) = (n : Int) := rfl
      rw [hn, ← hwd, Int.mul_sub]
      have hEqI : ((zrCoeffPos xSp c nCol + n * evalSpPos wR c : Nat) : Int) =
                  ((zrCoeffNeg xSp c nCol + n * evalSpNeg wR c : Nat) : Int) := congrArg Nat.cast hEq
      simp only [Int.natCast_add, Int.natCast_mul] at hEqI
      change (n : Int) * (evalSpPos wR c : Int) - (n : Int) * (evalSpNeg wR c : Int) -
        listSumInt nCol (fun s => if _ : s < nu then evalSparse (xSp s) c else 0) = 0
      omega
  | negSucc n =>
      simp only [checkZeroRowGMP, Bool.and_eq_true] at hChk
      have hBndLt : (zeroRowGMPAcc sh xSp nCol).2.2 + Int.natAbs (Int.negSucc n) * sumAbsSp wR < 2 ^ sh := by
        have h1 := lt_of_blt_true hChk.1
        rw [nat_add_eq, nat_mul_eq, nat_shl_eq, Nat.one_mul] at h1; exact h1
      have hEqPack := Nat.eq_of_beq_eq_true hChk.2
      simp only [nat_add_eq, nat_mul_eq] at hEqPack
      rw [hP, hNeg, hwP, hwN, packNat_mul_left, packNat_mul_left, ← packNat_add, ← packNat_add] at hEqPack
      have hAll := packNat_eq_iff (Nat.pow_pos (by omega : 0 < 2))
        (fun x => by
          have hb1 := (hB x.val).1
          have hm1 := Nat.mul_le_mul_left (Int.natAbs (Int.negSucc n)) (evalSpNeg_le_sumAbs wR x.val)
          omega)
        (fun x => by
          have hb2 := (hB x.val).2
          have hm2 := Nat.mul_le_mul_left (Int.natAbs (Int.negSucc n)) (evalSpPos_le_sumAbs wR x.val)
          omega)
        hEqPack
      have hEq := hAll ⟨c, hc⟩
      simp only [Int.natAbs] at hEq
      have hneg : (Int.negSucc n : Int) = -((n.succ : Nat) : Int) := rfl
      rw [hneg, Int.neg_mul, ← hwd, Int.mul_sub]
      have hEqI : ((zrCoeffPos xSp c nCol + n.succ * evalSpNeg wR c : Nat) : Int) =
                  ((zrCoeffNeg xSp c nCol + n.succ * evalSpPos wR c : Nat) : Int) := congrArg Nat.cast hEq
      simp only [Int.natCast_add, Int.natCast_mul] at hEqI
      change -((n.succ : Int) * (evalSpPos wR c : Int) - (n.succ : Int) * (evalSpNeg wR c : Int)) -
        listSumInt nCol (fun s => if _ : s < nu then evalSparse (xSp s) c else 0) = 0
      omega

/-! ## 6. GMP 3D Base-Atom Brent Checker (`checkBrentGMP_sound`) -/

def brentDiagGMP (sh m n p : Nat) (D : Nat) : Nat :=
  let db := Nat.mul n p
  let dc := Nat.mul p m
  (List.range m).foldl (fun acc1 i =>
    (List.range n).foldl (fun acc2 j =>
      (List.range p).foldl (fun acc3 k =>
        let a := Nat.add (Nat.mul i n) j
        let b := Nat.add (Nat.mul j p) k
        let c := Nat.add (Nat.mul k m) i
        let idx := Nat.add (Nat.mul (Nat.add (Nat.mul a db) b) dc) c
        Nat.add acc3 (Nat.shiftLeft D (Nat.mul idx sh))) acc2) acc1) 0

def brentGMPAcc (sh da db dc : Nat) (uSp vSp wSp : Nat → List (Nat × Int)) :
    Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | r + 1 =>
      let (accP, accN, accB) := brentGMPAcc sh da db dc uSp vSp wSp r
      let uL := uSp r; let vL := vSp r; let wL := wSp r
      let shC := sh
      let shB := Nat.mul dc sh
      let shA := Nat.mul (Nat.mul db dc) sh
      let uP := packSpPos shA uL; let uN := packSpNeg shA uL
      let vP := packSpPos shB vL; let vN := packSpNeg shB vL
      let wP := packSpPos shC wL; let wN := packSpNeg shC wL
      let uvP := Nat.add (Nat.mul uP vP) (Nat.mul uN vN)
      let uvN := Nat.add (Nat.mul uP vN) (Nat.mul uN vP)
      let uvwP := Nat.add (Nat.mul uvP wP) (Nat.mul uvN wN)
      let uvwN := Nat.add (Nat.mul uvP wN) (Nat.mul uvN wP)
      let bTerm := Nat.mul (sumAbsSp uL) (Nat.mul (sumAbsSp vL) (sumAbsSp wL))
      (Nat.add accP uvwP, Nat.add accN uvwN, Nat.add accB bTerm)

def checkBrentGMP (sh m n p R : Nat) (D : Nat)
    (uSp vSp wSp : Nat → List (Nat × Int)) : Bool :=
  let (accP, accN, accB) := brentGMPAcc sh (m * n) (n * p) (p * m) uSp vSp wSp R
  let diag := brentDiagGMP sh m n p D
  Nat.blt (Nat.add (Nat.mul 4 accB) D) (Nat.shiftLeft 1 sh) &&
  Nat.beq accP (Nat.add accN diag)

private def brCoeffPos (uSp vSp wSp : Nat → List (Nat × Int)) (a b c : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
      let uP := evalSpPos (uSp r) a; let uN := evalSpNeg (uSp r) a
      let vP := evalSpPos (vSp r) b; let vN := evalSpNeg (vSp r) b
      let wP := evalSpPos (wSp r) c; let wN := evalSpNeg (wSp r) c
      brCoeffPos uSp vSp wSp a b c r +
        ((uP * vP + uN * vN) * wP + (uP * vN + uN * vP) * wN)

private def brCoeffNeg (uSp vSp wSp : Nat → List (Nat × Int)) (a b c : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
      let uP := evalSpPos (uSp r) a; let uN := evalSpNeg (uSp r) a
      let vP := evalSpPos (vSp r) b; let vN := evalSpNeg (vSp r) b
      let wP := evalSpPos (wSp r) c; let wN := evalSpNeg (wSp r) c
      brCoeffNeg uSp vSp wSp a b c r +
        ((uP * vP + uN * vN) * wN + (uP * vN + uN * vP) * wP)

private theorem brCoeff_diff (uSp vSp wSp : Nat → List (Nat × Int)) (a b c : Nat) (R : Nat) :
    (brCoeffPos uSp vSp wSp a b c R : Int) - (brCoeffNeg uSp vSp wSp a b c R : Int) =
    sumFin R (fun r => evalSparse (uSp r.val) a * evalSparse (vSp r.val) b * evalSparse (wSp r.val) c) := by
  induction R with
  | zero => simp [brCoeffPos, brCoeffNeg, sumFin]
  | succ r ih =>
      simp only [brCoeffPos, brCoeffNeg, sumFin, Int.natCast_add, Int.natCast_mul]
      have hu := evalSpPos_sub_evalSpNeg (uSp r) a
      have hv := evalSpPos_sub_evalSpNeg (vSp r) b
      have hw := evalSpPos_sub_evalSpNeg (wSp r) c
      rw [← hu, ← hv, ← hw]
      have hterm : ∀ (a1 a2 b1 b2 c1 c2 : Int),
          (a1 - a2) * (b1 - b2) * (c1 - c2) =
          ((a1 * b1 + a2 * b2) * c1 + (a1 * b2 + a2 * b1) * c2) -
          ((a1 * b1 + a2 * b2) * c2 + (a1 * b2 + a2 * b1) * c1) := by
        intro a1 a2 b1 b2 c1 c2
        simp only [Int.sub_mul, Int.mul_sub, Int.add_mul]
        omega
      rw [hterm]
      have hih : sumFin r (fun i => evalSparse (uSp i.castSucc.val) a * evalSparse (vSp i.castSucc.val) b * evalSparse (wSp i.castSucc.val) c) =
          (brCoeffPos uSp vSp wSp a b c r : Int) - (brCoeffNeg uSp vSp wSp a b c r : Int) := ih.symm
      rw [hih]
      omega

private theorem brentGMPAcc_spec (sh da db dc R : Nat) (hdb : 0 < db) (hdc : 0 < dc)
    (uSp vSp wSp : Nat → List (Nat × Int))
    (hU : ∀ r < R, ∀ x ∈ uSp r, x.1 < da)
    (hV : ∀ r < R, ∀ y ∈ vSp r, y.1 < db)
    (hW : ∀ r < R, ∀ z ∈ wSp r, z.1 < dc) :
    let res := brentGMPAcc sh da db dc uSp vSp wSp R
    res.1 = packNat (2 ^ sh) (da * db * dc) (fun idx =>
      brCoeffPos uSp vSp wSp (idx.val / dc / db) (idx.val / dc % db) (idx.val % dc) R) ∧
    res.2.1 = packNat (2 ^ sh) (da * db * dc) (fun idx =>
      brCoeffNeg uSp vSp wSp (idx.val / dc / db) (idx.val / dc % db) (idx.val % dc) R) ∧
    (∀ a b c, brCoeffPos uSp vSp wSp a b c R ≤ 4 * res.2.2 ∧ brCoeffNeg uSp vSp wSp a b c R ≤ 4 * res.2.2) := by
  induction R with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp [brentGMPAcc, brCoeffPos, packNat_zero]
      · simp [brentGMPAcc, brCoeffNeg, packNat_zero]
      · intro a b c; simp [brentGMPAcc, brCoeffPos, brCoeffNeg]
  | succ r ih =>
      obtain ⟨ihP, ihN, ihB⟩ := ih (fun k hk => hU k (Nat.lt_succ_of_lt hk))
        (fun k hk => hV k (Nat.lt_succ_of_lt hk)) (fun k hk => hW k (Nat.lt_succ_of_lt hk))
      have hrU := hU r (Nat.lt_succ_self r)
      have hrV := hV r (Nat.lt_succ_self r)
      have hrW := hW r (Nat.lt_succ_self r)
      have hpowB : 2 ^ (dc * sh) = (2 ^ sh) ^ dc := by rw [Nat.mul_comm, Nat.pow_mul]
      have hpowA : 2 ^ (db * dc * sh) = ((2 ^ sh) ^ dc) ^ db := by
        rw [Nat.mul_assoc, Nat.mul_comm db (dc * sh), Nat.pow_mul, hpowB]
      have huP : packSpPos (db * dc * sh) (uSp r) = packNat (((2 ^ sh) ^ dc) ^ db) da (fun i => evalSpPos (uSp r) i.val) := by
        rw [packSpPos_eq_packNat _ da (uSp r) hrU, hpowA]
      have huN : packSpNeg (db * dc * sh) (uSp r) = packNat (((2 ^ sh) ^ dc) ^ db) da (fun i => evalSpNeg (uSp r) i.val) := by
        rw [packSpNeg_eq_packNat _ da (uSp r) hrU, hpowA]
      have hvP : packSpPos (dc * sh) (vSp r) = packNat ((2 ^ sh) ^ dc) db (fun j => evalSpPos (vSp r) j.val) := by
        rw [packSpPos_eq_packNat _ db (vSp r) hrV, hpowB]
      have hvN : packSpNeg (dc * sh) (vSp r) = packNat ((2 ^ sh) ^ dc) db (fun j => evalSpNeg (vSp r) j.val) := by
        rw [packSpNeg_eq_packNat _ db (vSp r) hrV, hpowB]
      have hwP : packSpPos sh (wSp r) = packNat (2 ^ sh) dc (fun k => evalSpPos (wSp r) k.val) :=
        packSpPos_eq_packNat sh dc (wSp r) hrW
      have hwN : packSpNeg sh (wSp r) = packNat (2 ^ sh) dc (fun k => evalSpNeg (wSp r) k.val) :=
        packSpNeg_eq_packNat sh dc (wSp r) hrW
      have huvP : packSpPos (db * dc * sh) (uSp r) * packSpPos (dc * sh) (vSp r) +
                  packSpNeg (db * dc * sh) (uSp r) * packSpNeg (dc * sh) (vSp r) =
                  packNat ((2 ^ sh) ^ dc) (da * db) (fun ab =>
                    evalSpPos (uSp r) (ab.val / db) * evalSpPos (vSp r) (ab.val % db) +
                    evalSpNeg (uSp r) (ab.val / db) * evalSpNeg (vSp r) (ab.val % db)) := by
        rw [huP, huN, hvP, hvN, packNat_mul_kron _ da db hdb, packNat_mul_kron _ da db hdb, ← packNat_add]
      have huvN : packSpPos (db * dc * sh) (uSp r) * packSpNeg (dc * sh) (vSp r) +
                  packSpNeg (db * dc * sh) (uSp r) * packSpPos (dc * sh) (vSp r) =
                  packNat ((2 ^ sh) ^ dc) (da * db) (fun ab =>
                    evalSpPos (uSp r) (ab.val / db) * evalSpNeg (vSp r) (ab.val % db) +
                    evalSpNeg (uSp r) (ab.val / db) * evalSpPos (vSp r) (ab.val % db)) := by
        rw [huP, huN, hvP, hvN, packNat_mul_kron _ da db hdb, packNat_mul_kron _ da db hdb, ← packNat_add]
      have huvwP :
          (packSpPos (db * dc * sh) (uSp r) * packSpPos (dc * sh) (vSp r) +
           packSpNeg (db * dc * sh) (uSp r) * packSpNeg (dc * sh) (vSp r)) * packSpPos sh (wSp r) +
          (packSpPos (db * dc * sh) (uSp r) * packSpNeg (dc * sh) (vSp r) +
           packSpNeg (db * dc * sh) (uSp r) * packSpPos (dc * sh) (vSp r)) * packSpNeg sh (wSp r) =
          packNat (2 ^ sh) (da * db * dc) (fun idx =>
            (evalSpPos (uSp r) (idx.val / dc / db) * evalSpPos (vSp r) (idx.val / dc % db) +
             evalSpNeg (uSp r) (idx.val / dc / db) * evalSpNeg (vSp r) (idx.val / dc % db)) * evalSpPos (wSp r) (idx.val % dc) +
            (evalSpPos (uSp r) (idx.val / dc / db) * evalSpNeg (vSp r) (idx.val / dc % db) +
             evalSpNeg (uSp r) (idx.val / dc / db) * evalSpPos (vSp r) (idx.val / dc % db)) * evalSpNeg (wSp r) (idx.val % dc)) := by
        rw [huvP, huvN, hwP, hwN, packNat_mul_kron (2 ^ sh) (da * db) dc hdc, packNat_mul_kron (2 ^ sh) (da * db) dc hdc, ← packNat_add]
      have huvwN :
          (packSpPos (db * dc * sh) (uSp r) * packSpPos (dc * sh) (vSp r) +
           packSpNeg (db * dc * sh) (uSp r) * packSpNeg (dc * sh) (vSp r)) * packSpNeg sh (wSp r) +
          (packSpPos (db * dc * sh) (uSp r) * packSpNeg (dc * sh) (vSp r) +
           packSpNeg (db * dc * sh) (uSp r) * packSpPos (dc * sh) (vSp r)) * packSpPos sh (wSp r) =
          packNat (2 ^ sh) (da * db * dc) (fun idx =>
            (evalSpPos (uSp r) (idx.val / dc / db) * evalSpPos (vSp r) (idx.val / dc % db) +
             evalSpNeg (uSp r) (idx.val / dc / db) * evalSpNeg (vSp r) (idx.val / dc % db)) * evalSpNeg (wSp r) (idx.val % dc) +
            (evalSpPos (uSp r) (idx.val / dc / db) * evalSpNeg (vSp r) (idx.val / dc % db) +
             evalSpNeg (uSp r) (idx.val / dc / db) * evalSpPos (vSp r) (idx.val / dc % db)) * evalSpPos (wSp r) (idx.val % dc)) := by
        rw [huvP, huvN, hwP, hwN, packNat_mul_kron (2 ^ sh) (da * db) dc hdc, packNat_mul_kron (2 ^ sh) (da * db) dc hdc, ← packNat_add]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [brentGMPAcc, brCoeffPos]; simp only [nat_add_eq, nat_mul_eq]
        rw [ihP, huvwP, ← packNat_add]
      · dsimp only [brentGMPAcc, brCoeffNeg]; simp only [nat_add_eq, nat_mul_eq]
        rw [ihN, huvwN, ← packNat_add]
      · intro a b c
        obtain ⟨hb1, hb2⟩ := ihB a b c
        dsimp only [brentGMPAcc, brCoeffPos, brCoeffNeg]; simp only [nat_add_eq, nat_mul_eq]
        have hu1 := evalSpPos_le_sumAbs (uSp r) a; have hu2 := evalSpNeg_le_sumAbs (uSp r) a
        have hv1 := evalSpPos_le_sumAbs (vSp r) b; have hv2 := evalSpNeg_le_sumAbs (vSp r) b
        have hw1 := evalSpPos_le_sumAbs (wSp r) c; have hw2 := evalSpNeg_le_sumAbs (wSp r) c
        have h1 : evalSpPos (uSp r) a * evalSpPos (vSp r) b * evalSpPos (wSp r) c ≤ sumAbsSp (uSp r) * (sumAbsSp (vSp r) * sumAbsSp (wSp r)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul hu1 (Nat.mul_le_mul hv1 hw1)
        have h2 : evalSpNeg (uSp r) a * evalSpNeg (vSp r) b * evalSpPos (wSp r) c ≤ sumAbsSp (uSp r) * (sumAbsSp (vSp r) * sumAbsSp (wSp r)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul hu2 (Nat.mul_le_mul hv2 hw1)
        have h3 : evalSpPos (uSp r) a * evalSpNeg (vSp r) b * evalSpNeg (wSp r) c ≤ sumAbsSp (uSp r) * (sumAbsSp (vSp r) * sumAbsSp (wSp r)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul hu1 (Nat.mul_le_mul hv2 hw2)
        have h4 : evalSpNeg (uSp r) a * evalSpPos (vSp r) b * evalSpNeg (wSp r) c ≤ sumAbsSp (uSp r) * (sumAbsSp (vSp r) * sumAbsSp (wSp r)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul hu2 (Nat.mul_le_mul hv1 hw2)
        have h5 : evalSpPos (uSp r) a * evalSpPos (vSp r) b * evalSpNeg (wSp r) c ≤ sumAbsSp (uSp r) * (sumAbsSp (vSp r) * sumAbsSp (wSp r)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul hu1 (Nat.mul_le_mul hv1 hw2)
        have h6 : evalSpNeg (uSp r) a * evalSpNeg (vSp r) b * evalSpNeg (wSp r) c ≤ sumAbsSp (uSp r) * (sumAbsSp (vSp r) * sumAbsSp (wSp r)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul hu2 (Nat.mul_le_mul hv2 hw2)
        have h7 : evalSpPos (uSp r) a * evalSpNeg (vSp r) b * evalSpPos (wSp r) c ≤ sumAbsSp (uSp r) * (sumAbsSp (vSp r) * sumAbsSp (wSp r)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul hu1 (Nat.mul_le_mul hv2 hw1)
        have h8 : evalSpNeg (uSp r) a * evalSpPos (vSp r) b * evalSpPos (wSp r) c ≤ sumAbsSp (uSp r) * (sumAbsSp (vSp r) * sumAbsSp (wSp r)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul hu2 (Nat.mul_le_mul hv1 hw1)
        have ht1 : (evalSpPos (uSp r) a * evalSpPos (vSp r) b + evalSpNeg (uSp r) a * evalSpNeg (vSp r) b) * evalSpPos (wSp r) c +
            (evalSpPos (uSp r) a * evalSpNeg (vSp r) b + evalSpNeg (uSp r) a * evalSpPos (vSp r) b) * evalSpNeg (wSp r) c ≤
            4 * (sumAbsSp (uSp r) * (sumAbsSp (vSp r) * sumAbsSp (wSp r))) := by
          simp only [Nat.add_mul]; omega
        have ht2 : (evalSpPos (uSp r) a * evalSpPos (vSp r) b + evalSpNeg (uSp r) a * evalSpNeg (vSp r) b) * evalSpNeg (wSp r) c +
            (evalSpPos (uSp r) a * evalSpNeg (vSp r) b + evalSpNeg (uSp r) a * evalSpPos (vSp r) b) * evalSpPos (wSp r) c ≤
            4 * (sumAbsSp (uSp r) * (sumAbsSp (vSp r) * sumAbsSp (wSp r))) := by
          simp only [Nat.add_mul]; omega
        have ha1 := Nat.add_le_add hb1 ht1; have ha2 := Nat.add_le_add hb2 ht2
        rw [← Nat.mul_add] at ha1 ha2
        exact ⟨ha1, ha2⟩

private def diagInd (m n p : Nat) (D : Nat) (idx : Fin (m * n * (n * p) * (p * m))) : Nat :=
  let c := idx.val % (p * m)
  let ab := idx.val / (p * m)
  let b := ab % (n * p)
  let a := ab / (n * p)
  if a / n = c % m ∧ a % n = b / p ∧ b % p = c / m then D else 0

private theorem diag_idx_lt {m n p i j k : Nat} (hi : i < m) (hj : j < n) (hk : k < p) :
    ((i * n + j) * (n * p) + (j * p + k)) * (p * m) + (k * m + i) < m * n * (n * p) * (p * m) := by
  have ha : i * n + j < m * n := by
    have hle : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have hb : j * p + k < n * p := by
    have hle : (j + 1) * p ≤ n * p := Nat.mul_le_mul_right p hj
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have hc : k * m + i < p * m := by
    have hle : (k + 1) * m ≤ p * m := Nat.mul_le_mul_right m hk
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have hab : (i * n + j) * (n * p) + (j * p + k) < m * n * (n * p) := by
    have hle : (i * n + j + 1) * (n * p) ≤ m * n * (n * p) := Nat.mul_le_mul_right (n * p) ha
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have htot : ((i * n + j) * (n * p) + (j * p + k) + 1) * (p * m) ≤ m * n * (n * p) * (p * m) :=
    Nat.mul_le_mul_right (p * m) hab
  rw [Nat.add_mul, Nat.one_mul] at htot; omega

private theorem foldl_range_step' {α : Type} (n : Nat) (f : α → Nat → α) (init : α) :
    (List.range (n + 1)).foldl f init = f ((List.range n).foldl f init) n := by
  rw [List.range_succ, List.foldl_append]; rfl

private theorem brentDiagGMP_eq_packNat (sh m n p D : Nat) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    brentDiagGMP sh m n p D = packNat (2 ^ sh) (m * n * (n * p) * (p * m)) (diagInd m n p D) := by
  let db := n * p; let dc := p * m; let N := m * n * db * dc
  have hdb : 0 < db := Nat.mul_pos hn hp
  have hdc : 0 < dc := Nat.mul_pos hp hm
  have hfold_eq : ∀ (M' : Nat) (hM' : M' ≤ m) (init : Fin N → Nat),
      (List.range M').foldl (fun acc1 i =>
        (List.range n).foldl (fun acc2 j =>
          (List.range p).foldl (fun acc3 k =>
            Nat.add acc3 (Nat.shiftLeft D (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul i n) j) db) (Nat.add (Nat.mul j p) k)) dc) (Nat.add (Nat.mul k m) i)) sh))) acc2) acc1)
        (packNat (2 ^ sh) N init) =
      packNat (2 ^ sh) N (fun idx =>
        let c := idx.val % dc; let ab := idx.val / dc; let b := ab % db; let a := ab / db
        init idx + (if a / n = c % m ∧ a / n < M' ∧ a % n = b / p ∧ b % p = c / m then D else 0)) := by
    intro M' hM' init
    induction M' generalizing init with
    | zero =>
        simp only [List.range_zero, List.foldl_nil]
        apply packNat_congr; intro idx
        have hf : ¬ (idx.val / dc / db / n = idx.val % dc % m ∧ idx.val / dc / db / n < 0 ∧
            idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc % db % p = idx.val % dc / m) := by omega
        rw [ite_f' hf, Nat.add_zero]
    | succ M' ihm =>
        rw [foldl_range_step']
        have hM'lt : M' < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self M') hM'
        rw [ihm (Nat.le_of_lt hM'lt)]
        have hNstep : ∀ (N' : Nat) (hN' : N' ≤ n) (f2 : Fin N → Nat),
            (List.range N').foldl (fun acc2 j =>
              (List.range p).foldl (fun acc3 k =>
                Nat.add acc3 (Nat.shiftLeft D (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul M' n) j) db) (Nat.add (Nat.mul j p) k)) dc) (Nat.add (Nat.mul k m) M')) sh))) acc2)
              (packNat (2 ^ sh) N f2) =
            packNat (2 ^ sh) N (fun idx =>
              let c := idx.val % dc; let ab := idx.val / dc; let b := ab % db; let a := ab / db
              f2 idx + (if a / n = M' ∧ c % m = M' ∧ a % n = b / p ∧ a % n < N' ∧ b % p = c / m then D else 0)) := by
          intro N' hN' f2
          induction N' generalizing f2 with
          | zero =>
              simp only [List.range_zero, List.foldl_nil]
              apply packNat_congr; intro idx
              have hf : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧
                  idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc / db % n < 0 ∧
                  idx.val / dc % db % p = idx.val % dc / m) := by omega
              rw [ite_f' hf, Nat.add_zero]
          | succ N' ihn =>
              rw [foldl_range_step']
              have hN'lt : N' < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self N') hN'
              rw [ihn (Nat.le_of_lt hN'lt)]
              have hPstep : ∀ (P' : Nat) (hP' : P' ≤ p) (f3 : Fin N → Nat),
                  (List.range P').foldl (fun acc3 k =>
                    Nat.add acc3 (Nat.shiftLeft D (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul M' n) N') db) (Nat.add (Nat.mul N' p) k)) dc) (Nat.add (Nat.mul k m) M')) sh)))
                    (packNat (2 ^ sh) N f3) =
                  packNat (2 ^ sh) N (fun idx =>
                    let c := idx.val % dc; let ab := idx.val / dc; let b := ab % db; let a := ab / db
                    f3 idx + (if a / n = M' ∧ c % m = M' ∧ a % n = N' ∧ b / p = N' ∧ b % p = c / m ∧ b % p < P' then D else 0)) := by
                intro P' hP' f3
                induction P' generalizing f3 with
                | zero =>
                    simp only [List.range_zero, List.foldl_nil]
                    apply packNat_congr; intro idx
                    have hf : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧
                        idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧
                        idx.val / dc % db % p = idx.val % dc / m ∧ idx.val / dc % db % p < 0) := by omega
                    rw [ite_f' hf, Nat.add_zero]
                | succ P' ihp =>
                    rw [foldl_range_step']
                    have hP'lt : P' < p := Nat.lt_of_lt_of_le (Nat.lt_succ_self P') hP'
                    rw [ihp (Nat.le_of_lt hP'lt), shiftLeft_mul_eq]
                    simp only [nat_add_eq, nat_mul_eq]
                    let kIdx : Fin N := ⟨((M' * n + N') * db + (N' * p + P')) * dc + (P' * m + M'),
                                         diag_idx_lt hM'lt hN'lt hP'lt⟩
                    rw [← packNat_delta kIdx D, ← packNat_add]
                    apply packNat_congr; intro idx
                    have hb_lt : N' * p + P' < db := by
                      have hle : (N' + 1) * p ≤ n * p := Nat.mul_le_mul_right p hN'lt
                      rw [Nat.add_mul, Nat.one_mul] at hle; omega
                    have hc_lt : P' * m + M' < dc := by
                      have hle : (P' + 1) * m ≤ p * m := Nat.mul_le_mul_right m hP'lt
                      rw [Nat.add_mul, Nat.one_mul] at hle; omega
                    have hidx_iff : idx = kIdx ↔
                        (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧
                         idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧
                         idx.val / dc % db % p = P' ∧ idx.val % dc / m = P') := by
                      constructor
                      · intro h; subst h
                        have hc1 : kIdx.val % dc = P' * m + M' := by
                          dsimp only [kIdx]
                          rw [Nat.mul_comm _ dc, Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt]
                        have hab1 : kIdx.val / dc = (M' * n + N') * db + (N' * p + P') := by
                          dsimp only [kIdx]
                          rw [Nat.mul_comm _ dc, Nat.mul_add_div hdc, Nat.div_eq_of_lt hc_lt, Nat.add_zero]
                        have hb1 : (kIdx.val / dc) % db = N' * p + P' := by
                          rw [hab1, Nat.mul_comm _ db, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
                        have ha1 : (kIdx.val / dc) / db = M' * n + N' := by
                          rw [hab1, Nat.mul_comm _ db, Nat.mul_add_div hdb, Nat.div_eq_of_lt hb_lt, Nat.add_zero]
                        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                        · rw [ha1, Nat.mul_comm M' n, Nat.mul_add_div hn, Nat.div_eq_of_lt hN'lt, Nat.add_zero]
                        · rw [hc1, Nat.mul_comm P' m, Nat.mul_add_mod, Nat.mod_eq_of_lt hM'lt]
                        · rw [ha1, Nat.mul_comm M' n, Nat.mul_add_mod, Nat.mod_eq_of_lt hN'lt]
                        · rw [hb1, Nat.mul_comm N' p, Nat.mul_add_div hp, Nat.div_eq_of_lt hP'lt, Nat.add_zero]
                        · rw [hb1, Nat.mul_comm N' p, Nat.mul_add_mod, Nat.mod_eq_of_lt hP'lt]
                        · rw [hc1, Nat.mul_comm P' m, Nat.mul_add_div hm, Nat.div_eq_of_lt hM'lt, Nat.add_zero]
                      · rintro ⟨e1, e2, e3, e4, e5, e6⟩
                        apply Fin.ext
                        have ha_eq : idx.val / dc / db = M' * n + N' := by
                          rw [← e1, ← e3, Nat.mul_comm _ n, Nat.div_add_mod]
                        have hb_eq : idx.val / dc % db = N' * p + P' := by
                          rw [← e4, ← e5, Nat.mul_comm _ p, Nat.div_add_mod]
                        have hc_eq : idx.val % dc = P' * m + M' := by
                          rw [← e6, ← e2, Nat.mul_comm _ m, Nat.div_add_mod]
                        have hab_eq : idx.val / dc = (M' * n + N') * db + (N' * p + P') := by
                          rw [← ha_eq, ← hb_eq, Nat.mul_comm _ db, Nat.div_add_mod]
                        dsimp only [kIdx]
                        rw [← hab_eq, ← hc_eq, Nat.mul_comm _ dc, Nat.div_add_mod]
                    by_cases hbase : idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧
                        idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧
                        idx.val / dc % db % p = idx.val % dc / m
                    · by_cases hlt : idx.val / dc % db % p < P'
                      · have hne : idx ≠ kIdx := fun h => by have := (hidx_iff.mp h).2.2.2.2.1; omega
                        have hc1 : idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧ idx.val / dc % db % p = idx.val % dc / m ∧ idx.val / dc % db % p < P' := ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2, hlt⟩
                        have hc2 : idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧ idx.val / dc % db % p = idx.val % dc / m ∧ idx.val / dc % db % p < P' + 1 := ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2, by omega⟩
                        rw [ite_f' hne, ite_t' hc1, ite_t' hc2, Nat.add_zero]
                      · by_cases heq : idx.val / dc % db % p = P'
                        · have hik : idx = kIdx := hidx_iff.mpr ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, heq, hbase.2.2.2.2.symm.trans heq⟩
                          have hc1 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧ idx.val / dc % db % p = idx.val % dc / m ∧ idx.val / dc % db % p < P') := fun x => hlt x.2.2.2.2.2
                          have hc2 : idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧ idx.val / dc % db % p = idx.val % dc / m ∧ idx.val / dc % db % p < P' + 1 := ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2, by omega⟩
                          rw [ite_t' hik, ite_f' hc1, ite_t' hc2, Nat.add_zero]
                        · have hne : idx ≠ kIdx := fun h => heq (hidx_iff.mp h).2.2.2.2.1
                          have hc1 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧ idx.val / dc % db % p = idx.val % dc / m ∧ idx.val / dc % db % p < P') := fun x => hlt x.2.2.2.2.2
                          have hc2 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧ idx.val / dc % db % p = idx.val % dc / m ∧ idx.val / dc % db % p < P' + 1) := fun x => by have := x.2.2.2.2.2; omega
                          rw [ite_f' hne, ite_f' hc1, ite_f' hc2, Nat.add_zero]
                    · have hne : idx ≠ kIdx := fun h => by
                        have hx := hidx_iff.mp h
                        exact hbase ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1.trans hx.2.2.2.2.2.symm⟩
                      have hc1 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧ idx.val / dc % db % p = idx.val % dc / m ∧ idx.val / dc % db % p < P') := fun x => hbase ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1⟩
                      have hc2 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧ idx.val / dc % db % p = idx.val % dc / m ∧ idx.val / dc % db % p < P' + 1) := fun x => hbase ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1⟩
                      rw [ite_f' hne, ite_f' hc1, ite_f' hc2, Nat.add_zero]
              rw [hPstep p (Nat.le_refl p)]
              apply packNat_congr; intro idx
              dsimp only
              have hplt : idx.val / dc % db % p < p := Nat.mod_lt _ hp
              by_cases hbase : idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧
                  idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc % db % p = idx.val % dc / m
              · by_cases hlt : idx.val / dc / db % n < N'
                · have hc1 : idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc / db % n < N' ∧ idx.val / dc % db % p = idx.val % dc / m := ⟨hbase.1, hbase.2.1, hbase.2.2.1, hlt, hbase.2.2.2⟩
                  have hc2 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧ idx.val / dc % db % p = idx.val % dc / m ∧ idx.val / dc % db % p < p) := fun x => by have := x.2.2.1; omega
                  have hc3 : idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc / db % n < N' + 1 ∧ idx.val / dc % db % p = idx.val % dc / m := ⟨hbase.1, hbase.2.1, hbase.2.2.1, by omega, hbase.2.2.2⟩
                  rw [ite_t' hc1, ite_f' hc2, ite_t' hc3, Nat.add_zero]
                · by_cases heq : idx.val / dc / db % n = N'
                  · have hc1 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc / db % n < N' ∧ idx.val / dc % db % p = idx.val % dc / m) := fun x => hlt x.2.2.2.1
                    have hc2 : idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧ idx.val / dc % db % p = idx.val % dc / m ∧ idx.val / dc % db % p < p := ⟨hbase.1, hbase.2.1, heq, hbase.2.2.1.symm.trans heq, hbase.2.2.2, hplt⟩
                    have hc3 : idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc / db % n < N' + 1 ∧ idx.val / dc % db % p = idx.val % dc / m := ⟨hbase.1, hbase.2.1, hbase.2.2.1, by omega, hbase.2.2.2⟩
                    rw [ite_f' hc1, ite_t' hc2, ite_t' hc3, Nat.add_zero]
                  · have hc1 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc / db % n < N' ∧ idx.val / dc % db % p = idx.val % dc / m) := fun x => hlt x.2.2.2.1
                    have hc2 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧ idx.val / dc % db % p = idx.val % dc / m ∧ idx.val / dc % db % p < p) := fun x => heq x.2.2.1
                    have hc3 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc / db % n < N' + 1 ∧ idx.val / dc % db % p = idx.val % dc / m) := fun x => by have := x.2.2.2.1; omega
                    rw [ite_f' hc1, ite_f' hc2, ite_f' hc3, Nat.add_zero]
              · have hc1 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc / db % n < N' ∧ idx.val / dc % db % p = idx.val % dc / m) := fun x => hbase ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.2⟩
                have hc2 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = N' ∧ idx.val / dc % db / p = N' ∧ idx.val / dc % db % p = idx.val % dc / m ∧ idx.val / dc % db % p < p) := fun x => hbase ⟨x.1, x.2.1, x.2.2.1.trans x.2.2.2.1.symm, x.2.2.2.2.1⟩
                have hc3 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc / db % n < N' + 1 ∧ idx.val / dc % db % p = idx.val % dc / m) := fun x => hbase ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.2⟩
                rw [ite_f' hc1, ite_f' hc2, ite_f' hc3, Nat.add_zero]
        rw [hNstep n (Nat.le_refl n)]
        apply packNat_congr; intro idx
        dsimp only
        have hnlt : idx.val / dc / db % n < n := Nat.mod_lt _ hn
        by_cases hbase : idx.val / dc / db / n = idx.val % dc % m ∧
            idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc % db % p = idx.val % dc / m
        · by_cases hlt : idx.val / dc / db / n < M'
          · have hc1 : idx.val / dc / db / n = idx.val % dc % m ∧ idx.val / dc / db / n < M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc % db % p = idx.val % dc / m := ⟨hbase.1, hlt, hbase.2.1, hbase.2.2⟩
            have hc2 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc / db % n < n ∧ idx.val / dc % db % p = idx.val % dc / m) := fun x => by have := x.1; omega
            have hc3 : idx.val / dc / db / n = idx.val % dc % m ∧ idx.val / dc / db / n < M' + 1 ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc % db % p = idx.val % dc / m := ⟨hbase.1, by omega, hbase.2.1, hbase.2.2⟩
            rw [ite_t' hc1, ite_f' hc2, ite_t' hc3, Nat.add_zero]
          · by_cases heq : idx.val / dc / db / n = M'
            · have hc1 : ¬ (idx.val / dc / db / n = idx.val % dc % m ∧ idx.val / dc / db / n < M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc % db % p = idx.val % dc / m) := fun x => hlt x.2.1
              have hc2 : idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc / db % n < n ∧ idx.val / dc % db % p = idx.val % dc / m := ⟨heq, hbase.1.symm.trans heq, hbase.2.1, hnlt, hbase.2.2⟩
              have hc3 : idx.val / dc / db / n = idx.val % dc % m ∧ idx.val / dc / db / n < M' + 1 ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc % db % p = idx.val % dc / m := ⟨hbase.1, by omega, hbase.2.1, hbase.2.2⟩
              rw [ite_f' hc1, ite_t' hc2, ite_t' hc3, Nat.add_zero]
            · have hc1 : ¬ (idx.val / dc / db / n = idx.val % dc % m ∧ idx.val / dc / db / n < M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc % db % p = idx.val % dc / m) := fun x => hlt x.2.1
              have hc2 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc / db % n < n ∧ idx.val / dc % db % p = idx.val % dc / m) := fun x => heq x.1
              have hc3 : ¬ (idx.val / dc / db / n = idx.val % dc % m ∧ idx.val / dc / db / n < M' + 1 ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc % db % p = idx.val % dc / m) := fun x => by have := x.2.1; omega
              rw [ite_f' hc1, ite_f' hc2, ite_f' hc3, Nat.add_zero]
        · have hc1 : ¬ (idx.val / dc / db / n = idx.val % dc % m ∧ idx.val / dc / db / n < M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc % db % p = idx.val % dc / m) := fun x => hbase ⟨x.1, x.2.2.1, x.2.2.2⟩
          have hc2 : ¬ (idx.val / dc / db / n = M' ∧ idx.val % dc % m = M' ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc / db % n < n ∧ idx.val / dc % db % p = idx.val % dc / m) := fun x => hbase ⟨x.1.trans x.2.1.symm, x.2.2.1, x.2.2.2.2⟩
          have hc3 : ¬ (idx.val / dc / db / n = idx.val % dc % m ∧ idx.val / dc / db / n < M' + 1 ∧ idx.val / dc / db % n = idx.val / dc % db / p ∧ idx.val / dc % db % p = idx.val % dc / m) := fun x => hbase ⟨x.1, x.2.2.1, x.2.2.2⟩
          rw [ite_f' hc1, ite_f' hc2, ite_f' hc3, Nat.add_zero]
  have hres := hfold_eq m (Nat.le_refl m) (fun _ => 0)
  rw [packNat_zero] at hres
  change (List.range m).foldl (fun acc1 i =>
    (List.range n).foldl (fun acc2 j =>
      (List.range p).foldl (fun acc3 k =>
        Nat.add acc3 (Nat.shiftLeft D (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul i n) j) db) (Nat.add (Nat.mul j p) k)) dc) (Nat.add (Nat.mul k m) i)) sh))) acc2) acc1) 0 = _
  rw [hres]
  apply packNat_congr; intro idx
  have ha_lt : idx.val / dc / db < m * n := div_lt_of_lt_mul_right (div_lt_of_lt_mul_right idx.isLt)
  have hi_lt : idx.val / dc / db / n < m := div_lt_of_lt_mul_right ha_lt
  simp only [diagInd, Nat.zero_add, hi_lt, true_and]
  rfl

theorem checkBrentGMP_sound {sh m n p R D : Nat}
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (uSp vSp wSp : Nat → List (Nat × Int))
    (hU : ∀ r < R, ∀ x ∈ uSp r, x.1 < m * n)
    (hV : ∀ r < R, ∀ y ∈ vSp r, y.1 < n * p)
    (hW : ∀ r < R, ∀ z ∈ wSp r, z.1 < p * m)
    (hChk : checkBrentGMP sh m n p R D uSp vSp wSp = true) :
    IsBrentDecompZ m n p R (D : Int)
      (fun r i j => evalSparse (uSp r.val) (i.val * n + j.val))
      (fun r j k => evalSparse (vSp r.val) (j.val * p + k.val))
      (fun r k i => evalSparse (wSp r.val) (k.val * m + i.val)) := by
  have hdb : 0 < n * p := Nat.mul_pos hn hp
  have hdc : 0 < p * m := Nat.mul_pos hp hm
  simp only [checkBrentGMP, Bool.and_eq_true] at hChk
  have hBndLt : 4 * (brentGMPAcc sh (m * n) (n * p) (p * m) uSp vSp wSp R).2.2 + D < 2 ^ sh := by
    have h1 := lt_of_blt_true hChk.1
    rw [nat_add_eq, nat_mul_eq, nat_shl_eq, Nat.one_mul] at h1; exact h1
  have hEqPack := Nat.eq_of_beq_eq_true hChk.2
  rw [nat_add_eq] at hEqPack
  obtain ⟨hP, hNeg, hB⟩ := brentGMPAcc_spec sh (m * n) (n * p) (p * m) R hdb hdc uSp vSp wSp hU hV hW
  rw [hP, hNeg, brentDiagGMP_eq_packNat sh m n p D hm hn hp, ← packNat_add] at hEqPack
  have hAll := packNat_eq_iff (Nat.pow_pos (by omega : 0 < 2))
    (fun idx => by
      have hb1 := (hB (idx.val / (p * m) / (n * p)) (idx.val / (p * m) % (n * p)) (idx.val % (p * m))).1
      omega)
    (fun idx => by
      have hb2 := (hB (idx.val / (p * m) / (n * p)) (idx.val / (p * m) % (n * p)) (idx.val % (p * m))).2
      have hdi : diagInd m n p D idx ≤ D := by simp only [diagInd]; split <;> omega
      omega)
    hEqPack
  intro i1 i2 j1 j2 k1 k2
  let a := i1.val * n + j1.val
  let b := j2.val * p + k1.val
  let c := k2.val * m + i2.val
  have ha : a < m * n := by
    have hle : (i1.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n i1.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle; have := j1.isLt; omega
  have hb : b < n * p := by
    have hle : (j2.val + 1) * p ≤ n * p := Nat.mul_le_mul_right p j2.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle; have := k1.isLt; omega
  have hc : c < p * m := by
    have hle : (k2.val + 1) * m ≤ p * m := Nat.mul_le_mul_right m k2.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle; have := i2.isLt; omega
  have hab : a * (n * p) + b < m * n * (n * p) := by
    have hle : (a + 1) * (n * p) ≤ m * n * (n * p) := Nat.mul_le_mul_right (n * p) ha
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have habc : (a * (n * p) + b) * (p * m) + c < m * n * (n * p) * (p * m) := by
    have hle : (a * (n * p) + b + 1) * (p * m) ≤ m * n * (n * p) * (p * m) := Nat.mul_le_mul_right (p * m) hab
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have hEq := hAll ⟨(a * (n * p) + b) * (p * m) + c, habc⟩
  have hc1 : ((a * (n * p) + b) * (p * m) + c) % (p * m) = c := by
    rw [Nat.mul_comm _ (p * m), Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have hab1 : ((a * (n * p) + b) * (p * m) + c) / (p * m) = a * (n * p) + b := by
    rw [Nat.mul_comm _ (p * m), Nat.mul_add_div hdc, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hb1 : (((a * (n * p) + b) * (p * m) + c) / (p * m)) % (n * p) = b := by
    rw [hab1, Nat.mul_comm a (n * p), Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have ha1 : (((a * (n * p) + b) * (p * m) + c) / (p * m)) / (n * p) = a := by
    rw [hab1, Nat.mul_comm a (n * p), Nat.mul_add_div hdb, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hai : a / n = i1.val := by dsimp only [a]; rw [Nat.mul_comm i1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j1.isLt, Nat.add_zero]
  have haj : a % n = j1.val := by dsimp only [a]; rw [Nat.mul_comm i1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j1.isLt]
  have hbj : b / p = j2.val := by dsimp only [b]; rw [Nat.mul_comm j2.val p, Nat.mul_add_div hp, Nat.div_eq_of_lt k1.isLt, Nat.add_zero]
  have hbk : b % p = k1.val := by dsimp only [b]; rw [Nat.mul_comm j2.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt k1.isLt]
  have hck : c / m = k2.val := by dsimp only [c]; rw [Nat.mul_comm k2.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt i2.isLt, Nat.add_zero]
  have hci : c % m = i2.val := by dsimp only [c]; rw [Nat.mul_comm k2.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt i2.isLt]
  simp only [diagInd, ha1, hb1, hc1, hai, haj, hbj, hbk, hck, hci] at hEq
  rw [← brCoeff_diff uSp vSp wSp a b c R]
  by_cases h : i1 = i2 ∧ j1 = j2 ∧ k1 = k2
  · have h' : i1.val = i2.val ∧ j1.val = j2.val ∧ k1.val = k2.val :=
      ⟨congrArg Fin.val h.1, congrArg Fin.val h.2.1, congrArg Fin.val h.2.2⟩
    rw [ite_t' h'] at hEq
    rw [ite_t' h]
    have hEqI : ((brCoeffPos uSp vSp wSp a b c R : Nat) : Int) = ((brCoeffNeg uSp vSp wSp a b c R + D : Nat) : Int) :=
      congrArg Nat.cast hEq
    simp only [Int.natCast_add] at hEqI
    omega
  · have h' : ¬ (i1.val = i2.val ∧ j1.val = j2.val ∧ k1.val = k2.val) :=
      fun x => h ⟨Fin.ext x.1, Fin.ext x.2.1, Fin.ext x.2.2⟩
    rw [ite_f' h', Nat.add_zero] at hEq
    rw [ite_f' h]
    have hEqI : ((brCoeffPos uSp vSp wSp a b c R : Nat) : Int) = ((brCoeffNeg uSp vSp wSp a b c R : Nat) : Int) :=
      congrArg Nat.cast hEq
    omega

/-! ## 7. O(n) Tail-Recursive Kept Bijection Checkers -/

def checkKeptLeftFast {R R' : Nat} (kept : Fin R' → Fin R) (idxOf : Fin R → Option (Fin R')) : Bool :=
  checkFinRange R' fun a => decide (idxOf (kept a) = some a)

theorem checkKeptLeftFast_sound {R R' : Nat} {kept : Fin R' → Fin R} {idxOf : Fin R → Option (Fin R')}
    (h : checkKeptLeftFast kept idxOf = true) :
    ∀ a : Fin R', idxOf (kept a) = some a :=
  fun a => of_decide_eq_true (checkFinRange_sound h a)

def checkKeptRightFast {R R' : Nat} (kept : Fin R' → Fin R) (idxOf : Fin R → Option (Fin R')) : Bool :=
  checkFinRange R fun r =>
    match idxOf r with
    | none => true
    | some a => decide (kept a = r)

theorem checkKeptRightFast_sound {R R' : Nat} {kept : Fin R' → Fin R} {idxOf : Fin R → Option (Fin R')}
    (h : checkKeptRightFast kept idxOf = true) :
    ∀ (r : Fin R) (a : Fin R'), idxOf r = some a → kept a = r := by
  intro r a hr
  have h1 := checkFinRange_sound h r
  rw [hr] at h1
  exact of_decide_eq_true h1

#print axioms checkFinRange_sound
#print axioms checkKRRowGMP_sound
#print axioms checkZeroRowGMP_sound
#print axioms checkBrentGMP_sound
#print axioms checkKeptLeftFast_sound
#print axioms checkKeptRightFast_sound

end MatMulUB
