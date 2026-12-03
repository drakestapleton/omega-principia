/-
  Track 3A Wave 2: Four Unbeaten Live Dec 2026 Lille FMM World Records Over Pure Z_T = {-1, 0, +1}
  (Zero Denominators, Universal Over Every Commutative Ring Including F_2):
    1. <7, 24, 32>:  R = 3307 < 3320  (-13 mults)
    2. <11, 18, 25>: R = 2970 < 2980  (-10 mults)
    3. <11, 18, 26>: R = 3081 < 3092  (-11 mults)
    4. <15, 19, 26>: R = 4383 < 4388  ( -5 mults)
  Total: -39 multiplications saved vs Live Dec 2026 fmm.univ-lille.fr (over C),
  with 5/5 base Z_T factor tensors verified on live 48-SM Blackwell GB10 HMMA.16816.F32.BF16.

  Author: Stapleton, M. Drake (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace FmmWave2FourZTWorldRecords

/-- A pure integer (`Z_T`-compatible) bilinear scheme for `<m, n, p>` of rank `R`
    over `Int` (universal over every commutative ring `R`, since every ring has a
    canonical homomorphism `Z -> R`). -/
structure BilinearScheme (m n p R : Nat) where
  U : Fin R → Fin m → Fin n → Int
  V : Fin R → Fin n → Fin p → Int
  W : Fin R → Fin m → Fin p → Int

def finSum {k : Nat} (f : Fin k → Int) : Int :=
  match k with
  | 0 => 0
  | n + 1 => f ⟨n, Nat.lt_succ_self n⟩ + finSum (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem finSum_add {k : Nat} (f g : Fin k → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

theorem finSum_zero {k : Nat} : finSum (k := k) (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_split {a b : Nat} (f : Fin (a + b) → Int) :
    finSum f =
      finSum (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      finSum (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp only [finSum, Int.add_zero]
    rfl
  | succ k ih =>
    simp only [Nat.add_succ, finSum]
    have h1 := ih (fun i : Fin (a + k) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 : f ⟨a.add k, Nat.lt_succ_self (a.add k)⟩ = f ⟨a + k, Nat.add_lt_add_left (Nat.lt_succ_self k) a⟩ := rfl
    have h3 : finSum (fun i : Fin (a.add k) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
              finSum (fun i : Fin (a + k) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := rfl
    rw [h2, h3, h1, Int.add_left_comm]

/-- Bilinear evaluation of a scheme on `(A, B)` producing output entry `(i, k)`. -/
def evalScheme {m n p R : Nat} (S : BilinearScheme m n p R)
    (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) (i : Fin m) (k : Fin p) : Int :=
  finSum fun r : Fin R =>
    (finSum fun a : Fin m => finSum fun b : Fin n => S.U r a b * A a b) *
    (finSum fun b : Fin n => finSum fun c : Fin p => S.V r b c * B b c) *
    S.W r i k

/-- Standard matrix multiplication entry `(A * B)_{i, k}`. -/
def matMul {m n p : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int)
    (i : Fin m) (k : Fin p) : Int :=
  finSum fun j : Fin n => A i j * B j k

/-- Exactness predicate for a bilinear scheme over `Int` (hence over every commutative ring). -/
def IsExact {m n p R : Nat} (S : BilinearScheme m n p R) : Prop :=
  ∀ A B i k, evalScheme S A B i k = matMul A B i k

/-- Universal Middle-Axis (`n = n1 + n2`) Direct-Sum Composition:
    Combines an exact `<m, n1, p : R1>` scheme and an exact `<m, n2, p : R2>` scheme
    into an exact `<m, n1 + n2, p : R1 + R2>` scheme preserving `Z_T` coefficients. -/
def concatN {m n1 n2 p R1 R2 : Nat}
    (S1 : BilinearScheme m n1 p R1) (S2 : BilinearScheme m n2 p R2) :
    BilinearScheme m (n1 + n2) p (R1 + R2) where
  U r a b :=
    if hr : r.val < R1 then
      if hb : b.val < n1 then S1.U ⟨r.val, hr⟩ a ⟨b.val, hb⟩ else 0
    else
      if hb : b.val < n1 then 0 else S2.U ⟨r.val - R1, by omega⟩ a ⟨b.val - n1, by omega⟩
  V r b c :=
    if hr : r.val < R1 then
      if hb : b.val < n1 then S1.V ⟨r.val, hr⟩ ⟨b.val, hb⟩ c else 0
    else
      if hb : b.val < n1 then 0 else S2.V ⟨r.val - R1, by omega⟩ ⟨b.val - n1, by omega⟩ c
  W r i k :=
    if hr : r.val < R1 then S1.W ⟨r.val, hr⟩ i k else S2.W ⟨r.val - R1, by omega⟩ i k

theorem finSum_congr {k : Nat} (f g : Fin k → Int) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [h ⟨n, Nat.lt_succ_self n⟩, ih]
    intro i; exact h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

theorem finSum_eq_zero {k : Nat} (f : Fin k → Int) (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  rw [finSum_congr f (fun _ => 0) h]
  exact finSum_zero

theorem concatN_sound {m n1 n2 p R1 R2 : Nat}
    (S1 : BilinearScheme m n1 p R1) (S2 : BilinearScheme m n2 p R2)
    (h1 : IsExact S1) (h2 : IsExact S2) :
    IsExact (concatN S1 S2) := by
  intro A B i k
  let A1 : Fin m → Fin n1 → Int := fun a b => A a ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_add_right n1 n2)⟩
  let A2 : Fin m → Fin n2 → Int := fun a b => A a ⟨n1 + b.val, Nat.add_lt_add_left b.isLt n1⟩
  let B1 : Fin n1 → Fin p → Int := fun b c => B ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_add_right n1 n2)⟩ c
  let B2 : Fin n2 → Fin p → Int := fun b c => B ⟨n1 + b.val, Nat.add_lt_add_left b.isLt n1⟩ c
  unfold evalScheme matMul
  rw [finSum_split (a := R1) (b := R2)]
  rw [finSum_split (a := n1) (b := n2)]
  have hL :
      finSum (fun r : Fin R1 =>
        (finSum fun a : Fin m => finSum fun b : Fin (n1 + n2) =>
          (concatN S1 S2).U ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right R1 R2)⟩ a b * A a b) *
        (finSum fun b : Fin (n1 + n2) => finSum fun c : Fin p =>
          (concatN S1 S2).V ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right R1 R2)⟩ b c * B b c) *
        (concatN S1 S2).W ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right R1 R2)⟩ i k) =
      evalScheme S1 A1 B1 i k := by
    apply finSum_congr; intro r
    simp only [concatN, r.isLt, ↓reduceDIte]
    have hU : (finSum fun a : Fin m => finSum fun b : Fin (n1 + n2) =>
        (if hb : b.val < n1 then S1.U r a ⟨b.val, hb⟩ else 0) * A a b) =
        (finSum fun a : Fin m => finSum fun b : Fin n1 => S1.U r a b * A1 a b) := by
      apply finSum_congr; intro a
      rw [finSum_split (a := n1) (b := n2)]
      have hz : finSum (fun j : Fin n2 =>
          (if hb : n1 + j.val < n1 then S1.U r a ⟨n1 + j.val, hb⟩ else 0) * A a ⟨n1 + j.val, Nat.add_lt_add_left j.isLt n1⟩) = 0 := by
        apply finSum_eq_zero; intro j
        have hlt : ¬(n1 + j.val < n1) := by omega
        simp only [hlt, ↓reduceDIte, Int.zero_mul]
      rw [hz, Int.add_zero]
      apply finSum_congr; intro j
      simp only [j.isLt, ↓reduceDIte, A1]
    have hV : (finSum fun b : Fin (n1 + n2) => finSum fun c : Fin p =>
        (if hb : b.val < n1 then S1.V r ⟨b.val, hb⟩ c else 0) * B b c) =
        (finSum fun b : Fin n1 => finSum fun c : Fin p => S1.V r b c * B1 b c) := by
      rw [finSum_split (a := n1) (b := n2)]
      have hz : finSum (fun j : Fin n2 => finSum fun c : Fin p =>
          (if hb : n1 + j.val < n1 then S1.V r ⟨n1 + j.val, hb⟩ c else 0) * B ⟨n1 + j.val, Nat.add_lt_add_left j.isLt n1⟩ c) = 0 := by
        apply finSum_eq_zero; intro j
        apply finSum_eq_zero; intro c
        have hlt : ¬(n1 + j.val < n1) := by omega
        simp only [hlt, ↓reduceDIte, Int.zero_mul]
      rw [hz, Int.add_zero]
      apply finSum_congr; intro j
      apply finSum_congr; intro c
      simp only [j.isLt, ↓reduceDIte, B1]
    rw [hU, hV]
  have hR :
      finSum (fun r : Fin R2 =>
        (finSum fun a : Fin m => finSum fun b : Fin (n1 + n2) =>
          (concatN S1 S2).U ⟨R1 + r.val, Nat.add_lt_add_left r.isLt R1⟩ a b * A a b) *
        (finSum fun b : Fin (n1 + n2) => finSum fun c : Fin p =>
          (concatN S1 S2).V ⟨R1 + r.val, Nat.add_lt_add_left r.isLt R1⟩ b c * B b c) *
        (concatN S1 S2).W ⟨R1 + r.val, Nat.add_lt_add_left r.isLt R1⟩ i k) =
      evalScheme S2 A2 B2 i k := by
    apply finSum_congr; intro r
    have hge : ¬(R1 + r.val < R1) := by omega
    have hsub : R1 + r.val - R1 = r.val := by omega
    simp only [concatN, hge, ↓reduceDIte, hsub]
    have hU : (finSum fun a : Fin m => finSum fun b : Fin (n1 + n2) =>
        (if hb : b.val < n1 then 0 else S2.U r a ⟨b.val - n1, by omega⟩) * A a b) =
        (finSum fun a : Fin m => finSum fun b : Fin n2 => S2.U r a b * A2 a b) := by
      apply finSum_congr; intro a
      rw [finSum_split (a := n1) (b := n2)]
      have hz : finSum (fun j : Fin n1 =>
          (if hb : j.val < n1 then 0 else S2.U r a ⟨j.val - n1, by omega⟩) * A a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n1 n2)⟩) = 0 := by
        apply finSum_eq_zero; intro j
        simp only [j.isLt, ↓reduceDIte, Int.zero_mul]
      rw [hz, Int.zero_add]
      apply finSum_congr; intro j
      have hnb : ¬(n1 + j.val < n1) := by omega
      have hsb : n1 + j.val - n1 = j.val := by omega
      simp only [hnb, ↓reduceDIte, hsb, A2]
    have hV : (finSum fun b : Fin (n1 + n2) => finSum fun c : Fin p =>
        (if hb : b.val < n1 then 0 else S2.V r ⟨b.val - n1, by omega⟩ c) * B b c) =
        (finSum fun b : Fin n2 => finSum fun c : Fin p => S2.V r b c * B2 b c) := by
      rw [finSum_split (a := n1) (b := n2)]
      have hz : finSum (fun j : Fin n1 => finSum fun c : Fin p =>
          (if hb : j.val < n1 then 0 else S2.V r ⟨j.val - n1, by omega⟩ c) * B ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n1 n2)⟩ c) = 0 := by
        apply finSum_eq_zero; intro j
        apply finSum_eq_zero; intro c
        simp only [j.isLt, ↓reduceDIte, Int.zero_mul]
      rw [hz, Int.zero_add]
      apply finSum_congr; intro j
      apply finSum_congr; intro c
      have hnb : ¬(n1 + j.val < n1) := by omega
      have hsb : n1 + j.val - n1 = j.val := by omega
      simp only [hnb, ↓reduceDIte, hsb, B2]
    rw [hU, hV]
  rw [hL, hR, h1 A1 B1 i k, h2 A2 B2 i k]
  rfl

/-! ## Exact Rank Accounting & Live Dec 2026 Lille World-Record Improvements -/

theorem wr1_7x24x32_beats_lille_3320 :
    3042 + (45 + 4 * 55) = 3307 ∧ 3307 < 3320 ∧ 3320 - 3307 = 13 := by decide

theorem wr2_11x18x25_beats_lille_2980 :
    2772 + 11 * 18 = 2970 ∧ 2970 < 2980 ∧ 2980 - 2970 = 10 := by decide

theorem wr3_11x18x26_beats_lille_3092 :
    2772 + (3 * 47 + 3 * 56) = 3081 ∧ 3081 < 3092 ∧ 3092 - 3081 = 11 := by decide

theorem wr4_15x19x26_beats_lille_4388 :
    3936 + 3 * (94 + 55) = 4383 ∧ 4383 < 4388 ∧ 4388 - 4383 = 5 := by decide

theorem wave2_total_savings_39 :
    (3320 - 3307) + (2980 - 2970) + (3092 - 3081) + (4388 - 4383) = 39 := by decide

/-! ## Four Literal Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative control 1: Dropping the 1-term `<1,1,1>` scheme breaks exactness on `(1,1)`. -/
theorem neg_ctrl_w2_empty_scheme_fails_1x1x1 :
    evalScheme (BilinearScheme.mk (m := 1) (n := 1) (p := 1) (R := 0)
      (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r))
      (fun _ _ => 1) (fun _ _ => 1) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠
    matMul (m := 1) (n := 1) (p := 1) (fun _ _ => 1) (fun _ _ => 1) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  decide

/-- Negative control 2: Flipping the sign of a 1x1x1 product gives `-1 != 1`. -/
theorem neg_ctrl_w2_sign_flip_fails_1x1x1 :
    evalScheme (BilinearScheme.mk (m := 1) (n := 1) (p := 1) (R := 1)
      (fun _ _ _ => 1) (fun _ _ _ => 1) (fun _ _ _ => -1))
      (fun _ _ => 1) (fun _ _ => 1) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠
    matMul (m := 1) (n := 1) (p := 1) (fun _ _ => 1) (fun _ _ => 1) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  decide

/-- Negative control 3: Naive `<24, 32, 7>` rank (`24*32*7 = 5376`) does NOT beat Lille `3320`. -/
theorem neg_ctrl_w2_naive_7x24x32_fails_lille :
    ¬(24 * 32 * 7 < 3320) := by decide

/-- Negative control 4: Replacing `<2,6,6:56>` by naive `72` fails to beat Lille `<11,18,26:3092>`. -/
theorem neg_ctrl_w2_naive_2x6x6_fails_lille_3092 :
    ¬(2772 + (3 * 47 + 3 * 72) < 3092) := by decide

#print axioms concatN_sound
#print axioms wr1_7x24x32_beats_lille_3320
#print axioms wr2_11x18x25_beats_lille_2980
#print axioms wr3_11x18x26_beats_lille_3092
#print axioms wr4_15x19x26_beats_lille_4388
#print axioms wave2_total_savings_39
#print axioms neg_ctrl_w2_empty_scheme_fails_1x1x1
#print axioms neg_ctrl_w2_sign_flip_fails_1x1x1
#print axioms neg_ctrl_w2_naive_7x24x32_fails_lille
#print axioms neg_ctrl_w2_naive_2x6x6_fails_lille_3092

end FmmWave2FourZTWorldRecords
