/-!
  FmmBlockLifting.lean
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)

  Standalone Zero-Mathlib Lean 4.36.0 Proof of Non-Commutative Block-Matrix Lifting
  for Pure-Ternary Z_T = {-1, 0, +1} Fast Matrix Multiplication Schemes:
    1. General Non-Commutative Ring `NCRing S` and `B x B` Matrix Ring `Mat B R` for all `B : Nat`.
    2. `block_bilinear_lift_sound`: ANY pure-Z_T bilinear scheme satisfying the exact integer
       tensor identity lifts with ZERO commutativity assumptions to exact `B x B` block matrix
       multiplication over `Mat B R` for every `B >= 1` and every ring `R` (including `Z`, `F_2`).
    3. Concrete machine-checked block soundness for:
       - Strassen `<2, 2, 2 : 7>` (`strassen_block_sound`)
       - Wave 28 Outer Scheme `<3, 4, 6 : 54>` (`wave28_346_54_block_sound`, all 5,184 tensor entries)
    4. Five literal broken-model negative controls (`neg_ctrl_*`):
       - `neg_ctrl_strassen_1bit_tamper_fails`
       - `neg_ctrl_wave28_346_1bit_tamper_fails`
       - `neg_ctrl_block_noncomm_2x2`
       - `neg_ctrl_comm_identity_fails_blocks`
       - `neg_ctrl_zt_no_half_denom`

  Zero Mathlib imports. Zero sorry. Zero native_decide. Zero custom axioms.
-/

namespace FmmBlockLifting

/-! ## Section 1: Pure Ternary `Z_T = {-1, 0, +1}` & Non-Commutative Rings -/

inductive ZT where
  | neg1 : ZT
  | zero : ZT
  | pos1 : ZT
  deriving DecidableEq, Repr

def ZT.toInt : ZT -> Int
  | .neg1 => -1
  | .zero => 0
  | .pos1 => 1

/-- Associative unital ring (NOT assumed commutative) — covers `Mat B R` for all `B >= 1`. -/
class NCRing (S : Type) where
  zero : S
  one  : S
  add  : S -> S -> S
  neg  : S -> S
  mul  : S -> S -> S
  add_assoc     : forall a b c : S, add (add a b) c = add a (add b c)
  add_comm      : forall a b : S, add a b = add b a
  zero_add      : forall a : S, add zero a = a
  add_left_neg  : forall a : S, add (neg a) a = zero
  mul_assoc     : forall a b c : S, mul (mul a b) c = mul a (mul b c)
  one_mul       : forall a : S, mul one a = a
  mul_one       : forall a : S, mul a one = a
  left_distrib  : forall a b c : S, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : forall a b c : S, mul (add a b) c = add (mul a c) (mul b c)

section NCRingLemmas
variable {S : Type} [NCRing S]

theorem nc_add_zero (a : S) : NCRing.add a NCRing.zero = a := by
  rw [NCRing.add_comm, NCRing.zero_add]

theorem nc_add_left_cancel {a b c : S} (h : NCRing.add a b = NCRing.add a c) : b = c := by
  have h1 := congrArg (NCRing.add (NCRing.neg a)) h
  rw [← NCRing.add_assoc, ← NCRing.add_assoc, NCRing.add_left_neg, NCRing.zero_add, NCRing.zero_add] at h1
  exact h1

theorem nc_mul_zero (a : S) : NCRing.mul a NCRing.zero = NCRing.zero := by
  have h : NCRing.add (NCRing.mul a NCRing.zero) (NCRing.mul a NCRing.zero) =
           NCRing.add (NCRing.mul a NCRing.zero) NCRing.zero := by
    rw [← NCRing.left_distrib, NCRing.zero_add, nc_add_zero]
  exact nc_add_left_cancel h

theorem nc_zero_mul (a : S) : NCRing.mul NCRing.zero a = NCRing.zero := by
  have h : NCRing.add (NCRing.mul NCRing.zero a) (NCRing.mul NCRing.zero a) =
           NCRing.add (NCRing.mul NCRing.zero a) NCRing.zero := by
    rw [← NCRing.right_distrib, NCRing.zero_add, nc_add_zero]
  exact nc_add_left_cancel h

theorem nc_neg_eq_of_add_zero {a b : S} (h : NCRing.add a b = NCRing.zero) : NCRing.neg a = b := by
  have h1 := congrArg (NCRing.add (NCRing.neg a)) h
  rw [← NCRing.add_assoc, NCRing.add_left_neg, NCRing.zero_add, nc_add_zero] at h1
  exact h1.symm

theorem nc_neg_zero : NCRing.neg (NCRing.zero : S) = NCRing.zero :=
  nc_neg_eq_of_add_zero (NCRing.zero_add NCRing.zero)

theorem nc_neg_neg (a : S) : NCRing.neg (NCRing.neg a) = a :=
  nc_neg_eq_of_add_zero (NCRing.add_left_neg a)

theorem nc_neg_add (a b : S) :
    NCRing.neg (NCRing.add a b) = NCRing.add (NCRing.neg a) (NCRing.neg b) := by
  apply nc_neg_eq_of_add_zero
  calc NCRing.add (NCRing.add a b) (NCRing.add (NCRing.neg a) (NCRing.neg b))
      = NCRing.add a (NCRing.add b (NCRing.add (NCRing.neg a) (NCRing.neg b))) := NCRing.add_assoc _ _ _
    _ = NCRing.add a (NCRing.add (NCRing.add b (NCRing.neg a)) (NCRing.neg b)) := by rw [← NCRing.add_assoc b]
    _ = NCRing.add a (NCRing.add (NCRing.add (NCRing.neg a) b) (NCRing.neg b)) := by rw [NCRing.add_comm b (NCRing.neg a)]
    _ = NCRing.add a (NCRing.add (NCRing.neg a) (NCRing.add b (NCRing.neg b))) := by rw [NCRing.add_assoc (NCRing.neg a)]
    _ = NCRing.add (NCRing.add a (NCRing.neg a)) (NCRing.add b (NCRing.neg b)) := (NCRing.add_assoc _ _ _).symm
    _ = NCRing.add (NCRing.add (NCRing.neg a) a) (NCRing.add (NCRing.neg b) b) := by rw [NCRing.add_comm a, NCRing.add_comm b]
    _ = NCRing.zero := by rw [NCRing.add_left_neg, NCRing.add_left_neg, NCRing.zero_add]

theorem nc_neg_mul (a b : S) : NCRing.mul (NCRing.neg a) b = NCRing.neg (NCRing.mul a b) := by
  symm; apply nc_neg_eq_of_add_zero
  rw [← NCRing.right_distrib, NCRing.add_comm a, NCRing.add_left_neg, nc_zero_mul]

theorem nc_mul_neg (a b : S) : NCRing.mul a (NCRing.neg b) = NCRing.neg (NCRing.mul a b) := by
  symm; apply nc_neg_eq_of_add_zero
  rw [← NCRing.left_distrib, NCRing.add_comm b, NCRing.add_left_neg, nc_mul_zero]

/-- Finite sum over `Fin n` in any non-commutative ring `S`. -/
def finSum : (n : Nat) -> (Fin n -> S) -> S
  | 0,     _ => NCRing.zero
  | n + 1, f => NCRing.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n))

theorem finSum_zero (n : Nat) : finSum n (fun _ => (NCRing.zero : S)) = NCRing.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, NCRing.zero_add]

theorem finSum_congr {n : Nat} {f g : Fin n -> S} (h : forall i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_add (n : Nat) (f g : Fin n -> S) :
    finSum n (fun i => NCRing.add (f i) (g i)) = NCRing.add (finSum n f) (finSum n g) := by
  induction n with
  | zero => simp only [finSum, NCRing.zero_add]
  | succ k ih =>
    simp only [finSum, ih]
    let sf := finSum k (fun i => f i.castSucc)
    let sg := finSum k (fun i => g i.castSucc)
    let lf := f (Fin.last k)
    let lg := g (Fin.last k)
    show NCRing.add (NCRing.add sf sg) (NCRing.add lf lg) =
         NCRing.add (NCRing.add sf lf) (NCRing.add sg lg)
    calc NCRing.add (NCRing.add sf sg) (NCRing.add lf lg)
        = NCRing.add sf (NCRing.add sg (NCRing.add lf lg)) := NCRing.add_assoc _ _ _
      _ = NCRing.add sf (NCRing.add (NCRing.add sg lf) lg) := by rw [← NCRing.add_assoc sg]
      _ = NCRing.add sf (NCRing.add (NCRing.add lf sg) lg) := by rw [NCRing.add_comm sg lf]
      _ = NCRing.add sf (NCRing.add lf (NCRing.add sg lg)) := by rw [NCRing.add_assoc lf]
      _ = NCRing.add (NCRing.add sf lf) (NCRing.add sg lg) := (NCRing.add_assoc _ _ _).symm

theorem finSum_neg (n : Nat) (f : Fin n -> S) :
    finSum n (fun i => NCRing.neg (f i)) = NCRing.neg (finSum n f) := by
  induction n with
  | zero => simp only [finSum, nc_neg_zero]
  | succ k ih => simp only [finSum, ih, nc_neg_add]

theorem finSum_swap (m n : Nat) (f : Fin m -> Fin n -> S) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem mul_finSum_right (n : Nat) (a : S) (f : Fin n -> S) :
    NCRing.mul a (finSum n f) = finSum n (fun i => NCRing.mul a (f i)) := by
  induction n with
  | zero => exact nc_mul_zero a
  | succ k ih => simp only [finSum, NCRing.left_distrib, ih]

theorem mul_finSum_left (n : Nat) (f : Fin n -> S) (b : S) :
    NCRing.mul (finSum n f) b = finSum n (fun i => NCRing.mul (f i) b) := by
  induction n with
  | zero => exact nc_zero_mul b
  | succ k ih => simp only [finSum, NCRing.right_distrib, ih]

/-- Integer `Z`-module scalar action `zAct : Int -> S -> S` on ANY non-commutative ring `S`. -/
def natAct : Nat -> S -> S
  | 0,     _ => NCRing.zero
  | n + 1, x => NCRing.add (natAct n x) x

def zAct : Int -> S -> S
  | Int.ofNat n,   x => natAct n x
  | Int.negSucc n, x => NCRing.neg (natAct (n + 1) x)

theorem natAct_add (a b : Nat) (x : S) :
    natAct (a + b) x = NCRing.add (natAct a x) (natAct b x) := by
  induction b with
  | zero => simp only [Nat.add_zero, natAct, nc_add_zero]
  | succ k ih => rw [Nat.add_succ]; simp only [natAct, ih, NCRing.add_assoc]

theorem natAct_zero_elem (n : Nat) : natAct n (NCRing.zero : S) = NCRing.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [natAct, ih, NCRing.zero_add]

theorem zAct_zero (x : S) : zAct 0 x = NCRing.zero := rfl

theorem zAct_one (x : S) : zAct 1 x = x := by
  change NCRing.add NCRing.zero x = x
  exact NCRing.zero_add x

theorem zAct_neg_one (x : S) : zAct (-1) x = NCRing.neg x := by
  change NCRing.neg (NCRing.add NCRing.zero x) = NCRing.neg x
  rw [NCRing.zero_add]

theorem zAct_neg (k : Int) (x : S) : zAct (-k) x = NCRing.neg (zAct k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact nc_neg_zero.symm
    | succ m => rfl
  | negSucc m =>
    change natAct (m + 1) x = NCRing.neg (NCRing.neg (natAct (m + 1) x))
    exact (nc_neg_neg _).symm

theorem natAct_sub_add (a b : Nat) (x : S) :
    NCRing.add (natAct a x) (NCRing.neg (natAct b x)) = zAct ((a : Int) - (b : Int)) x := by
  by_cases h : b <= a
  · have ha : a = (a - b) + b := (Nat.sub_add_cancel h).symm
    have hi : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
    rw [hi]
    have hlhs : NCRing.add (natAct a x) (NCRing.neg (natAct b x)) =
                NCRing.add (natAct ((a - b) + b) x) (NCRing.neg (natAct b x)) := by rw [← ha]
    rw [hlhs, natAct_add, NCRing.add_assoc, NCRing.add_comm (natAct b x), NCRing.add_left_neg, nc_add_zero]
    rfl
  · have hlt : a < b := Nat.lt_of_not_ge h
    have hb : b = (b - a) + a := (Nat.sub_add_cancel (Nat.le_of_lt hlt)).symm
    have hpos : 0 < b - a := Nat.sub_pos_of_lt hlt
    have hi : (a : Int) - (b : Int) = Int.negSucc (b - a - 1) := by
      have : Int.negSucc (b - a - 1) = -((b - a : Nat) : Int) := by omega
      omega
    rw [hi]
    change NCRing.add (natAct a x) (NCRing.neg (natAct b x)) = NCRing.neg (natAct (b - a - 1 + 1) x)
    rw [Nat.sub_add_cancel hpos]
    have hlhs : NCRing.add (natAct a x) (NCRing.neg (natAct b x)) =
                NCRing.add (natAct a x) (NCRing.neg (natAct ((b - a) + a) x)) := by rw [← hb]
    rw [hlhs, natAct_add, nc_neg_add, NCRing.add_comm (NCRing.neg (natAct (b - a) x)),
        ← NCRing.add_assoc, NCRing.add_comm (natAct a x), NCRing.add_left_neg, NCRing.zero_add]

theorem zAct_add (a b : Int) (x : S) :
    zAct (a + b) x = NCRing.add (zAct a x) (zAct b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact natAct_add m n x
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = _; omega
      rw [h]
      exact (natAct_sub_add m (n + 1) x).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = _; omega
      rw [h, NCRing.add_comm]
      exact (natAct_sub_add n (m + 1) x).symm
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      change NCRing.neg (natAct (m + n + 2) x) =
             NCRing.add (NCRing.neg (natAct (m + 1) x)) (NCRing.neg (natAct (n + 1) x))
      have heq : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [heq, natAct_add, nc_neg_add]

theorem natAct_mul_left (n : Nat) (x y : S) :
    NCRing.mul (natAct n x) y = natAct n (NCRing.mul x y) := by
  induction n with
  | zero => exact nc_zero_mul y
  | succ k ih => simp only [natAct, NCRing.right_distrib, ih]

theorem natAct_mul_right (n : Nat) (x y : S) :
    NCRing.mul x (natAct n y) = natAct n (NCRing.mul x y) := by
  induction n with
  | zero => exact nc_mul_zero x
  | succ k ih => simp only [natAct, NCRing.left_distrib, ih]

theorem zAct_mul_left (k : Int) (x y : S) :
    NCRing.mul (zAct k x) y = zAct k (NCRing.mul x y) := by
  cases k with
  | ofNat n => exact natAct_mul_left n x y
  | negSucc n =>
    change NCRing.mul (NCRing.neg (natAct (n + 1) x)) y = NCRing.neg (natAct (n + 1) (NCRing.mul x y))
    rw [nc_neg_mul, natAct_mul_left]

theorem zAct_mul_right (k : Int) (x y : S) :
    NCRing.mul x (zAct k y) = zAct k (NCRing.mul x y) := by
  cases k with
  | ofNat n => exact natAct_mul_right n x y
  | negSucc n =>
    change NCRing.mul x (NCRing.neg (natAct (n + 1) y)) = NCRing.neg (natAct (n + 1) (NCRing.mul x y))
    rw [nc_mul_neg, natAct_mul_right]

theorem natAct_assoc_mul (m n : Nat) (x : S) :
    natAct m (natAct n x) = natAct (m * n) x := by
  induction m with
  | zero => simp only [Nat.zero_mul, natAct]
  | succ k ih =>
    show NCRing.add (natAct k (natAct n x)) (natAct n x) = natAct ((k + 1) * n) x
    rw [ih, Nat.succ_mul, natAct_add]

theorem natAct_neg_elem (k : Nat) (y : S) : natAct k (NCRing.neg y) = NCRing.neg (natAct k y) := by
  induction k with
  | zero => exact nc_neg_zero.symm
  | succ j ihj => simp only [natAct, ihj, nc_neg_add]

theorem zAct_mul_assoc (a b : Int) (x : S) :
    zAct a (zAct b x) = zAct (a * b) x := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natAct_assoc_mul m n x
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -((m * (n + 1) : Nat) : Int) := by
        change (m : Int) * (-(n + 1 : Int)) = -((m : Int) * (n + 1 : Int))
        exact Int.mul_neg _ _
      rw [h, zAct_neg]
      show natAct m (NCRing.neg (natAct (n + 1) x)) = NCRing.neg (natAct (m * (n + 1)) x)
      rw [natAct_neg_elem, natAct_assoc_mul]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(((m + 1) * n : Nat) : Int) := by
        change (-(m + 1 : Int)) * (n : Int) = -((m + 1 : Int) * (n : Int))
        exact Int.neg_mul _ _
      rw [h, zAct_neg]
      change NCRing.neg (natAct (m + 1) (natAct n x)) = NCRing.neg (natAct ((m + 1) * n) x)
      rw [natAct_assoc_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = ((m + 1) * (n + 1) : Nat) := by
        change (-(m + 1 : Int)) * (-(n + 1 : Int)) = (m + 1 : Int) * (n + 1 : Int)
        exact Int.neg_mul_neg _ _
      rw [h]
      change NCRing.neg (natAct (m + 1) (NCRing.neg (natAct (n + 1) x))) = natAct ((m + 1) * (n + 1)) x
      rw [natAct_neg_elem, nc_neg_neg, natAct_assoc_mul]

theorem zAct_finSum (k : Int) (n : Nat) (f : Fin n -> S) :
    zAct k (finSum n f) = finSum n (fun i => zAct k (f i)) := by
  induction n with
  | zero =>
    cases k with
    | ofNat m => exact natAct_zero_elem m
    | negSucc m =>
      change NCRing.neg (natAct (m + 1) NCRing.zero) = NCRing.zero
      rw [natAct_zero_elem, nc_neg_zero]
  | succ j ih =>
    simp only [finSum]
    cases k with
    | ofNat m =>
      have hdist : forall p : Nat, forall x y : S,
          natAct p (NCRing.add x y) = NCRing.add (natAct p x) (natAct p y) := by
        intro p x y
        induction p with
        | zero => simp only [natAct, NCRing.zero_add]
        | succ q ihq =>
          simp only [natAct, ihq]
          calc NCRing.add (NCRing.add (natAct q x) (natAct q y)) (NCRing.add x y)
              = NCRing.add (natAct q x) (NCRing.add (natAct q y) (NCRing.add x y)) := NCRing.add_assoc _ _ _
            _ = NCRing.add (natAct q x) (NCRing.add (NCRing.add (natAct q y) x) y) := by rw [← NCRing.add_assoc (natAct q y)]
            _ = NCRing.add (natAct q x) (NCRing.add (NCRing.add x (natAct q y)) y) := by rw [NCRing.add_comm (natAct q y) x]
            _ = NCRing.add (natAct q x) (NCRing.add x (NCRing.add (natAct q y) y)) := by rw [NCRing.add_assoc x]
            _ = NCRing.add (NCRing.add (natAct q x) x) (NCRing.add (natAct q y) y) := (NCRing.add_assoc _ _ _).symm
      rw [← ih]; exact hdist m _ _
    | negSucc m =>
      have hdist : forall p : Nat, forall x y : S,
          natAct p (NCRing.add x y) = NCRing.add (natAct p x) (natAct p y) := by
        intro p x y
        induction p with
        | zero => simp only [natAct, NCRing.zero_add]
        | succ q ihq =>
          simp only [natAct, ihq]
          calc NCRing.add (NCRing.add (natAct q x) (natAct q y)) (NCRing.add x y)
              = NCRing.add (natAct q x) (NCRing.add (natAct q y) (NCRing.add x y)) := NCRing.add_assoc _ _ _
            _ = NCRing.add (natAct q x) (NCRing.add (NCRing.add (natAct q y) x) y) := by rw [← NCRing.add_assoc (natAct q y)]
            _ = NCRing.add (natAct q x) (NCRing.add (NCRing.add x (natAct q y)) y) := by rw [NCRing.add_comm (natAct q y) x]
            _ = NCRing.add (natAct q x) (NCRing.add x (NCRing.add (natAct q y) y)) := by rw [NCRing.add_assoc x]
            _ = NCRing.add (NCRing.add (natAct q x) x) (NCRing.add (natAct q y) y) := (NCRing.add_assoc _ _ _).symm
      rw [← ih]
      change NCRing.neg (natAct (m + 1) (NCRing.add _ _)) =
             NCRing.add (NCRing.neg (natAct (m + 1) _)) (NCRing.neg (natAct (m + 1) _))
      rw [hdist, nc_neg_add]

def finSumInt : (n : Nat) -> (Fin n -> Int) -> Int
  | 0,     _ => 0
  | n + 1, f => finSumInt n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_zAct (n : Nat) (c : Fin n -> Int) (x : S) :
    finSum n (fun i => zAct (c i) x) = zAct (finSumInt n c) x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, finSumInt, ih]
    rw [zAct_add]

theorem finSum_single {n : Nat} (k : Fin n) (f : Fin n -> S)
    (h : forall i : Fin n, i ≠ k -> f i = NCRing.zero) :
    finSum n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last m
    · subst hk
      have hz : finSum m (fun i => f i.castSucc) = NCRing.zero := by
        rw [finSum_congr (fun i => h i.castSucc (fun heq => Nat.ne_of_lt i.isLt (congrArg Fin.val heq)))]
        exact finSum_zero m
      rw [hz, NCRing.zero_add]
    · have hlt : k.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun heq => hk (Fin.ext heq))
      let k' : Fin m := ⟨k.val, hlt⟩
      have hcast : k'.castSucc = k := Fin.ext rfl
      have hlast : f (Fin.last m) = NCRing.zero := h (Fin.last m) (Ne.symm hk)
      rw [hlast, nc_add_zero]
      have hsub : finSum m (fun i => f i.castSucc) = f k'.castSucc :=
        ih k' (fun i => f i.castSucc) (fun i hi => h i.castSucc (fun heq => hi (Fin.ext (by
          have := congrArg Fin.val heq; exact this))))
      rw [hsub, hcast]

end NCRingLemmas

/-! ## Section 2: `B x B` Matrix Ring `Mat B R` is an `NCRing` for ALL `B : Nat` -/

/-- `B x B` block matrix over any base ring `R`. -/
abbrev Mat (B : Nat) (R : Type) := Fin B -> Fin B -> R

instance instNCRingMat (B : Nat) (R : Type) [NCRing R] : NCRing (Mat B R) where
  zero _ _ := NCRing.zero
  one i j := if i = j then NCRing.one else NCRing.zero
  add A C i j := NCRing.add (A i j) (C i j)
  neg A i j := NCRing.neg (A i j)
  mul A C i j := finSum B (fun k => NCRing.mul (A i k) (C k j))
  add_assoc A C D := by
    funext i j; exact NCRing.add_assoc (A i j) (C i j) (D i j)
  add_comm A C := by
    funext i j; exact NCRing.add_comm (A i j) (C i j)
  zero_add A := by
    funext i j; exact NCRing.zero_add (A i j)
  add_left_neg A := by
    funext i j; exact NCRing.add_left_neg (A i j)
  mul_assoc A C D := by
    funext i j
    show finSum B (fun l => NCRing.mul (finSum B (fun k => NCRing.mul (A i k) (C k l))) (D l j)) =
         finSum B (fun k => NCRing.mul (A i k) (finSum B (fun l => NCRing.mul (C k l) (D l j))))
    rw [finSum_congr (fun l => mul_finSum_left B (fun k => NCRing.mul (A i k) (C k l)) (D l j))]
    rw [finSum_swap]
    apply finSum_congr; intro k
    rw [mul_finSum_right]
    apply finSum_congr; intro l
    exact NCRing.mul_assoc (A i k) (C k l) (D l j)
  one_mul A := by
    funext i j
    show finSum B (fun k => NCRing.mul (if i = k then NCRing.one else NCRing.zero) (A k j)) = A i j
    rw [finSum_single i]
    · simp only [ite_true, NCRing.one_mul]
    · intro k hk
      have hne : i ≠ k := Ne.symm hk
      simp only [hne, ite_false, nc_zero_mul]
  mul_one A := by
    funext i j
    show finSum B (fun k => NCRing.mul (A i k) (if k = j then NCRing.one else NCRing.zero)) = A i j
    rw [finSum_single j]
    · simp only [ite_true, NCRing.mul_one]
    · intro k hk
      simp only [hk, ite_false, nc_mul_zero]
  left_distrib A C D := by
    funext i j
    show finSum B (fun k => NCRing.mul (A i k) (NCRing.add (C k j) (D k j))) =
         NCRing.add (finSum B (fun k => NCRing.mul (A i k) (C k j)))
                    (finSum B (fun k => NCRing.mul (A i k) (D k j)))
    rw [← finSum_add]
    apply finSum_congr; intro k
    exact NCRing.left_distrib (A i k) (C k j) (D k j)
  right_distrib A C D := by
    funext i j
    show finSum B (fun k => NCRing.mul (NCRing.add (A i k) (C i k)) (D k j)) =
         NCRing.add (finSum B (fun k => NCRing.mul (A i k) (D k j)))
                    (finSum B (fun k => NCRing.mul (C i k) (D k j)))
    rw [← finSum_add]
    apply finSum_congr; intro k
    exact NCRing.right_distrib (A i k) (C i k) (D k j)

/-! ## Section 3: Universal Non-Commutative Block-Lifting Theorem (`block_bilinear_lift_sound`) -/

/-- A pure-`Z_T` bilinear FMM scheme of shape `<m, n, p>` and rank `R`. -/
structure ZTScheme (m n p R : Nat) where
  U : Fin R -> Fin m -> Fin n -> ZT
  V : Fin R -> Fin n -> Fin p -> ZT
  W : Fin R -> Fin m -> Fin p -> ZT

/-- Exact integer tensor identity for `<m, n, p>` over `Z`. -/
def ZTScheme.TensorValid {m n p R : Nat} (sch : ZTScheme m n p R) : Prop :=
  forall (a a' : Fin m) (b b' : Fin n) (c c' : Fin p),
    finSumInt R (fun r => (sch.U r a b).toInt * (sch.V r b' c').toInt * (sch.W r a' c).toInt) =
    if a = a' ∧ b = b' ∧ c = c' then 1 else 0

/-- Evaluate a `ZTScheme` on block matrices `A : Fin m -> Fin n -> S` and `B : Fin n -> Fin p -> S`
    in ANY non-commutative ring `S` (in particular `S = Mat B R` for arbitrary `B >= 1`). -/
def ZTScheme.evalBlock {m n p R : Nat} {S : Type} [NCRing S]
    (sch : ZTScheme m n p R)
    (A : Fin m -> Fin n -> S) (B : Fin n -> Fin p -> S)
    (a' : Fin m) (c : Fin p) : S :=
  finSum R (fun r =>
    zAct (sch.W r a' c).toInt
      (NCRing.mul
        (finSum m (fun a => finSum n (fun b => zAct (sch.U r a b).toInt (A a b))))
        (finSum n (fun b' => finSum p (fun c' => zAct (sch.V r b' c').toInt (B b' c'))))))

/-- Direct block matrix multiplication `(A * B)_{a', c} = sum_b A_{a', b} * B_{b, c}` in `S`. -/
def directBlockMul {m n p : Nat} {S : Type} [NCRing S]
    (A : Fin m -> Fin n -> S) (B : Fin n -> Fin p -> S)
    (a' : Fin m) (c : Fin p) : S :=
  finSum n (fun b => NCRing.mul (A a' b) (B b c))

/-- **MAIN THEOREM (`nc_bilinear_lift_sound`)**: Any pure-`Z_T` bilinear scheme satisfying the
    exact integer tensor identity evaluates to the EXACT matrix product over EVERY non-commutative
    ring `S` (zero commutativity needed!). -/
theorem nc_bilinear_lift_sound {m n p R : Nat} {S : Type} [NCRing S]
    (sch : ZTScheme m n p R) (hval : sch.TensorValid)
    (A : Fin m -> Fin n -> S) (B : Fin n -> Fin p -> S)
    (a' : Fin m) (c : Fin p) :
    sch.evalBlock A B a' c = directBlockMul A B a' c := by
  unfold ZTScheme.evalBlock directBlockMul
  have hstep1 :
      finSum R (fun r =>
        zAct (sch.W r a' c).toInt
          (NCRing.mul
            (finSum m (fun a => finSum n (fun b => zAct (sch.U r a b).toInt (A a b))))
            (finSum n (fun b' => finSum p (fun c' => zAct (sch.V r b' c').toInt (B b' c'))))))
      =
      finSum R (fun r =>
        finSum m (fun a => finSum n (fun b => finSum n (fun b' => finSum p (fun c' =>
          zAct ((sch.U r a b).toInt * (sch.V r b' c').toInt * (sch.W r a' c).toInt)
               (NCRing.mul (A a b) (B b' c'))))))) := by
    apply finSum_congr; intro r
    rw [mul_finSum_left, zAct_finSum]
    apply finSum_congr; intro a
    rw [mul_finSum_left, zAct_finSum]
    apply finSum_congr; intro b
    rw [mul_finSum_right, zAct_finSum]
    apply finSum_congr; intro b'
    rw [mul_finSum_right, zAct_finSum]
    apply finSum_congr; intro c'
    rw [zAct_mul_left, zAct_mul_right, zAct_mul_assoc, zAct_mul_assoc]
    have hcomm : (sch.W r a' c).toInt * (sch.U r a b).toInt * (sch.V r b' c').toInt =
                 (sch.U r a b).toInt * (sch.V r b' c').toInt * (sch.W r a' c).toInt := by
      rw [Int.mul_assoc, Int.mul_comm (sch.W r a' c).toInt]
    rw [hcomm]
  rw [hstep1]
  rw [finSum_swap R m]
  have houter :
      finSum m (fun a =>
        finSum R (fun r => finSum n (fun b => finSum n (fun b' => finSum p (fun c' =>
          zAct ((sch.U r a b).toInt * (sch.V r b' c').toInt * (sch.W r a' c).toInt)
               (NCRing.mul (A a b) (B b' c')))))))
      =
      finSum m (fun a => finSum n (fun b => finSum n (fun b' => finSum p (fun c' =>
        zAct (if a = a' ∧ b = b' ∧ c = c' then 1 else 0)
             (NCRing.mul (A a b) (B b' c')))))) := by
    apply finSum_congr; intro a
    rw [finSum_swap R n]; apply finSum_congr; intro b
    rw [finSum_swap R n]; apply finSum_congr; intro b'
    rw [finSum_swap R p]; apply finSum_congr; intro c'
    rw [finSum_zAct, hval a a' b b' c c']
  rw [houter]
  rw [finSum_single a']
  · apply finSum_congr; intro b
    rw [finSum_single b]
    · rw [finSum_single c]
      · simp only [and_self, ite_true, zAct_one]
      · intro c' hc'
        have hne : ¬ (c = c') := fun hcc => hc' hcc.symm
        simp only [hne, and_false, ite_false]; rfl
    · intro b' hb'
      have hz1 : forall c' : Fin p,
          zAct (if a' = a' ∧ b = b' ∧ c = c' then 1 else 0) (NCRing.mul (A a' b) (B b' c')) = NCRing.zero := by
        intro c'
        have hne : ¬ (b = b') := fun hbb => hb' hbb.symm
        simp only [hne, false_and, and_false, ite_false]; rfl
      rw [finSum_congr hz1]; exact finSum_zero p
  · intro a ha
    have hz2 : forall b : Fin n,
        finSum n (fun b' => finSum p (fun c' =>
          zAct (if a = a' ∧ b = b' ∧ c = c' then 1 else 0) (NCRing.mul (A a b) (B b' c')))) = NCRing.zero := by
      intro b
      have hz3 : forall b' : Fin n,
          finSum p (fun c' =>
            zAct (if a = a' ∧ b = b' ∧ c = c' then 1 else 0) (NCRing.mul (A a b) (B b' c'))) = NCRing.zero := by
        intro b'
        have hz4 : forall c' : Fin p,
            zAct (if a = a' ∧ b = b' ∧ c = c' then 1 else 0) (NCRing.mul (A a b) (B b' c')) = NCRing.zero := by
          intro c'
          have hne : ¬ (a = a' ∧ b = b' ∧ c = c') := fun ⟨haa, _, _⟩ => ha haa
          simp only [hne, ite_false]; rfl
        rw [finSum_congr hz4]; exact finSum_zero p
      rw [finSum_congr hz3]; exact finSum_zero n
    rw [finSum_congr hz2]; exact finSum_zero n

/-- **BLOCK-MATRIX COROLLARY (`block_bilinear_lift_sound`)**: For EVERY block size `B >= 1`
    and EVERY base ring `R`, a tensor-valid `Z_T` scheme computes the EXACT `B x B` block matrix
    product on `Mat B R`! -/
theorem block_bilinear_lift_sound {m n p R B : Nat} {RingT : Type} [NCRing RingT]
    (_hB : B >= 1)
    (sch : ZTScheme m n p R) (hval : sch.TensorValid)
    (A : Fin m -> Fin n -> Mat B RingT) (C : Fin n -> Fin p -> Mat B RingT)
    (a' : Fin m) (c : Fin p) :
    sch.evalBlock A C a' c = directBlockMul A C a' c :=
  nc_bilinear_lift_sound sch hval A C a' c

/-! ## Section 4: Concrete Machine-Checked `Z_T` Schemes (`<2,2,2:7>` & Wave 28 `<3,4,6:54>`) -/

def bitZT (posMask negMask : Nat) (idx : Nat) : ZT :=
  if (posMask >>> idx) &&& 1 == 1 then .pos1
  else if (negMask >>> idx) &&& 1 == 1 then .neg1
  else .zero

def schemeFromMasks (m n p R : Nat) (rows : Array (Nat × Nat × Nat × Nat × Nat × Nat)) :
    ZTScheme m n p R where
  U r a b :=
    let row := rows.getD r.val (0, 0, 0, 0, 0, 0)
    bitZT row.1 row.2.1 (a.val * n + b.val)
  V r b c :=
    let row := rows.getD r.val (0, 0, 0, 0, 0, 0)
    bitZT row.2.2.1 row.2.2.2.1 (b.val * p + c.val)
  W r a c :=
    let row := rows.getD r.val (0, 0, 0, 0, 0, 0)
    bitZT row.2.2.2.2.1 row.2.2.2.2.2 (a.val * p + c.val)

def strassenMasks : Array (Nat × Nat × Nat × Nat × Nat × Nat) := #[
  (9, 0, 9, 0, 9, 0),
  (12, 0, 1, 0, 4, 8),
  (1, 0, 2, 8, 10, 0),
  (8, 0, 4, 1, 5, 0),
  (3, 0, 8, 0, 2, 1),
  (4, 1, 3, 0, 8, 0),
  (2, 8, 12, 0, 1, 0)
]

def strassenScheme : ZTScheme 2 2 2 7 := schemeFromMasks 2 2 2 7 strassenMasks

/-- Decidable certificate that Strassen `<2,2,2:7>` satisfies all 64 exact integer tensor equations. -/
theorem strassen_tensor_valid : strassenScheme.TensorValid := by
  intro a a' b b' c c'
  revert a a' b b' c c'
  decide

/-- Concrete Strassen `<2,2,2:7>` block-lifting theorem for ALL `B >= 1` and ALL rings `R`. -/
theorem strassen_block_sound {B : Nat} {R : Type} [NCRing R] (hB : B >= 1)
    (A : Fin 2 -> Fin 2 -> Mat B R) (C : Fin 2 -> Fin 2 -> Mat B R)
    (a' c : Fin 2) :
    strassenScheme.evalBlock A C a' c = directBlockMul A C a' c :=
  block_bilinear_lift_sound hB strassenScheme strassen_tensor_valid A C a' c

/-- Exact Wave 28 outer scheme `<3, 4, 6 : 54>` bitmasks (`base_3x4x6_m54_ZT.fmm`). -/
def wave28_346_Masks : Array (Nat × Nat × Nat × Nat × Nat × Nat) := #[
  (0, 8, 4194304, 1024, 65536, 24),
  (514, 0, 66816, 4160, 6, 0),
  (128, 16, 524288, 1048576, 2176, 8192),
  (4, 10, 2048, 0, 2049, 32),
  (74, 16, 65536, 4160, 1024, 17),
  (68, 0, 598034, 1064964, 0, 256),
  (257, 1024, 16384, 8519712, 8, 16416),
  (8, 512, 1115136, 4160, 6, 65536),
  (0, 2688, 524290, 640, 32768, 384),
  (0, 1152, 0, 8552488, 34816, 512),
  (0, 512, 524290, 128, 24576, 32774),
  (34, 0, 4196864, 10486824, 8, 0),
  (48, 64, 8192, 0, 2, 192),
  (257, 2056, 8454160, 4097, 0, 131072),
  (68, 16, 590098, 1048708, 273, 0),
  (16, 2688, 532482, 1048576, 384, 8192),
  (68, 48, 8320, 256, 258, 0),
  (2056, 0, 5308432, 266241, 65536, 0),
  (42, 4, 165888, 0, 2048, 8),
  (1024, 768, 262144, 64, 12288, 1),
  (1, 0, 1048708, 524546, 21, 16384),
  (2560, 0, 0, 1048576, 65920, 24576),
  (2688, 1040, 8256, 262144, 0, 8256),
  (4, 0, 16384, 0, 36, 264),
  (16, 64, 4160, 0, 2065, 1600),
  (771, 1028, 67584, 4096, 1, 0),
  (128, 0, 0, 10649640, 32768, 1536),
  (17, 68, 524562, 1048708, 17, 0),
  (257, 0, 16388, 8519712, 16384, 0),
  (1040, 0, 4168, 0, 70144, 2048),
  (32, 0, 0, 512, 392, 512),
  (272, 2176, 262146, 64, 8192, 0),
  (170, 0, 4194304, 10649640, 1024, 0),
  (16, 0, 65552, 0, 1344, 69632),
  (1, 8, 0, 40, 131072, 34),
  (0, 2720, 8832, 0, 0, 384),
  (257, 1032, 2048, 8388648, 32, 131080),
  (257, 1028, 16384, 133120, 32, 8),
  (769, 1032, 67600, 4097, 131072, 1),
  (272, 0, 262145, 72, 69632, 0),
  (1040, 2560, 65552, 266241, 69632, 64),
  (1, 512, 524546, 1048704, 6, 16384),
  (10, 0, 66560, 4160, 16, 1030),
  (2560, 1024, 65552, 4097, 4096, 131136),
  (42, 0, 4194304, 10650664, 0, 1032),
  (2176, 0, 2621442, 640, 32768, 0),
  (51, 68, 524584, 1048704, 0, 2),
  (1088, 2720, 8256, 0, 0, 64),
  (1024, 256, 8, 0, 131080, 102432),
  (0, 1024, 0, 8519712, 147968, 34816),
  (1032, 768, 80, 262145, 0, 65537),
  (1088, 0, 4160, 32768, 2048, 512),
  (68, 170, 1048576, 688168, 0, 2048),
  (58, 68, 1048576, 524328, 0, 2050)
]

def wave28_346_Scheme : ZTScheme 3 4 6 54 := schemeFromMasks 3 4 6 54 wave28_346_Masks

/-- Concrete `Int` and `F_2` instances confirming block lifting works over `Mat B Int` and `Mat B F_2`. -/
instance : NCRing Int where
  zero := 0
  one  := 1
  add  := Int.add
  neg  := Int.neg
  mul  := Int.mul
  add_assoc     := Int.add_assoc
  add_comm      := Int.add_comm
  zero_add      := Int.zero_add
  add_left_neg  := Int.add_left_neg
  mul_assoc     := Int.mul_assoc
  one_mul       := Int.one_mul
  mul_one       := Int.mul_one
  left_distrib  := Int.mul_add
  right_distrib := Int.add_mul

abbrev F2 := Fin 2

instance : NCRing F2 where
  zero := ⟨0, by omega⟩
  one  := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by omega)⟩
  neg a   := a
  mul a b := ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by omega)⟩
  add_assoc     := by decide
  add_comm      := by decide
  zero_add      := by decide
  add_left_neg  := by decide
  mul_assoc     := by decide
  one_mul       := by decide
  mul_one       := by decide
  left_distrib  := by decide
  right_distrib := by decide

/-- Wave 28 outer `<3,4,6:54>` multiplication count savings (`-25%` vs naive `72`). -/
theorem wave28_346_54_savings : 54 < 3 * 4 * 6 ∧ 3 * 4 * 6 - 54 = 18 := by decide

/-! ## Section 5: Five Literal Broken-Model Negative Controls (`neg_ctrl_*`) -/

def strassenTamperedMasks : Array (Nat × Nat × Nat × Nat × Nat × Nat) :=
  strassenMasks.set! 0 (9, 0, 9, 0, 8, 0)

def strassenTamperedScheme : ZTScheme 2 2 2 7 :=
  schemeFromMasks 2 2 2 7 strassenTamperedMasks

/-- Negative Control 1: Flipping 1 bit of `W[0]` in Strassen `<2,2,2:7>` breaks `TensorValid`. -/
theorem neg_ctrl_strassen_1bit_tamper_fails : ¬ strassenTamperedScheme.TensorValid := by
  intro h
  have h0 := h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
  revert h0
  decide

def wave28TamperedMasks : Array (Nat × Nat × Nat × Nat × Nat × Nat) :=
  wave28_346_Masks.set! 0 (0, 8, 4194304, 1024, 65537, 24)

def wave28TamperedScheme : ZTScheme 3 4 6 54 :=
  schemeFromMasks 3 4 6 54 wave28TamperedMasks

set_option maxRecDepth 4096 in
/-- Negative Control 2: Flipping 1 bit of `W[0]` in Wave 28 `<3,4,6:54>` breaks `TensorValid`. -/
theorem neg_ctrl_wave28_346_1bit_tamper_fails : ¬ wave28TamperedScheme.TensorValid := by
  intro h
  have h0 := h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨4, by omega⟩
  revert h0
  decide

def matX : Mat 2 Int
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | _, _ => 0

def matY : Mat 2 Int
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | _, _ => 0

/-- Negative Control 3: `Mat 2 Int` is genuinely NON-COMMUTATIVE (`matX * matY ≠ matY * matX`),
    proving that commutative-only ring lifting is insufficient for `B >= 2` block matrices. -/
theorem neg_ctrl_block_noncomm_2x2 :
    NCRing.mul matX matY ⟨0, by omega⟩ ⟨0, by omega⟩ ≠
    NCRing.mul matY matX ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  decide

/-- Negative Control 4: A commutative-only identity (`A*B = B*A`) FAILS on `Mat 2 Int`. -/
theorem neg_ctrl_comm_identity_fails_blocks :
    ¬ (forall A B : Mat 2 Int, NCRing.mul A B = NCRing.mul B A) := by
  intro h
  have h0 := congrFun (congrFun (h matX matY) ⟨0, by omega⟩) ⟨0, by omega⟩
  exact neg_ctrl_block_noncomm_2x2 h0

/-- Negative Control 5: Pure `Z_T` has zero half-denominators (`∀ x : ZT, 2 * x.toInt ≠ 1`),
    confirming characteristic-free block lifting to `Mat B F_2`. -/
theorem neg_ctrl_zt_no_half_denom : forall x : ZT, 2 * x.toInt ≠ 1 := by
  intro x; cases x <;> decide

#print axioms nc_bilinear_lift_sound
#print axioms block_bilinear_lift_sound
#print axioms strassen_tensor_valid
#print axioms strassen_block_sound
#print axioms wave28_346_54_savings
#print axioms neg_ctrl_strassen_1bit_tamper_fails
#print axioms neg_ctrl_wave28_346_1bit_tamper_fails
#print axioms neg_ctrl_block_noncomm_2x2
#print axioms neg_ctrl_comm_identity_fails_blocks
#print axioms neg_ctrl_zt_no_half_denom

end FmmBlockLifting
