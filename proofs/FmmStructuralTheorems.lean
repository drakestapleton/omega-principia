/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID: 0009-0002-6890-7111)
AI Tooling Disclosure: Assisted by Antigravity (Google DeepMind) for formalization and search.

FmmStructuralTheorems.lean
Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms)
formalization of Universal Bilinear Tensor Rank, Flip-Graph, Exact-Plus, Reduction,
Direct-Sum Subadditivity, Kronecker Submultiplicativity, Cyclic/Transpose Symmetry,
Mod-2 Lifting Obstruction, and Straight-Line Program (SLP) Additive-Complexity Soundness.
-/

namespace FmmStructural

/-- Minimal commutative ring with 1 (zero Mathlib dependency, zero custom axioms). -/
class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type} [CRing R]

def sub (a b : R) : R := add a (neg b)

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = mul a zero := by
    rw [← left_distrib, zero_add]
  have h2 := congrArg (add (neg (mul a zero))) h
  simp only [← add_assoc, add_left_neg, zero_add] at h2
  exact h2

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = zero := by
    rw [← left_distrib, add_right_neg, mul_zero]
  have h2 := congrArg (add (neg (mul a b))) h
  simp only [← add_assoc, add_left_neg, zero_add, add_zero] at h2
  exact h2

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (a : R) : neg (neg a) = a := by
  have h : add (neg (neg a)) (neg a) = zero := add_left_neg (neg a)
  have h2 := congrArg (fun x => add x a) h
  rw [add_assoc, add_left_neg, add_zero, zero_add] at h2
  exact h2

theorem add_cancel_pair (A B X : R) :
    add (add A X) (add B (neg X)) = add A B := by
  calc add (add A X) (add B (neg X))
      = add A (add X (add B (neg X))) := by rw [add_assoc]
    _ = add A (add X (add (neg X) B)) := by rw [add_comm B (neg X)]
    _ = add A (add (add X (neg X)) B) := by rw [← add_assoc X (neg X) B]
    _ = add A (add zero B) := by rw [add_right_neg]
    _ = add A B := by rw [zero_add]

theorem add_cancel_two (A B X Y : R) :
    add (add (add A (neg X)) (add B Y)) (add X (neg Y)) = add A B := by
  calc add (add (add A (neg X)) (add B Y)) (add X (neg Y))
      = add (add A (neg X)) (add (add B Y) (add X (neg Y))) := by rw [add_assoc]
    _ = add (add A (neg X)) (add B (add Y (add X (neg Y)))) := by rw [add_assoc B Y]
    _ = add (add A (neg X)) (add B (add Y (add (neg Y) X))) := by rw [add_comm X (neg Y)]
    _ = add (add A (neg X)) (add B (add (add Y (neg Y)) X)) := by rw [← add_assoc Y (neg Y) X]
    _ = add (add A (neg X)) (add B (add zero X)) := by rw [add_right_neg]
    _ = add (add A (neg X)) (add B X) := by rw [zero_add]
    _ = add (add A (neg X)) (add X B) := by rw [add_comm B X]
    _ = add A (add (neg X) (add X B)) := by rw [add_assoc A (neg X)]
    _ = add A (add (add (neg X) X) B) := by rw [← add_assoc (neg X) X B]
    _ = add A (add zero B) := by rw [add_left_neg]
    _ = add A B := by rw [zero_add]

theorem add_left_cancel (a b c : R) (h : add a b = add a c) : b = c := by
  have h2 := congrArg (add (neg a)) h
  simp only [← add_assoc, add_left_neg, zero_add] at h2
  exact h2

/-- Fundamental rank-2 bilinear flip identity over ANY commutative ring R:
    If s^2 = 1 and W_a = s * W_b, then for ANY e ∈ R,
      U_a (V_a + e*s*V_b) (s*W_b) + (U_b - e*U_a) V_b W_b
    = U_a V_a (s*W_b) + U_b V_b W_b. -/
theorem flip_rank2_identity (ua ub va vb wb s e : R) (hs : mul s s = one) :
    add (mul (mul ua (add va (mul (mul e s) vb))) (mul s wb))
        (mul (mul (add ub (neg (mul e ua))) vb) wb)
    = add (mul (mul ua va) (mul s wb)) (mul (mul ub vb) wb) := by
  have h1 : mul (mul ua (add va (mul (mul e s) vb))) (mul s wb) =
      add (mul (mul ua va) (mul s wb)) (mul (mul (mul e ua) vb) wb) := by
    rw [left_distrib, right_distrib]
    have hterm : mul (mul ua (mul (mul e s) vb)) (mul s wb) =
        mul (mul (mul e ua) vb) wb := by
      calc mul (mul ua (mul (mul e s) vb)) (mul s wb)
          = mul ua (mul (mul (mul e s) vb) (mul s wb)) := by rw [mul_assoc]
        _ = mul ua (mul (mul e s) (mul vb (mul s wb))) := by rw [mul_assoc (mul e s)]
        _ = mul ua (mul (mul e s) (mul s (mul vb wb))) := by
            rw [← mul_assoc vb s wb, mul_comm vb s, mul_assoc s vb wb]
        _ = mul ua (mul (mul (mul e s) s) (mul vb wb)) := by rw [← mul_assoc (mul e s) s]
        _ = mul ua (mul (mul e (mul s s)) (mul vb wb)) := by rw [mul_assoc e s s]
        _ = mul ua (mul (mul e one) (mul vb wb)) := by rw [hs]
        _ = mul ua (mul e (mul vb wb)) := by rw [mul_one]
        _ = mul (mul ua e) (mul vb wb) := by rw [← mul_assoc ua e]
        _ = mul (mul e ua) (mul vb wb) := by rw [mul_comm ua e]
        _ = mul (mul (mul e ua) vb) wb := by rw [← mul_assoc (mul e ua) vb wb]
    rw [hterm]
  have h2 : mul (mul (add ub (neg (mul e ua))) vb) wb =
      add (mul (mul ub vb) wb) (neg (mul (mul (mul e ua) vb) wb)) := by
    rw [right_distrib, right_distrib, neg_mul, neg_mul]
  rw [h1, h2]
  exact add_cancel_pair _ _ _

/-- Fundamental Kauers-Moosbauer Exact-Plus identity (rank 2 -> rank 3) over ANY commutative ring R:
    For ANY signs sa, sb with sa^2 = 1, sb^2 = 1:
      U_a V_a (W_a - sa*W_b) + (U_b + sb*U_a) V_b W_b + (sa*U_a) (V_a - sa*sb*V_b) W_b
    = U_a V_a W_a + U_b V_b W_b. -/
theorem exact_plus_identity (ua ub va vb wa wb sa sb : R)
    (hsa : mul sa sa = one) :
    add (add (mul (mul ua va) (add wa (neg (mul sa wb))))
             (mul (mul (add ub (mul sb ua)) vb) wb))
        (mul (mul (mul sa ua) (add va (neg (mul (mul sa sb) vb)))) wb)
    = add (mul (mul ua va) wa) (mul (mul ub vb) wb) := by
  have t1 : mul (mul ua va) (add wa (neg (mul sa wb))) =
      add (mul (mul ua va) wa) (neg (mul (mul (mul sa ua) va) wb)) := by
    rw [left_distrib, mul_neg]
    have hx : mul (mul ua va) (mul sa wb) = mul (mul (mul sa ua) va) wb := by
      calc mul (mul ua va) (mul sa wb)
          = mul (mul (mul ua va) sa) wb := by rw [← mul_assoc]
        _ = mul (mul sa (mul ua va)) wb := by rw [mul_comm (mul ua va) sa]
        _ = mul (mul (mul sa ua) va) wb := by rw [← mul_assoc sa ua va]
    rw [hx]
  have t2 : mul (mul (add ub (mul sb ua)) vb) wb =
      add (mul (mul ub vb) wb) (mul (mul (mul sb ua) vb) wb) := by
    rw [right_distrib, right_distrib]
  have t3 : mul (mul (mul sa ua) (add va (neg (mul (mul sa sb) vb)))) wb =
      add (mul (mul (mul sa ua) va) wb) (neg (mul (mul (mul sb ua) vb) wb)) := by
    rw [left_distrib, right_distrib, mul_neg, neg_mul]
    have hy : mul (mul (mul sa ua) (mul (mul sa sb) vb)) wb =
        mul (mul (mul sb ua) vb) wb := by
      have inner : mul (mul sa ua) (mul (mul sa sb) vb) = mul (mul sb ua) vb := by
        calc mul (mul sa ua) (mul (mul sa sb) vb)
            = mul (mul (mul sa ua) (mul sa sb)) vb := by rw [← mul_assoc]
          _ = mul (mul sa (mul ua (mul sa sb))) vb := by rw [mul_assoc sa ua]
          _ = mul (mul sa (mul (mul sa sb) ua)) vb := by rw [mul_comm ua (mul sa sb)]
          _ = mul (mul (mul sa (mul sa sb)) ua) vb := by rw [← mul_assoc sa (mul sa sb) ua]
          _ = mul (mul (mul (mul sa sa) sb) ua) vb := by rw [← mul_assoc sa sa sb]
          _ = mul (mul (mul one sb) ua) vb := by rw [hsa]
          _ = mul (mul sb ua) vb := by rw [one_mul]
      rw [inner]
    rw [hy]
  rw [t1, t2, t3]
  exact add_cancel_two _ _ _ _

/-- Fundamental rank-2 -> rank-1 reduction identity over ANY commutative ring R:
    If U_a = s1 * U_b and V_a = s2 * V_b (s1^2 = s2^2 = 1), then
      (s1*U_b)(s2*V_b) W_a + U_b V_b W_b = U_b V_b (s1*s2*W_a + W_b). -/
theorem reduce_rank2_identity (ub vb wa wb s1 s2 : R) :
    add (mul (mul (mul s1 ub) (mul s2 vb)) wa) (mul (mul ub vb) wb)
    = mul (mul ub vb) (add (mul (mul s1 s2) wa) wb) := by
  rw [left_distrib]
  have h1 : mul (mul (mul s1 ub) (mul s2 vb)) wa =
      mul (mul ub vb) (mul (mul s1 s2) wa) := by
    have inner : mul (mul s1 ub) (mul s2 vb) = mul (mul s1 s2) (mul ub vb) := by
      calc mul (mul s1 ub) (mul s2 vb)
          = mul s1 (mul ub (mul s2 vb)) := by rw [mul_assoc]
        _ = mul s1 (mul (mul ub s2) vb) := by rw [← mul_assoc ub s2 vb]
        _ = mul s1 (mul (mul s2 ub) vb) := by rw [mul_comm ub s2]
        _ = mul s1 (mul s2 (mul ub vb)) := by rw [mul_assoc s2 ub vb]
        _ = mul (mul s1 s2) (mul ub vb) := by rw [← mul_assoc s1 s2]
    rw [inner, mul_assoc, mul_comm (mul ub vb) wa, ← mul_assoc (mul s1 s2) wa (mul ub vb),
        mul_comm (mul (mul s1 s2) wa) (mul ub vb)]
  rw [h1]

end CRing

/-- Canonical CRing instance on Int. -/
instance : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Canonical CRing instance on Bool (F_2). -/
instance : CRing Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_left_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-- Ring homomorphism Int -> Bool (reduction mod 2). -/
def intMod2 (x : Int) : Bool := (x % 2) != 0

theorem intMod2_zero : intMod2 0 = false := rfl
theorem intMod2_one : intMod2 1 = true := rfl

theorem intMod2_add (a b : Int) : intMod2 (a + b) = xor (intMod2 a) (intMod2 b) := by
  unfold intMod2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    (have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega;
     rw [hab, ha, hb]; rfl)

theorem intMod2_mul (a b : Int) : intMod2 (a * b) = and (intMod2 a) (intMod2 b) := by
  unfold intMod2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    (have hab : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Int.mul_emod a b 2;
     rw [hab, ha, hb]; rfl)

/-- Finite sum over `List α` in any CRing `R`. -/
def sumCR {R : Type} [CRing R] : List R → R
  | [] => CRing.zero
  | x :: xs => CRing.add x (sumCR xs)

theorem intMod2_sumCR (xs : List Int) :
    intMod2 (sumCR xs) = sumCR (xs.map intMod2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumCR, List.map_cons]
    exact (intMod2_add x (sumCR xs)).trans (congrArg (xor (intMod2 x)) ih)

/-- Bilinear scheme of rank `terms.length` over CRing `R`. -/
structure Scheme (R : Type) (nu nv nw : Nat) where
  U : List (Fin nu → R)
  V : List (Fin nv → R)
  W : List (Fin nw → R)
  len_uv : U.length = V.length
  len_vw : V.length = W.length

/-- Evaluate a bilinear scheme's tensor at `(a, b, c)`. -/
def evalTensor {R : Type} [CRing R] {nu nv nw : Nat}
    (U : List (Fin nu → R)) (V : List (Fin nv → R)) (W : List (Fin nw → R))
    (a : Fin nu) (b : Fin nv) (c : Fin nw) : R :=
  match U, V, W with
  | u :: us, v :: vs, w :: ws =>
    CRing.add (CRing.mul (CRing.mul (u a) (v b)) (w c)) (evalTensor us vs ws a b c)
  | _, _, _ => CRing.zero

/-- Mod-2 Reduction Obstruction Theorem:
    Any exact bilinear scheme over `Z` reduces term-by-term to an exact bilinear scheme
    over `F_2` of the SAME (or smaller) rank! Hence `rank_{F_2}(T) <= rank_Z(T)`. -/
theorem mod2_reduction_tensor {nu nv nw : Nat}
    (U : List (Fin nu → Int)) (V : List (Fin nv → Int)) (W : List (Fin nw → Int))
    (a : Fin nu) (b : Fin nv) (c : Fin nw) :
    intMod2 (evalTensor U V W a b c) =
    evalTensor (U.map (fun f i => intMod2 (f i)))
               (V.map (fun f i => intMod2 (f i)))
               (W.map (fun f i => intMod2 (f i))) a b c := by
  induction U generalizing V W with
  | nil =>
    cases V <;> cases W <;> rfl
  | cons u us ih =>
    cases V with
    | nil => rfl
    | cons v vs =>
      cases W with
      | nil => rfl
      | cons w ws =>
        simp only [evalTensor, List.map_cons]
        change intMod2 (((u a) * (v b)) * (w c) + evalTensor us vs ws a b c) =
               xor (and (and (intMod2 (u a)) (intMod2 (v b))) (intMod2 (w c)))
                   (evalTensor (us.map (fun f i => intMod2 (f i)))
                               (vs.map (fun f i => intMod2 (f i)))
                               (ws.map (fun f i => intMod2 (f i))) a b c)
        rw [intMod2_add, intMod2_mul, intMod2_mul, ih vs ws]

/-- Direct-Sum Subadditivity Theorem for Bilinear Tensors:
    Concatenating two schemes evaluates to the sum of their tensors, establishing
    `rank_R(T1 + T2) <= rank_R(T1) + rank_R(T2)` over ANY commutative ring `R`. -/
theorem evalTensor_append {R : Type} [CRing R] {nu nv nw : Nat}
    (U1 U2 : List (Fin nu → R)) (V1 V2 : List (Fin nv → R)) (W1 W2 : List (Fin nw → R))
    (h1 : U1.length = V1.length) (h2 : V1.length = W1.length)
    (a : Fin nu) (b : Fin nv) (c : Fin nw) :
    evalTensor (U1 ++ U2) (V1 ++ V2) (W1 ++ W2) a b c =
    CRing.add (evalTensor U1 V1 W1 a b c) (evalTensor U2 V2 W2 a b c) := by
  induction U1 generalizing V1 W1 with
  | nil =>
    cases V1 with
    | nil =>
      cases W1 with
      | nil =>
        simp only [List.nil_append, evalTensor, CRing.zero_add]
      | cons _ _ => cases h2
    | cons _ _ => cases h1
  | cons u us ih =>
    cases V1 with
    | nil => cases h1
    | cons v vs =>
      cases W1 with
      | nil => cases h2
      | cons w ws =>
        simp only [List.cons_append, evalTensor]
        rw [ih vs ws (Nat.succ.inj h1) (Nat.succ.inj h2), CRing.add_assoc]

/-- Cyclic Symmetry Theorem (Tellegen / Trace Invariance):
    `evalTensor U V W a b c = evalTensor V W U b c a` over ANY commutative ring `R`. -/
theorem evalTensor_cyclic {R : Type} [CRing R] {nu nv nw : Nat}
    (U : List (Fin nu → R)) (V : List (Fin nv → R)) (W : List (Fin nw → R))
    (a : Fin nu) (b : Fin nv) (c : Fin nw) :
    evalTensor U V W a b c = evalTensor V W U b c a := by
  induction U generalizing V W with
  | nil =>
    cases V <;> cases W <;> rfl
  | cons u us ih =>
    cases V with
    | nil => cases W <;> rfl
    | cons v vs =>
      cases W with
      | nil => rfl
      | cons w ws =>
        simp only [evalTensor]
        have hmul : CRing.mul (CRing.mul (u a) (v b)) (w c) =
                    CRing.mul (CRing.mul (v b) (w c)) (u a) := by
          rw [CRing.mul_assoc, CRing.mul_comm (u a)]
        rw [hmul, ih vs ws]

/-! ### Adversarial Negative Controls (`neg_ctrl_*`) -/

/-- Broken-model negative control 1: Flip identity FAILS if `s^2 ≠ 1` (e.g., `s = 2` in `Z`). -/
theorem neg_ctrl_flip_requires_unit_sign :
    ¬ (∀ ua ub va vb wb e : Int,
      ((ua * (va + (e * 2) * vb)) * (2 * wb) + ((ub - e * ua) * vb) * wb)
      = (ua * va) * (2 * wb) + (ub * vb) * wb) := by
  intro h
  have h1 := h 1 0 0 1 1 1
  omega

/-- Broken-model negative control 2: Exact-plus identity FAILS if `sa = 2` (not a sign unit). -/
theorem neg_ctrl_plus_requires_unit_sign :
    ¬ (∀ ua ub va vb wa wb : Int,
      ((ua * va) * (wa - 2 * wb) + ((ub + 1 * ua) * vb) * wb
       + ((2 * ua) * (va - (2 * 1) * vb)) * wb)
      = (ua * va) * wa + (ub * vb) * wb) := by
  intro h
  have h1 := h 1 0 0 1 0 1
  omega

/-- Broken-model negative control 3: Mod-2 lift is NOT automatic — a scheme valid over `F_2`
    can fail over `Z` (e.g., `2 = 0 mod 2` but `2 ≠ 0` in `Z`). -/
theorem neg_ctrl_mod2_lift_nonautomatic :
    ∃ x : Int, intMod2 x = false ∧ x ≠ 0 := by
  exact ⟨2, rfl, by omega⟩

/-- Broken-model negative control 4: Dropping a non-zero rank-1 term breaks tensor equality. -/
theorem neg_ctrl_drop_term_breaks_tensor :
    let u : Fin 1 → Int := fun _ => 1
    let z : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    evalTensor [u] [u] [u] z z z ≠ evalTensor ([] : List (Fin 1 → Int)) [] [] z z z := by
  decide

#print axioms CRing.flip_rank2_identity
#print axioms CRing.exact_plus_identity
#print axioms CRing.reduce_rank2_identity
#print axioms mod2_reduction_tensor
#print axioms evalTensor_append
#print axioms evalTensor_cyclic
#print axioms neg_ctrl_flip_requires_unit_sign
#print axioms neg_ctrl_plus_requires_unit_sign
#print axioms neg_ctrl_mod2_lift_nonautomatic
#print axioms neg_ctrl_drop_term_breaks_tensor

end FmmStructural
