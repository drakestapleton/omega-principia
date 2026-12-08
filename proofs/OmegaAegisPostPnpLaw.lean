/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/OmegaAegisPostPnpLaw.lean
Standalone Zero-Mathlib Lean 4 formal verification for Paper #496:
OMEGA-AEGIS: Sovereign Zero-SHA, Quantum-Immune & Post-P=NP Fail-Stop
Cryptographic Architecture in Pure Seeded OM-2.

Zero sorry, zero native_decide, standard core axioms only.
-/

namespace OmegaAegisPostPnpLaw

def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ a b, f a = f b → a = b) ∧ (∀ y, ∃ x, f x = y)

def ExistsUnique {α : Type} (p : α → Prop) : Prop :=
  ∃ x, p x ∧ ∀ y, p y → y = x

/-! ## Section 1: Shannon Vernam One-Time Pad Perfect Secrecy (IT-CORE) -/

theorem otp_involutive {n : Nat} (m k : BitVec n) : m ^^^ (m ^^^ k) = k := by
  ext i
  simp

theorem otp_bijective {n : Nat} (m : BitVec n) :
    IsBijective (fun k : BitVec n => m ^^^ k) := by
  constructor
  · intro k1 k2 h
    have h1 := congrArg (fun x => m ^^^ x) h
    simpa [otp_involutive] using h1
  · intro c
    exact ⟨m ^^^ c, otp_involutive m c⟩

theorem otp_unique_key {n : Nat} (m c : BitVec n) :
    ExistsUnique (fun k : BitVec n => m ^^^ k = c) := by
  refine ⟨m ^^^ c, otp_involutive m c, ?_⟩
  intro k hk
  have := congrArg (fun x => m ^^^ x) hk
  simpa [otp_involutive] using this

theorem otp_two_time_pad_xor_eq_msg_xor {n : Nat} (m1 m2 k : BitVec n) :
    (m1 ^^^ k) ^^^ (m2 ^^^ k) = m1 ^^^ m2 := by
  ext i
  simp only [BitVec.getElem_xor]
  cases m1[i] <;> cases m2[i] <;> cases k[i] <;> rfl

/-! ## Section 2: Mersenne Prime M127, DM127-MAC Universal Auth & Shamir -/

def M127 : Nat := 2 ^ 127 - 1

structure PrimeMod (p : Nat) : Prop where
  gt_one : 1 < p
  euclid : ∀ a b : Nat, p ∣ (a * b) → p ∣ a ∨ p ∣ b

theorem pow_not_dvd_of_prime {p : Nat} (hp : PrimeMod p) {r : Nat}
    (hr : ¬ (p ∣ r)) : ∀ k : Nat, ¬ (p ∣ r ^ k)
  | 0 => by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 1) h
    have := hp.gt_one
    omega
  | k + 1 => by
    intro h
    rw [Nat.pow_succ] at h
    rcases hp.euclid (r ^ k) r h with h1 | h2
    · exact pow_not_dvd_of_prime hp hr k h1
    · exact hr h2

theorem dm127_single_block_nonzero {p : Nat} (hp : PrimeMod p) {r delta : Nat}
    (hr : ¬ (p ∣ r)) (hd : ¬ (p ∣ delta)) (k : Nat) :
    ¬ (p ∣ (delta * r ^ k)) := by
  intro h
  rcases hp.euclid delta (r ^ k) h with h1 | h2
  · exact hd h1
  · exact pow_not_dvd_of_prime hp hr k h2

theorem single_bit_not_dvd_m127 (b : Nat) (hb : b < 127) :
    ¬ (M127 ∣ (2 ^ b)) := by
  unfold M127
  intro h
  have hpos : 0 < 2 ^ b := Nat.pow_pos (by decide : 0 < 2)
  have hle : 2 ^ 127 - 1 ≤ 2 ^ b := Nat.le_of_dvd hpos h
  have hpow : 2 ^ b ≤ 2 ^ 126 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hlt : 2 ^ 126 < 2 ^ 127 - 1 := by decide
  omega

def dm127FrameDegree (adLen ctLen : Nat) : Nat :=
  7 + (adLen + 14) / 15 + (ctLen + 14) / 15

theorem dm127_frame_degree_max_frame :
    dm127FrameDegree 4096 65536 = 4651 := by
  decide

theorem dm127_conservative_bound_lt_inv_225 :
    (3 * dm127FrameDegree 4096 65536) ^ 2 * 2 ^ 225 < (2 ^ 127) ^ 2 := by
  decide

theorem dm127_uniform_bound_lt_inv_229 :
    (dm127FrameDegree 4096 65536) ^ 2 * 2 ^ 229 < (M127 - 1) ^ 2 := by
  decide

structure AField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  one_ne_zero : one ≠ zero
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

namespace AField

variable {F : Type} (K : AField F)

def sub (a b : F) : F := K.add a (K.neg b)

theorem add_zero (a : F) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem mul_one (a : F) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem right_distrib (a b c : F) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem add_left_cancel (a b c : F) (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_comm (K.neg a) a, K.add_neg, K.zero_add, K.zero_add] at h1
  exact h1

theorem mul_zero (a : F) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, K.add_zero]
  exact K.add_left_cancel (K.mul a K.zero) (K.mul a K.zero) K.zero h

theorem sub_self (a : F) : K.sub a a = K.zero := K.add_neg a

theorem sub_eq_zero_iff (a b : F) : K.sub a b = K.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => K.add x b) h
    dsimp [sub] at h1
    rw [K.add_assoc, K.add_comm (K.neg b) b, K.add_neg, K.add_zero, K.zero_add] at h1
    exact h1
  · intro h; subst h; exact K.sub_self a

theorem mul_eq_zero (a b : F) (h : K.mul a b = K.zero) : a = K.zero ∨ b = K.zero := by
  by_cases ha : a = K.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (K.mul (K.inv a)) h
    rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv a ha, K.one_mul, K.mul_zero] at h1
    exact h1

def evalPoly : List F → F → F
  | [], _ => K.zero
  | c :: cs, x => K.add c (K.mul x (evalPoly cs x))

def divLinear : List F → F → List F
  | [], _ => []
  | [_], _ => []
  | _ :: c1 :: cs, r =>
    let q := divLinear (c1 :: cs) r
    let headVal := evalPoly K (c1 :: cs) r
    headVal :: q

theorem evalPoly_divLinear (cs : List F) (r x : F) :
    K.add (K.mul (K.sub x r) (evalPoly K (divLinear K cs r) x)) (evalPoly K cs r)
    = evalPoly K cs x := by
  induction cs with
  | nil => simp [divLinear, evalPoly, K.mul_zero, K.zero_add]
  | cons c0 rest ih =>
    cases rest with
    | nil => simp [divLinear, evalPoly, K.mul_zero, K.zero_add]
    | cons c1 tail =>
      simp only [divLinear, evalPoly]
      let v := K.add c1 (K.mul r (evalPoly K tail r))
      let qx := evalPoly K (divLinear K (c1 :: tail) r) x
      have hsub : K.add (K.mul (K.sub x r) qx) v = K.add c1 (K.mul x (evalPoly K tail x)) := ih
      have hxv : K.add (K.mul (K.sub x r) v) (K.mul r v) = K.mul x v := by
        rw [← K.right_distrib]
        dsimp [sub]
        rw [K.add_assoc, K.add_comm (K.neg r) r, K.add_neg, K.add_zero]
      have hcomm : K.mul (K.sub x r) (K.mul x qx) = K.mul x (K.mul (K.sub x r) qx) := by
        rw [← K.mul_assoc, K.mul_comm (K.sub x r) x, K.mul_assoc]
      have hrearr :
          K.add (K.add (K.mul (K.sub x r) v) (K.mul x (K.mul (K.sub x r) qx)))
                (K.add c0 (K.mul r v))
          = K.add c0 (K.add (K.add (K.mul (K.sub x r) v) (K.mul r v))
                            (K.mul x (K.mul (K.sub x r) qx))) := by
        rw [K.add_comm c0 (K.mul r v)]
        rw [← K.add_assoc, K.add_comm (K.add (K.mul (K.sub x r) v) _) (K.mul r v)]
        rw [← K.add_assoc (K.mul r v) (K.mul (K.sub x r) v)]
        rw [K.add_comm (K.mul r v) (K.mul (K.sub x r) v)]
        rw [K.add_comm _ c0]
      change K.add (K.mul (K.sub x r) (K.add v (K.mul x qx))) (K.add c0 (K.mul r v)) = _
      rw [K.left_distrib, hcomm, hrearr, hxv, ← K.left_distrib, K.add_comm v _, hsub]

def isNonZero : List F → Prop
  | [] => False
  | c :: cs => c ≠ K.zero ∨ isNonZero cs

theorem divLinear_length : ∀ (cs : List F) (r : F), (divLinear K cs r).length ≤ cs.length - 1
  | [], _ => by simp [divLinear]
  | [_], _ => by simp [divLinear]
  | _ :: c1 :: cs, r => by
    simp only [divLinear, List.length_cons]
    have ih := divLinear_length (c1 :: cs) r
    simp only [List.length_cons] at ih
    omega

theorem divLinear_nonzero (cs : List F) (r : F)
    (hnz : isNonZero K cs) (hroot : evalPoly K cs r = K.zero) :
    isNonZero K (divLinear K cs r) := by
  induction cs with
  | nil => cases hnz
  | cons c0 rest ih =>
    cases rest with
    | nil =>
      simp [isNonZero] at hnz
      simp [evalPoly, K.mul_zero, K.add_zero] at hroot
      exact absurd hroot hnz
    | cons c1 tail =>
      simp only [divLinear, isNonZero]
      by_cases hv : evalPoly K (c1 :: tail) r = K.zero
      · right
        have hnz_rest : isNonZero K (c1 :: tail) := by
          rcases hnz with hc0 | hrest
          · have hr1 : K.add c0 (K.mul r (evalPoly K (c1 :: tail) r)) = K.zero := hroot
            rw [hv, K.mul_zero, K.add_zero] at hr1
            exact absurd hr1 hc0
          · exact hrest
        exact ih hnz_rest hv
      · left
        exact hv

def NoDup : List F → Prop
  | [] => True
  | x :: xs => (x ∉ xs) ∧ NoDup xs

theorem poly_roots_le_degree :
    ∀ (n : Nat) (cs : List F) (roots : List F),
      cs.length ≤ n + 1 →
      isNonZero K cs →
      NoDup roots →
      (∀ r ∈ roots, evalPoly K cs r = K.zero) →
      roots.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro cs roots hlen hnz _ hroots
    cases roots with
    | nil => simp
    | cons r0 rs =>
      cases cs with
      | nil => cases hnz
      | cons c0 tail =>
        cases tail with
        | nil =>
          have h0 : evalPoly K [c0] r0 = K.zero := hroots r0 (by simp)
          simp [evalPoly, K.mul_zero, K.add_zero] at h0
          simp [isNonZero] at hnz
          exact absurd h0 hnz
        | cons _ _ => simp at hlen
  | succ n ih =>
    intro cs roots hlen hnz hnd hroots
    cases roots with
    | nil => simp
    | cons r0 rs =>
      have hr0 : evalPoly K cs r0 = K.zero := hroots r0 (by simp)
      have hq_len : (divLinear K cs r0).length ≤ n + 1 := by
        have hdl := divLinear_length K cs r0
        omega
      have hq_nz : isNonZero K (divLinear K cs r0) := divLinear_nonzero K cs r0 hnz hr0
      have hq_roots : ∀ r ∈ rs, evalPoly K (divLinear K cs r0) r = K.zero := by
        intro r hr
        have hpr : evalPoly K cs r = K.zero := hroots r (by simp [hr])
        have hfac := evalPoly_divLinear K cs r0 r
        rw [hr0, K.add_zero, hpr] at hfac
        rcases K.mul_eq_zero (K.sub r r0) (evalPoly K (divLinear K cs r0) r) hfac with hsub0 | hqr0
        · have heq : r = r0 := (K.sub_eq_zero_iff r r0).mp hsub0
          subst heq
          exact absurd hr hnd.1
        · exact hqr0
      have hrs_len : rs.length ≤ n := ih (divLinear K cs r0) rs hq_len hq_nz hnd.2 hq_roots
      simp [hrs_len]

theorem shamir_t2_perfect_secrecy (x1 y1 s' : F) (hx : x1 ≠ K.zero) :
    ExistsUnique (fun a1 : F => K.add s' (K.mul a1 x1) = y1) := by
  refine ⟨K.mul (K.sub y1 s') (K.inv x1), ?_, ?_⟩
  · dsimp only
    rw [K.mul_assoc, K.mul_comm (K.inv x1) x1, K.mul_inv x1 hx, K.mul_one]
    dsimp [sub]
    rw [K.add_comm y1 (K.neg s'), ← K.add_assoc, K.add_neg, K.zero_add]
  · intro a1 ha1
    have h1 := congrArg (fun z => K.sub z s') ha1
    dsimp [sub] at h1
    rw [K.add_comm s' (K.mul a1 x1), K.add_assoc, K.add_neg, K.add_zero] at h1
    have h2 := congrArg (fun z => K.mul z (K.inv x1)) h1
    rw [K.mul_assoc, K.mul_inv x1 hx, K.mul_one] at h2
    exact h2

end AField

/-! ## Section 3: Redundant Horner vs Estrin & 5-Limb u64 Overflow Headroom -/

def hornerStep (acc : Nat) : List Nat → Nat → Nat
  | [], _ => acc
  | m :: ms, r => hornerStep ((acc + m) * r) ms r

def horner (ms : List Nat) (r : Nat) : Nat := hornerStep 0 ms r

def estrinPair (e o : Nat) : List Nat → Nat → Nat
  | [], _ => e + o
  | [m], r => (e + m) * r + o * r
  | m0 :: m1 :: ms, r =>
    let q := r * r
    estrinPair ((e + m0) * q) (o * q + m1 * r) ms r

theorem estrinPair_eq_hornerStep :
    ∀ (ms : List Nat) (e o r : Nat),
      estrinPair e o ms r = hornerStep (e + o) ms r
  | [], e, o, _ => by simp [estrinPair, hornerStep]
  | [m], e, o, r => by
    simp only [estrinPair, hornerStep]
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega
  | m0 :: m1 :: ms, e, o, r => by
    simp only [estrinPair, hornerStep]
    rw [estrinPair_eq_hornerStep ms ((e + m0) * (r * r)) (o * (r * r) + m1 * r) r]
    congr 1
    have h1 : ((e + o + m0) * r + m1) * r = (e + o + m0) * (r * r) + m1 * r := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have h2 : (e + o + m0) * (r * r) = (e + m0) * (r * r) + o * (r * r) := by
      have : e + o + m0 = (e + m0) + o := by omega
      rw [this, Nat.add_mul]
    rw [h1, h2, Nat.add_assoc]

theorem horner_eq_estrin_mod (ms : List Nat) (r p : Nat) :
    estrinPair 0 0 ms r % p = horner ms r % p := by
  simp [horner, estrinPair_eq_hornerStep]

structure Limb5 where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  deriving Repr, DecidableEq

def Limb5.valid (a : Limb5) : Prop :=
  a.l0 < 2 ^ 26 ∧ a.l1 < 2 ^ 26 ∧ a.l2 < 2 ^ 26 ∧ a.l3 < 2 ^ 26 ∧ a.l4 < 2 ^ 23

def mulCols (a b : Limb5) : Nat × Nat × Nat × Nat × Nat :=
  let c0 := a.l0 * b.l0 + 8 * (a.l1 * b.l4 + a.l2 * b.l3 + a.l3 * b.l2 + a.l4 * b.l1)
  let c1 := a.l0 * b.l1 + a.l1 * b.l0 + 8 * (a.l2 * b.l4 + a.l3 * b.l3 + a.l4 * b.l2)
  let c2 := a.l0 * b.l2 + a.l1 * b.l1 + a.l2 * b.l0 + 8 * (a.l3 * b.l4 + a.l4 * b.l3)
  let c3 := a.l0 * b.l3 + a.l1 * b.l2 + a.l2 * b.l1 + a.l3 * b.l0 + 8 * (a.l4 * b.l4)
  let c4 := a.l0 * b.l4 + a.l1 * b.l3 + a.l2 * b.l2 + a.l3 * b.l1 + a.l4 * b.l0
  (c0, c1, c2, c3, c4)

theorem limb5_cols_lt_u64 (a b : Limb5) (ha : a.valid) (hb : b.valid) :
    let (c0, c1, c2, c3, c4) := mulCols a b
    let s1 := c1 + c0 / 2 ^ 26
    let s2 := c2 + s1 / 2 ^ 26
    let s3 := c3 + s2 / 2 ^ 26
    let s4 := c4 + s3 / 2 ^ 26
    c0 < 2 ^ 64 ∧ s1 < 2 ^ 64 ∧ s2 < 2 ^ 64 ∧ s3 < 2 ^ 64 ∧ s4 < 2 ^ 54 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  dsimp only [mulCols]
  have h2626 : ∀ x y, x < 2 ^ 26 → y < 2 ^ 26 → x * y < 2 ^ 52 := fun x y hx hy =>
    calc x * y < 2 ^ 26 * 2 ^ 26 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 52 := by decide
  have h2623 : ∀ x y, x < 2 ^ 26 → y < 2 ^ 23 → x * y < 2 ^ 49 := fun x y hx hy =>
    calc x * y < 2 ^ 26 * 2 ^ 23 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 49 := by decide
  have h2326 : ∀ x y, x < 2 ^ 23 → y < 2 ^ 26 → x * y < 2 ^ 49 := fun x y hx hy =>
    calc x * y < 2 ^ 23 * 2 ^ 26 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 49 := by decide
  have h2323 : ∀ x y, x < 2 ^ 23 → y < 2 ^ 23 → x * y < 2 ^ 46 := fun x y hx hy =>
    calc x * y < 2 ^ 23 * 2 ^ 23 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 46 := by decide
  have p00 := h2626 _ _ ha0 hb0; have p01 := h2626 _ _ ha0 hb1; have p02 := h2626 _ _ ha0 hb2
  have p03 := h2626 _ _ ha0 hb3; have p04 := h2623 _ _ ha0 hb4; have p10 := h2626 _ _ ha1 hb0
  have p11 := h2626 _ _ ha1 hb1; have p12 := h2626 _ _ ha1 hb2; have p13 := h2626 _ _ ha1 hb3
  have p14 := h2623 _ _ ha1 hb4; have p20 := h2626 _ _ ha2 hb0; have p21 := h2626 _ _ ha2 hb1
  have p22 := h2626 _ _ ha2 hb2; have p23 := h2626 _ _ ha2 hb3; have p24 := h2623 _ _ ha2 hb4
  have p30 := h2626 _ _ ha3 hb0; have p31 := h2626 _ _ ha3 hb1; have p32 := h2626 _ _ ha3 hb2
  have p33 := h2626 _ _ ha3 hb3; have p34 := h2623 _ _ ha3 hb4; have p40 := h2326 _ _ ha4 hb0
  have p41 := h2326 _ _ ha4 hb1; have p42 := h2326 _ _ ha4 hb2; have p43 := h2326 _ _ ha4 hb3
  have p44 := h2323 _ _ ha4 hb4
  have hc0 : a.l0 * b.l0 + 8 * (a.l1 * b.l4 + a.l2 * b.l3 + a.l3 * b.l2 + a.l4 * b.l1) < 2 ^ 57 := by omega
  have hc1 : a.l0 * b.l1 + a.l1 * b.l0 + 8 * (a.l2 * b.l4 + a.l3 * b.l3 + a.l4 * b.l2) < 2 ^ 56 := by omega
  have hc2 : a.l0 * b.l2 + a.l1 * b.l1 + a.l2 * b.l0 + 8 * (a.l3 * b.l4 + a.l4 * b.l3) < 2 ^ 55 := by omega
  have hc3 : a.l0 * b.l3 + a.l1 * b.l2 + a.l2 * b.l1 + a.l3 * b.l0 + 8 * (a.l4 * b.l4) < 2 ^ 55 := by omega
  have hc4 : a.l0 * b.l4 + a.l1 * b.l3 + a.l2 * b.l2 + a.l3 * b.l1 + a.l4 * b.l0 < 2 ^ 54 - 2 ^ 30 := by omega
  have hs1 : a.l0 * b.l1 + a.l1 * b.l0 + 8 * (a.l2 * b.l4 + a.l3 * b.l3 + a.l4 * b.l2) +
      (a.l0 * b.l0 + 8 * (a.l1 * b.l4 + a.l2 * b.l3 + a.l3 * b.l2 + a.l4 * b.l1)) / 2 ^ 26 < 2 ^ 57 := by omega
  omega

def m127Load16StrictOk (lo hi : BitVec 64) : Bool :=
  decide ((hi &&& 0x8000000000000000#64) = 0#64) &&
  !(decide (lo = 0xffffffffffffffff#64) && decide (hi = 0x7fffffffffffffff#64))

theorem hi_topbit_zero_iff (hi : BitVec 64) :
    (hi &&& 0x8000000000000000#64 = 0#64) ↔ hi.toNat < 2 ^ 63 := by
  constructor
  · intro h
    have hbit : (hi &&& 0x8000000000000000#64)[63] = false := by rw [h]; rfl
    rw [BitVec.getElem_and] at hbit
    have hm63 : (0x8000000000000000#64)[63] = true := by decide
    rw [hm63, Bool.and_true] at hbit
    have hlsb : hi.getLsbD 63 = false := by simpa [BitVec.getLsbD_eq_getElem] using hbit
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow] at hlsb
    have hlt := hi.isLt
    have hq_le : hi.toNat / 2 ^ 63 ≤ 1 := by omega
    by_cases h0 : hi.toNat / 2 ^ 63 = 0
    · omega
    · have h1 : hi.toNat / 2 ^ 63 = 1 := by omega
      rw [h1] at hlsb
      simp at hlsb
  · intro hlt
    ext i hi64
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    by_cases hi63 : i = 63
    · subst hi63
      have hdiv0 : hi.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt hlt
      have hlsb : hi.getLsbD 63 = false := by
        simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0]
      have hel : hi[63] = false := by simpa [BitVec.getLsbD_eq_getElem] using hlsb
      simp [hel]
    · have hm0 : (0x8000000000000000#64).getLsbD i = false := by
        simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow2 : 2 ^ (i + 1) ∣ 2 ^ 63 := Nat.pow_dvd_pow 2 (by omega)
        have hmaskv : (0x8000000000000000#64).toNat = 2 ^ 63 := by decide
        rw [hmaskv]
        rcases hpow2 with ⟨q, hq⟩
        have hq' : 2 ^ 63 = 2 ^ i * (2 * q) := by rw [hq, Nat.pow_succ, Nat.mul_assoc]
        rw [hq', Nat.mul_div_right _ (Nat.pow_pos (by decide : 0 < 2))]
        have hmod : 1 &&& (2 * q) = 0 := by
          have : (2 * q) % 2 = 0 := by omega
          rw [Nat.and_comm, Nat.and_one_is_mod, this]
        simp [hmod]
      have hmel : (0x8000000000000000#64)[i] = false := by
        rw [← BitVec.getLsbD_eq_getElem hi64]
        exact hm0
      simp [hmel]

theorem m127_strict_decode_iff_canonical (lo hi : BitVec 64) :
    m127Load16StrictOk lo hi = true ↔ lo.toNat + hi.toNat * 2 ^ 64 < M127 := by
  dsimp only [m127Load16StrictOk, M127]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not, hi_topbit_zero_iff]
  have hlo : lo.toNat < 2 ^ 64 := lo.isLt
  have hhi : hi.toNat < 2 ^ 64 := hi.isLt
  have hlo_eq : (lo = 0xffffffffffffffff#64) ↔ lo.toNat = 2 ^ 64 - 1 := by
    constructor
    · intro h; rw [h]; decide
    · intro h; apply BitVec.eq_of_toNat_eq; exact h
  have hhi_eq : (hi = 0x7fffffffffffffff#64) ↔ hi.toNat = 2 ^ 63 - 1 := by
    constructor
    · intro h; rw [h]; decide
    · intro h; apply BitVec.eq_of_toNat_eq; exact h
  rw [hlo_eq, hhi_eq]
  omega

/-! ## Section 4: OM-HELIX-1024 Sponge Capacity & Permutation Bijectivity -/

def HELIX_WIDTH : Nat := 1024
def HELIX_RATE  : Nat := 256
def HELIX_CAP   : Nat := 768

def spongeGroverBits (outBits capBits : Nat) : Nat := min outBits capBits / 2
def spongeBhtBits (outBits capBits : Nat) : Nat := min outBits capBits / 3

theorem helix1024_state_partition :
    HELIX_RATE + HELIX_CAP = HELIX_WIDTH := rfl

theorem helix1024_hash512_quantum_bounds :
    spongeGroverBits 512 HELIX_CAP = 256 ∧ spongeBhtBits 512 HELIX_CAP = 170 := by
  decide

theorem helix1024_tag256_quantum_bounds :
    spongeGroverBits 256 HELIX_CAP = 128 ∧ spongeBhtBits 256 HELIX_CAP = 85 := by
  decide

theorem helix1024_xof768_quantum_bounds :
    spongeGroverBits 768 HELIX_CAP = 384 ∧ spongeBhtBits 768 HELIX_CAP = 256 := by
  decide

def invOdd64 (u : BitVec 64) : BitVec 64 :=
  let x1 := u
  let x2 := x1 * (2#64 - u * x1)
  let x3 := x2 * (2#64 - u * x2)
  let x4 := x3 * (2#64 - u * x3)
  let x5 := x4 * (2#64 - u * x4)
  x5 * (2#64 - u * x5)

theorem bv64_sub_mul (a b c : BitVec 64) : (a - b) * c = a * c - b * c := by
  rw [BitVec.mul_comm, BitVec.mul_sub, BitVec.mul_comm c a, BitVec.mul_comm c b]

theorem newton_step_err (u x : BitVec 64) :
    1#64 - u * (x * (2#64 - u * x)) = (1#64 - u * x) * (1#64 - u * x) := by
  have h1 : u * (x * (2#64 - u * x)) = (u * x) * (2#64 - u * x) := by
    rw [BitVec.mul_assoc]
  rw [h1]
  generalize u * x = t
  rw [BitVec.mul_sub, bv64_sub_mul, BitVec.mul_sub, BitVec.mul_sub,
      BitVec.one_mul, BitVec.one_mul, BitVec.mul_one]
  have h2 : t * 2#64 = t + t := by
    have : 2#64 = 1#64 + 1#64 := rfl
    rw [this, BitVec.mul_add, BitVec.mul_one]
  rw [h2]
  have hsub : ∀ a b c : BitVec 64, a - (b - c) = a - b + c := by
    intro a b c
    rw [BitVec.sub_eq_add_neg a (b - c), BitVec.neg_sub, ← BitVec.add_assoc,
        ← BitVec.sub_eq_add_neg]
  rw [hsub, hsub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.neg_add, BitVec.sub_eq_add_neg, ← BitVec.add_assoc]

theorem bv64_sq_dvd (e : BitVec 64) (k : Nat) (hk : 2 ^ k ∣ e.toNat) :
    2 ^ (min 64 (2 * k)) ∣ (e * e).toNat := by
  rcases hk with ⟨q, hq⟩
  rw [BitVec.toNat_mul, hq]
  have hsq : (2 ^ k * q) * (2 ^ k * q) = 2 ^ (2 * k) * (q * q) := by
    have : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← Nat.pow_add]; congr 1; omega
    calc (2 ^ k * q) * (2 ^ k * q) = (2 ^ k * 2 ^ k) * (q * q) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm q (2 ^ k) q, ← Nat.mul_assoc]
      _ = 2 ^ (2 * k) * (q * q) := by rw [this]
  rw [hsq]
  have h1 : 2 ^ (min 64 (2 * k)) ∣ 2 ^ (2 * k) := Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)
  have h2 : 2 ^ (min 64 (2 * k)) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)
  exact (Nat.dvd_mod_iff h2).mpr (Nat.dvd_trans h1 (Nat.dvd_mul_right _ _))

theorem odd_mul_invOdd64 (b : BitVec 64) :
    (1#64 + (b <<< 1)) * invOdd64 (1#64 + (b <<< 1)) = 1#64 := by
  dsimp only [invOdd64]
  have hu_odd : (1#64 + (b <<< 1)).toNat % 2 = 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft]
    have hsh : b.toNat <<< 1 = b.toNat * 2 := by simp [Nat.shiftLeft_eq]
    rw [hsh]
    omega
  generalize 1#64 + (b <<< 1) = u at hu_odd ⊢
  have he1_4 : 2 ^ 2 ∣ (1#64 - u * u).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h4 : u.toNat % 4 = 1 ∨ u.toNat % 4 = 3 := by omega
    have hsq4 : (u.toNat * u.toNat) % 4 = 1 := by
      rw [Nat.mul_mod]
      rcases h4 with h | h <;> rw [h] <;> decide
    omega
  let x1 := u
  let x2 := x1 * (2#64 - u * x1)
  let x3 := x2 * (2#64 - u * x2)
  let x4 := x3 * (2#64 - u * x3)
  let x5 := x4 * (2#64 - u * x4)
  let x6 := x5 * (2#64 - u * x5)
  have h2b : 2 ^ 4 ∣ (1#64 - u * x2).toNat := by
    change 2 ^ (min 64 (2 * 2)) ∣ (1#64 - u * (x1 * (2#64 - u * x1))).toNat
    rw [newton_step_err u x1]; exact bv64_sq_dvd _ 2 he1_4
  have h3b : 2 ^ 8 ∣ (1#64 - u * x3).toNat := by
    change 2 ^ (min 64 (2 * 4)) ∣ (1#64 - u * (x2 * (2#64 - u * x2))).toNat
    rw [newton_step_err u x2]; exact bv64_sq_dvd _ 4 h2b
  have h4b : 2 ^ 16 ∣ (1#64 - u * x4).toNat := by
    change 2 ^ (min 64 (2 * 8)) ∣ (1#64 - u * (x3 * (2#64 - u * x3))).toNat
    rw [newton_step_err u x3]; exact bv64_sq_dvd _ 8 h3b
  have h5b : 2 ^ 32 ∣ (1#64 - u * x5).toNat := by
    change 2 ^ (min 64 (2 * 16)) ∣ (1#64 - u * (x4 * (2#64 - u * x4))).toNat
    rw [newton_step_err u x4]; exact bv64_sq_dvd _ 16 h4b
  have h6b : 2 ^ 64 ∣ (1#64 - u * x6).toNat := by
    change 2 ^ (min 64 (2 * 32)) ∣ (1#64 - u * (x5 * (2#64 - u * x5))).toNat
    rw [newton_step_err u x5]; exact bv64_sq_dvd _ 32 h5b
  have hzero : (1#64 - u * x6) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have hlt := (1#64 - u * x6).isLt
    rcases h6b with ⟨k, hk⟩
    cases k with
    | zero => simpa using hk
    | succ k' => omega
  have hadd := congrArg (fun z => z + u * x6) hzero
  simpa [BitVec.sub_add_cancel, BitVec.zero_add] using hadd.symm

def oddMix (a b : BitVec 64) : BitVec 64 := a + b + ((a * b) <<< 1)
def oddUnmix (y b : BitVec 64) : BitVec 64 := (y - b) * invOdd64 (1#64 + (b <<< 1))

theorem oddMix_eq_affine (a b : BitVec 64) :
    oddMix a b = a * (1#64 + (b <<< 1)) + b := by
  dsimp only [oddMix]
  have hsh : ∀ x : BitVec 64, x <<< 1 = x + x := by
    intro x
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add]
    have : x.toNat <<< 1 = x.toNat * 2 := by simp [Nat.shiftLeft_eq]
    rw [this]; congr 1; omega
  rw [hsh (a * b), hsh b, BitVec.mul_add, BitVec.mul_one, BitVec.mul_add]
  ac_rfl

theorem odd_group_bijective (b : BitVec 64) :
    IsBijective (fun a : BitVec 64 => oddMix a b) := by
  have hL : ∀ a, oddUnmix (oddMix a b) b = a := fun a => by
    dsimp only [oddUnmix]
    rw [oddMix_eq_affine, BitVec.add_sub_cancel, BitVec.mul_assoc, odd_mul_invOdd64, BitVec.mul_one]
  have hR : ∀ y, oddMix (oddUnmix y b) b = y := fun y => by
    dsimp only [oddUnmix]
    rw [oddMix_eq_affine, BitVec.mul_assoc, BitVec.mul_comm (invOdd64 _) _, odd_mul_invOdd64,
        BitVec.mul_one, BitVec.sub_add_cancel]
  exact ⟨fun _ _ h => by simpa [hL] using congrArg (fun z => oddUnmix z b) h,
         fun y => ⟨oddUnmix y b, hR y⟩⟩

abbrev State16 := Fin 16 → BitVec 64

def toffoliLayer (s : State16) : State16 := fun i =>
  match i.val with
  | 0  => s 0  ^^^ (s 5  &&& s 10)
  | 4  => s 4  ^^^ (s 9  &&& s 14)
  | 8  => s 8  ^^^ (s 13 &&& s 2)
  | 12 => s 12 ^^^ (s 1  &&& s 6)
  | _  => s i

theorem bv64_xor_cancel (x y : BitVec 64) : (x ^^^ y) ^^^ y = x := by
  ext i; simp

theorem toffoli_involutive (s : State16) : toffoliLayer (toffoliLayer s) = s := by
  funext ⟨v, hv⟩
  match v with
  | 0 => dsimp [toffoliLayer]; exact bv64_xor_cancel _ _
  | 4 => dsimp [toffoliLayer]; exact bv64_xor_cancel _ _
  | 8 => dsimp [toffoliLayer]; exact bv64_xor_cancel _ _
  | 12 => dsimp [toffoliLayer]; exact bv64_xor_cancel _ _
  | 1 | 2 | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 13 | 14 | 15 => rfl
  | n + 16 => omega

/-! ## Section 5: HALT-SEAL Fail-Stop Vault Safety & Downgrade Exclusion -/

structure VaultState where
  halted    : Bool
  seq       : Nat
  padCursor : Nat
  padTotal  : Nat
  deriving Repr, DecidableEq

inductive VaultEvent where
  | seal     (needBytes : Nat)
  | openOk   (frameSeq : Nat)
  | tamperBit
  | faultMismatch
  | katFail
  deriving Repr, DecidableEq

def vaultStep (s : VaultState) (ev : VaultEvent) : VaultState × Bool × Option (Nat × Nat) :=
  if s.halted then
    (s, false, none)
  else
    match ev with
    | .seal need =>
      if s.padCursor + need ≤ s.padTotal ∧ need > 0 then
        ({ s with seq := s.seq + 1, padCursor := s.padCursor + need },
         false, some (s.padCursor, s.padCursor + need))
      else
        ({ s with halted := true }, false, none)
    | .openOk frameSeq =>
      if frameSeq > s.seq then
        ({ s with seq := frameSeq }, true, none)
      else
        ({ s with halted := true }, false, none)
    | .tamperBit => ({ s with halted := true }, false, none)
    | .faultMismatch => ({ s with halted := true }, false, none)
    | .katFail => ({ s with halted := true }, false, none)

theorem halt_latch_absorbing (s : VaultState) (ev : VaultEvent) (h : s.halted = true) :
    let r := vaultStep s ev
    r.1.halted = true ∧ r.2.1 = false ∧ r.2.2 = none := by
  simp [vaultStep, h]

theorem pad_disjoint_monotonic (s : VaultState) (ev : VaultEvent) :
    let r := vaultStep s ev
    s.padCursor ≤ r.1.padCursor ∧
    (∀ lo hi, r.2.2 = some (lo, hi) →
      lo = s.padCursor ∧ hi = r.1.padCursor ∧ lo < hi ∧ hi ≤ s.padTotal) := by
  by_cases hh : s.halted = true
  · simp [vaultStep, hh]
  · have hf : s.halted = false := by cases h : s.halted <;> simp_all
    match ev with
    | .seal need =>
      simp only [vaultStep, hf, Bool.false_eq_true, ↓reduceIte]
      split
      · next hcond =>
        dsimp only
        refine ⟨by omega, ?_⟩
        intro lo hi heq
        injection heq with hpair
        have hlo : lo = s.padCursor := (congrArg Prod.fst hpair).symm
        have hhi : hi = s.padCursor + need := (congrArg Prod.snd hpair).symm
        omega
      · simp
    | .openOk _ =>
      simp only [vaultStep, hf, Bool.false_eq_true, ↓reduceIte]
      split <;> simp
    | .tamperBit => simp [vaultStep, hf]
    | .faultMismatch => simp [vaultStep, hf]
    | .katFail => simp [vaultStep, hf]

def runTrace (s : VaultState) : List VaultEvent → VaultState × Bool
  | [] => (s, false)
  | ev :: rest =>
    let r := vaultStep s ev
    let tail := runTrace r.1 rest
    (tail.1, r.2.1 || tail.2)

theorem halted_trace_never_releases (s : VaultState) (evs : List VaultEvent)
    (h : s.halted = true) :
    (runTrace s evs).1.halted = true ∧ (runTrace s evs).2 = false := by
  induction evs generalizing s with
  | nil => simp [runTrace, h]
  | cons ev rest ih =>
    have hstep := halt_latch_absorbing s ev h
    simp only [runTrace]
    have htail := ih (vaultStep s ev).1 hstep.1
    simp [hstep.2.1, htail]

def policyAllowsMode (policy mode : Nat) : Bool :=
  if policy = 0 then
    decide (mode = 1 ∨ mode = 2)
  else
    decide (policy = mode)

theorem policy_it_required_blocks_pq (policy mode : Nat)
    (hp : policy ≤ 2) (hallow : policyAllowsMode policy mode = true) :
    mode ≠ 3 ∧ (mode = 1 ∨ mode = 2) := by
  dsimp only [policyAllowsMode] at hallow
  split at hallow
  · simp only [decide_eq_true_eq] at hallow
    omega
  · simp only [decide_eq_true_eq] at hallow
    omega

theorem seq_u64_step_strict_mono (cur : Nat) (h : cur < 2 ^ 64 - 1) :
    (cur + 1) % 2 ^ 64 = cur + 1 ∧ cur < (cur + 1) % 2 ^ 64 := by
  have hlt : cur + 1 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

theorem parse_dec_u63_step_safe (v d : Nat)
    (hd : d ≤ 9) (hv : v ≤ 922337203685477580) (hedge : v = 922337203685477580 → d ≤ 7) :
    v * 10 + d < 2 ^ 63 := by
  by_cases heq : v = 922337203685477580
  · have hd7 := hedge heq
    subst heq
    omega
  · omega

/-! ## Section 6: Broken-Model Negative Controls (Non-Vacuity Witnesses) -/

/-- NC1: Reusing an OTP pad across two messages exposes `m1 ^^^ m2` directly. -/
theorem neg_ctrl_two_time_pad_leaks_msg_diff :
    (0x41424344#32 ^^^ 0xdeadbeef#32) ^^^ (0x41424345#32 ^^^ 0xdeadbeef#32) = 0x00000001#32 := by
  decide

/-- NC2: A 1-bit ALU fault between Horner and Estrin evaluators is detected over M127. -/
theorem neg_ctrl_estrin_fault_detected :
    estrinPair 0 0 [12345, 67890, 11111] 98765 % M127 ≠
    (horner [12345, 67890, 11111] 98765 + 1) % M127 := by
  decide

/-- NC3: Strict M127 wire decoder rejects both exact modulus `M127` and top-bit-set values. -/
theorem neg_ctrl_noncanonical_m127_rejected :
    m127Load16StrictOk 0xffffffffffffffff#64 0x7fffffffffffffff#64 = false ∧
    m127Load16StrictOk 0x0000000000000000#64 0x8000000000000000#64 = false := by
  decide

/-- NC4: IT-required vault policies (0, 1, 2) strictly reject PQ_SPONGE (mode=3) wire downgrade. -/
theorem neg_ctrl_pq_downgrade_blocked_by_it_policy :
    policyAllowsMode 0 3 = false ∧
    policyAllowsMode 1 3 = false ∧
    policyAllowsMode 2 3 = false := by
  decide

def brokenVaultStep (s : VaultState) (ev : VaultEvent) : VaultState × Bool :=
  match ev with
  | .openOk fseq => if fseq > s.seq then ({ s with seq := fseq }, true) else (s, false)
  | .tamperBit => ({ s with halted := true }, false)
  | _ => (s, false)

/-- NC5: A broken vault that fails to enforce the absorbing HALT latch leaks plaintext after tamper. -/
theorem neg_ctrl_broken_vault_leaks_after_tamper :
    let s0 : VaultState := ⟨false, 0, 0, 1024⟩
    let s1 := (brokenVaultStep s0 .tamperBit).1
    s1.halted = true ∧ (brokenVaultStep s1 (.openOk 1)).2 = true := by
  decide

/-- NC6: Unchecked `u64` sequence increment wraps `2^64 - 1` back to `0`, breaking monotonicity. -/
theorem neg_ctrl_seq_u64_wrap_unsafe :
    ((2 ^ 64 - 1) + 1) % 2 ^ 64 = 0 := by
  decide

/-- NC7: Short 256-bit `Tag_B` Grover security (128 b) is strictly below capacity ceiling `c/2 = 384` b. -/
theorem neg_ctrl_sponge_short_tag_capped_by_n :
    spongeGroverBits 256 HELIX_CAP < HELIX_CAP / 2 ∧
    spongeBhtBits 256 HELIX_CAP < HELIX_CAP / 3 := by
  decide

/-- NC8: Composite modulus `15` admits nonzero zero-divisors (`3 * 5 % 15 = 0`), breaking deterministic single-block catch. -/
theorem neg_ctrl_composite_modulus_zero_divisor :
    3 % 15 ≠ 0 ∧ 5 % 15 ≠ 0 ∧ (3 * 5) % 15 = 0 := by
  decide

/-! ## Axiom Audit (Zero sorry, Zero native_decide, Standard Core Axioms Only) -/

#print axioms otp_bijective
#print axioms otp_unique_key
#print axioms otp_two_time_pad_xor_eq_msg_xor
#print axioms dm127_single_block_nonzero
#print axioms single_bit_not_dvd_m127
#print axioms dm127_frame_degree_max_frame
#print axioms dm127_conservative_bound_lt_inv_225
#print axioms dm127_uniform_bound_lt_inv_229
#print axioms AField.poly_roots_le_degree
#print axioms AField.shamir_t2_perfect_secrecy
#print axioms horner_eq_estrin_mod
#print axioms limb5_cols_lt_u64
#print axioms m127_strict_decode_iff_canonical
#print axioms helix1024_state_partition
#print axioms helix1024_hash512_quantum_bounds
#print axioms helix1024_tag256_quantum_bounds
#print axioms helix1024_xof768_quantum_bounds
#print axioms odd_group_bijective
#print axioms toffoli_involutive
#print axioms halt_latch_absorbing
#print axioms pad_disjoint_monotonic
#print axioms halted_trace_never_releases
#print axioms policy_it_required_blocks_pq
#print axioms seq_u64_step_strict_mono
#print axioms parse_dec_u63_step_safe
#print axioms neg_ctrl_two_time_pad_leaks_msg_diff
#print axioms neg_ctrl_estrin_fault_detected
#print axioms neg_ctrl_noncanonical_m127_rejected
#print axioms neg_ctrl_pq_downgrade_blocked_by_it_policy
#print axioms neg_ctrl_broken_vault_leaks_after_tamper
#print axioms neg_ctrl_seq_u64_wrap_unsafe
#print axioms neg_ctrl_sponge_short_tag_capped_by_n
#print axioms neg_ctrl_composite_modulus_zero_divisor

end OmegaAegisPostPnpLaw
