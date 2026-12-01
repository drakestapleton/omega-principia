/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/DiscreteQuantumTurLaw.lean -- Kernel-Verified Lean 4.36.0 Formal Proofs
  for the OMSC01 Discrete-Time & Rational Coherent-Kraus TUR Breakdown Collider.
  Zero imports, zero Mathlib, zero sorry, zero native_decide, strictly standard core axioms.

  Model-to-system link:
    Models the universal 5th-order classical sub-third discrete-time TUR law
    (A <= 1/3 => Q_cl >= 2 with O(x^4) quartic flatness), exact rational real_givens
    collision models rat_A and rat_B (CPTP completeness, steady state, Drazin Var/RelVar),
    the two-tier measurement separation (S_meas,B violates Q >= 2 and Timpanaro, while
    full joint Sagawa-Ueda S_meas,SB restores Q > 2 and Timpanaro), and 5 structural
    broken-model negative controls executed in:
      - src/omsci_discrete_quantum_tur_collider.om
-/

namespace DiscreteQuantumTurLaw

/-! ## 1. Self-Contained Constructive Rational Kernel (`Q`) -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq

def qOfInt (n : Int) : Q := ⟨n, 1, by decide⟩
def qOfNat (n : Nat) : Q := ⟨(n : Int), 1, by decide⟩

def qNorm (a : Q) : Q :=
  let g := Nat.gcd a.num.natAbs a.den
  if hg : 0 < g then
    ⟨a.num / (g : Int), a.den / g, Nat.div_pos (Nat.le_of_dvd a.den_pos (Nat.gcd_dvd_right a.num.natAbs a.den)) hg⟩
  else a

def qAddRaw (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qSubRaw (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qMulRaw (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qNeg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def qDivPos (a b : Q) (hb : 0 < b.num) : Q :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat, Nat.mul_pos a.den_pos (by omega)⟩

def qDivNZ (a b : Q) (hb : b.num ≠ 0) : Q :=
  if hpos : 0 < b.num then
    ⟨a.num * (b.den : Int), a.den * b.num.toNat, Nat.mul_pos a.den_pos (by omega)⟩
  else
    ⟨-(a.num * (b.den : Int)), a.den * (-b.num).toNat, Nat.mul_pos a.den_pos (by omega)⟩

def qPowRaw (x : Q) : Nat → Q
  | 0 => qOfNat 1
  | k + 1 => qMulRaw (qPowRaw x k) x

def qAdd (a b : Q) : Q := qNorm (qAddRaw a b)
def qSub (a b : Q) : Q := qNorm (qSubRaw a b)
def qMul (a b : Q) : Q := qNorm (qMulRaw a b)
def qDiv (a b : Q) (hb : b.num ≠ 0) : Q := qNorm (qDivNZ a b hb)
def qPow (x : Q) : Nat → Q
  | 0 => qOfNat 1
  | k + 1 => qMul (qPow x k) x

def Q.eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def Q.le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def Q.lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

infixl:50 " ==ᵥ " => Q.eqv

instance (a b : Q) : Decidable (Q.eqv a b) := inferInstanceAs (Decidable (_ = _))
instance (a b : Q) : Decidable (Q.le a b) := inferInstanceAs (Decidable (_ ≤ _))
instance (a b : Q) : Decidable (Q.lt a b) := inferInstanceAs (Decidable (_ < _))

theorem q_den_int_pos (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos
  omega

theorem q_eqv_symm {a b : Q} (h : a ==ᵥ b) : b ==ᵥ a := h.symm

theorem q_lt_asymm {a b : Q} (h1 : Q.lt a b) (h2 : Q.lt b a) : False := by
  unfold Q.lt at h1 h2
  omega

theorem q_lt_of_lt_of_le {a b c : Q} (h1 : Q.lt a b) (h2 : Q.le b c) : Q.lt a c := by
  unfold Q.lt Q.le at *
  have ha := Int.le_of_lt (q_den_int_pos a)
  have hb := q_den_int_pos b
  have hc := q_den_int_pos c
  have m1 := Int.mul_lt_mul_of_pos_right h1 hc
  have m2 := Int.mul_le_mul_of_nonneg_right h2 ha
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have m3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hb)

theorem q_le_of_lt {a b : Q} (h : Q.lt a b) : Q.le a b := by
  unfold Q.lt Q.le at *
  omega

theorem q_lt_of_le_of_lt {a b c : Q} (h1 : Q.le a b) (h2 : Q.lt b c) : Q.lt a c := by
  unfold Q.lt Q.le at *
  have ha := Int.le_of_lt (q_den_int_pos a)
  have hb := q_den_int_pos b
  have hc := q_den_int_pos c
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 := Int.mul_lt_mul_of_pos_right h2 (q_den_int_pos a)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have m3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hb)

theorem q_le_trans {a b c : Q} (h1 : Q.le a b) (h2 : Q.le b c) : Q.le a c := by
  unfold Q.le at *
  have ha := Int.le_of_lt (q_den_int_pos a)
  have hb := q_den_int_pos b
  have hc := Int.le_of_lt (q_den_int_pos c)
  have m1 := Int.mul_le_mul_of_nonneg_right h1 hc
  have m2 := Int.mul_le_mul_of_nonneg_right h2 ha
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have m3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.le_of_mul_le_mul_right m3 hb

theorem q_lt_of_eqv_of_lt {a b c : Q} (he : a ==ᵥ b) (h : Q.lt b c) : Q.lt a c := by
  unfold Q.eqv Q.lt at *
  have ha := q_den_int_pos a
  have hb := q_den_int_pos b
  have hc := q_den_int_pos c
  have m1 : a.num * (b.den : Int) * (c.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by rw [he]
  have m2 := Int.mul_lt_mul_of_pos_right h ha
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have m3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hb)

theorem q_lt_of_lt_of_eqv {a b c : Q} (h : Q.lt a b) (he : b ==ᵥ c) : Q.lt a c := by
  unfold Q.eqv Q.lt at *
  have ha := q_den_int_pos a
  have hb := q_den_int_pos b
  have hc := q_den_int_pos c
  have m1 := Int.mul_lt_mul_of_pos_right h hc
  have m2 : b.num * (c.den : Int) * (a.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by rw [he]
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have m3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hb)

theorem q_le_of_eqv_of_le {a b c : Q} (he : a ==ᵥ b) (h : Q.le b c) : Q.le a c := by
  unfold Q.eqv Q.le at *
  have ha := Int.le_of_lt (q_den_int_pos a)
  have hb := q_den_int_pos b
  have m1 : a.num * (b.den : Int) * (c.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by rw [he]
  have m2 := Int.mul_le_mul_of_nonneg_right h ha
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have m3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.le_of_mul_le_mul_right m3 hb

theorem q_le_of_le_of_eqv {a b c : Q} (h : Q.le a b) (he : b ==ᵥ c) : Q.le a c := by
  unfold Q.eqv Q.le at *
  have ha := Int.le_of_lt (q_den_int_pos a)
  have hb := q_den_int_pos b
  have hc := Int.le_of_lt (q_den_int_pos c)
  have m1 := Int.mul_le_mul_of_nonneg_right h hc
  have m2 : b.num * (c.den : Int) * (a.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by rw [he]
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have m3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.le_of_mul_le_mul_right m3 hb

theorem qAddRaw_nonneg {a b : Q} (ha : Q.le (qOfNat 0) a) (hb : Q.le (qOfNat 0) b) :
    Q.le (qOfNat 0) (qAddRaw a b) := by
  unfold Q.le qOfNat qAddRaw at *
  simp at *
  have h1 : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg (by omega) (Int.le_of_lt (q_den_int_pos b))
  have h2 : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg (by omega) (Int.le_of_lt (q_den_int_pos a))
  omega

theorem qAddRaw_le_left {a b : Q} (hb : Q.le (qOfNat 0) b) : Q.le a (qAddRaw a b) := by
  unfold Q.le qOfNat qAddRaw at *
  simp at *
  have ha_pos := Int.le_of_lt (q_den_int_pos a)
  have h1 : 0 ≤ b.num * (a.den : Int) * (a.den : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) ha_pos) ha_pos
  have e1 : a.num * ((a.den : Int) * (b.den : Int)) = a.num * (b.den : Int) * (a.den : Int) := by ac_rfl
  have e2 : (a.num * (b.den : Int) + b.num * (a.den : Int)) * (a.den : Int) =
      a.num * (b.den : Int) * (a.den : Int) + b.num * (a.den : Int) * (a.den : Int) :=
    Int.add_mul _ _ _
  push_cast
  rw [e1, e2]
  omega

theorem qMulRaw_pos {a b : Q} (ha : Q.lt (qOfNat 0) a) (hb : Q.lt (qOfNat 0) b) :
    Q.lt (qOfNat 0) (qMulRaw a b) := by
  unfold Q.lt qOfNat qMulRaw at *; simp at *
  exact Int.mul_pos (by omega) (by omega)

theorem qMulRaw_nonneg {a b : Q} (ha : Q.le (qOfNat 0) a) (hb : Q.le (qOfNat 0) b) :
    Q.le (qOfNat 0) (qMulRaw a b) := by
  unfold Q.le qOfNat qMulRaw at *; simp at *
  exact Int.mul_nonneg (by omega) (by omega)

theorem qDivPos_pos {a b : Q} (ha : Q.lt (qOfNat 0) a) (hb : 0 < b.num) :
    Q.lt (qOfNat 0) (qDivPos a b hb) := by
  unfold Q.lt qOfNat qDivPos at *; simp at *
  exact Int.mul_pos (by omega) (q_den_int_pos b)

theorem qDivPos_nonneg {a b : Q} (ha : Q.le (qOfNat 0) a) (hb : 0 < b.num) :
    Q.le (qOfNat 0) (qDivPos a b hb) := by
  unfold Q.le qOfNat qDivPos at *; simp at *
  exact Int.mul_nonneg (by omega) (Int.le_of_lt (q_den_int_pos b))

theorem qPowRaw_pos {x : Q} (hx : Q.lt (qOfNat 0) x) : ∀ k : Nat, Q.lt (qOfNat 0) (qPowRaw x k)
  | 0 => by unfold Q.lt qOfNat qPowRaw; decide
  | k + 1 => qMulRaw_pos (qPowRaw_pos hx k) hx

theorem qPowRaw_nonneg {x : Q} (hx : Q.le (qOfNat 0) x) : ∀ k : Nat, Q.le (qOfNat 0) (qPowRaw x k)
  | 0 => by unfold Q.le qOfNat qPowRaw; decide
  | k + 1 => qMulRaw_nonneg (qPowRaw_nonneg hx k) hx

theorem qMulRaw_le_mul_pos {a b c d : Q}
    (ha : Q.le (qOfNat 0) a) (hc : Q.le (qOfNat 0) c)
    (hab : Q.le a b) (hcd : Q.le c d) :
    Q.le (qMulRaw a c) (qMulRaw b d) := by
  unfold Q.le qOfNat qMulRaw at *; simp at *
  have ha0 : 0 ≤ a.num := by omega
  have hc0 : 0 ≤ c.num := by omega
  have hb0 : 0 ≤ b.num :=
    Int.nonneg_of_mul_nonneg_left (Int.le_trans (Int.mul_nonneg ha0 (Int.le_of_lt (q_den_int_pos b))) hab) (q_den_int_pos a)
  have m1 := Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc0 (Int.le_of_lt (q_den_int_pos d)))
  have m2 := Int.mul_le_mul_of_nonneg_left hcd (Int.mul_nonneg hb0 (Int.le_of_lt (q_den_int_pos a)))
  have m12 := Int.le_trans m1 m2
  push_cast
  have e1 : a.num * c.num * ((b.den : Int) * (d.den : Int)) = a.num * (b.den : Int) * (c.num * (d.den : Int)) := by ac_rfl
  have e2 : b.num * d.num * ((a.den : Int) * (c.den : Int)) = b.num * (a.den : Int) * (d.num * (c.den : Int)) := by ac_rfl
  omega

theorem qMulRaw_lt_mul_pos {a b c d : Q}
    (ha : Q.lt (qOfNat 0) a) (hc : Q.lt (qOfNat 0) c)
    (hab : Q.lt a b) (hcd : Q.le c d) :
    Q.lt (qMulRaw a c) (qMulRaw b d) := by
  unfold Q.lt Q.le qOfNat qMulRaw at *; simp at *
  have hc0 : 0 < c.num := by omega
  have hb0 : 0 < b.num :=
    Int.pos_of_mul_pos_left (Int.lt_trans (Int.mul_pos (by omega) (q_den_int_pos b)) hab) (q_den_int_pos a)
  have m1 := Int.mul_lt_mul_of_pos_right hab (Int.mul_pos hc0 (q_den_int_pos d))
  have m2 := Int.mul_le_mul_of_nonneg_left hcd (Int.le_of_lt (Int.mul_pos hb0 (q_den_int_pos a)))
  have m12 := Int.lt_of_lt_of_le m1 m2
  push_cast
  have e1 : a.num * c.num * ((b.den : Int) * (d.den : Int)) = a.num * (b.den : Int) * (c.num * (d.den : Int)) := by ac_rfl
  have e2 : b.num * d.num * ((a.den : Int) * (c.den : Int)) = b.num * (a.den : Int) * (d.num * (c.den : Int)) := by ac_rfl
  omega

theorem qSubRaw_ge_of_le {a b c : Q} (hbc : Q.le b c) :
    Q.le (qSubRaw a c) (qSubRaw a b) := by
  unfold Q.le qSubRaw at *
  have ha := Int.le_of_lt (q_den_int_pos a)
  push_cast
  have mul_bc : b.num * (c.den : Int) * (a.den : Int) * (a.den : Int) ≤
      c.num * (b.den : Int) * (a.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hbc ha) ha
  have lhs_e : (a.num * (c.den : Int) - c.num * (a.den : Int)) * ((a.den : Int) * (b.den : Int)) =
      a.num * (c.den : Int) * (a.den : Int) * (b.den : Int) - c.num * (b.den : Int) * (a.den : Int) * (a.den : Int) := by
    rw [Int.sub_mul]
    congr 1 <;> ac_rfl
  have rhs_e : (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      a.num * (c.den : Int) * (a.den : Int) * (b.den : Int) - b.num * (c.den : Int) * (a.den : Int) * (a.den : Int) := by
    rw [Int.sub_mul]
    congr 1 <;> ac_rfl
  omega

theorem qSubRaw_pos_of_lt {a b : Q} (hab : Q.lt a b) : Q.lt (qOfNat 0) (qSubRaw b a) := by
  unfold Q.lt qOfNat qSubRaw at *; simp at *
  omega

theorem qMulRaw_lt_one_of_lt_one {a b : Q}
    (ha0 : Q.lt (qOfNat 0) a) (ha1 : Q.lt a (qOfNat 1))
    (hb0 : Q.lt (qOfNat 0) b) (hb1 : Q.lt b (qOfNat 1)) :
    Q.lt (qMulRaw a b) (qOfNat 1) := by
  have h1 := qMulRaw_lt_mul_pos ha0 hb0 ha1 (q_le_of_lt hb1)
  have h2 : qMulRaw (qOfNat 1) (qOfNat 1) ==ᵥ qOfNat 1 := by decide
  exact q_lt_of_lt_of_eqv h1 h2

theorem qPowRaw_lt_one {x : Q} (hx0 : Q.lt (qOfNat 0) x) (hx1 : Q.lt x (qOfNat 1)) :
    ∀ k : Nat, 0 < k → Q.lt (qPowRaw x k) (qOfNat 1)
  | 0, hk => by omega
  | 1, _ => by
    have h1 : qPowRaw x 1 ==ᵥ x := by
      unfold qPowRaw Q.eqv qMulRaw
      simp; ac_rfl
    exact q_lt_of_eqv_of_lt h1 hx1
  | k + 2, _ => qMulRaw_lt_one_of_lt_one (qPowRaw_pos hx0 (k + 1)) (qPowRaw_lt_one hx0 hx1 (k + 1) (by omega)) hx0 hx1

/-! ## 2. Pillar I — Universal 5th-Order Classical Discrete-Time TUR & Quartic Flatness -/

/-- Exact 5th-order algebraic identity over Q:
    (1 + x^2/3 + x^4/5) * (1 - x^2/3) ==ᵥ 1 + x^4 * (4 - 3*x^2) / 45 -/
theorem fifth_order_sub_third_identity (x : Q) :
    let x2 := qPowRaw x 2
    let x4 := qPowRaw x 4
    let f5 := qAddRaw (qOfNat 1) (qAddRaw (qDivPos x2 (qOfNat 3) (by decide)) (qDivPos x4 (qOfNat 5) (by decide)))
    let g3 := qSubRaw (qOfNat 1) (qDivPos x2 (qOfNat 3) (by decide))
    let rhs := qAddRaw (qOfNat 1) (qDivPos (qMulRaw x4 (qSubRaw (qOfNat 4) (qMulRaw (qOfNat 3) x2))) (qOfNat 45) (by decide))
    qMulRaw f5 g3 ==ᵥ rhs := by
  intro x2 x4 f5 g3 rhs
  simp only [Q.eqv, f5, g3, rhs, x4, x2, qPowRaw, qAddRaw, qSubRaw, qMulRaw, qDivPos, qOfNat]
  push_cast
  grind

/-- For all x in (0, 1), (1 + x^2/3 + x^4/5) * (1 - x^2/3) > 1 -/
theorem fifth_order_sub_third_strict_gt_one (x : Q)
    (hx0 : Q.lt (qOfNat 0) x) (hx1 : Q.lt x (qOfNat 1)) :
    let x2 := qPowRaw x 2
    let x4 := qPowRaw x 4
    let f5 := qAddRaw (qOfNat 1) (qAddRaw (qDivPos x2 (qOfNat 3) (by decide)) (qDivPos x4 (qOfNat 5) (by decide)))
    let g3 := qSubRaw (qOfNat 1) (qDivPos x2 (qOfNat 3) (by decide))
    Q.lt (qOfNat 1) (qMulRaw f5 g3) := by
  intro x2 x4 f5 g3
  have hx2_pos : Q.lt (qOfNat 0) x2 := qPowRaw_pos hx0 2
  have hx2_lt1 : Q.lt x2 (qOfNat 1) := qPowRaw_lt_one hx0 hx1 2 (by decide)
  have hx4_pos : Q.lt (qOfNat 0) x4 := qPowRaw_pos hx0 4
  have h3x2_lt3 : Q.lt (qMulRaw (qOfNat 3) x2) (qOfNat 3) := by
    unfold Q.lt qOfNat at hx2_lt1
    unfold Q.lt qMulRaw qOfNat
    simp at hx2_lt1 ⊢
    omega
  have h4_sub : Q.lt (qOfNat 0) (qSubRaw (qOfNat 4) (qMulRaw (qOfNat 3) x2)) :=
    qSubRaw_pos_of_lt (q_lt_of_lt_of_le h3x2_lt3 (by decide))
  have hnum_pos : Q.lt (qOfNat 0) (qMulRaw x4 (qSubRaw (qOfNat 4) (qMulRaw (qOfNat 3) x2))) :=
    qMulRaw_pos hx4_pos h4_sub
  have hterm_pos : Q.lt (qOfNat 0)
      (qDivPos (qMulRaw x4 (qSubRaw (qOfNat 4) (qMulRaw (qOfNat 3) x2))) (qOfNat 45) (by decide)) :=
    qDivPos_pos hnum_pos (by decide)
  have hrhs_gt1 : Q.lt (qOfNat 1)
      (qAddRaw (qOfNat 1) (qDivPos (qMulRaw x4 (qSubRaw (qOfNat 4) (qMulRaw (qOfNat 3) x2))) (qOfNat 45) (by decide))) := by
    unfold Q.lt qAddRaw qOfNat at *
    simp at *
    have hd : (0 : Int) < (qDivPos (qMulRaw x4 (qSubRaw (qOfNat 4) (qMulRaw (qOfNat 3) x2))) (qOfNat 45) (by decide)).den :=
      q_den_int_pos _
    omega
  exact q_lt_of_lt_of_eqv hrhs_gt1 (q_eqv_symm (fifth_order_sub_third_identity x))

/-- Constructive rational Taylor partial sums for atanh(x) -/
def atanhLower (x : Q) : Nat → Q
  | 0 => x
  | n + 1 => qAddRaw (atanhLower x n) (qDivPos (qPowRaw x (2 * n + 3)) (qOfNat (2 * n + 3)) (by unfold qOfNat; simp; omega))

def atanhUpper (x : Q) (N : Nat) (hx : Q.lt (qPowRaw x 2) (qOfNat 1)) : Q :=
  let remDen := qMulRaw (qOfNat (2 * N + 3)) (qSubRaw (qOfNat 1) (qPowRaw x 2))
  have hden : 0 < remDen.num := by
    unfold Q.lt qOfNat at hx
    unfold remDen qMulRaw qSubRaw qOfNat
    simp at hx ⊢
    exact Int.mul_pos (by omega) (by omega)
  qAddRaw (atanhLower x N) (qDivPos (qPowRaw x (2 * N + 3)) remDen hden)

theorem atanhLower_nonneg (x : Q) (hx : Q.le (qOfNat 0) x) : ∀ n : Nat, Q.le (qOfNat 0) (atanhLower x n)
  | 0 => hx
  | n + 1 => by
    unfold atanhLower
    apply qAddRaw_nonneg (atanhLower_nonneg x hx n)
    apply qDivPos_nonneg (qPowRaw_nonneg hx (2 * n + 3))

theorem atanhLower_mono_step (x : Q) (hx : Q.le (qOfNat 0) x) (n : Nat) :
    Q.le (atanhLower x n) (atanhLower x (n + 1)) := by
  simp only [atanhLower]
  apply qAddRaw_le_left
  apply qDivPos_nonneg (qPowRaw_nonneg hx (2 * n + 3))

theorem atanhLower_mono (x : Q) (hx : Q.le (qOfNat 0) x) : ∀ {n m : Nat}, n ≤ m →
    Q.le (atanhLower x n) (atanhLower x m)
  | n, m, hnm => by
    induction hnm with
    | refl => unfold Q.le; exact Int.le_refl _
    | @step k hk ih => exact q_le_trans ih (atanhLower_mono_step x hx k)

theorem atanhLower_le_upper (x : Q) (N : Nat) (hx0 : Q.le (qOfNat 0) x) (hx1 : Q.lt (qPowRaw x 2) (qOfNat 1)) :
    Q.le (atanhLower x N) (atanhUpper x N hx1) := by
  unfold atanhUpper
  apply qAddRaw_le_left
  apply qDivPos_nonneg (qPowRaw_nonneg hx0 (2 * N + 3))

/-- Exact rational N-th order discrete-time TUR product Q_cl(x, A) using atanhLower(x, N) -/
def qClTaylor (x A : Q) (N : Nat) (hx0 : Q.lt (qOfNat 0) x) : Q :=
  have hxpos : 0 < x.num := by
    unfold Q.lt qOfNat at hx0
    simp at hx0
    exact hx0
  qMulRaw (qDivPos (qMulRaw (qOfNat 2) (atanhLower x N)) x hxpos) (qSubRaw (qOfNat 1) (qMulRaw A (qPowRaw x 2)))

/-- Helper identity: (atanhLower x 2) / x ==ᵥ 1 + x^2/3 + x^4/5 -/
theorem atanhLower2_div_x_eqv (x : Q) (hx0 : Q.lt (qOfNat 0) x) :
    have hxpos : 0 < x.num := by unfold Q.lt qOfNat at hx0; simp at hx0; exact hx0
    let x2 := qPowRaw x 2
    let x4 := qPowRaw x 4
    let f5 := qAddRaw (qOfNat 1) (qAddRaw (qDivPos x2 (qOfNat 3) (by decide)) (qDivPos x4 (qOfNat 5) (by decide)))
    qDivPos (atanhLower x 2) x hxpos ==ᵥ f5 := by
  intro hxpos x2 x4 f5
  simp only [Q.eqv, atanhLower, f5, x4, x2, qPowRaw, qAddRaw, qDivPos, qMulRaw, qOfNat]
  have hxto : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (Int.le_of_lt hxpos)
  push_cast
  rw [hxto]
  grind

/-- Main Universal Sub-Third Theorem:
    For all x in (0, 1), 0 < A <= 1/3, and N >= 2: Q_cl^{(N)}(x, A) > 2 -/
theorem classical_sub_third_tur_universal
    (x A : Q) (hx0 : Q.lt (qOfNat 0) x) (hx1 : Q.lt x (qOfNat 1))
    (hA0 : Q.lt (qOfNat 0) A) (hA3 : Q.le A ⟨1, 3, by decide⟩)
    (N : Nat) (hN : 2 ≤ N) :
    Q.lt (qOfNat 2) (qClTaylor x A N hx0) := by
  have hxpos : 0 < x.num := by unfold Q.lt qOfNat at hx0; simp at hx0; exact hx0
  have hx_nonneg : Q.le (qOfNat 0) x := q_le_of_lt hx0
  have hAtanh2_le_N : Q.le (atanhLower x 2) (atanhLower x N) := atanhLower_mono x hx_nonneg hN
  have hdiv_le : Q.le (qDivPos (atanhLower x 2) x hxpos) (qDivPos (atanhLower x N) x hxpos) := by
    unfold Q.le qDivPos at *
    have hxden : (0 : Int) < (x.den : Int) := q_den_int_pos x
    have hxto : (0 : Int) ≤ (x.num.toNat : Int) := by omega
    -- Cross-multiply: (a2.num * x.den) * (aN.den * x.num.toNat) <= (aN.num * x.den) * (a2.den * x.num.toNat)
    push_cast
    have m1 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hAtanh2_le_N (Int.le_of_lt hxden)) hxto
    have e1 : (atanhLower x 2).num * (x.den : Int) * ((atanhLower x N).den * (x.num.toNat : Int)) =
        (atanhLower x 2).num * ((atanhLower x N).den : Int) * (x.den : Int) * (x.num.toNat : Int) := by ac_rfl
    have e2 : (atanhLower x N).num * (x.den : Int) * ((atanhLower x 2).den * (x.num.toNat : Int)) =
        (atanhLower x N).num * ((atanhLower x 2).den : Int) * (x.den : Int) * (x.num.toNat : Int) := by ac_rfl
    omega
  have hf5_eqv := atanhLower2_div_x_eqv x hx0
  have hf5_le : Q.le (qAddRaw (qOfNat 1) (qAddRaw (qDivPos (qPowRaw x 2) (qOfNat 3) (by decide))
      (qDivPos (qPowRaw x 4) (qOfNat 5) (by decide))))
      (qDivPos (atanhLower x N) x hxpos) :=
    q_le_of_eqv_of_le (q_eqv_symm hf5_eqv) hdiv_le
  -- Also 1 - x^2/3 <= 1 - A*x^2 because A <= 1/3 and x^2 > 0
  have hx2_pos : Q.lt (qOfNat 0) (qPowRaw x 2) := qPowRaw_pos hx0 2
  have hAx2_le : Q.le (qMulRaw A (qPowRaw x 2)) (qDivPos (qPowRaw x 2) (qOfNat 3) (by decide)) := by
    have hmul := qMulRaw_le_mul_pos (q_le_of_lt hA0) (q_le_of_lt hx2_pos) hA3 (by unfold Q.le; exact Int.le_refl _)
    have heqv : qMulRaw ⟨1, 3, by decide⟩ (qPowRaw x 2) ==ᵥ qDivPos (qPowRaw x 2) (qOfNat 3) (by decide) := by
      unfold Q.eqv qMulRaw qDivPos qOfNat
      simp; ac_rfl
    exact q_le_trans hmul (by unfold Q.le; unfold Q.eqv at heqv; omega)
  have hg3_le : Q.le (qSubRaw (qOfNat 1) (qDivPos (qPowRaw x 2) (qOfNat 3) (by decide)))
      (qSubRaw (qOfNat 1) (qMulRaw A (qPowRaw x 2))) := qSubRaw_ge_of_le hAx2_le
  -- Positivity of f5 and g3
  have hf5_pos : Q.lt (qOfNat 0)
      (qAddRaw (qOfNat 1) (qAddRaw (qDivPos (qPowRaw x 2) (qOfNat 3) (by decide))
        (qDivPos (qPowRaw x 4) (qOfNat 5) (by decide)))) := by
    have hge1 : Q.le (qOfNat 1)
        (qAddRaw (qOfNat 1) (qAddRaw (qDivPos (qPowRaw x 2) (qOfNat 3) (by decide))
          (qDivPos (qPowRaw x 4) (qOfNat 5) (by decide)))) := by
      apply qAddRaw_le_left
      exact qAddRaw_nonneg (qDivPos_nonneg (qPowRaw_nonneg hx_nonneg 2) _) (qDivPos_nonneg (qPowRaw_nonneg hx_nonneg 4) _)
    exact q_lt_of_lt_of_le (by decide) hge1
  have hx2_lt1 : Q.lt (qPowRaw x 2) (qOfNat 1) := qPowRaw_lt_one hx0 hx1 2 (by decide)
  have hg3_pos : Q.lt (qOfNat 0) (qSubRaw (qOfNat 1) (qDivPos (qPowRaw x 2) (qOfNat 3) (by decide))) := by
    unfold Q.lt qSubRaw qDivPos qOfNat at *
    simp at *
    omega
  have hprod_gt1 := fifth_order_sub_third_strict_gt_one x hx0 hx1
  have hprod_le : Q.le
      (qMulRaw
        (qAddRaw (qOfNat 1) (qAddRaw (qDivPos (qPowRaw x 2) (qOfNat 3) (by decide))
          (qDivPos (qPowRaw x 4) (qOfNat 5) (by decide))))
        (qSubRaw (qOfNat 1) (qDivPos (qPowRaw x 2) (qOfNat 3) (by decide))))
      (qMulRaw (qDivPos (atanhLower x N) x hxpos) (qSubRaw (qOfNat 1) (qMulRaw A (qPowRaw x 2)))) :=
    qMulRaw_le_mul_pos (q_le_of_lt hf5_pos) (q_le_of_lt hg3_pos) hf5_le hg3_le
  have h1_lt : Q.lt (qOfNat 1)
      (qMulRaw (qDivPos (atanhLower x N) x hxpos) (qSubRaw (qOfNat 1) (qMulRaw A (qPowRaw x 2)))) :=
    q_lt_of_lt_of_le hprod_gt1 hprod_le
  have h2y : Q.lt (qOfNat 2) (qClTaylor x A N hx0) := by
    unfold qClTaylor
    unfold Q.lt qMulRaw qDivPos qOfNat at h1_lt ⊢
    push_cast at h1_lt ⊢
    grind
  exact h2y

/-- Quartic flatness at A = 1/3 (N = 3 Taylor):
    qClTaylor x (1/3) 3 ==ᵥ 2 + (8/45)*x^4 + (16/105)*x^6 - (2/21)*x^8 (vanishing x^2 term!) -/
theorem quartic_flatness_at_third (x : Q) (hx0 : Q.lt (qOfNat 0) x) :
    let x4 := qPowRaw x 4
    let x6 := qPowRaw x 6
    let x8 := qPowRaw x 8
    let rhs := qAddRaw (qOfNat 2)
      (qSubRaw (qAddRaw (qMulRaw ⟨8, 45, by decide⟩ x4) (qMulRaw ⟨16, 105, by decide⟩ x6))
               (qMulRaw ⟨2, 21, by decide⟩ x8))
    qClTaylor x ⟨1, 3, by decide⟩ 3 hx0 ==ᵥ rhs := by
  intro x4 x6 x8 rhs
  have hxpos : 0 < x.num := by unfold Q.lt qOfNat at hx0; simp at hx0; exact hx0
  have hxto : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (Int.le_of_lt hxpos)
  simp only [Q.eqv, qClTaylor, atanhLower, rhs, x4, x6, x8, qPowRaw, qAddRaw, qSubRaw, qMulRaw, qDivPos, qOfNat]
  push_cast
  rw [hxto]
  grind

/-! ## 3. Exact 2x2 Matrix & 3-State Superoperator Engine + Constructive Log/Sinh/Tanh Bounds -/

structure Mat2 where
  a00 : Q
  a01 : Q
  a10 : Q
  a11 : Q
  deriving DecidableEq

def mat2Id : Mat2 := ⟨qOfNat 1, qOfNat 0, qOfNat 0, qOfNat 1⟩

def mat2Eqv (A B : Mat2) : Prop :=
  A.a00 ==ᵥ B.a00 ∧ A.a01 ==ᵥ B.a01 ∧ A.a10 ==ᵥ B.a10 ∧ A.a11 ==ᵥ B.a11

instance (A B : Mat2) : Decidable (mat2Eqv A B) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def mat2Mul (A B : Mat2) : Mat2 :=
  ⟨qAdd (qMul A.a00 B.a00) (qMul A.a01 B.a10),
   qAdd (qMul A.a00 B.a01) (qMul A.a01 B.a11),
   qAdd (qMul A.a10 B.a00) (qMul A.a11 B.a10),
   qAdd (qMul A.a10 B.a01) (qMul A.a11 B.a11)⟩

def mat2T (A : Mat2) : Mat2 := ⟨A.a00, A.a10, A.a01, A.a11⟩

def mat2Add (A B : Mat2) : Mat2 :=
  ⟨qAdd A.a00 B.a00, qAdd A.a01 B.a01, qAdd A.a10 B.a10, qAdd A.a11 B.a11⟩

def mat2Scale (c : Q) (A : Mat2) : Mat2 :=
  ⟨qMul c A.a00, qMul c A.a01, qMul c A.a10, qMul c A.a11⟩

def mat2Trace (A : Mat2) : Q := qAdd A.a00 A.a11

structure Vec3 where
  v0 : Q
  v1 : Q
  v2 : Q
  deriving DecidableEq

def vec3Eqv (u v : Vec3) : Prop := u.v0 ==ᵥ v.v0 ∧ u.v1 ==ᵥ v.v1 ∧ u.v2 ==ᵥ v.v2
instance (u v : Vec3) : Decidable (vec3Eqv u v) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def vec3Add (u v : Vec3) : Vec3 := ⟨qAdd u.v0 v.v0, qAdd u.v1 v.v1, qAdd u.v2 v.v2⟩
def vec3Sub (u v : Vec3) : Vec3 := ⟨qSub u.v0 v.v0, qSub u.v1 v.v1, qSub u.v2 v.v2⟩
def vec3Scale (c : Q) (u : Vec3) : Vec3 := ⟨qMul c u.v0, qMul c u.v1, qMul c u.v2⟩
def vec3Trace (u : Vec3) : Q := qAdd u.v0 u.v2

def vec3ToMat2 (v : Vec3) : Mat2 := ⟨v.v0, v.v1, v.v1, v.v2⟩

def applyKraus3 (c : Q) (K : Mat2) (v : Vec3) : Vec3 :=
  let r := mat2Mul K (mat2Mul (vec3ToMat2 v) (mat2T K))
  ⟨qMul c r.a00, qMul c r.a01, qMul c r.a11⟩

def krausGivens (cth sth cph sph : Q) (n m : Nat) : Mat2 :=
  -- U = U_sw(phi) * (R(theta) kron I_2), K_{n,m} = <n|_B U |m>_B
  -- Basis order |00>, |01>, |10>, |11>
  match n, m with
  | 0, 0 => ⟨cth, qNeg sth, qMul cph sth, qMul cph cth⟩
  | 0, 1 => ⟨qOfNat 0, qOfNat 0, qMul sph cth, qMul sph (qNeg sth)⟩
  | 1, 0 => ⟨qMul (qNeg sph) sth, qMul (qNeg sph) cth, qOfNat 0, qOfNat 0⟩
  | _, _ => ⟨qMul cph cth, qMul cph (qNeg sth), sth, cth⟩

def cptpSum (cth sth cph sph q0 q1 : Q) (eps00 : Q) : Mat2 :=
  let k00 := krausGivens cth sth cph sph 0 0
  let k00p : Mat2 := ⟨qAdd k00.a00 eps00, k00.a01, k00.a10, k00.a11⟩
  let k01 := krausGivens cth sth cph sph 0 1
  let k10 := krausGivens cth sth cph sph 1 0
  let k11 := krausGivens cth sth cph sph 1 1
  let t00 := mat2Scale q0 (mat2Mul (mat2T k00p) k00p)
  let t01 := mat2Scale q1 (mat2Mul (mat2T k01) k01)
  let t10 := mat2Scale q0 (mat2Mul (mat2T k10) k10)
  let t11 := mat2Scale q1 (mat2Mul (mat2T k11) k11)
  mat2Add (mat2Add t00 t01) (mat2Add t10 t11)

def superM (cth sth cph sph q0 q1 : Q) (v : Vec3) : Vec3 :=
  let t00 := applyKraus3 q0 (krausGivens cth sth cph sph 0 0) v
  let t01 := applyKraus3 q1 (krausGivens cth sth cph sph 0 1) v
  let t10 := applyKraus3 q0 (krausGivens cth sth cph sph 1 0) v
  let t11 := applyKraus3 q1 (krausGivens cth sth cph sph 1 1) v
  vec3Add (vec3Add t00 t01) (vec3Add t10 t11)

def superMJ (cth sth cph sph q0 q1 : Q) (v : Vec3) : Vec3 :=
  let t10 := applyKraus3 q0 (krausGivens cth sth cph sph 1 0) v
  let t01 := applyKraus3 q1 (krausGivens cth sth cph sph 0 1) v
  vec3Sub t10 t01

def superMJ2 (cth sth cph sph q0 q1 : Q) (v : Vec3) : Vec3 :=
  let t10 := applyKraus3 q0 (krausGivens cth sth cph sph 1 0) v
  let t01 := applyKraus3 q1 (krausGivens cth sth cph sph 0 1) v
  vec3Add t10 t01

/-! ## 4. Canonical Witnesses `rat_A` & `rat_B` Exact Kernel Verification -/

def ratA_cth : Q := ⟨1599, 1601, by decide⟩
def ratA_sth : Q := ⟨80, 1601, by decide⟩
def ratA_cph : Q := ⟨35, 37, by decide⟩
def ratA_sph : Q := ⟨12, 37, by decide⟩
def ratA_q0  : Q := ⟨4, 5, by decide⟩
def ratA_q1  : Q := ⟨1, 5, by decide⟩

def ratA_ss : Vec3 :=
  ⟨⟨20948804, 33536005, by decide⟩,
   ⟨1343160, 6707201, by decide⟩,
   ⟨12587201, 33536005, by decide⟩⟩

def ratA_vsol : Vec3 :=
  ⟨⟨796142438508462886404, 7543345032921591040025, by decide⟩,
   ⟨29967155951892274752, 301733801316863641601, by decide⟩,
   ⟨-796142438508462886404, 7543345032921591040025, by decide⟩⟩

def ratA_anz : Q := ⟨10565453952, 229553954225, by decide⟩
def ratA_meanJ : Q := ⟨138240, 6707201, by decide⟩
def ratA_varJ : Q := ⟨7722669329459020800, 301733801316863641601, by decide⟩
def ratA_relVar : Q := ⟨33518530075777, 556322079744, by decide⟩

def ratA_rhoBp : Mat2 :=
  ⟨⟨26137604, 33536005, by decide⟩, ⟨-1381536, 33536005, by decide⟩,
   ⟨-1381536, 33536005, by decide⟩, ⟨7398401, 33536005, by decide⟩⟩

def ratA_rhoSB00 : Mat2 :=
  ⟨⟨81030416, 167680025, by decide⟩, ⟨1074528, 6707201, by decide⟩,
   ⟨1074528, 6707201, by decide⟩, ⟨49657604, 167680025, by decide⟩⟩

def ratA_rhoSB11 : Mat2 :=
  ⟨⟨23713604, 167680025, by decide⟩, ⟨268632, 6707201, by decide⟩,
   ⟨268632, 6707201, by decide⟩, ⟨13278401, 167680025, by decide⟩⟩

theorem ratA_cptp_exact :
    mat2Eqv (cptpSum ratA_cth ratA_sth ratA_cph ratA_sph ratA_q0 ratA_q1 (qOfNat 0)) mat2Id := by
  decide

theorem ratA_steady_state_exact :
    vec3Eqv (superM ratA_cth ratA_sth ratA_cph ratA_sph ratA_q0 ratA_q1 ratA_ss) ratA_ss ∧
    vec3Trace ratA_ss ==ᵥ qOfNat 1 := by
  decide

theorem ratA_sub_third_activity_and_moments :
    Q.lt ratA_anz ⟨1, 3, by decide⟩ ∧
    vec3Trace (superMJ2 ratA_cth ratA_sth ratA_cph ratA_sph ratA_q0 ratA_q1 ratA_ss) ==ᵥ ratA_anz ∧
    vec3Trace (superMJ ratA_cth ratA_sth ratA_cph ratA_sph ratA_q0 ratA_q1 ratA_ss) ==ᵥ ratA_meanJ ∧
    vec3Eqv
      (vec3Sub ratA_vsol (superM ratA_cth ratA_sth ratA_cph ratA_sph ratA_q0 ratA_q1 ratA_vsol))
      (vec3Sub (superMJ ratA_cth ratA_sth ratA_cph ratA_sph ratA_q0 ratA_q1 ratA_ss) (vec3Scale ratA_meanJ ratA_ss)) ∧
    vec3Trace ratA_vsol ==ᵥ qOfNat 0 ∧
    qSub (qAdd ratA_anz (qMul (qOfNat 2) (vec3Trace (superMJ ratA_cth ratA_sth ratA_cph ratA_sph ratA_q0 ratA_q1 ratA_vsol))))
         (qPow ratA_meanJ 2) ==ᵥ ratA_varJ ∧
    qDiv ratA_varJ (qPow ratA_meanJ 2) (by decide) ==ᵥ ratA_relVar := by
  decide

/-- Compute rho_B', rho_SB,00', rho_SB,11' directly from Kraus operators on rho_ss -/
theorem ratA_rhoSB_blocks_exact :
    let k00 := krausGivens ratA_cth ratA_sth ratA_cph ratA_sph 0 0
    let k01 := krausGivens ratA_cth ratA_sth ratA_cph ratA_sph 0 1
    let k10 := krausGivens ratA_cth ratA_sth ratA_cph ratA_sph 1 0
    let k11 := krausGivens ratA_cth ratA_sth ratA_cph ratA_sph 1 1
    let rho := vec3ToMat2 ratA_ss
    let b00 := mat2Add (mat2Scale ratA_q0 (mat2Mul k00 (mat2Mul rho (mat2T k00))))
                       (mat2Scale ratA_q1 (mat2Mul k01 (mat2Mul rho (mat2T k01))))
    let b11 := mat2Add (mat2Scale ratA_q0 (mat2Mul k10 (mat2Mul rho (mat2T k10))))
                       (mat2Scale ratA_q1 (mat2Mul k11 (mat2Mul rho (mat2T k11))))
    let b01 := mat2Add (mat2Scale ratA_q0 (mat2Mul k00 (mat2Mul rho (mat2T k10))))
                       (mat2Scale ratA_q1 (mat2Mul k01 (mat2Mul rho (mat2T k11))))
    let b10 := mat2T b01
    let rhoBpCalc : Mat2 := ⟨mat2Trace b00, mat2Trace b01, mat2Trace b10, mat2Trace b11⟩
    let purSB := qAdd (qAdd (mat2Trace (mat2Mul b00 b00)) (mat2Trace (mat2Mul b11 b11)))
                      (qMul (qOfNat 2) (mat2Trace (mat2Mul b01 b10)))
    let purProd := qMul (mat2Trace (mat2Mul rho rho)) (qAdd (qPow ratA_q0 2) (qPow ratA_q1 2))
    mat2Eqv b00 ratA_rhoSB00 ∧
    mat2Eqv b11 ratA_rhoSB11 ∧
    mat2Eqv rhoBpCalc ratA_rhoBp ∧
    purSB ==ᵥ purProd := by
  decide

/-! ## 5. Certified Rational Log-Sum & Timpanaro Two-Tier Separation -/

def mat2Disc (M : Mat2) : Q :=
  qAdd (qPow (qSub M.a00 M.a11) 2) (qMul (qOfNat 4) (qMul M.a01 M.a10))

def sqrtBracketOk (M : Mat2) (rLo rHi : Q) : Bool :=
  let d := mat2Disc M
  decide (Q.le (qOfNat 0) rLo) && decide (Q.le (qPow rLo 2) d) && decide (Q.le d (qPow rHi 2))

theorem ratA_sqrt_brackets_certified :
    sqrtBracketOk (vec3ToMat2 ratA_ss) ⟨23589, 50000, by decide⟩ ⟨471781, 1000000, by decide⟩ = true ∧
    sqrtBracketOk ratA_rhoBp ⟨28241, 50000, by decide⟩ ⟨564821, 1000000, by decide⟩ = true ∧
    sqrtBracketOk ratA_rhoSB00 ⟨371037, 1000000, by decide⟩ ⟨185519, 500000, by decide⟩ = true ∧
    sqrtBracketOk ratA_rhoSB11 ⟨25359, 250000, by decide⟩ ⟨101437, 1000000, by decide⟩ = true := by
  decide

/-- Normalized N=6 atanh lower/upper enclosures for x in [0, 1/3] -/
def atanhLoN (x : Q) : Nat → Q
  | 0 => x
  | n + 1 => qAdd (atanhLoN x n) (qDiv (qPow x (2 * n + 3)) (qOfNat (2 * n + 3)) (by unfold qOfNat; simp; omega))

def atanhHiN6 (x : Q) : Q :=
  let denRem := qMul (qOfNat 15) (qSub (qOfNat 1) (qPow x 2))
  if h : denRem.num ≠ 0 then
    qAdd (atanhLoN x 6) (qDiv (qPow x 15) denRem h)
  else qOfNat 1000

def ln2Lo6 : Q := qMul (qOfNat 2) (atanhLoN ⟨1, 3, by decide⟩ 6)
def ln2Hi6 : Q := qMul (qOfNat 2) (atanhHiN6 ⟨1, 3, by decide⟩)

/-- Given p in (0, 1] and k with m = p * 2^k in [1/2, 1], compute -ln(p) bounds -/
def negLnLo (p : Q) (k : Nat) : Q :=
  let m := qMul p (qOfNat (2 ^ k))
  let den := qAdd (qOfNat 1) m
  if h : den.num ≠ 0 then
    let u := qDiv (qSub (qOfNat 1) m) den h
    qAdd (qMul (qOfNat k) ln2Lo6) (qMul (qOfNat 2) (atanhLoN u 6))
  else qOfNat 0

def negLnHi (p : Q) (k : Nat) : Q :=
  let m := qMul p (qOfNat (2 ^ k))
  let den := qAdd (qOfNat 1) m
  if h : den.num ≠ 0 then
    let u := qDiv (qSub (qOfNat 1) m) den h
    qAdd (qMul (qOfNat k) ln2Hi6) (qMul (qOfNat 2) (atanhHiN6 u))
  else qOfNat 1000

/-- Monotone interval enclosure for -p * ln(p) on [pLo, pHi] subset (0, 1] -/
def negPLnPLo (pLo pHi : Q) (kHi : Nat) : Q := qMul pLo (negLnLo pHi kHi)
def negPLnPHi (pLo pHi : Q) (kLo : Nat) : Q := qMul pHi (negLnHi pLo kLo)

def scaleOk (p : Q) (k : Nat) : Bool :=
  let m := qMul p (qOfNat (2 ^ k))
  decide (Q.le ⟨1, 2, by decide⟩ m) && decide (Q.le m (qOfNat 1))

def eig2PlusLo (M : Mat2) (rLo : Q) : Q := qDiv (qAdd (mat2Trace M) rLo) (qOfNat 2) (by decide)
def eig2PlusHi (M : Mat2) (rHi : Q) : Q := qDiv (qAdd (mat2Trace M) rHi) (qOfNat 2) (by decide)
def eig2MinusLo (M : Mat2) (rHi : Q) : Q := qDiv (qSub (mat2Trace M) rHi) (qOfNat 2) (by decide)
def eig2MinusHi (M : Mat2) (rLo : Q) : Q := qDiv (qSub (mat2Trace M) rLo) (qOfNat 2) (by decide)

/-- Hyperbolic rational Taylor bounds (N = 4 -> error < 1e-12 for g < 1) -/
def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

theorem factNat_pos (k : Nat) : 0 < factNat k := by
  induction k with
  | zero => decide
  | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih

def sinhLo (g : Q) : Nat → Q
  | 0 => g
  | n + 1 => qAdd (sinhLo g n) (qDiv (qPow g (2 * n + 3)) (qOfNat (factNat (2 * n + 3)))
      (by unfold qOfNat; have := factNat_pos (2 * n + 3); simp; omega))

def sinhHi4 (g : Q) : Q :=
  let d := qMul (qOfNat (factNat 11)) (qSub (qOfNat 1) (qPow g 2))
  if h : d.num ≠ 0 then qAdd (sinhLo g 4) (qDiv (qPow g 11) d h) else qOfNat 1000

def coshLo (g : Q) : Nat → Q
  | 0 => qOfNat 1
  | n + 1 => qAdd (coshLo g n) (qDiv (qPow g (2 * n + 2)) (qOfNat (factNat (2 * n + 2)))
      (by unfold qOfNat; have := factNat_pos (2 * n + 2); simp; omega))

def coshHi4 (g : Q) : Q :=
  let d := qMul (qOfNat (factNat 10)) (qSub (qOfNat 1) (qPow g 2))
  if h : d.num ≠ 0 then qAdd (coshLo g 4) (qDiv (qPow g 10) d h) else qOfNat 1000

def tanhLo4 (g : Q) : Q :=
  let c := coshHi4 g
  if h : c.num ≠ 0 then qDiv (sinhLo g 4) c h else qOfNat 0

def tanhHi4 (g : Q) : Q :=
  let c := coshLo g 4
  if h : c.num ≠ 0 then qDiv (sinhHi4 g) c h else qOfNat 1000

theorem qNorm_eqv (a : Q) : qNorm a ==ᵥ a := by
  unfold qNorm
  dsimp only
  by_cases hg : 0 < Nat.gcd a.num.natAbs a.den
  · simp only [hg, ↓reduceDIte]
    unfold Q.eqv
    dsimp only
    let g := Nat.gcd a.num.natAbs a.den
    have hg_pos : (0 : Int) < (g : Int) := by omega
    have hd1 : (g : Int) ∣ a.num := Int.natAbs_dvd.mp (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left a.num.natAbs a.den))
    have hd2 : g ∣ a.den := Nat.gcd_dvd_right a.num.natAbs a.den
    have hm1 : a.num / (g : Int) * (g : Int) = a.num := Int.ediv_mul_cancel hd1
    have hm2 : (a.den / g : Nat) * g = a.den := Nat.div_mul_cancel hd2
    have hm2i : ((a.den / g : Nat) : Int) * (g : Int) = (a.den : Int) := by exact_mod_cast hm2
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hg_pos)
    calc
      (a.num / (g : Int)) * (a.den : Int) * (g : Int)
          = (a.num / (g : Int) * (g : Int)) * (a.den : Int) := by ac_rfl
      _ = a.num * (a.den : Int) := by rw [hm1]
      _ = a.num * (((a.den / g : Nat) : Int) * (g : Int)) := by rw [hm2i]
      _ = a.num * ((a.den / g : Nat) : Int) * (g : Int) := by ac_rfl
  · simp only [hg, ↓reduceDIte]
    unfold Q.eqv
    rfl

theorem qAdd_le_qAdd {a b c d : Q} (hab : Q.le a b) (hcd : Q.le c d) :
    Q.le (qAdd a c) (qAdd b d) := by
  have hraw : Q.le (qAddRaw a c) (qAddRaw b d) := by
    unfold Q.le qAddRaw at *
    have hca : (0 : Int) ≤ (c.den : Int) * (d.den : Int) :=
      Int.mul_nonneg (Int.le_of_lt (q_den_int_pos c)) (Int.le_of_lt (q_den_int_pos d))
    have hab' := Int.mul_le_mul_of_nonneg_right hab hca
    have hba : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
      Int.mul_nonneg (Int.le_of_lt (q_den_int_pos a)) (Int.le_of_lt (q_den_int_pos b))
    have hcd' := Int.mul_le_mul_of_nonneg_right hcd hba
    push_cast
    have e1 : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
        a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) +
        c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    have e2 : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
        b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) +
        d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    omega
  exact q_le_of_eqv_of_le (qNorm_eqv _) (q_le_of_le_of_eqv hraw (q_eqv_symm (qNorm_eqv _)))

theorem qSub_le_qSub {a b c d : Q} (hab : Q.le a b) (hdc : Q.le d c) :
    Q.le (qSub a c) (qSub b d) := by
  have hraw : Q.le (qSubRaw a c) (qSubRaw b d) := by
    unfold Q.le qSubRaw at *
    have hcd : (0 : Int) ≤ (c.den : Int) * (d.den : Int) :=
      Int.mul_nonneg (Int.le_of_lt (q_den_int_pos c)) (Int.le_of_lt (q_den_int_pos d))
    have hab' := Int.mul_le_mul_of_nonneg_right hab hcd
    have hba : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
      Int.mul_nonneg (Int.le_of_lt (q_den_int_pos a)) (Int.le_of_lt (q_den_int_pos b))
    have hdc' := Int.mul_le_mul_of_nonneg_right hdc hba
    push_cast
    have e1 : (a.num * (c.den : Int) - c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
        a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) -
        c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.sub_mul]; congr 1 <;> ac_rfl
    have e2 : (b.num * (d.den : Int) - d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
        b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) -
        d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.sub_mul]; congr 1 <;> ac_rfl
    omega
  exact q_le_of_eqv_of_le (qNorm_eqv _) (q_le_of_le_of_eqv hraw (q_eqv_symm (qNorm_eqv _)))

theorem qMul_le_qMul {a b c d : Q}
    (ha : Q.le (qOfNat 0) a) (hc : Q.le (qOfNat 0) c)
    (hab : Q.le a b) (hcd : Q.le c d) :
    Q.le (qMul a c) (qMul b d) :=
  q_le_of_eqv_of_le (qNorm_eqv _)
    (q_le_of_le_of_eqv (qMulRaw_le_mul_pos ha hc hab hcd) (q_eqv_symm (qNorm_eqv _)))

theorem qDiv_pos_le {a b c : Q} (hc : c.num ≠ 0) (hcpos : 0 < c.num) (hab : Q.le a b) :
    Q.le (qDiv a c hc) (qDiv b c hc) := by
  have hraw : Q.le (qDivNZ a c hc) (qDivNZ b c hc) := by
    unfold Q.le at hab
    unfold Q.le qDivNZ
    simp only [hcpos, ↓reduceDIte]
    have hfac : (0 : Int) ≤ (c.den : Int) * (c.num.toNat : Int) :=
      Int.mul_nonneg (Int.le_of_lt (q_den_int_pos c)) (by omega)
    have hm := Int.mul_le_mul_of_nonneg_right hab hfac
    push_cast
    have e1 : a.num * (c.den : Int) * ((b.den : Int) * (c.num.toNat : Int)) =
        a.num * (b.den : Int) * ((c.den : Int) * (c.num.toNat : Int)) := by ac_rfl
    have e2 : b.num * (c.den : Int) * ((a.den : Int) * (c.num.toNat : Int)) =
        b.num * (a.den : Int) * ((c.den : Int) * (c.num.toNat : Int)) := by ac_rfl
    omega
  exact q_le_of_eqv_of_le (qNorm_eqv _) (q_le_of_le_of_eqv hraw (q_eqv_symm (qNorm_eqv _)))

/-- Certified Tier-1 S_meas,B upper bound components for rat_A -/
def ratA_sigHi : Q :=
  let dN := qSub ratA_rhoBp.a11 ratA_q1
  qMul dN (qMul (qOfNat 2) ln2Hi6)

def ratA_sDiagB_hi : Q :=
  qAdd (negPLnPHi ratA_rhoBp.a00 ratA_rhoBp.a00 0) (negPLnPHi ratA_rhoBp.a11 ratA_rhoBp.a11 2)

def ratA_vN_B_lo : Q :=
  let rLo : Q := ⟨28241, 50000, by decide⟩
  let rHi : Q := ⟨564821, 1000000, by decide⟩
  let lpLo := eig2PlusLo ratA_rhoBp rLo
  let lpHi := eig2PlusHi ratA_rhoBp rHi
  let lmLo := eig2MinusLo ratA_rhoBp rHi
  let lmHi := eig2MinusHi ratA_rhoBp rLo
  qAdd (negPLnPLo lpLo lpHi 0) (negPLnPLo lmLo lmHi 2)

def ratA_S_meas_B_hi : Q :=
  qAdd ratA_sigHi (qSub ratA_sDiagB_hi ratA_vN_B_lo)

theorem ratA_S_meas_B_hi_ub : Q.le ratA_S_meas_B_hi ⟨32414, 1000000, by decide⟩ := by
  have h1 : Q.le ratA_sigHi ⟨28573, 1000000, by decide⟩ := by decide
  have h2 : Q.le ratA_sDiagB_hi ⟨527680, 1000000, by decide⟩ := by decide
  have h3 : Q.le ⟨523839, 1000000, by decide⟩ ratA_vN_B_lo := by decide
  have hsub : Q.le (qSub ratA_sDiagB_hi ratA_vN_B_lo)
      (qSub ⟨527680, 1000000, by decide⟩ ⟨523839, 1000000, by decide⟩) :=
    qSub_le_qSub h2 h3
  have hadd : Q.le ratA_S_meas_B_hi
      (qAdd ⟨28573, 1000000, by decide⟩ (qSub ⟨527680, 1000000, by decide⟩ ⟨523839, 1000000, by decide⟩)) :=
    qAdd_le_qAdd h1 hsub
  exact q_le_trans hadd (by decide)

theorem ratA_S_meas_B_hi_nonneg : Q.le (qOfNat 0) ratA_S_meas_B_hi := by
  have h1 : Q.le ⟨28572, 1000000, by decide⟩ ratA_sigHi := by decide
  have h2 : Q.le ⟨527679, 1000000, by decide⟩ ratA_sDiagB_hi := by decide
  have h3 : Q.le ratA_vN_B_lo ⟨523840, 1000000, by decide⟩ := by decide
  have hsub : Q.le (qSub ⟨527679, 1000000, by decide⟩ ⟨523840, 1000000, by decide⟩)
      (qSub ratA_sDiagB_hi ratA_vN_B_lo) :=
    qSub_le_qSub h2 h3
  have hadd : Q.le (qAdd ⟨28572, 1000000, by decide⟩ (qSub ⟨527679, 1000000, by decide⟩ ⟨523840, 1000000, by decide⟩))
      ratA_S_meas_B_hi :=
    qAdd_le_qAdd h1 hsub
  exact q_le_trans (by decide) hadd

/-- Certified Tier-2 S_meas,SB lower bound components for rat_A -/
def ratA_sigLo : Q :=
  let dN := qSub ratA_rhoBp.a11 ratA_q1
  qMul dN (qMul (qOfNat 2) ln2Lo6)

def ratA_vN_00_lo : Q :=
  let r00Lo : Q := ⟨371037, 1000000, by decide⟩
  let r00Hi : Q := ⟨185519, 500000, by decide⟩
  qAdd
    (negPLnPLo (eig2PlusLo ratA_rhoSB00 r00Lo) (eig2PlusHi ratA_rhoSB00 r00Hi) 0)
    (negPLnPLo (eig2MinusLo ratA_rhoSB00 r00Hi) (eig2MinusHi ratA_rhoSB00 r00Lo) 2)

def ratA_vN_11_lo : Q :=
  let r11Lo : Q := ⟨25359, 250000, by decide⟩
  let r11Hi : Q := ⟨101437, 1000000, by decide⟩
  qAdd
    (negPLnPLo (eig2PlusLo ratA_rhoSB11 r11Lo) (eig2PlusHi ratA_rhoSB11 r11Hi) 2)
    (negPLnPLo (eig2MinusLo ratA_rhoSB11 r11Hi) (eig2MinusHi ratA_rhoSB11 r11Lo) 4)

def ratA_vN_SS_hi : Q :=
  let rSSLo : Q := ⟨23589, 50000, by decide⟩
  let rSSHi : Q := ⟨471781, 1000000, by decide⟩
  let ssMat := vec3ToMat2 ratA_ss
  qAdd
    (negPLnPHi (eig2PlusLo ssMat rSSLo) (eig2PlusHi ssMat rSSHi) 0)
    (negPLnPHi (eig2MinusLo ssMat rSSHi) (eig2MinusHi ssMat rSSLo) 1)

def ratA_vN_B0_hi : Q :=
  qAdd (negPLnPHi ratA_q0 ratA_q0 0) (negPLnPHi ratA_q1 ratA_q1 2)

def ratA_S_meas_SB_lo : Q :=
  qAdd ratA_sigLo (qSub (qAdd ratA_vN_00_lo ratA_vN_11_lo) (qAdd ratA_vN_SS_hi ratA_vN_B0_hi))

def ratA_S_meas_SB_cert : Q := ⟨55459, 1000000, by decide⟩
def ratA_S_meas_SB_half_cert : Q := qDiv ratA_S_meas_SB_cert (qOfNat 2) (by decide)

theorem ratA_S_meas_SB_lo_lb : Q.le ratA_S_meas_SB_cert ratA_S_meas_SB_lo := by
  have h1 : Q.le ⟨28572, 1000000, by decide⟩ ratA_sigLo := by decide
  have h2 : Q.le ⟨642489, 1000000, by decide⟩ ratA_vN_00_lo := by decide
  have h3 : Q.le ⟨462114, 1000000, by decide⟩ ratA_vN_11_lo := by decide
  have h4 : Q.le ratA_vN_SS_hi ⟨577313, 1000000, by decide⟩ := by decide
  have h5 : Q.le ratA_vN_B0_hi ⟨500403, 1000000, by decide⟩ := by decide
  have hadd1 : Q.le (qAdd ⟨642489, 1000000, by decide⟩ ⟨462114, 1000000, by decide⟩)
      (qAdd ratA_vN_00_lo ratA_vN_11_lo) := qAdd_le_qAdd h2 h3
  have hadd2 : Q.le (qAdd ratA_vN_SS_hi ratA_vN_B0_hi)
      (qAdd ⟨577313, 1000000, by decide⟩ ⟨500403, 1000000, by decide⟩) := qAdd_le_qAdd h4 h5
  have hsub : Q.le
      (qSub (qAdd ⟨642489, 1000000, by decide⟩ ⟨462114, 1000000, by decide⟩)
            (qAdd ⟨577313, 1000000, by decide⟩ ⟨500403, 1000000, by decide⟩))
      (qSub (qAdd ratA_vN_00_lo ratA_vN_11_lo) (qAdd ratA_vN_SS_hi ratA_vN_B0_hi)) :=
    qSub_le_qSub hadd1 hadd2
  have htot : Q.le
      (qAdd ⟨28572, 1000000, by decide⟩
        (qSub (qAdd ⟨642489, 1000000, by decide⟩ ⟨462114, 1000000, by decide⟩)
              (qAdd ⟨577313, 1000000, by decide⟩ ⟨500403, 1000000, by decide⟩)))
      ratA_S_meas_SB_lo :=
    qAdd_le_qAdd h1 hsub
  exact q_le_trans (by decide) htot

/-- All scaling exponents k used in ratA_S_meas_B_hi and ratA_S_meas_SB_lo lie in [1/2, 1] -/
theorem ratA_log_scales_valid :
    let rBLo : Q := ⟨28241, 50000, by decide⟩
    let rBHi : Q := ⟨564821, 1000000, by decide⟩
    let r00Lo : Q := ⟨371037, 1000000, by decide⟩
    let r00Hi : Q := ⟨185519, 500000, by decide⟩
    let r11Lo : Q := ⟨25359, 250000, by decide⟩
    let r11Hi : Q := ⟨101437, 1000000, by decide⟩
    let rSSLo : Q := ⟨23589, 50000, by decide⟩
    let rSSHi : Q := ⟨471781, 1000000, by decide⟩
    let ssMat := vec3ToMat2 ratA_ss
    scaleOk ratA_rhoBp.a00 0 = true ∧ scaleOk ratA_rhoBp.a11 2 = true ∧
    scaleOk (eig2PlusHi ratA_rhoBp rBHi) 0 = true ∧ scaleOk (eig2MinusHi ratA_rhoBp rBLo) 2 = true ∧
    scaleOk (eig2PlusHi ratA_rhoSB00 r00Hi) 0 = true ∧ scaleOk (eig2MinusHi ratA_rhoSB00 r00Lo) 2 = true ∧
    scaleOk (eig2PlusHi ratA_rhoSB11 r11Hi) 2 = true ∧ scaleOk (eig2MinusHi ratA_rhoSB11 r11Lo) 4 = true ∧
    scaleOk (eig2PlusLo ssMat rSSLo) 0 = true ∧ scaleOk (eig2MinusLo ssMat rSSHi) 1 = true ∧
    scaleOk ratA_q0 0 = true ∧ scaleOk ratA_q1 2 = true := by
  decide

/-- Tier 1 (Marginal Ancilla S_meas,B): Q_meas,B < 2 AND RelVar < csch^2(g(S_meas,B/2)) -/
theorem ratA_tier1_violates_classical_and_timpanaro :
    let gBhi : Q := ⟨1277, 10000, by decide⟩
    let shBhi := sinhHi4 gBhi
    Q.lt (qMul ratA_relVar ratA_S_meas_B_hi) (qOfNat 2) ∧
    Q.lt (qDiv ratA_S_meas_B_hi (qOfNat 2) (by decide)) (qMul gBhi (tanhLo4 gBhi)) ∧
    Q.lt (qMul ratA_relVar (qPow shBhi 2)) (qOfNat 1) := by
  intro gBhi shBhi
  have hub := ratA_S_meas_B_hi_ub
  have hnn := ratA_S_meas_B_hi_nonneg
  have h0rv : Q.le (qOfNat 0) ratA_relVar := by decide
  have hrv_ub : Q.lt (qMul ratA_relVar ⟨32414, 1000000, by decide⟩) (qOfNat 2) := by decide
  have h1 : Q.lt (qMul ratA_relVar ratA_S_meas_B_hi) (qOfNat 2) :=
    q_lt_of_le_of_lt (qMul_le_qMul h0rv hnn (by unfold Q.le; exact Int.le_refl _) hub) hrv_ub
  have hhalf_ub : Q.le (qDiv ratA_S_meas_B_hi (qOfNat 2) (by decide))
      (qDiv ⟨32414, 1000000, by decide⟩ (qOfNat 2) (by decide)) :=
    qDiv_pos_le (by decide) (by decide) hub
  have hhalf_lt : Q.lt (qDiv ⟨32414, 1000000, by decide⟩ (qOfNat 2) (by decide))
      (qMul gBhi (tanhLo4 gBhi)) := by decide
  have h2 : Q.lt (qDiv ratA_S_meas_B_hi (qOfNat 2) (by decide)) (qMul gBhi (tanhLo4 gBhi)) :=
    q_lt_of_le_of_lt hhalf_ub hhalf_lt
  have h3 : Q.lt (qMul ratA_relVar (qPow shBhi 2)) (qOfNat 1) := by decide
  exact ⟨h1, h2, h3⟩

/-- Tier 2 (Full Joint Sagawa-Ueda S_meas,SB): Q_meas,SB > 2 AND RelVar > csch^2(g(S_meas,SB/2)) -/
theorem ratA_tier2_restores_classical_and_timpanaro :
    let gSBlo : Q := ⟨1672, 10000, by decide⟩
    let shSBlo := sinhLo gSBlo 4
    Q.lt (qOfNat 2) (qMul ratA_relVar ratA_S_meas_SB_lo) ∧
    Q.lt (qMul gSBlo (tanhHi4 gSBlo)) (qDiv ratA_S_meas_SB_lo (qOfNat 2) (by decide)) ∧
    Q.lt (qOfNat 1) (qMul ratA_relVar (qPow shSBlo 2)) := by
  intro gSBlo shSBlo
  have hlb := ratA_S_meas_SB_lo_lb
  have h0rv : Q.le (qOfNat 0) ratA_relVar := by decide
  have h0cert : Q.le (qOfNat 0) ratA_S_meas_SB_cert := by decide
  have h1_cert : Q.lt (qOfNat 2) (qMul ratA_relVar ratA_S_meas_SB_cert) := by decide
  have h1 : Q.lt (qOfNat 2) (qMul ratA_relVar ratA_S_meas_SB_lo) :=
    q_lt_of_lt_of_le h1_cert (qMul_le_qMul h0rv h0cert (by unfold Q.le; exact Int.le_refl _) hlb)
  have h2_cert : Q.lt (qMul gSBlo (tanhHi4 gSBlo)) ratA_S_meas_SB_half_cert := by decide
  have h2_le : Q.le ratA_S_meas_SB_half_cert (qDiv ratA_S_meas_SB_lo (qOfNat 2) (by decide)) :=
    qDiv_pos_le (by decide) (by decide) hlb
  have h2 : Q.lt (qMul gSBlo (tanhHi4 gSBlo)) (qDiv ratA_S_meas_SB_lo (qOfNat 2) (by decide)) :=
    q_lt_of_lt_of_le h2_cert h2_le
  have h3 : Q.lt (qOfNat 1) (qMul ratA_relVar (qPow shSBlo 2)) := by decide
  exact ⟨h1, h2, h3⟩

/-! ## 6. All 5 Structural Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: Classical walk (p+, p0, p-) = (3/4, 0, 1/4) gives Q_cl < 2 (A = 1 > 1/3),
    refuting the false implication "Q < 2 => quantum coherence" -/
theorem neg_ctrl_unmatched_p0_zero_tur_claim :
    let pPlus : Q := ⟨3, 4, by decide⟩
    let pMinus : Q := ⟨1, 4, by decide⟩
    let A := qAdd pPlus pMinus
    let x := qDiv (qSub pPlus pMinus) A (by decide)
    let relVar := qDiv (qSub (qOfNat 1) (qMul A (qPow x 2))) (qMul A (qPow x 2)) (by decide)
    let sigmaHi := qMul (qMul A x) (qMul (qOfNat 2) (atanhHiN6 x))
    ¬ (Q.le (qOfNat 2) (qMul relVar sigmaHi)) := by
  decide

/-- Negative Control 2: No classical 3-outcome walk with 0 < A <= 1/3 can satisfy Q_cl < 2 -/
theorem neg_ctrl_sub_third_activity_classical_violation_false
    (x A : Q) (hx0 : Q.lt (qOfNat 0) x) (hx1 : Q.lt x (qOfNat 1))
    (hA0 : Q.lt (qOfNat 0) A) (hA3 : Q.le A ⟨1, 3, by decide⟩)
    (N : Nat) (hN : 2 ≤ N) :
    ¬ (Q.lt (qClTaylor x A N hx0) (qOfNat 2)) := by
  intro hlt
  have hgt := classical_sub_third_tur_universal x A hx0 hx1 hA0 hA3 N hN
  exact q_lt_asymm hgt hlt

/-- Negative Control 3: Perturbing K_{0,0}[0,0] by +1/1601 breaks exact CPTP completeness -/
theorem neg_ctrl_non_cptp_kraus_breaks_trace :
    ¬ mat2Eqv (cptpSum ratA_cth ratA_sth ratA_cph ratA_sph ratA_q0 ratA_q1 ⟨1, 1601, by decide⟩) mat2Id := by
  decide

/-- Negative Control 4: Setting bath thermal affinity Delta s = ln((1/2)/(1/2)) = 0
    while preserving biased jump weights yields Sigma_heat = 0 with <J> != 0 (second-law violation) -/
theorem neg_ctrl_broken_microreversibility_perpetual_motion :
    let qHalf : Q := ⟨1, 2, by decide⟩
    let ratio := qDiv qHalf qHalf (by decide)
    let deltaS := qNeg (negLnHi ratio 0)
    let sigmaHeat := qMul (qSub ratA_rhoBp.a11 qHalf) deltaS
    let jMean := vec3Trace (superMJ ratA_cth ratA_sth ratA_cph ratA_sph ratA_q0 ratA_q1 ratA_ss)
    scaleOk ratio 0 = true ∧ sigmaHeat ==ᵥ qOfNat 0 ∧ ¬ (jMean ==ᵥ qOfNat 0) := by
  decide

/-- Negative Control 5: Omitting S_meas on witness rat_B (c_phi=12/13, s_phi=5/13) gives false Q_heat < 2,
    whereas charging marginal S_meas,B lifts rat_B above 2 (Q_meas,B > 2) -/
def ratB_cph : Q := ⟨12, 13, by decide⟩
def ratB_sph : Q := ⟨5, 13, by decide⟩
def ratB_ss : Vec3 :=
  ⟨⟨15475204, 22800005, by decide⟩,
   ⟨921024, 4560001, by decide⟩,
   ⟨7324801, 22800005, by decide⟩⟩
def ratB_relVar : Q := ⟨15264648394753, 262656057600, by decide⟩
def ratB_rhoBp : Mat2 :=
  ⟨⟨17760004, 22800005, by decide⟩, ⟨-230256, 4560001, by decide⟩,
   ⟨-230256, 4560001, by decide⟩, ⟨5040001, 22800005, by decide⟩⟩

def ratB_sigmaHeat_hi : Q :=
  qMul (qSub ratB_rhoBp.a11 ratA_q1) (qMul (qOfNat 2) ln2Hi6)

def ratB_sigLo : Q :=
  qMul (qSub ratB_rhoBp.a11 ratA_q1) (qMul (qOfNat 2) ln2Lo6)

def ratB_sDiagLo : Q :=
  qAdd (negPLnPLo ratB_rhoBp.a00 ratB_rhoBp.a00 0) (negPLnPLo ratB_rhoBp.a11 ratB_rhoBp.a11 2)

def ratB_vN_B_hi : Q :=
  let rLo : Q := ⟨566961, 1000000, by decide⟩
  let rHi : Q := ⟨283481, 500000, by decide⟩
  let lpLo := eig2PlusLo ratB_rhoBp rLo
  let lpHi := eig2PlusHi ratB_rhoBp rHi
  let lmLo := eig2MinusLo ratB_rhoBp rHi
  let lmHi := eig2MinusHi ratB_rhoBp rLo
  qAdd (negPLnPHi lpLo lpHi 0) (negPLnPHi lmLo lmHi 2)

def ratB_S_meas_B_lo : Q :=
  qAdd ratB_sigLo (qSub ratB_sDiagLo ratB_vN_B_hi)

theorem ratB_S_meas_B_lo_lb : Q.le ⟨34953, 1000000, by decide⟩ ratB_S_meas_B_lo := by
  have h1 : Q.le ⟨29185, 1000000, by decide⟩ ratB_sigLo := by decide
  have h2 : Q.le ⟨528237, 1000000, by decide⟩ ratB_sDiagLo := by decide
  have h3 : Q.le ratB_vN_B_hi ⟨522469, 1000000, by decide⟩ := by decide
  have hsub : Q.le (qSub ⟨528237, 1000000, by decide⟩ ⟨522469, 1000000, by decide⟩)
      (qSub ratB_sDiagLo ratB_vN_B_hi) := qSub_le_qSub h2 h3
  have htot : Q.le (qAdd ⟨29185, 1000000, by decide⟩
      (qSub ⟨528237, 1000000, by decide⟩ ⟨522469, 1000000, by decide⟩)) ratB_S_meas_B_lo :=
    qAdd_le_qAdd h1 hsub
  exact q_le_trans (by decide) htot

theorem ratB_scales_and_sqrt_valid :
    vec3Eqv (superM ratA_cth ratA_sth ratB_cph ratB_sph ratA_q0 ratA_q1 ratB_ss) ratB_ss ∧
    sqrtBracketOk ratB_rhoBp ⟨566961, 1000000, by decide⟩ ⟨283481, 500000, by decide⟩ = true ∧
    scaleOk ratB_rhoBp.a00 0 = true ∧ scaleOk ratB_rhoBp.a11 2 = true ∧
    scaleOk (eig2PlusLo ratB_rhoBp ⟨566961, 1000000, by decide⟩) 0 = true ∧
    scaleOk (eig2MinusLo ratB_rhoBp ⟨283481, 500000, by decide⟩) 2 = true := by
  decide

theorem neg_ctrl_omitted_s_meas_false_advantage :
    Q.lt (qMul ratB_relVar ratB_sigmaHeat_hi) (qOfNat 2) ∧
    ¬ (Q.lt (qMul ratB_relVar ratB_S_meas_B_lo) (qOfNat 2)) := by
  have h1 : Q.lt (qMul ratB_relVar ratB_sigmaHeat_hi) (qOfNat 2) := by decide
  have hlb := ratB_S_meas_B_lo_lb
  have h0rv : Q.le (qOfNat 0) ratB_relVar := by decide
  have h0c : Q.le (qOfNat 0) ⟨34953, 1000000, by decide⟩ := by decide
  have hgt : Q.lt (qOfNat 2) (qMul ratB_relVar ⟨34953, 1000000, by decide⟩) := by decide
  have hmul : Q.le (qMul ratB_relVar ⟨34953, 1000000, by decide⟩) (qMul ratB_relVar ratB_S_meas_B_lo) :=
    qMul_le_qMul h0rv h0c (by unfold Q.le; exact Int.le_refl _) hlb
  have hgt2 : Q.lt (qOfNat 2) (qMul ratB_relVar ratB_S_meas_B_lo) := q_lt_of_lt_of_le hgt hmul
  exact ⟨h1, fun hlt => q_lt_asymm hgt2 hlt⟩

end DiscreteQuantumTurLaw

#print axioms DiscreteQuantumTurLaw.q_den_int_pos
#print axioms DiscreteQuantumTurLaw.q_eqv_symm
#print axioms DiscreteQuantumTurLaw.q_lt_asymm
#print axioms DiscreteQuantumTurLaw.q_lt_of_lt_of_le
#print axioms DiscreteQuantumTurLaw.q_le_of_lt
#print axioms DiscreteQuantumTurLaw.q_lt_of_le_of_lt
#print axioms DiscreteQuantumTurLaw.q_le_trans
#print axioms DiscreteQuantumTurLaw.q_lt_of_eqv_of_lt
#print axioms DiscreteQuantumTurLaw.q_lt_of_lt_of_eqv
#print axioms DiscreteQuantumTurLaw.q_le_of_eqv_of_le
#print axioms DiscreteQuantumTurLaw.q_le_of_le_of_eqv
#print axioms DiscreteQuantumTurLaw.qAddRaw_nonneg
#print axioms DiscreteQuantumTurLaw.qAddRaw_le_left
#print axioms DiscreteQuantumTurLaw.qMulRaw_pos
#print axioms DiscreteQuantumTurLaw.qMulRaw_nonneg
#print axioms DiscreteQuantumTurLaw.qDivPos_pos
#print axioms DiscreteQuantumTurLaw.qDivPos_nonneg
#print axioms DiscreteQuantumTurLaw.qPowRaw_pos
#print axioms DiscreteQuantumTurLaw.qPowRaw_nonneg
#print axioms DiscreteQuantumTurLaw.qMulRaw_le_mul_pos
#print axioms DiscreteQuantumTurLaw.qMulRaw_lt_mul_pos
#print axioms DiscreteQuantumTurLaw.qSubRaw_ge_of_le
#print axioms DiscreteQuantumTurLaw.qSubRaw_pos_of_lt
#print axioms DiscreteQuantumTurLaw.qMulRaw_lt_one_of_lt_one
#print axioms DiscreteQuantumTurLaw.qPowRaw_lt_one
#print axioms DiscreteQuantumTurLaw.fifth_order_sub_third_identity
#print axioms DiscreteQuantumTurLaw.fifth_order_sub_third_strict_gt_one
#print axioms DiscreteQuantumTurLaw.atanhLower_nonneg
#print axioms DiscreteQuantumTurLaw.atanhLower_mono_step
#print axioms DiscreteQuantumTurLaw.atanhLower_mono
#print axioms DiscreteQuantumTurLaw.atanhLower_le_upper
#print axioms DiscreteQuantumTurLaw.atanhLower2_div_x_eqv
#print axioms DiscreteQuantumTurLaw.classical_sub_third_tur_universal
#print axioms DiscreteQuantumTurLaw.quartic_flatness_at_third
#print axioms DiscreteQuantumTurLaw.ratA_cptp_exact
#print axioms DiscreteQuantumTurLaw.ratA_steady_state_exact
#print axioms DiscreteQuantumTurLaw.ratA_sub_third_activity_and_moments
#print axioms DiscreteQuantumTurLaw.ratA_rhoSB_blocks_exact
#print axioms DiscreteQuantumTurLaw.ratA_sqrt_brackets_certified
#print axioms DiscreteQuantumTurLaw.factNat_pos
#print axioms DiscreteQuantumTurLaw.qNorm_eqv
#print axioms DiscreteQuantumTurLaw.qAdd_le_qAdd
#print axioms DiscreteQuantumTurLaw.qSub_le_qSub
#print axioms DiscreteQuantumTurLaw.qMul_le_qMul
#print axioms DiscreteQuantumTurLaw.qDiv_pos_le
#print axioms DiscreteQuantumTurLaw.ratA_S_meas_B_hi_ub
#print axioms DiscreteQuantumTurLaw.ratA_S_meas_B_hi_nonneg
#print axioms DiscreteQuantumTurLaw.ratA_S_meas_SB_lo_lb
#print axioms DiscreteQuantumTurLaw.ratA_log_scales_valid
#print axioms DiscreteQuantumTurLaw.ratA_tier1_violates_classical_and_timpanaro
#print axioms DiscreteQuantumTurLaw.ratA_tier2_restores_classical_and_timpanaro
#print axioms DiscreteQuantumTurLaw.neg_ctrl_unmatched_p0_zero_tur_claim
#print axioms DiscreteQuantumTurLaw.neg_ctrl_sub_third_activity_classical_violation_false
#print axioms DiscreteQuantumTurLaw.neg_ctrl_non_cptp_kraus_breaks_trace
#print axioms DiscreteQuantumTurLaw.neg_ctrl_broken_microreversibility_perpetual_motion
#print axioms DiscreteQuantumTurLaw.ratB_S_meas_B_lo_lb
#print axioms DiscreteQuantumTurLaw.ratB_scales_and_sqrt_valid
#print axioms DiscreteQuantumTurLaw.neg_ctrl_omitted_s_meas_false_advantage
