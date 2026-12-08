/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/OmegaLockstepLaw.lean
Standalone Zero-Mathlib Lean 4.32.2 formal verification for Paper #503:
Zero-Rootkit Multiplayer Anti-Cheat & Bit-Exact Lockstep Verification in
56.8 KiB of Pure Seeded Omega (OM-2): Strassen-49 Transforms, Division-Free
ML-KEM/ML-DSA Commitments, Carry-Conserving Fixed-Point Physics, and
88-Byte OLS1 Execution Proofs.

Zero sorry, zero native_decide, standard core axioms only.
-/

namespace OmegaLockstepLaw

/-! ## Section 1: Track 3 — Carry-Conserving Fixed-Point Physics (Q = 64) -/

def Q_SUB : Int := 64

def totalSubUnits (x r : Int) : Int := Q_SUB * x + r

def carryStep (x r dx : Int) : Int × Int :=
  let s := r + dx
  let k := Int.tdiv s Q_SUB
  (x + k, s - Q_SUB * k)

theorem carry_step_conserves_any_k (x r dx k : Int) :
    totalSubUnits (x + k) (r + dx - Q_SUB * k) = totalSubUnits x r + dx := by
  unfold totalSubUnits Q_SUB
  omega

theorem carry_step_conserves (x r dx : Int) :
    let (x', r') := carryStep x r dx
    totalSubUnits x' r' = totalSubUnits x r + dx := by
  unfold carryStep totalSubUnits Q_SUB
  omega

theorem carry_step_rem_eq_tmod (x r dx : Int) :
    (carryStep x r dx).2 = Int.tmod (r + dx) Q_SUB := by
  unfold carryStep Q_SUB
  dsimp only
  have h := Int.tmod_add_mul_tdiv (r + dx) 64
  omega

theorem carry_step_rem_abs_lt_64 (x r dx : Int) :
    (carryStep x r dx).2 < 64 ∧ (carryStep x r dx).2 > -64 := by
  rw [carry_step_rem_eq_tmod]
  unfold Q_SUB
  have hlt : Int.tmod (r + dx) 64 < 64 := Int.tmod_lt_of_pos (r + dx) (by decide)
  have hneg : Int.tmod (-(r + dx)) 64 < 64 := Int.tmod_lt_of_pos (-(r + dx)) (by decide)
  rw [Int.neg_tmod] at hneg
  omega

def carryRun (x r : Int) : List Int → Int × Int
  | [] => (x, r)
  | dx :: rest =>
      let (x', r') := carryStep x r dx
      carryRun x' r' rest

def sumDeltas : List Int → Int
  | [] => 0
  | dx :: rest => dx + sumDeltas rest

theorem carry_run_conserves (ds : List Int) :
    ∀ x r : Int,
      let (x', r') := carryRun x r ds
      totalSubUnits x' r' = totalSubUnits x r + sumDeltas ds := by
  induction ds with
  | nil =>
      intro x r
      simp [carryRun, sumDeltas]
  | cons dx rest ih =>
      intro x r
      simp only [carryRun, sumDeltas]
      have hstep := carry_step_conserves x r dx
      have hrest := ih (carryStep x r dx).1 (carryStep x r dx).2
      dsimp only at hstep hrest ⊢
      omega

theorem wall_bounce_involutive (v : Int) : -(-v) = v := by omega

theorem arena_bounce_preserves_speed (v : Int) :
    Int.natAbs (-v) = Int.natAbs v := by
  omega

/-! ## Section 2: Track 2a — Division-Free ML-KEM q = 3329 Barrett Reduction -/

def Q_MLKEM : Nat := 3329
def BARRETT_M : Nat := 20158
def BARRETT_S : Nat := 67108864 -- 2^26

def mlkemBarrett (x : Nat) : Nat :=
  let qhat := (x * BARRETT_M) / BARRETT_S
  let r := x - qhat * Q_MLKEM
  if r ≥ Q_MLKEM then r - Q_MLKEM else r

theorem mlkem_barrett_const_identity :
    BARRETT_M * Q_MLKEM = 67105982 ∧
    BARRETT_S - BARRETT_M * Q_MLKEM = 2882 := by
  decide

theorem mlkem_barrett_no_underflow (x : Nat) :
    ((x * BARRETT_M) / BARRETT_S) * Q_MLKEM ≤ x := by
  have h1 : ((x * BARRETT_M) / BARRETT_S) * BARRETT_S ≤ x * BARRETT_M :=
    Nat.div_mul_le_self (x * BARRETT_M) BARRETT_S
  have h2 : BARRETT_M * Q_MLKEM ≤ BARRETT_S := by decide
  have h3 : ((x * BARRETT_M) / BARRETT_S) * Q_MLKEM * BARRETT_S ≤ x * BARRETT_S := by
    calc ((x * BARRETT_M) / BARRETT_S) * Q_MLKEM * BARRETT_S
        = ((x * BARRETT_M) / BARRETT_S) * BARRETT_S * Q_MLKEM := by
            rw [Nat.mul_right_comm]
      _ ≤ (x * BARRETT_M) * Q_MLKEM := Nat.mul_le_mul_right Q_MLKEM h1
      _ = x * (BARRETT_M * Q_MLKEM) := Nat.mul_assoc x BARRETT_M Q_MLKEM
      _ ≤ x * BARRETT_S := Nat.mul_le_mul_left x h2
  exact Nat.le_of_mul_le_mul_right h3 (by decide : 0 < BARRETT_S)

theorem mlkem_barrett_raw_lt_2q (x : Nat) (hx : x < Q_MLKEM * Q_MLKEM) :
    x - ((x * BARRETT_M) / BARRETT_S) * Q_MLKEM < 2 * Q_MLKEM := by
  have hdm := Nat.div_add_mod (x * BARRETT_M) BARRETT_S
  have hmod : (x * BARRETT_M) % BARRETT_S < BARRETT_S :=
    Nat.mod_lt _ (by decide : 0 < BARRETT_S)
  have hle := mlkem_barrett_no_underflow x
  unfold Q_MLKEM BARRETT_M BARRETT_S at *
  omega

theorem mlkem_barrett_lt_q (x : Nat) (hx : x < Q_MLKEM * Q_MLKEM) :
    mlkemBarrett x < Q_MLKEM := by
  have h2q := mlkem_barrett_raw_lt_2q x hx
  unfold mlkemBarrett
  dsimp only
  split <;> omega

theorem mlkem_barrett_exact (x : Nat) (hx : x < Q_MLKEM * Q_MLKEM) :
    mlkemBarrett x = x % Q_MLKEM := by
  have hle := mlkem_barrett_no_underflow x
  have h2q := mlkem_barrett_raw_lt_2q x hx
  unfold mlkemBarrett
  dsimp only
  generalize hq : (x * BARRETT_M) / BARRETT_S = qhat at hle h2q ⊢
  generalize hr : x - qhat * Q_MLKEM = r at h2q ⊢
  split
  · rename_i hge
    have hEq : x = (qhat + 1) * Q_MLKEM + (r - Q_MLKEM) := by
      have : (qhat + 1) * Q_MLKEM = qhat * Q_MLKEM + Q_MLKEM := Nat.succ_mul qhat Q_MLKEM
      omega
    have hlt : r - Q_MLKEM < Q_MLKEM := by omega
    rw [hEq, Nat.mul_comm (qhat + 1) Q_MLKEM, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · rename_i hlt_not
    have hEq : x = qhat * Q_MLKEM + r := by omega
    have hlt : r < Q_MLKEM := by omega
    rw [hEq, Nat.mul_comm qhat Q_MLKEM, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem mlkem_accum_in_domain (k x0 y0 : Nat)
    (hk : k < Q_MLKEM) (hx : x0 ≤ 255) (hy : y0 ≤ 255) :
    k * 131 + x0 + y0 < Q_MLKEM * Q_MLKEM := by
  unfold Q_MLKEM at *
  omega

theorem mlkem_barrett_boundary_11082240 :
    mlkemBarrett 11082240 = 11082240 % Q_MLKEM ∧ mlkemBarrett 11082240 = 3328 := by
  decide

/-! ## Section 3: Track 2b — Division-Free ML-DSA q = 8380417 Shift-13 Reduction -/

def Q_MLDSA : Nat := 8380417
def MLDSA_SHIFT : Nat := 8388608 -- 2^23
def MLDSA_DELTA : Nat := 8191    -- 2^13 - 1

def mldsaStep (v : Nat) : Nat :=
  (v % MLDSA_SHIFT) + (v / MLDSA_SHIFT) * MLDSA_DELTA

def mldsaReduce (v : Nat) : Nat :=
  let v1 := mldsaStep v
  let v2 := mldsaStep v1
  let v3 := if v2 ≥ Q_MLDSA then v2 - Q_MLDSA else v2
  if v3 ≥ Q_MLDSA then v3 - Q_MLDSA else v3

theorem mldsa_modulus_identity :
    MLDSA_SHIFT = Q_MLDSA + MLDSA_DELTA := by
  decide

theorem mldsa_step_congruent (v : Nat) :
    mldsaStep v % Q_MLDSA = v % Q_MLDSA := by
  unfold mldsaStep
  have hdecomp : v = (v / MLDSA_SHIFT) * MLDSA_SHIFT + (v % MLDSA_SHIFT) := by
    have h := Nat.div_add_mod v MLDSA_SHIFT
    rw [Nat.mul_comm] at h
    exact h.symm
  have hshift : MLDSA_SHIFT = Q_MLDSA + MLDSA_DELTA := mldsa_modulus_identity
  have hrewrite :
      v = Q_MLDSA * (v / MLDSA_SHIFT) + ((v % MLDSA_SHIFT) + (v / MLDSA_SHIFT) * MLDSA_DELTA) := by
    calc v = (v / MLDSA_SHIFT) * MLDSA_SHIFT + (v % MLDSA_SHIFT) := hdecomp
      _ = (v / MLDSA_SHIFT) * (Q_MLDSA + MLDSA_DELTA) + (v % MLDSA_SHIFT) := by rw [hshift]
      _ = (v / MLDSA_SHIFT) * Q_MLDSA + (v / MLDSA_SHIFT) * MLDSA_DELTA + (v % MLDSA_SHIFT) := by
            rw [Nat.mul_add]
      _ = Q_MLDSA * (v / MLDSA_SHIFT) + ((v % MLDSA_SHIFT) + (v / MLDSA_SHIFT) * MLDSA_DELTA) := by
            rw [Nat.mul_comm (v / MLDSA_SHIFT) Q_MLDSA]
            omega
  conv => rhs; rw [hrewrite]
  rw [Nat.mul_add_mod]

theorem mldsa_two_steps_congruent (v : Nat) :
    mldsaStep (mldsaStep v) % Q_MLDSA = v % Q_MLDSA := by
  rw [mldsa_step_congruent, mldsa_step_congruent]

theorem mldsa_two_steps_lt_2q (v : Nat) (hv : v < 68719476736) :
    mldsaStep (mldsaStep v) < 2 * Q_MLDSA := by
  unfold mldsaStep Q_MLDSA MLDSA_SHIFT MLDSA_DELTA at *
  omega

theorem mldsa_reduce_lt_q (v : Nat) (hv : v < 68719476736) :
    mldsaReduce v < Q_MLDSA := by
  have h2q := mldsa_two_steps_lt_2q v hv
  unfold mldsaReduce
  dsimp only
  generalize hv2 : mldsaStep (mldsaStep v) = v2 at h2q ⊢
  by_cases h1 : v2 ≥ Q_MLDSA
  · simp only [h1, ↓reduceIte]
    have h2 : ¬(v2 - Q_MLDSA ≥ Q_MLDSA) := by omega
    simp only [h2, ↓reduceIte]
    omega
  · simp only [h1, ↓reduceIte]
    omega

theorem mldsa_reduce_exact (v : Nat) (hv : v < 68719476736) :
    mldsaReduce v = v % Q_MLDSA := by
  have h2q := mldsa_two_steps_lt_2q v hv
  have hcong := mldsa_two_steps_congruent v
  unfold mldsaReduce
  dsimp only
  generalize hv2 : mldsaStep (mldsaStep v) = v2 at h2q hcong ⊢
  have hmod_sub : ∀ a : Nat, a ≥ Q_MLDSA → (a - Q_MLDSA) % Q_MLDSA = a % Q_MLDSA := by
    intro a ha
    have hEq : a = Q_MLDSA * 1 + (a - Q_MLDSA) := by omega
    conv => rhs; rw [hEq]
    rw [Nat.mul_add_mod]
  by_cases h1 : v2 ≥ Q_MLDSA
  · simp only [h1, ↓reduceIte]
    have h2 : ¬(v2 - Q_MLDSA ≥ Q_MLDSA) := by omega
    simp only [h2, ↓reduceIte]
    have hlt : v2 - Q_MLDSA < Q_MLDSA := by omega
    have hm : (v2 - Q_MLDSA) % Q_MLDSA = v2 % Q_MLDSA := hmod_sub v2 h1
    rw [Nat.mod_eq_of_lt hlt] at hm
    rw [hm, hcong]
  · simp only [h1, ↓reduceIte]
    have hlt : v2 < Q_MLDSA := by omega
    rw [← hcong, Nat.mod_eq_of_lt hlt]

theorem mldsa_accum_in_domain (d x0 y0 : Nat)
    (hd : d < Q_MLDSA) (hx : x0 < 65536) (hy : y0 < 65536) :
    d * 257 + x0 + y0 < 68719476736 := by
  unfold Q_MLDSA at *
  omega

theorem mldsa_selftest_witness_12345678901 :
    mldsaReduce 12345678901 = 12345678901 % Q_MLDSA :=
  mldsa_reduce_exact 12345678901 (by decide)

/-! ## Section 4: Track 1 — Exact Strassen-49 4x4 Integer Transforms -/

structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq

def Mat2.add (X Y : Mat2) : Mat2 :=
  ⟨X.a00 + Y.a00, X.a01 + Y.a01, X.a10 + Y.a10, X.a11 + Y.a11⟩

def Mat2.sub (X Y : Mat2) : Mat2 :=
  ⟨X.a00 - Y.a00, X.a01 - Y.a01, X.a10 - Y.a10, X.a11 - Y.a11⟩

def naiveMul2 (A B : Mat2) : Mat2 :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10,
   A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10,
   A.a10 * B.a01 + A.a11 * B.a11⟩

def strassen2 (A B : Mat2) : Mat2 :=
  let m0 := (A.a00 + A.a11) * (B.a00 + B.a11)
  let m1 := (A.a10 + A.a11) * B.a00
  let m2 := A.a00 * (B.a01 - B.a11)
  let m3 := A.a11 * (B.a10 - B.a00)
  let m4 := (A.a00 + A.a01) * B.a11
  let m5 := (A.a10 - A.a00) * (B.a00 + B.a01)
  let m6 := (A.a01 - A.a11) * (B.a10 + B.a11)
  ⟨m0 + m3 - m4 + m6,
   m2 + m4,
   m1 + m3,
   m0 - m1 + m2 + m5⟩

theorem strassen_2x2_exact (A B : Mat2) :
    strassen2 A B = naiveMul2 A B := by
  cases A with
  | mk a00 a01 a10 a11 =>
    cases B with
    | mk b00 b01 b10 b11 =>
      simp only [strassen2, naiveMul2, Mat2.mk.injEq,
        Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

structure Mat4 where
  q00 : Mat2
  q01 : Mat2
  q10 : Mat2
  q11 : Mat2
  deriving DecidableEq

def naiveMul4 (A B : Mat4) : Mat4 :=
  ⟨Mat2.add (naiveMul2 A.q00 B.q00) (naiveMul2 A.q01 B.q10),
   Mat2.add (naiveMul2 A.q00 B.q01) (naiveMul2 A.q01 B.q11),
   Mat2.add (naiveMul2 A.q10 B.q00) (naiveMul2 A.q11 B.q10),
   Mat2.add (naiveMul2 A.q10 B.q01) (naiveMul2 A.q11 B.q11)⟩

def strassen4 (A B : Mat4) : Mat4 :=
  let p0 := strassen2 (Mat2.add A.q00 A.q11) (Mat2.add B.q00 B.q11)
  let p1 := strassen2 (Mat2.add A.q10 A.q11) B.q00
  let p2 := strassen2 A.q00 (Mat2.sub B.q01 B.q11)
  let p3 := strassen2 A.q11 (Mat2.sub B.q10 B.q00)
  let p4 := strassen2 (Mat2.add A.q00 A.q01) B.q11
  let p5 := strassen2 (Mat2.sub A.q10 A.q00) (Mat2.add B.q00 B.q01)
  let p6 := strassen2 (Mat2.sub A.q01 A.q11) (Mat2.add B.q10 B.q11)
  ⟨Mat2.add (Mat2.sub (Mat2.add p0 p3) p4) p6,
   Mat2.add p2 p4,
   Mat2.add p1 p3,
   Mat2.add (Mat2.add (Mat2.sub p0 p1) p2) p5⟩

theorem mat2_mul_add_left (X Y Z : Mat2) :
    naiveMul2 (Mat2.add X Y) Z = Mat2.add (naiveMul2 X Z) (naiveMul2 Y Z) := by
  cases X; cases Y; cases Z
  simp only [naiveMul2, Mat2.add, Mat2.mk.injEq, Int.add_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mat2_mul_sub_left (X Y Z : Mat2) :
    naiveMul2 (Mat2.sub X Y) Z = Mat2.sub (naiveMul2 X Z) (naiveMul2 Y Z) := by
  cases X; cases Y; cases Z
  simp only [naiveMul2, Mat2.sub, Mat2.mk.injEq, Int.sub_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mat2_mul_add_right (X Y Z : Mat2) :
    naiveMul2 X (Mat2.add Y Z) = Mat2.add (naiveMul2 X Y) (naiveMul2 X Z) := by
  cases X; cases Y; cases Z
  simp only [naiveMul2, Mat2.add, Mat2.mk.injEq, Int.mul_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mat2_mul_sub_right (X Y Z : Mat2) :
    naiveMul2 X (Mat2.sub Y Z) = Mat2.sub (naiveMul2 X Y) (naiveMul2 X Z) := by
  cases X; cases Y; cases Z
  simp only [naiveMul2, Mat2.sub, Mat2.mk.injEq, Int.mul_sub]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mat2_strassen_combine_c00 (a b c d e f g : Mat2) :
    Mat2.add (Mat2.sub (Mat2.add (Mat2.add (Mat2.add a c) (Mat2.add b d)) (Mat2.sub e c))
      (Mat2.add b f)) (Mat2.add (Mat2.sub g e) (Mat2.sub f d)) = Mat2.add a g := by
  cases a; cases b; cases c; cases d; cases e; cases f; cases g
  simp only [Mat2.add, Mat2.sub, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mat2_strassen_combine_c01 (a b c : Mat2) :
    Mat2.add (Mat2.sub a b) (Mat2.add b c) = Mat2.add a c := by
  cases a; cases b; cases c
  simp only [Mat2.add, Mat2.sub, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mat2_strassen_combine_c10 (a b c : Mat2) :
    Mat2.add (Mat2.add a b) (Mat2.sub c b) = Mat2.add a c := by
  cases a; cases b; cases c
  simp only [Mat2.add, Mat2.sub, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mat2_strassen_combine_c11 (a b c d e f g : Mat2) :
    Mat2.add (Mat2.add (Mat2.sub (Mat2.add (Mat2.add a c) (Mat2.add b d))
      (Mat2.add e c)) (Mat2.sub f b)) (Mat2.add (Mat2.sub e a) (Mat2.sub g f)) =
    Mat2.add g d := by
  cases a; cases b; cases c; cases d; cases e; cases f; cases g
  simp only [Mat2.add, Mat2.sub, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem strassen_4x4_exact (A B : Mat4) :
    strassen4 A B = naiveMul4 A B := by
  unfold strassen4 naiveMul4
  simp only [strassen_2x2_exact,
    mat2_mul_add_left, mat2_mul_sub_left, mat2_mul_add_right, mat2_mul_sub_right]
  simp only [Mat4.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mat2_strassen_combine_c00
      (naiveMul2 A.q00 B.q00) (naiveMul2 A.q00 B.q11)
      (naiveMul2 A.q11 B.q00) (naiveMul2 A.q11 B.q11)
      (naiveMul2 A.q11 B.q10) (naiveMul2 A.q01 B.q11)
      (naiveMul2 A.q01 B.q10)
  · exact mat2_strassen_combine_c01
      (naiveMul2 A.q00 B.q01) (naiveMul2 A.q00 B.q11) (naiveMul2 A.q01 B.q11)
  · exact mat2_strassen_combine_c10
      (naiveMul2 A.q10 B.q00) (naiveMul2 A.q11 B.q00) (naiveMul2 A.q11 B.q10)
  · exact mat2_strassen_combine_c11
      (naiveMul2 A.q00 B.q00) (naiveMul2 A.q00 B.q11)
      (naiveMul2 A.q11 B.q00) (naiveMul2 A.q11 B.q11)
      (naiveMul2 A.q10 B.q00) (naiveMul2 A.q00 B.q01)
      (naiveMul2 A.q10 B.q01)

theorem strassen_4x4_rank49_lt_naive :
    7 * 7 = 49 ∧ 49 < 4 * 4 * 4 ∧ 64 - 49 = 15 := by
  decide

/-! ## Section 5: 88-Byte OLS1 Lockstep Proof & Zero-Rootkit Cheat Detection -/

def OLS1_MAGIC : Nat := 0x31534c4f -- "OLS1" little-endian
def OLS1_VERSION : Nat := 1
def OLS1_MAX_TICKS : Nat := 4096

theorem ols1_wire_length_88 :
    4 + 4 + 8 + 8 + 8 + 8 + 32 + 8 + 8 = 88 := rfl

structure OLS1Proof where
  magic : Nat
  version : Nat
  seed : Nat
  ticks : Nat
  mldsaCommit : Nat
  mlkemCommit : Nat
  stateDigest : Nat
  p0x : Int
  p0y : Int
  deriving DecidableEq

def headerValid (p : OLS1Proof) : Bool :=
  decide (p.magic = OLS1_MAGIC ∧ p.version = OLS1_VERSION ∧
          1 ≤ p.ticks ∧ p.ticks ≤ OLS1_MAX_TICKS)

def verifyOLS1 (clientProof authProof : OLS1Proof) : Nat :=
  if !headerValid clientProof then 1
  else if clientProof = authProof then 0
  else 2

theorem verify_legit_returns_clean (p : OLS1Proof) (hv : headerValid p = true) :
    verifyOLS1 p p = 0 := by
  simp [verifyOLS1, hv]

theorem verify_mismatch_returns_cheat (c a : OLS1Proof)
    (hv : headerValid c = true) (hne : c ≠ a) :
    verifyOLS1 c a = 2 := by
  simp [verifyOLS1, hv, hne]

theorem verify_invalid_header_returns_1 (c a : OLS1Proof) (hv : headerValid c = false) :
    verifyOLS1 c a = 1 := by
  simp [verifyOLS1, hv]

theorem speedhack_shifts_total_displacement (x r vx : Int) :
    let (xL, rL) := carryStep x r vx
    let (xC, rC) := carryStep x r (vx + 1)
    totalSubUnits xC rC = totalSubUnits xL rL + 1 ∧
    (xC, rC) ≠ (xL, rL) := by
  have hL := carry_step_conserves x r vx
  have hC := carry_step_conserves x r (vx + 1)
  dsimp only at hL hC ⊢
  constructor
  · omega
  · intro heq
    have hx : (carryStep x r (vx + 1)).1 = (carryStep x r vx).1 := congrArg Prod.fst heq
    have hr : (carryStep x r (vx + 1)).2 = (carryStep x r vx).2 := congrArg Prod.snd heq
    unfold totalSubUnits Q_SUB at hL hC
    omega

theorem teleport_shifts_total_displacement (x r vx : Int) :
    let (xL, rL) := carryStep x r vx
    totalSubUnits (xL + 1) rL = totalSubUnits xL rL + 64 ∧
    (xL + 1, rL) ≠ (xL, rL) := by
  unfold totalSubUnits Q_SUB
  constructor
  · omega
  · intro heq
    have hx := congrArg Prod.fst heq
    omega

theorem carry_zero_tamper_breaks_state (x r vx : Int) (hr : r ≠ 0) :
    let (xL, rL) := carryStep x r vx
    let (xC, rC) := carryStep x 0 vx
    totalSubUnits xC rC ≠ totalSubUnits xL rL ∧
    (xC, rC) ≠ (xL, rL) := by
  have hL := carry_step_conserves x r vx
  have hC := carry_step_conserves x 0 vx
  dsimp only at hL hC ⊢
  unfold totalSubUnits Q_SUB at *
  constructor
  · omega
  · intro heq
    have hx : (carryStep x 0 vx).1 = (carryStep x r vx).1 := congrArg Prod.fst heq
    have hr2 : (carryStep x 0 vx).2 = (carryStep x r vx).2 := congrArg Prod.snd heq
    omega

theorem xor1_bit_flip_ne (b : UInt8) : (b ^^^ 1) ≠ b := by
  intro h
  have h2 : ((b ^^^ 1) ^^^ b) = (b ^^^ b) := congrArg (· ^^^ b) h
  have hzero : (b ^^^ b) = 0 := UInt8.xor_self
  have h1 : ((b ^^^ 1) ^^^ b) = 1 := by
    rw [UInt8.xor_comm b 1, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]
  rw [h1, hzero] at h2
  exact absurd h2 (by decide)

inductive PrivilegeRing where
  | UserRing3
  | KernelRing0
  deriving DecidableEq

def zeroRootkitAdmit (ring : PrivilegeRing) (requiresDriver : Bool) : Bool :=
  decide (ring = .UserRing3 ∧ requiresDriver = false)

theorem omega_lockstep_zero_rootkit_admitted :
    zeroRootkitAdmit .UserRing3 false = true := by decide

theorem admitted_never_uses_ring0 (ring : PrivilegeRing) (drv : Bool)
    (h : zeroRootkitAdmit ring drv = true) :
    ring ≠ .KernelRing0 ∧ drv = false := by
  simp [zeroRootkitAdmit] at h
  rcases h with ⟨rfl, rfl⟩
  exact ⟨by decide, rfl⟩

/-! ## Section 6: Broken-Model Negative Controls (Non-Vacuity Refutations) -/

def brokenBarrett20159 (x : Nat) : Nat :=
  let qhat := (x * 20159) / BARRETT_S
  x - qhat * Q_MLKEM

theorem neg_ctrl_barrett_wrong_mult_20159_underflows :
    20159 * Q_MLKEM > BARRETT_S ∧
    ((11082240 * 20159) / BARRETT_S) * Q_MLKEM > 11082240 := by
  decide

theorem neg_ctrl_barrett_out_of_domain_fails :
    mlkemBarrett 100000000 ≥ Q_MLKEM := by
  decide

theorem neg_ctrl_mldsa_single_pass_exceeds_2q :
    mldsaStep 34359738368 ≥ 2 * Q_MLDSA := by
  decide

def brokenStrassenNoM6 (A B : Mat2) : Mat2 :=
  let m0 := (A.a00 + A.a11) * (B.a00 + B.a11)
  let m1 := (A.a10 + A.a11) * B.a00
  let m2 := A.a00 * (B.a01 - B.a11)
  let m3 := A.a11 * (B.a10 - B.a00)
  let m4 := (A.a00 + A.a01) * B.a11
  let m5 := (A.a10 - A.a00) * (B.a00 + B.a01)
  ⟨m0 + m3 - m4, m2 + m4, m1 + m3, m0 - m1 + m2 + m5⟩

theorem neg_ctrl_broken_strassen_missing_m6 :
    brokenStrassenNoM6 ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ ≠
    naiveMul2 ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ := by
  decide

theorem neg_ctrl_carry_zeroing_leaks_37_subunits :
    let (xL, rL) := carryStep 10 37 20
    let (xC, rC) := carryStep 10 0 20
    totalSubUnits xL rL - totalSubUnits xC rC = 37 := by
  decide

def sampleAuthProof : OLS1Proof :=
  { magic := OLS1_MAGIC, version := 1, seed := 20261129, ticks := 60,
    mldsaCommit := 7705753, mlkemCommit := 1213, stateDigest := 0x3e97e903,
    p0x := 120, p0y := -45 }

theorem neg_ctrl_speedhack_proof_caught_rc2 :
    verifyOLS1 { sampleAuthProof with mldsaCommit := 7705754 } sampleAuthProof = 2 := by
  decide

theorem neg_ctrl_teleport_proof_caught_rc2 :
    verifyOLS1 { sampleAuthProof with p0x := 121 } sampleAuthProof = 2 := by
  decide

theorem neg_ctrl_forged_digest_caught_rc2 :
    verifyOLS1 { sampleAuthProof with stateDigest := 0x3e97e902 } sampleAuthProof = 2 := by
  decide

theorem neg_ctrl_zero_ticks_rejected_rc1 :
    verifyOLS1 { sampleAuthProof with ticks := 0 } sampleAuthProof = 1 ∧
    verifyOLS1 { sampleAuthProof with ticks := 4097 } sampleAuthProof = 1 := by
  decide

theorem neg_ctrl_ring0_driver_forbidden :
    zeroRootkitAdmit .KernelRing0 true = false ∧
    zeroRootkitAdmit .UserRing3 true = false := by
  decide

/-! ## Axiom Hygiene Audits (Standard Core Axioms Only) -/

#print axioms carry_step_conserves
#print axioms carry_step_rem_abs_lt_64
#print axioms carry_run_conserves
#print axioms mlkem_barrett_exact
#print axioms mlkem_accum_in_domain
#print axioms mldsa_step_congruent
#print axioms mldsa_reduce_exact
#print axioms mldsa_accum_in_domain
#print axioms strassen_2x2_exact
#print axioms strassen_4x4_exact
#print axioms strassen_4x4_rank49_lt_naive
#print axioms verify_legit_returns_clean
#print axioms verify_mismatch_returns_cheat
#print axioms speedhack_shifts_total_displacement
#print axioms teleport_shifts_total_displacement
#print axioms carry_zero_tamper_breaks_state
#print axioms xor1_bit_flip_ne
#print axioms admitted_never_uses_ring0
#print axioms neg_ctrl_barrett_wrong_mult_20159_underflows
#print axioms neg_ctrl_barrett_out_of_domain_fails
#print axioms neg_ctrl_mldsa_single_pass_exceeds_2q
#print axioms neg_ctrl_broken_strassen_missing_m6
#print axioms neg_ctrl_carry_zeroing_leaks_37_subunits
#print axioms neg_ctrl_speedhack_proof_caught_rc2
#print axioms neg_ctrl_teleport_proof_caught_rc2
#print axioms neg_ctrl_forged_digest_caught_rc2
#print axioms neg_ctrl_zero_ticks_rejected_rc1
#print axioms neg_ctrl_ring0_driver_forbidden

end OmegaLockstepLaw
