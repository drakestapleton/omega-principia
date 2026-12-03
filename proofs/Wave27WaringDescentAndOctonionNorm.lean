/-
  Wave 27: Universal p-Adic Infinite-Descent Waring Power-Sum Obstructions
  (Legendre 4^a(8b+7) 3-Squares, Sums-of-3-Cubes Mod-9, Arbitrary-m <= 15 16-Adic
   16^a(16b+r) Quartic Waring Descent) & Universal Euler 4-Square / Degen-Graves
  8-Square Octonion Norm Multiplicativity in Zero-Mathlib Lean 4.36.0!

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave27WaringDescentOctonion

-- ============================================================================
-- SECTION 1: UNIVERSAL 2-ADIC DESCENT FOR LEGENDRE 4^a(8b + 7) (ALL a in N!)
-- ============================================================================

private theorem sq_mod8 (x : Int) :
    x ^ 2 % 8 = 0 \/ x ^ 2 % 8 = 1 \/ x ^ 2 % 8 = 4 := by
  have h : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    rw [Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one, Int.mul_emod]
  rw [h]
  have hlo : 0 <= x % 8 := Int.emod_nonneg x (by omega)
  have hhi : x % 8 < 8 := Int.emod_lt_of_pos x (by omega)
  have hcases : x % 8 = 0 \/ x % 8 = 1 \/ x % 8 = 2 \/ x % 8 = 3 \/
                x % 8 = 4 \/ x % 8 = 5 \/ x % 8 = 6 \/ x % 8 = 7 := by omega
  rcases hcases with hr | hr | hr | hr | hr | hr | hr | hr <;> (rw [hr]; decide)

private theorem sq_even_of_3sq_div4 (x y z : Int)
    (h4 : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0) :
    x % 2 = 0 /\ y % 2 = 0 /\ z % 2 = 0 := by
  have hsq : forall u : Int, u ^ 2 % 4 = if u % 2 = 0 then 0 else 1 := by
    intro u
    have hrem : u % 2 = 0 \/ u % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · simp only [h0, ↓reduceIte]
      have hu : u = 2 * (u / 2) := by omega
      have h2 : u ^ 2 = 4 * ((u / 2) * (u / 2)) := by
        have : forall q : Int, (2 * q) ^ 2 = 4 * (q * q) := by intro q; grind
        rw [← this (u / 2), ← hu]
      rw [h2]; omega
    · have hne : u % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have hu : u = 2 * (u / 2) + 1 := by omega
      have h2 : u ^ 2 = 4 * ((u / 2) * (u / 2) + (u / 2)) + 1 := by
        have : forall q : Int, (2 * q + 1) ^ 2 = 4 * (q * q + q) + 1 := by intro q; grind
        rw [← this (u / 2), ← hu]
      rw [h2]; omega
  have hx := hsq x; have hy := hsq y; have hz := hsq z
  have hsum : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = (x ^ 2 % 4 + y ^ 2 % 4 + z ^ 2 % 4) % 4 := by
    rw [Int.add_emod, Int.add_emod (x ^ 2) (y ^ 2) 4]
    rw [Int.add_emod (x ^ 2 % 4 + y ^ 2 % 4) (z ^ 2 % 4) 4, Int.emod_emod]
  rw [hsum, hx, hy, hz] at h4
  split at h4 <;> split at h4 <;> split at h4 <;> omega

/-- Universal Theorem 1 (Legendre 4^a(8b + 7) Three-Square Infinite-Descent Obstruction):
    For ALL a in Nat and ALL integers b, x, y, z, x^2 + y^2 + z^2 != 4^a * (8*b + 7)! -/
theorem legendre_3sq_4a_8b7_impossible :
    forall (a : Nat) (b x y z : Int),
      x ^ 2 + y ^ 2 + z ^ 2 ≠ ((4 ^ a : Nat) : Int) * (8 * b + 7) := by
  intro a
  induction a with
  | zero =>
    intro b x y z h
    have hx := sq_mod8 x; have hy := sq_mod8 y; have hz := sq_mod8 z
    have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 7 := by
      rw [h]; simp only [Nat.pow_zero, Int.natCast_one, Int.one_mul]; omega
    have hsum : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = (x ^ 2 % 8 + y ^ 2 % 8 + z ^ 2 % 8) % 8 := by
      rw [Int.add_emod, Int.add_emod (x ^ 2) (y ^ 2) 8]
      rw [Int.add_emod (x ^ 2 % 8 + y ^ 2 % 8) (z ^ 2 % 8) 8, Int.emod_emod]
    rw [hsum] at hmod
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;> omega
  | succ k ih =>
    intro b x y z h
    have h4pow : ((4 ^ (k + 1) : Nat) : Int) = 4 * ((4 ^ k : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
    rw [h4pow, Int.mul_assoc] at h
    have h4 : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by rw [h]; omega
    have ⟨hx2, hy2, hz2⟩ := sq_even_of_3sq_div4 x y z h4
    have h2sq : forall u : Int, u % 2 = 0 -> u ^ 2 = 4 * (u / 2) ^ 2 := by
      intro u hu0
      have hu : u = 2 * (u / 2) := by omega
      have halg : forall q : Int, (2 * q) ^ 2 = 4 * q ^ 2 := by intro q; grind
      rw [← halg (u / 2), ← hu]
    have hdesc : (x / 2) ^ 2 + (y / 2) ^ 2 + (z / 2) ^ 2 = ((4 ^ k : Nat) : Int) * (8 * b + 7) := by
      have hx' := h2sq x hx2
      have hy' := h2sq y hy2
      have hz' := h2sq z hz2
      omega
    exact ih b (x / 2) (y / 2) (z / 2) hdesc

-- ============================================================================
-- SECTION 2: UNIVERSAL SUMS-OF-THREE-CUBES MOD-9 OBSTRUCTION (ALL b, x, y, z)
-- ============================================================================

private theorem cube_mod9 (x : Int) :
    x ^ 3 % 9 = 0 \/ x ^ 3 % 9 = 1 \/ x ^ 3 % 9 = 8 := by
  have h : x ^ 3 % 9 = (x % 9) ^ 3 % 9 := by
    have h1 : x ^ 3 = x * x * x := by grind
    have h2 : (x % 9) ^ 3 = (x % 9) * (x % 9) * (x % 9) := by grind
    rw [h1, h2, Int.mul_emod, Int.mul_emod x x 9]
    rw [Int.mul_emod ((x % 9) * (x % 9)) (x % 9) 9, Int.mul_emod (x % 9) (x % 9) 9, Int.emod_emod]
  rw [h]
  have hlo : 0 <= x % 9 := Int.emod_nonneg x (by omega)
  have hhi : x % 9 < 9 := Int.emod_lt_of_pos x (by omega)
  have hcases : x % 9 = 0 \/ x % 9 = 1 \/ x % 9 = 2 \/ x % 9 = 3 \/ x % 9 = 4 \/
                x % 9 = 5 \/ x % 9 = 6 \/ x % 9 = 7 \/ x % 9 = 8 := by omega
  rcases hcases with hr | hr | hr | hr | hr | hr | hr | hr | hr <;> (rw [hr]; decide)

/-- Universal Theorem 2 (Sums-of-Three-Cubes Mod-9 Obstruction):
    For ALL integers b, x, y, z, x^3 + y^3 + z^3 != 9*b + 4 AND != 9*b + 5! -/
theorem waring_3cube_mod9_impossible (b x y z : Int) :
    x ^ 3 + y ^ 3 + z ^ 3 ≠ 9 * b + 4 /\ x ^ 3 + y ^ 3 + z ^ 3 ≠ 9 * b + 5 := by
  have hx := cube_mod9 x; have hy := cube_mod9 y; have hz := cube_mod9 z
  have hsum : (x ^ 3 + y ^ 3 + z ^ 3) % 9 = (x ^ 3 % 9 + y ^ 3 % 9 + z ^ 3 % 9) % 9 := by
    rw [Int.add_emod, Int.add_emod (x ^ 3) (y ^ 3) 9]
    rw [Int.add_emod (x ^ 3 % 9 + y ^ 3 % 9) (z ^ 3 % 9) 9, Int.emod_emod]
  constructor <;> (intro h; have hm : (x ^ 3 + y ^ 3 + z ^ 3) % 9 = 4 \/ (x ^ 3 + y ^ 3 + z ^ 3) % 9 = 5 := by rw [h]; omega)
  all_goals
    rw [hsum] at hm
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;> omega

-- ============================================================================
-- SECTION 3: HEADLINE UNIVERSAL THEOREM 3 — ARBITRARY-m <= 15 16-ADIC DESCENT
--            FOR WARING FOURTH POWERS (ALL a in N, ALL m < r < 16!)
-- ============================================================================

def powSum4 : List Int -> Int
  | [] => 0
  | x :: xs => x ^ 4 + powSum4 xs

private theorem pow4_mod16 (x : Int) :
    (x % 2 = 0 -> x ^ 4 % 16 = 0) /\ (x % 2 ≠ 0 -> x ^ 4 % 16 = 1) := by
  have hrem : x % 2 = 0 \/ x % 2 = 1 := by omega
  constructor
  · intro h0
    have hx : x = 2 * (x / 2) := by omega
    have h16 : x ^ 4 = 16 * ((x / 2) ^ 4) := by rw [hx]; grind
    rw [h16]; omega
  · intro hne
    have h1 : x % 2 = 1 := by omega
    have hx : x = 2 * (x / 2) + 1 := by omega
    have h16 : x ^ 4 = 16 * ((x / 2) ^ 4 + 2 * (x / 2) ^ 3 + (x / 2) ^ 2) + 8 * ((x / 2) * ((x / 2) + 1)) + 1 := by
      rw [hx]; grind
    have heven : ((x / 2) * ((x / 2) + 1)) % 2 = 0 := by
      have hq : (x / 2) % 2 = 0 \/ (x / 2) % 2 = 1 := by omega
      rcases hq with hq | hq
      · have : x / 2 = 2 * ((x / 2) / 2) := by omega
        rw [this]; grind
      · have : x / 2 = 2 * ((x / 2) / 2) + 1 := by omega
        rw [this]; grind
    have h8 : 8 * ((x / 2) * ((x / 2) + 1)) % 16 = 0 := by omega
    omega

def oddCount : List Int -> Nat
  | [] => 0
  | x :: xs => (if x % 2 = 0 then 0 else 1) + oddCount xs

private theorem oddCount_le_len (xs : List Int) : oddCount xs <= xs.length := by
  induction xs with
  | nil => simp [oddCount]
  | cons x xs ih =>
    simp only [oddCount, List.length_cons]
    split <;> omega

private theorem powSum4_congr_oddCount (xs : List Int) :
    powSum4 xs % 16 = (oddCount xs : Int) % 16 := by
  induction xs with
  | nil => simp [powSum4, oddCount]
  | cons x xs ih =>
    simp only [powSum4, oddCount]
    rw [Int.add_emod, ih]
    have h4 := pow4_mod16 x
    split
    · rename_i h0
      rw [h4.1 h0, Int.zero_add, Int.emod_emod]
      simp
    · rename_i hne
      rw [h4.2 hne]
      have hl : (((1 + oddCount xs : Nat) : Int)) = 1 + (oddCount xs : Int) := by omega
      rw [hl, Int.add_emod 1 (oddCount xs : Int) 16, Int.add_emod 1 ((oddCount xs : Int) % 16) 16, Int.emod_emod]

private theorem powSum4_half_of_oddCount_zero (xs : List Int) (hz : oddCount xs = 0) :
    powSum4 xs = 16 * powSum4 (xs.map (fun x => x / 2)) := by
  induction xs with
  | nil => simp [powSum4]
  | cons x xs ih =>
    simp only [oddCount] at hz
    have hx0 : x % 2 = 0 := by
      split at hz
      · assumption
      · omega
    have hxs0 : oddCount xs = 0 := by
      split at hz <;> omega
    have hx : x = 2 * (x / 2) := by omega
    have hx4 : x ^ 4 = 16 * (x / 2) ^ 4 := by rw [hx]; grind
    simp only [powSum4, List.map_cons, hx4, ih hxs0]
    omega

/-- HEADLINE UNIVERSAL THEOREM 3 (Arbitrary-m <= 15 16-Adic Infinite-Descent Waring Quartic Obstruction):
    For ALL a in Nat, ALL lists xs with xs.length <= 15, ALL b in Int, and ALL r with xs.length < r < 16:
      sum_{x in xs} x^4 != 16^a * (16*b + r)! -/
theorem waring_k_4th_powers_16a_descent :
    forall (a : Nat) (xs : List Int) (b r : Int),
      xs.length <= 15 -> (xs.length : Int) < r -> r < 16 ->
      powSum4 xs ≠ ((16 ^ a : Nat) : Int) * (16 * b + r) := by
  intro a
  induction a with
  | zero =>
    intro xs b r hlen hlo hhi h
    have hmod := powSum4_congr_oddCount xs
    have hoc := oddCount_le_len xs
    have h1 : powSum4 xs % 16 = r := by
      rw [h]; simp only [Nat.pow_zero, Int.natCast_one, Int.one_mul]; omega
    have h2 : (oddCount xs : Int) % 16 = (oddCount xs : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    omega
  | succ k ih =>
    intro xs b r hlen hlo hhi h
    have h16pow : ((16 ^ (k + 1) : Nat) : Int) = 16 * ((16 ^ k : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
    rw [h16pow, Int.mul_assoc] at h
    have hmod0 : powSum4 xs % 16 = 0 := by rw [h]; omega
    have hoc_mod := powSum4_congr_oddCount xs
    have hoc_le := oddCount_le_len xs
    have hoc0 : oddCount xs = 0 := by
      have h2 : (oddCount xs : Int) % 16 = (oddCount xs : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    have hhalf := powSum4_half_of_oddCount_zero xs hoc0
    have hdesc : powSum4 (xs.map (fun x => x / 2)) = ((16 ^ k : Nat) : Int) * (16 * b + r) := by omega
    have hlen' : (xs.map (fun x => x / 2)).length = xs.length := List.length_map _
    exact ih (xs.map (fun x => x / 2)) b r (by omega) (by omega) hhi hdesc

-- ============================================================================
-- SECTION 4: UNIVERSAL EULER 4-SQUARE & DEGEN-GRAVES 8-SQUARE OCTONION IDENTITIES
-- ============================================================================

/-- Universal Theorem 4a (Euler Four-Square / Quaternion Norm Multiplicativity): -/
theorem euler_4sq_norm_multiplicative (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    (a1^2 + a2^2 + a3^2 + a4^2) * (b1^2 + b2^2 + b3^2 + b4^2) =
      (a1*b1 - a2*b2 - a3*b3 - a4*b4)^2 +
      (a1*b2 + a2*b1 + a3*b4 - a4*b3)^2 +
      (a1*b3 - a2*b4 + a3*b1 + a4*b2)^2 +
      (a1*b4 + a2*b3 - a3*b2 + a4*b1)^2 := by
  grind

/-- Universal Theorem 4b (Degen-Graves Eight-Square / Octonion Norm Multiplicativity): -/
theorem degen_8sq_norm_multiplicative
    (a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 : Int) :
    (a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 + a7^2 + a8^2) *
    (b1^2 + b2^2 + b3^2 + b4^2 + b5^2 + b6^2 + b7^2 + b8^2) =
      (a1*b1 - a2*b2 - a3*b3 - a4*b4 - a5*b5 - a6*b6 - a7*b7 - a8*b8)^2 +
      (a1*b2 + a2*b1 + a3*b4 - a4*b3 + a5*b6 - a6*b5 - a7*b8 + a8*b7)^2 +
      (a1*b3 - a2*b4 + a3*b1 + a4*b2 + a5*b7 + a6*b8 - a7*b5 - a8*b6)^2 +
      (a1*b4 + a2*b3 - a3*b2 + a4*b1 + a5*b8 - a6*b7 + a7*b6 - a8*b5)^2 +
      (a1*b5 - a2*b6 - a3*b7 - a4*b8 + a5*b1 + a6*b2 + a7*b3 + a8*b4)^2 +
      (a1*b6 + a2*b5 - a3*b8 + a4*b7 - a5*b2 + a6*b1 - a7*b4 + a8*b3)^2 +
      (a1*b7 + a2*b8 + a3*b5 - a4*b6 - a5*b3 + a6*b4 + a7*b1 - a8*b2)^2 +
      (a1*b8 - a2*b7 + a3*b6 + a4*b5 - a5*b4 - a6*b3 + a7*b2 + a8*b1)^2 := by
  grind

-- ============================================================================
-- SECTION 5: ADVERSARIAL BROKEN-MODEL NEGATIVE CONTROLS (4 ZERO-AXIOM neg_ctrl_*)
-- ============================================================================

/-- NEG CTRL 1: 4 squares DO represent 7 = 2^2 + 1^2 + 1^2 + 1^2 (3-square obstruction is sharp)! -/
theorem neg_ctrl_4sq_hits_7 :
    (2 : Int) ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 = 7 := by
  decide

/-- NEG CTRL 2: 3 cubes DO represent 3 = 1^3 + 1^3 + 1^3 (mod-9 residue 3 is reachable)! -/
theorem neg_ctrl_3cube_hits_3 :
    (1 : Int) ^ 3 + 1 ^ 3 + 1 ^ 3 = 3 := by
  decide

/-- NEG CTRL 3: 16 fourth powers DO represent 16 = 1^4 + ... + 1^4 (m <= 15 descent bound is SHARP)! -/
theorem neg_ctrl_16_4th_powers_hits_16 :
    powSum4 (List.replicate 16 (1 : Int)) = 16 := by
  decide

/-- NEG CTRL 4: Flipping one sign in Degen's 8-square composition breaks norm multiplicativity! -/
theorem neg_ctrl_degen_8sq_tamper_fails :
    let (a1,a2,a3,a4,a5,a6,a7,a8) : Int × Int × Int × Int × Int × Int × Int × Int := (1,2,3,4,5,6,7,8)
    let (b1,b2,b3,b4,b5,b6,b7,b8) : Int × Int × Int × Int × Int × Int × Int × Int := (2,3,5,7,11,13,17,19)
    let lhs := (a1^2+a2^2+a3^2+a4^2+a5^2+a6^2+a7^2+a8^2) * (b1^2+b2^2+b3^2+b4^2+b5^2+b6^2+b7^2+b8^2)
    let bad :=
      (a1*b1 + a2*b2 - a3*b3 - a4*b4 - a5*b5 - a6*b6 - a7*b7 - a8*b8)^2 +
      (a1*b2 + a2*b1 + a3*b4 - a4*b3 + a5*b6 - a6*b5 - a7*b8 + a8*b7)^2 +
      (a1*b3 - a2*b4 + a3*b1 + a4*b2 + a5*b7 + a6*b8 - a7*b5 - a8*b6)^2 +
      (a1*b4 + a2*b3 - a3*b2 + a4*b1 + a5*b8 - a6*b7 + a7*b6 - a8*b5)^2 +
      (a1*b5 - a2*b6 - a3*b7 - a4*b8 + a5*b1 + a6*b2 + a7*b3 + a8*b4)^2 +
      (a1*b6 + a2*b5 - a3*b8 + a4*b7 - a5*b2 + a6*b1 - a7*b4 + a8*b3)^2 +
      (a1*b7 + a2*b8 + a3*b5 - a4*b6 - a5*b3 + a6*b4 + a7*b1 - a8*b2)^2 +
      (a1*b8 - a2*b7 + a3*b6 + a4*b5 - a5*b4 - a6*b3 + a7*b2 + a8*b1)^2
    lhs ≠ bad := by
  decide

-- ============================================================================
-- AXIOM AUDIT
-- ============================================================================
#print axioms legendre_3sq_4a_8b7_impossible
#print axioms waring_3cube_mod9_impossible
#print axioms waring_k_4th_powers_16a_descent
#print axioms euler_4sq_norm_multiplicative
#print axioms degen_8sq_norm_multiplicative
#print axioms neg_ctrl_4sq_hits_7
#print axioms neg_ctrl_3cube_hits_3
#print axioms neg_ctrl_16_4th_powers_hits_16
#print axioms neg_ctrl_degen_8sq_tamper_fails

end Wave27WaringDescentOctonion
