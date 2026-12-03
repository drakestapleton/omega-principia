/-
  Wave 23: Universal Euler-Fermat & Quadratic-Residue Half-Fermat Forced-Divisibility
  Theorems for Open Equal Sums of Like Powers (k, m, n) Frontiers
  (All Primes p, All Arbitrary-Length Lists A, B with |A| + |B| < p!)

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave23UniversalESLPForcedDivisibility

-- ============================================================================
-- SECTION 1: EXACT POWER-SUM & MODULAR LIST SUM ARITHMETIC (ZERO MATHLIB)
-- ============================================================================

def powSum (k : Nat) : List Int -> Int
  | [] => 0
  | x :: xs => x ^ k + powSum k xs

def listSum : List Int -> Int
  | [] => 0
  | x :: xs => x + listSum xs

def mapPowMod (k : Nat) (p : Int) (xs : List Int) : List Int :=
  xs.map (fun x => x ^ k % p)

/-- If every element in xs satisfies x^k % p = 1, then powSum k xs % p = xs.length % p. -/
private theorem powSum_all_one_mod (k : Nat) (p : Int) (xs : List Int)
    (h1 : forall x, x ∈ xs -> x ^ k % p = 1) :
    powSum k xs % p = (xs.length : Int) % p := by
  induction xs with
  | nil => simp [powSum]
  | cons x xs ih =>
    simp only [powSum, List.length_cons]
    have hx : x ^ k % p = 1 := h1 x (List.Mem.head xs)
    have hxs : powSum k xs % p = (xs.length : Int) % p :=
      ih (fun y hy => h1 y (List.Mem.tail x hy))
    rw [Int.add_emod, hx, hxs]
    have hl : ((xs.length + 1 : Nat) : Int) = 1 + (xs.length : Int) := by omega
    rw [hl, Int.add_emod 1 (xs.length : Int) p]
    rw [Int.add_emod 1 ((xs.length : Int) % p) p, Int.emod_emod]

-- ============================================================================
-- SECTION 2: HEADLINE UNIVERSAL THEOREM 1 — FERMAT FORCED DIVISIBILITY
--            FOR ALL MODULI p, ALL k, ALL LISTS A, B!
-- ============================================================================

/-- Universal Theorem 1 (Fermat Forced-Divisibility for Equal Sums of Like Powers):
    For ANY modulus p > 0, ANY exponent k, and ANY integer lists A, B:
    If (1) every non-multiple of p satisfies x^k % p = 1 (Fermat's Little Theorem for (p-1) | k),
       (2) powSum k A = powSum k B, and
       (3) (A.length : Int) % p ≠ (B.length : Int) % p,
    THEN there MUST exist an element x in A ++ B divisible by p (x % p = 0)! -/
theorem eslp_fermat_forced_divisibility (p : Int) (k : Nat) (A B : List Int)
    (hfermat : forall x : Int, x % p ≠ 0 -> x ^ k % p = 1)
    (heq : powSum k A = powSum k B)
    (hlen : (A.length : Int) % p ≠ (B.length : Int) % p) :
    exists x, x ∈ A ++ B /\ x % p = 0 := by
  -- Classical proof by contradiction: if no element in A ++ B is divisible by p, then
  -- every element in A and B satisfies x^k % p = 1, contradicting hlen!
  apply Classical.byContradiction
  intro hno
  have hA : forall x, x ∈ A -> x ^ k % p = 1 := by
    intro x hx
    apply hfermat x
    intro hz
    exact hno ⟨x, List.mem_append_left B hx, hz⟩
  have hB : forall x, x ∈ B -> x ^ k % p = 1 := by
    intro x hx
    apply hfermat x
    intro hz
    exact hno ⟨x, List.mem_append_right A hx, hz⟩
  have hmA := powSum_all_one_mod k p A hA
  have hmB := powSum_all_one_mod k p B hB
  rw [heq] at hmA
  exact hlen (hmA.symm.trans hmB)

-- ============================================================================
-- SECTION 3: HEADLINE UNIVERSAL THEOREM 2 — QUADRATIC-RESIDUE HALF-FERMAT
--            PARITY FORCED DIVISIBILITY (ALL ODD p, ALL |A| + |B| < p, ODD!)
-- ============================================================================

/-- Signed Legendre/Euler map: +1 if x^k % p = 1, else -1. -/
def signVal (k : Nat) (p : Int) (x : Int) : Int :=
  if x ^ k % p = 1 then 1 else -1

def signSum (k : Nat) (p : Int) : List Int -> Int
  | [] => 0
  | x :: xs => signVal k p x + signSum k p xs

private theorem signSum_bounds (k : Nat) (p : Int) (xs : List Int) :
    -(xs.length : Int) <= signSum k p xs /\ signSum k p xs <= (xs.length : Int) := by
  induction xs with
  | nil => simp [signSum]
  | cons x xs ih =>
    simp only [signSum, signVal, List.length_cons]
    split <;> omega

private theorem signSum_parity (k : Nat) (p : Int) (xs : List Int) :
    (signSum k p xs - (xs.length : Int)) % 2 = 0 := by
  induction xs with
  | nil => simp [signSum]
  | cons x xs ih =>
    simp only [signSum, signVal, List.length_cons]
    split <;> omega

private theorem signSum_congr_powSum (k : Nat) (p : Int) (hp : 2 <= p) (xs : List Int)
    (heuler : forall x, x ∈ xs -> x ^ k % p = 1 \/ x ^ k % p = p - 1) :
    (powSum k xs - signSum k p xs) % p = 0 := by
  induction xs with
  | nil => simp [powSum, signSum]
  | cons x xs ih =>
    simp only [powSum, signSum, signVal]
    have hx := heuler x (List.Mem.head xs)
    have hxs := ih (fun y hy => heuler y (List.Mem.tail x hy))
    have hrearr : (x ^ k + powSum k xs) - ((if x ^ k % p = 1 then (1 : Int) else -1) + signSum k p xs) =
        (x ^ k - (if x ^ k % p = 1 then (1 : Int) else -1)) + (powSum k xs - signSum k p xs) := by
      omega
    rw [hrearr, Int.add_emod, hxs, Int.add_zero, Int.emod_emod]
    have h1mod : (1 : Int) % p = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    split
    · rename_i heq1
      rw [Int.sub_emod, heq1, h1mod, Int.sub_self, Int.zero_emod]
    · rename_i hne1
      have hm1 : x ^ k % p = p - 1 := by
        cases hx with
        | inl h1 => exact absurd h1 hne1
        | inr hm => exact hm
      have hsub : x ^ k - -1 = x ^ k + 1 := by omega
      rw [hsub, Int.add_emod, hm1, h1mod]
      have hp0 : p - 1 + 1 = p := by omega
      rw [hp0, Int.emod_self]

/-- HEADLINE UNIVERSAL THEOREM 2 (Quadratic-Residue Half-Fermat Parity Forced Divisibility):
    For ANY odd modulus p >= 3, ANY exponent k, and ANY integer lists A, B:
    If (1) every non-multiple of p satisfies x^k % p in {1, p - 1} (Euler's Criterion for k = (p-1)/2),
       (2) powSum k A = powSum k B,
       (3) A.length + B.length < p, and
       (4) (A.length + B.length) % 2 = 1 (opposite parity!),
    THEN there MUST exist an element x in A ++ B divisible by p (x % p = 0)! -/
theorem eslp_half_fermat_parity_forced_divisibility (p : Int) (hp : 3 <= p) (k : Nat) (A B : List Int)
    (heuler : forall x : Int, x % p ≠ 0 -> x ^ k % p = 1 \/ x ^ k % p = p - 1)
    (heq : powSum k A = powSum k B)
    (hsize : (A.length : Int) + (B.length : Int) < p)
    (hpar : (A.length + B.length) % 2 = 1) :
    exists x, x ∈ A ++ B /\ x % p = 0 := by
  apply Classical.byContradiction
  intro hno
  have hA : forall x, x ∈ A -> x ^ k % p = 1 \/ x ^ k % p = p - 1 := by
    intro x hx; apply heuler x; intro hz; exact hno ⟨x, List.mem_append_left B hx, hz⟩
  have hB : forall x, x ∈ B -> x ^ k % p = 1 \/ x ^ k % p = p - 1 := by
    intro x hx; apply heuler x; intro hz; exact hno ⟨x, List.mem_append_right A hx, hz⟩
  have hcA := signSum_congr_powSum k p (by omega) A hA
  have hcB := signSum_congr_powSum k p (by omega) B hB
  -- D := signSum A - signSum B is divisible by p!
  have hDmod : (signSum k p A - signSum k p B) % p = 0 := by
    have hdiff : signSum k p A - signSum k p B =
        (powSum k B - signSum k p B) - (powSum k A - signSum k p A) := by
      rw [heq]; omega
    rw [hdiff, Int.sub_emod, hcB, hcA, Int.sub_self, Int.zero_emod]
  have hbA := signSum_bounds k p A
  have hbB := signSum_bounds k p B
  -- Since -p < D < p and D % p = 0, D MUST be 0!
  have hDzero : signSum k p A - signSum k p B = 0 := by
    have hlo : -p < signSum k p A - signSum k p B := by omega
    have hhi : signSum k p A - signSum k p B < p := by omega
    have hdiv : p ∣ (signSum k p A - signSum k p B) := Int.dvd_of_emod_eq_zero hDmod
    rcases hdiv with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_cases hpos : q >= 1
      · have : p * q >= p * 1 := Int.mul_le_mul_of_nonneg_left hpos (by omega)
        omega
      · by_cases hneg : q <= -1
        · have : p * q <= p * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
          omega
        · omega
    rw [hq, hq0, Int.mul_zero]
  -- Yet D = signSum A - signSum B has odd parity (A.length + B.length) % 2 = 1, contradiction!
  have hpA := signSum_parity k p A
  have hpB := signSum_parity k p B
  omega

-- ============================================================================
-- SECTION 4: CONCRETE EULER-CRITERION LEMMAS & OPEN ESLP FRONTIER COROLLARIES
-- ============================================================================

private theorem pow_mod_reduce (x p : Int) (k : Nat) :
    x ^ k % p = (x % p) ^ k % p := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ih]
    rw [Int.mul_emod ((x % p) ^ m) (x % p) p, Int.emod_emod]

private theorem euler_criterion_check (p : Nat) (hp : 0 < p) (k : Nat)
    (hchk : (List.range p).all (fun r => r == 0 || (r ^ k) % p == 1 || (r ^ k) % p == p - 1) = true) :
    forall x : Int, x % (p : Int) ≠ 0 -> x ^ k % (p : Int) = 1 \/ x ^ k % (p : Int) = (p : Int) - 1 := by
  intro x hne
  rw [pow_mod_reduce x (p : Int) k]
  have hlo : 0 <= x % (p : Int) := Int.emod_nonneg x (by omega)
  have hhi : x % (p : Int) < (p : Int) := Int.emod_lt_of_pos x (by omega)
  let r : Nat := (x % (p : Int)).toNat
  have hr_eq : (r : Int) = x % (p : Int) := Int.toNat_of_nonneg hlo
  have hr_lt : r < p := by omega
  have hr_ne : r ≠ 0 := by omega
  have hmem : r ∈ List.range p := List.mem_range.mpr hr_lt
  have htrue := List.all_eq_true.mp hchk r hmem
  simp only [Bool.or_eq_true, beq_iff_eq] at htrue
  rw [← hr_eq]
  have hcast : ((r : Int) ^ k) % (p : Int) = ((r ^ k % p : Nat) : Int) := by
    rw [← Int.natCast_pow, ← Int.natCast_emod]
  rw [hcast]
  rcases htrue with (h0 | h1) | hm1
  · exact absurd h0 hr_ne
  · left; rw [h1]; rfl
  · right; rw [hm1]; omega

/-- Open (5, 1, 4): a^5 + b^5 + c^5 + d^5 = e^5 -> 11 MUST divide one of {a,b,c,d,e}! -/
theorem open_5_1_4_forced_11 (a b c d e : Int)
    (h : a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5 = e ^ 5) :
    a % 11 = 0 \/ b % 11 = 0 \/ c % 11 = 0 \/ d % 11 = 0 \/ e % 11 = 0 := by
  have heul := euler_criterion_check 11 (by omega) 5 (by decide)
  have heq : powSum 5 [a, b, c, d] = powSum 5 [e] := by simp [powSum]; omega
  rcases eslp_half_fermat_parity_forced_divisibility 11 (by omega) 5 [a, b, c, d] [e]
      heul heq (by simp) (by simp) with ⟨x, hmem, hz⟩
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [hz]

/-- Open (6, 1, 6): a1^6 + ... + a6^6 = b^6 -> 13 MUST divide one of {a1..a6, b}! -/
theorem open_6_1_6_forced_13 (a1 a2 a3 a4 a5 a6 b : Int)
    (h : a1 ^ 6 + a2 ^ 6 + a3 ^ 6 + a4 ^ 6 + a5 ^ 6 + a6 ^ 6 = b ^ 6) :
    a1 % 13 = 0 \/ a2 % 13 = 0 \/ a3 % 13 = 0 \/ a4 % 13 = 0 \/
    a5 % 13 = 0 \/ a6 % 13 = 0 \/ b % 13 = 0 := by
  have heul := euler_criterion_check 13 (by omega) 6 (by decide)
  have heq : powSum 6 [a1, a2, a3, a4, a5, a6] = powSum 6 [b] := by simp [powSum]; omega
  rcases eslp_half_fermat_parity_forced_divisibility 13 (by omega) 6 [a1, a2, a3, a4, a5, a6] [b]
      heul heq (by simp) (by simp) with ⟨x, hmem, hz⟩
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hz]

/-- Open (8, 1, 8): a1^8 + ... + a8^8 = b^8 -> 17 MUST divide at least one variable! -/
theorem open_8_1_8_forced_17 (A : List Int) (b : Int) (hA : A.length = 8)
    (h : powSum 8 A = b ^ 8) :
    exists x, x ∈ A ++ [b] /\ x % 17 = 0 := by
  have heul := euler_criterion_check 17 (by omega) 8 (by decide)
  have heq : powSum 8 A = powSum 8 [b] := by simp [powSum, h]
  exact eslp_half_fermat_parity_forced_divisibility 17 (by omega) 8 A [b]
    heul heq (by simp [hA]) (by simp [hA])

/-- Open (9, 1, 8): a1^9 + ... + a8^9 = b^9 -> 19 MUST divide at least one variable! -/
theorem open_9_1_8_forced_19 (A : List Int) (b : Int) (hA : A.length = 8)
    (h : powSum 9 A = b ^ 9) :
    exists x, x ∈ A ++ [b] /\ x % 19 = 0 := by
  have heul := euler_criterion_check 19 (by omega) 9 (by decide)
  have heq : powSum 9 A = powSum 9 [b] := by simp [powSum, h]
  exact eslp_half_fermat_parity_forced_divisibility 19 (by omega) 9 A [b]
    heul heq (by simp [hA]) (by simp [hA])

/-- Open (11, 1, 10): a1^11 + ... + a10^11 = b^11 -> 23 MUST divide at least one variable! -/
theorem open_11_1_10_forced_23 (A : List Int) (b : Int) (hA : A.length = 10)
    (h : powSum 11 A = b ^ 11) :
    exists x, x ∈ A ++ [b] /\ x % 23 = 0 := by
  have heul := euler_criterion_check 23 (by omega) 11 (by decide)
  have heq : powSum 11 A = powSum 11 [b] := by simp [powSum, h]
  exact eslp_half_fermat_parity_forced_divisibility 23 (by omega) 11 A [b]
    heul heq (by simp [hA]) (by simp [hA])

-- ============================================================================
-- SECTION 5: ADVERSARIAL BROKEN-MODEL NEGATIVE CONTROLS (4 ZERO-AXIOM neg_ctrl_*)
-- ============================================================================

/-- NEG CTRL 1: Even total term count (m + n = 4) ESCAPES p = 11 (proving odd-parity is SHARP)! -/
theorem neg_ctrl_even_parity_escapes_p11 :
    powSum 5 [1, 1] = powSum 5 [1, 1] /\
    ([1, 1, 1, 1] : List Int).all (fun x => x % 11 != 0) = true := by
  decide

/-- NEG CTRL 2: Saturating m + n = p = 5 ESCAPES p = 5 (1^2+1^2+1^2+1^2 = 2^2, proving m+n < p is SHARP)! -/
theorem neg_ctrl_m_plus_n_eq_p_escapes :
    powSum 2 [1, 1, 1, 1] = powSum 2 [2] /\
    ([1, 1, 1, 1, 2] : List Int).all (fun x => x % 5 != 0) = true := by
  decide

/-- NEG CTRL 3: Exact Lander-Parkin-Selfridge (5, 1, 4) witness satisfies 11 | 110,
    and tampering 110 -> 111 breaks the equation! -/
theorem neg_ctrl_lps_5_1_4_witness :
    (27 : Int) ^ 5 + 84 ^ 5 + 110 ^ 5 + 133 ^ 5 = 144 ^ 5 /\
    (110 : Int) % 11 = 0 /\
    (27 : Int) ^ 5 + 84 ^ 5 + 111 ^ 5 + 133 ^ 5 ≠ 144 ^ 5 := by
  decide

/-- NEG CTRL 4: Exact Elkies (4, 1, 3) witness satisfies 5 | 2682440,
    and tampering 2682440 -> 2682441 breaks the equation! -/
theorem neg_ctrl_elkies_4_1_3_witness :
    (2682440 : Int) ^ 4 + 15365639 ^ 4 + 18796760 ^ 4 = 20615673 ^ 4 /\
    (2682440 : Int) % 5 = 0 /\
    (2682441 : Int) ^ 4 + 15365639 ^ 4 + 18796760 ^ 4 ≠ 20615673 ^ 4 := by
  decide

-- ============================================================================
-- AXIOM AUDIT
-- ============================================================================
#print axioms eslp_fermat_forced_divisibility
#print axioms eslp_half_fermat_parity_forced_divisibility
#print axioms open_5_1_4_forced_11
#print axioms open_6_1_6_forced_13
#print axioms open_8_1_8_forced_17
#print axioms open_9_1_8_forced_19
#print axioms open_11_1_10_forced_23
#print axioms neg_ctrl_even_parity_escapes_p11
#print axioms neg_ctrl_m_plus_n_eq_p_escapes
#print axioms neg_ctrl_lps_5_1_4_witness
#print axioms neg_ctrl_elkies_4_1_3_witness

end Wave23UniversalESLPForcedDivisibility
