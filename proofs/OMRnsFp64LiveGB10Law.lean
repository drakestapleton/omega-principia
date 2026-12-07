/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)

Standalone Zero-Mathlib Lean 4 Formalization:
  OM-RNS-HMMA: 0-ULP IEEE-754 binary64 (FP64) Matrix Multiplication on BF16
  HMMA.16816.F32.BF16 Blackwell GB10 Tensor Cores via 16/17-Prime Eisenstein RNS Banks.

Model-to-System Link:
  - Prime bank & Eisenstein roots copied verbatim from
    `src/omsci_omega_rns_fp64_on_bf16_hmma_lean4.om` (lines 283-373):
    `fp64_17p = [241, 229, 223, 211, 199, 193, 181, 163, 157, 151, 139, 127, 109, 103, 97, 79, 73]`.
  - Hardware arithmetic model:
    * BF16 (1/8/7, 8-bit significand): exact integer grid `[-256, 256]`, centered residues `[-120, 120]`.
    * FP32 (1/8/23, 24-bit significand): step-by-step rounded `hmmaDotFP32` accumulator exact up to `2^24`
      (`K <= 1165` single-tile; arbitrary `K` via tiled modular reduction).
    * FP64 (1/11/52, 53-bit significand): genuine IEEE-754 binary64 `(E, F)` encoding exactness up to `2^53`
      and 0-ULP RNE-optimal equivalence for arbitrary exact dot products in `(-M_17/2, M_17/2)`.
  - Constructive Bezout / Garner CRT reconstruction proved universally (existence, uniqueness, exact signed
    recovery) and specialized directly to `fp64_16p` and `fp64_17p`.
  - Ten genuine broken-model negative controls (`neg_ctrl_1` .. `neg_ctrl_9`, incl. `3a` & `3b`) refuting false hypotheses.

Hygiene: zero sorry, zero native_decide, zero Mathlib, standard core axioms only.
-/

set_option maxRecDepth 2048

namespace OMRnsFp64LiveGB10Law

/-! ### 1. Exact IEEE-754 Binary Floating-Point Representability & RNE Rounding -/

/-- Exact IEEE-754 significand representability predicate for nonnegative integers:
    `n` is representable with 0-ULP error in a `sigBits`-bit binary floating-point format
    (below exponent overflow) iff `n = m * 2^e` for some `m < 2^sigBits`. -/
def IsExactFloatNat (sigBits n : Nat) : Prop :=
  ∃ m e : Nat, m < 2 ^ sigBits ∧ m * 2 ^ e = n

/-- Exact IEEE-754 binary64 (1/11/52) normal positive encoding check:
    a normal binary64 value `(1 + F / 2^52) * 2^(E - 1023)` equals integer `n`
    iff `(2^52 + F) * 2^(E - 1023) = n * 2^52` with `1023 <= E <= 1076 < 2047` and `F < 2^52`. -/
def HasExactBinary64Encoding (n : Nat) : Prop :=
  ∃ E F : Nat, 1023 ≤ E ∧ E ≤ 1076 ∧ F < 2 ^ 52 ∧
    (2 ^ 52 + F) * 2 ^ (E - 1023) = n * 2 ^ 52

def msbNatFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n ≤ 1 then 0 else 1 + msbNatFuel fuel (n / 2)

/-- Exact bit-index `floor(log2 n)` for ALL `n < 2^129`, covering the entire 128-bit
    17-prime RNS dynamic range `(-M_17/2, M_17/2)` (`M_17 < 2^128`) without fuel saturation. -/
def msbNat128 (n : Nat) : Nat := msbNatFuel 128 n

/-- Round-to-nearest-even right shift by `sh` bits. -/
def rneShiftRightNat (n sh : Nat) : Nat :=
  if sh == 0 then n
  else
    let q := n >>> sh
    let hb := sh - 1
    let half := (n >>> hb) &&& 1
    let sticky := (n % (2 ^ hb)) != 0
    if half == 1 && (sticky || ((q &&& 1) == 1)) then q + 1 else q

/-- Round nonnegative integer `n < 2^129` to `sigBits`-bit IEEE-754 RNE integer value. -/
def roundToSigNat (sigBits n : Nat) : Nat :=
  if n == 0 then 0
  else
    let h := msbNat128 n
    if h < sigBits then n
    else
      let sh := (h + 1) - sigBits
      (rneShiftRightNat n sh) <<< sh

def roundToBF16Nat (n : Nat) : Nat := roundToSigNat 8 n
def roundToFP32Nat (n : Nat) : Nat := roundToSigNat 24 n
def roundToFP64Nat (n : Nat) : Nat := roundToSigNat 53 n

def roundToBF16Int (x : Int) : Int :=
  if x ≥ 0 then (roundToBF16Nat x.natAbs : Int)
  else -(roundToBF16Nat x.natAbs : Int)

def roundToFP32Int (x : Int) : Int :=
  if x ≥ 0 then (roundToFP32Nat x.natAbs : Int)
  else -(roundToFP32Nat x.natAbs : Int)

def roundToFP64Int (x : Int) : Int :=
  if x ≥ 0 then (roundToFP64Nat x.natAbs : Int)
  else -(roundToFP64Nat x.natAbs : Int)

theorem isExactFloatNat_of_le_pow {sig n : Nat} (hs : sig ≥ 1) (hn : n ≤ 2 ^ sig) :
    IsExactFloatNat sig n := by
  by_cases hlt : n < 2 ^ sig
  · exact ⟨n, 0, hlt, by simp⟩
  · have heq : n = 2 ^ sig := by omega
    refine ⟨2 ^ (sig - 1), 1, ?_, ?_⟩
    · have hpow : 2 ^ sig = 2 ^ (sig - 1) * 2 := by
        cases sig with
        | zero => omega
        | succ k => simp [Nat.pow_succ]
      have hpos : 0 < 2 ^ (sig - 1) := Nat.pow_pos (by omega)
      omega
    · rw [heq]
      cases sig with
      | zero => omega
      | succ k => simp [Nat.pow_succ]

/-- Universal impossibility theorem: for EVERY significand width `sig >= 1`,
    the integer `2^sig + 1` is NOT exactly representable in `sig`-bit binary floating point. -/
theorem not_isExactFloatNat_pow_succ {sig : Nat} (hs : sig ≥ 1) :
    ¬ IsExactFloatNat sig (2 ^ sig + 1) := by
  rintro ⟨m, e, hm, heq⟩
  cases e with
  | zero =>
      simp at heq
      omega
  | succ e' =>
      have hpow_even : 2 ∣ 2 ^ sig := by
        cases sig with
        | zero => omega
        | succ k =>
            refine ⟨2 ^ k, ?_⟩
            rw [Nat.pow_succ, Nat.mul_comm]
      have hlhs_even : 2 ∣ m * 2 ^ (e' + 1) := by
        refine ⟨m * 2 ^ e', ?_⟩
        rw [Nat.pow_succ]
        have hassoc : m * (2 ^ e' * 2) = (m * 2 ^ e') * 2 := (Nat.mul_assoc m (2 ^ e') 2).symm
        rw [hassoc, Nat.mul_comm]
      rw [heq] at hlhs_even
      obtain ⟨q1, hq1⟩ := hpow_even
      obtain ⟨q2, hq2⟩ := hlhs_even
      omega

theorem msbNatFuel_lt_of_lt_pow {f k n : Nat} (hk : k ≥ 1) (hf : k ≤ f) (hn : n < 2 ^ k) :
    msbNatFuel f n < k := by
  induction k generalizing f n with
  | zero => omega
  | succ k' ih =>
      cases f with
      | zero => omega
      | succ f' =>
          unfold msbNatFuel
          split
          · omega
          · next hgt =>
              by_cases hk0 : k' = 0
              · subst hk0
                simp at hn
                omega
              · have hk' : k' ≥ 1 := by omega
                have hdiv : n / 2 < 2 ^ k' := by
                  have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by
                    rw [Nat.pow_succ, Nat.mul_comm]
                  omega
                have hlt' := ih (f := f') hk' (by omega) hdiv
                omega

theorem msbNatFuel_bounds {f n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ (f + 1)) :
    2 ^ (msbNatFuel f n) ≤ n ∧ n < 2 ^ (msbNatFuel f n + 1) := by
  induction f generalizing n with
  | zero =>
      unfold msbNatFuel
      simp at hlt
      omega
  | succ f' ih =>
      unfold msbNatFuel
      split
      · next hle =>
          have hn1 : n = 1 := by omega
          subst hn1
          decide
      · next hgt =>
          have hdiv_pos : 1 ≤ n / 2 := by omega
          have hpow : 2 ^ (f' + 2) = 2 * 2 ^ (f' + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          have hdiv_lt : n / 2 < 2 ^ (f' + 1) := by omega
          have ⟨hlo, hhi⟩ := ih hdiv_pos hdiv_lt
          have h1 : 2 ^ (1 + msbNatFuel f' (n / 2)) = 2 * 2 ^ (msbNatFuel f' (n / 2)) := by
            rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
          have h2 : 2 ^ (1 + msbNatFuel f' (n / 2) + 1) = 2 * 2 ^ (msbNatFuel f' (n / 2) + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
            congr 1
            rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
          omega

theorem roundToSigNat_exact_of_lt_pow {sig n : Nat} (hs : sig ≥ 1) (hs128 : sig ≤ 128)
    (hn : n < 2 ^ sig) : roundToSigNat sig n = n := by
  unfold roundToSigNat
  by_cases hz : n = 0
  · subst hz; rfl
  · have hne : (n == 0) = false := by
      cases n <;> simp_all
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlt : msbNat128 n < sig := msbNatFuel_lt_of_lt_pow hs hs128 hn
    simp [hlt]

/-- Exactness of `msbNat128` across the full 128-bit RNS range (`1 <= n < 2^128`):
    guarantees `2^(msbNat128 n) <= n < 2^(msbNat128 n + 1)` with zero fuel saturation. -/
theorem msbNat128_exact_u128 {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 128) :
    2 ^ (msbNat128 n) ≤ n ∧ n < 2 ^ (msbNat128 n + 1) :=
  msbNatFuel_bounds (f := 128) hpos (Nat.lt_trans hlt (by decide))

/-- Explicit regression witnesses confirming IEEE-754 binary64 RNE rounding above `2^64`
    (inside `(-M_17/2, M_17/2)`):
    * `2^100 + 2^30` has `msbNat128 = 100` and rounds down to exact `2^100` (53-bit significand).
    * `2^100 + 2^47 + 1` (just above midpoint `2^47`) rounds up to `2^100 + 2^48`.
    * Exact tie `2^100 + 2^47` rounds to even (`2^100`), while `2^100 + 2^48 + 2^47` rounds to even (`2^100 + 2^49`). -/
theorem roundToFP64Nat_u128_rne_witnesses :
    msbNat128 (2 ^ 100 + 2 ^ 30) = 100 ∧
    roundToFP64Nat (2 ^ 100 + 2 ^ 30) = 2 ^ 100 ∧
    roundToFP64Nat (2 ^ 100 + 2 ^ 47 + 1) = 2 ^ 100 + 2 ^ 48 ∧
    roundToFP64Nat (2 ^ 100 + 2 ^ 47) = 2 ^ 100 ∧
    roundToFP64Nat (2 ^ 100 + 2 ^ 48 + 2 ^ 47) = 2 ^ 100 + 2 ^ 49 := by
  decide

theorem bf16_nat_exact_256 : ∀ n : Nat, n ≤ 256 → roundToBF16Nat n = n ∧ IsExactFloatNat 8 n := by
  intro n hle
  refine ⟨?_, isExactFloatNat_of_le_pow (by omega) hle⟩
  by_cases heq : n = 256
  · subst heq; decide
  · exact roundToSigNat_exact_of_lt_pow (by omega) (by omega) (by omega : n < 2 ^ 8)

theorem fp32_nat_exact_2pow24 :
    ∀ n : Nat, n ≤ 2 ^ 24 → roundToFP32Nat n = n ∧ IsExactFloatNat 24 n := by
  intro n hle
  refine ⟨?_, isExactFloatNat_of_le_pow (by omega) hle⟩
  by_cases heq : n = 2 ^ 24
  · subst heq; decide
  · exact roundToSigNat_exact_of_lt_pow (by omega) (by omega) (by omega : n < 2 ^ 24)

theorem fp64_nat_exact_2pow53 :
    ∀ n : Nat, n ≤ 2 ^ 53 → roundToFP64Nat n = n ∧ IsExactFloatNat 53 n := by
  intro n hle
  refine ⟨?_, isExactFloatNat_of_le_pow (by omega) hle⟩
  by_cases heq : n = 2 ^ 53
  · subst heq; decide
  · exact roundToSigNat_exact_of_lt_pow (by omega) (by omega) (by omega : n < 2 ^ 53)

theorem bf16_int_exact_256 (x : Int) (hlo : -256 ≤ x) (hhi : x ≤ 256) :
    roundToBF16Int x = x ∧ IsExactFloatNat 8 x.natAbs := by
  have ⟨hr, hf⟩ := bf16_nat_exact_256 x.natAbs (by omega)
  refine ⟨?_, hf⟩
  unfold roundToBF16Int
  rw [hr]
  split <;> omega

theorem fp32_int_exact_2pow24 (x : Int) (habs : x.natAbs ≤ 2 ^ 24) :
    roundToFP32Int x = x ∧ IsExactFloatNat 24 x.natAbs := by
  have ⟨hr, hf⟩ := fp32_nat_exact_2pow24 x.natAbs habs
  refine ⟨?_, hf⟩
  unfold roundToFP32Int
  rw [hr]
  split <;> omega

theorem fp64_int_exact_2pow53 (x : Int) (habs : x.natAbs ≤ 2 ^ 53) :
    roundToFP64Int x = x ∧ IsExactFloatNat 53 x.natAbs := by
  have ⟨hr, hf⟩ := fp64_nat_exact_2pow53 x.natAbs habs
  refine ⟨?_, hf⟩
  unfold roundToFP64Int
  rw [hr]
  split <;> omega

/-- Constructive IEEE-754 binary64 (1/11/52) normal-number bit-level encoding theorem:
    every integer `1 <= n <= 2^53` admits an exact biased exponent `E in [1023, 1076]`
    and 52-bit trailing significand `F < 2^52` whose exact real value `(1 + F/2^52)*2^(E-1023)`
    equals `n` with 0 ULP error. -/
theorem ieee754_binary64_exact_encoding (n : Nat) (hpos : 1 ≤ n) (hle : n ≤ 2 ^ 53) :
    HasExactBinary64Encoding n := by
  by_cases htop : n = 2 ^ 53
  · subst htop
    refine ⟨1076, 0, by omega, by omega, by decide, ?_⟩
    decide
  · have hlt53 : n < 2 ^ 53 := by omega
    have hlt128 : n < 2 ^ 128 := Nat.lt_trans hlt53 (by decide)
    have ⟨hlo, hhi⟩ := msbNat128_exact_u128 hpos hlt128
    let h := msbNat128 n
    have hh_lt : h < 53 := msbNatFuel_lt_of_lt_pow (by omega) (by omega) hlt53
    have hlo' : 2 ^ h ≤ n := hlo
    have hhi' : n < 2 ^ (h + 1) := hhi
    let E := 1023 + h
    let F := (n - 2 ^ h) * 2 ^ (52 - h)
    refine ⟨E, F, by omega, by omega, ?_, ?_⟩
    · have hsub_lt : n - 2 ^ h < 2 ^ h := by
        have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by
          rw [Nat.pow_succ, Nat.mul_two]
        omega
      have hmul : (n - 2 ^ h) * 2 ^ (52 - h) < 2 ^ h * 2 ^ (52 - h) :=
        Nat.mul_lt_mul_of_pos_right hsub_lt (Nat.pow_pos (by omega))
      have hpow52 : 2 ^ h * 2 ^ (52 - h) = 2 ^ 52 := by
        rw [← Nat.pow_add]
        have : h + (52 - h) = 52 := by omega
        rw [this]
      omega
    · have hEsub : E - 1023 = h := by omega
      rw [hEsub]
      have hpow52 : 2 ^ 52 = 2 ^ h * 2 ^ (52 - h) := by
        rw [← Nat.pow_add]
        have : h + (52 - h) = 52 := by omega
        rw [this]
      have hsum_inner : 2 ^ 52 + (n - 2 ^ h) * 2 ^ (52 - h) = n * 2 ^ (52 - h) := by
        calc
          2 ^ 52 + (n - 2 ^ h) * 2 ^ (52 - h)
              = 2 ^ h * 2 ^ (52 - h) + (n - 2 ^ h) * 2 ^ (52 - h) := by rw [hpow52]
          _   = (2 ^ h + (n - 2 ^ h)) * 2 ^ (52 - h) := (Nat.add_mul _ _ _).symm
          _   = n * 2 ^ (52 - h) := by
                  have : 2 ^ h + (n - 2 ^ h) = n := by omega
                  rw [this]
      calc
        (2 ^ 52 + (n - 2 ^ h) * 2 ^ (52 - h)) * 2 ^ h
            = (n * 2 ^ (52 - h)) * 2 ^ h := by rw [hsum_inner]
        _   = n * (2 ^ (52 - h) * 2 ^ h) := Nat.mul_assoc _ _ _
        _   = n * (2 ^ h * 2 ^ (52 - h)) := by rw [Nat.mul_comm (2 ^ (52 - h)) (2 ^ h)]
        _   = n * 2 ^ 52 := by rw [← hpow52]

/-! ### 2. Centered Residues & Step-by-Step HMMA.16816.F32.BF16 Accumulator Exactness -/

def modPos (x : Int) (p : Nat) : Nat :=
  (x % (p : Int)).toNat

def centerFp (r p : Nat) : Int :=
  if r ≤ (p - 1) / 2 then (r : Int)
  else (r : Int) - (p : Int)

def centerProj (A : Nat → Int) (p : Nat) (k : Nat) : Int :=
  centerFp (modPos (A k) p) p

theorem modPos_lt {x : Int} {p : Nat} (hp : 0 < p) : modPos x p < p := by
  unfold modPos
  have h0 : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by omega)
  have h1 : x % (p : Int) < (p : Int) := Int.emod_lt_of_pos x (by omega)
  omega

theorem modPos_coe {x : Int} {p : Nat} (hp : 0 < p) :
    (modPos x p : Int) = x % (p : Int) := by
  unfold modPos
  have h0 : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by omega)
  omega

theorem centerFp_mod_eq {r p : Nat} :
    centerFp r p % (p : Int) = (r : Int) % (p : Int) := by
  unfold centerFp
  split
  · rfl
  · rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]

theorem centerProj_mod_eq (A : Nat → Int) {p : Nat} (hp : 0 < p) (k : Nat) :
    centerProj A p k % (p : Int) = A k % (p : Int) := by
  unfold centerProj
  rw [centerFp_mod_eq, modPos_coe hp, Int.emod_emod]

theorem centerFp_bounds {r p : Nat} (hodd : p % 2 = 1) (hp : p ≤ 241) (hr : r < p) :
    (centerFp r p).natAbs ≤ 120 ∧
    roundToBF16Int (centerFp r p) = centerFp r p := by
  have hb : -120 ≤ centerFp r p ∧ centerFp r p ≤ 120 := by
    unfold centerFp
    split <;> omega
  exact ⟨by omega, (bf16_int_exact_256 _ (by omega) (by omega)).1⟩

theorem centerProj_bounds (A : Nat → Int) {p : Nat} (hodd : p % 2 = 1) (hp : p ≤ 241) (k : Nat) :
    (centerProj A p k).natAbs ≤ 120 ∧
    roundToBF16Int (centerProj A p k) = centerProj A p k := by
  exact centerFp_bounds hodd hp (modPos_lt (by omega))

/-- Exact mathematical integer dot product of length `t`. -/
def exactDot (u v : Nat → Int) : Nat → Int
  | 0 => 0
  | t + 1 => exactDot u v t + u t * v t

/-- Step-by-step hardware `HMMA.16816.F32.BF16` accumulator model:
    every input operand is rounded to BF16, every pairwise product is rounded to FP32,
    and every running accumulation step is rounded to FP32 RNE. -/
def hmmaDotFP32 (u v : Nat → Int) : Nat → Int
  | 0 => 0
  | t + 1 =>
      let acc := hmmaDotFP32 u v t
      let prod := roundToFP32Int (roundToBF16Int (u t) * roundToBF16Int (v t))
      roundToFP32Int (acc + prod)

theorem exactDot_bound (u v : Nat → Int) (h K : Nat)
    (hb : ∀ k < K, (u k).natAbs ≤ h ∧ (v k).natAbs ≤ h) :
    ∀ t ≤ K, (exactDot u v t).natAbs ≤ t * (h * h) := by
  intro t ht
  induction t with
  | zero => simp [exactDot]
  | succ t' ih =>
      have hprev := ih (by omega)
      have hkt := hb t' (by omega)
      have hmul : (u t' * v t').natAbs ≤ h * h := by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul hkt.1 hkt.2
      change (exactDot u v t' + u t' * v t').natAbs ≤ (t' + 1) * (h * h)
      have hadd := Int.natAbs_add_le (exactDot u v t') (u t' * v t')
      have hsucc : (t' + 1) * (h * h) = t' * (h * h) + h * h := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Exactness of step-by-step hardware `HMMA.16816.F32.BF16` accumulation:
    when inputs stay in `[-120, 120]` and tile length `K <= 1165`, EVERY intermediate
    BF16 load, FP32 product, and FP32 accumulation step is 100% bit-exact. -/
theorem hmmaDotFP32_eq_exactDot (u v : Nat → Int) (K : Nat) (hK : K ≤ 1165)
    (hb : ∀ k < K, (u k).natAbs ≤ 120 ∧ (v k).natAbs ≤ 120) :
    ∀ t ≤ K, hmmaDotFP32 u v t = exactDot u v t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t' ih =>
      have hprev : hmmaDotFP32 u v t' = exactDot u v t' := ih (by omega)
      have hkt := hb t' (by omega)
      have hubf : roundToBF16Int (u t') = u t' :=
        (bf16_int_exact_256 (u t') (by omega) (by omega)).1
      have hvbf : roundToBF16Int (v t') = v t' :=
        (bf16_int_exact_256 (v t') (by omega) (by omega)).1
      have hmul_le : (u t' * v t').natAbs ≤ 14400 := by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul hkt.1 hkt.2
      have hprod_exact : roundToFP32Int (u t' * v t') = u t' * v t' :=
        (fp32_int_exact_2pow24 (u t' * v t') (by omega)).1
      have hsum_le : (exactDot u v (t' + 1)).natAbs ≤ 2 ^ 24 := by
        have hbnd := exactDot_bound u v 120 K hb (t' + 1) ht
        have hstep : (t' + 1) * (120 * 120) ≤ 1165 * (120 * 120) :=
          Nat.mul_le_mul_right (120 * 120) (by omega)
        have hcap : 1165 * (120 * 120) ≤ 2 ^ 24 := by decide
        omega
      have hacc_exact : roundToFP32Int (exactDot u v t' + u t' * v t') =
          exactDot u v t' + u t' * v t' :=
        (fp32_int_exact_2pow24 _ hsum_le).1
      unfold hmmaDotFP32
      rw [hprev, hubf, hvbf, hprod_exact, hacc_exact]
      rfl

theorem exactDot_mod_congr (u1 v1 u2 v2 : Nat → Int) (m : Int)
    (hu : ∀ k, u1 k % m = u2 k % m)
    (hv : ∀ k, v1 k % m = v2 k % m) :
    ∀ t : Nat, exactDot u1 v1 t % m = exactDot u2 v2 t % m := by
  intro t
  induction t with
  | zero => rfl
  | succ t' ih =>
      unfold exactDot
      rw [Int.add_emod, ih, Int.mul_emod, hu t', hv t', ← Int.mul_emod, ← Int.add_emod]

/-- Derived residue homomorphism for single-tile live HMMA.16816.F32.BF16:
    NO `hwExact` assumption needed — the BF16-rounded, FP32-accumulated HMMA dot product
    of centered residues is proved congruent mod `p` to the exact unreduced integer dot product. -/
theorem hmmaDotFP32_centered_mod_eq (A B : Nat → Int) {p : Nat}
    (hodd : p % 2 = 1) (hp : p ≤ 241) (K : Nat) (hK : K ≤ 1165) :
    hmmaDotFP32 (centerProj A p) (centerProj B p) K % (p : Int) =
    exactDot A B K % (p : Int) := by
  have hb : ∀ k < K, (centerProj A p k).natAbs ≤ 120 ∧ (centerProj B p k).natAbs ≤ 120 :=
    fun k _ => ⟨(centerProj_bounds A hodd hp k).1, (centerProj_bounds B hodd hp k).1⟩
  rw [hmmaDotFP32_eq_exactDot _ _ K hK hb K (Nat.le_refl K)]
  exact exactDot_mod_congr (centerProj A p) (centerProj B p) A B (p : Int)
    (fun k => centerProj_mod_eq A (by omega) k)
    (fun k => centerProj_mod_eq B (by omega) k) K

/-- Multi-tile HMMA dot product over `numTiles` tiles of width `tileSize <= 1165`,
    reducing mod `p` between tiles to support arbitrarily large GEMM inner dimensions `K`
    (e.g., `K = 2048, 4096, 16384`). -/
def hmmaTiledMod (A B : Nat → Int) (p tileSize : Nat) : Nat → Int
  | 0 => 0
  | n + 1 =>
      let prev := hmmaTiledMod A B p tileSize n
      let off := n * tileSize
      let tile := hmmaDotFP32
        (fun k => centerProj A p (off + k))
        (fun k => centerProj B p (off + k))
        tileSize
      (prev + tile) % (p : Int)

theorem exactDot_split (A B : Nat → Int) (off len : Nat) :
    exactDot A B (off + len) =
    exactDot A B off + exactDot (fun k => A (off + k)) (fun k => B (off + k)) len := by
  induction len with
  | zero =>
      simp [exactDot]
  | succ l ih =>
      have hadd : off + (l + 1) = (off + l) + 1 := by omega
      rw [hadd]
      change exactDot A B (off + l) + A (off + l) * B (off + l) =
             exactDot A B off + (exactDot (fun k => A (off + k)) (fun k => B (off + k)) l +
               A (off + l) * B (off + l))
      rw [ih, Int.add_assoc]

theorem hmmaTiledMod_eq_exactDot_mod (A B : Nat → Int) {p : Nat}
    (hodd : p % 2 = 1) (hp : p ≤ 241) (tileSize : Nat) (ht : tileSize ≤ 1165) :
    ∀ numTiles : Nat,
      hmmaTiledMod A B p tileSize numTiles % (p : Int) =
      exactDot A B (numTiles * tileSize) % (p : Int) := by
  intro numTiles
  induction numTiles with
  | zero => simp [hmmaTiledMod, exactDot]
  | succ n ih =>
      unfold hmmaTiledMod
      rw [Int.emod_emod, Int.add_emod, ih]
      have htile :
          hmmaDotFP32 (fun k => centerProj A p (n * tileSize + k))
                      (fun k => centerProj B p (n * tileSize + k)) tileSize % (p : Int) =
          exactDot (fun k => A (n * tileSize + k)) (fun k => B (n * tileSize + k)) tileSize % (p : Int) := by
        have h1 : (fun k => centerProj A p (n * tileSize + k)) =
                  centerProj (fun k => A (n * tileSize + k)) p := rfl
        have h2 : (fun k => centerProj B p (n * tileSize + k)) =
                  centerProj (fun k => B (n * tileSize + k)) p := rfl
        rw [h1, h2]
        exact hmmaDotFP32_centered_mod_eq _ _ hodd hp tileSize ht
      rw [htile, ← Int.add_emod]
      have hmul : (n + 1) * tileSize = n * tileSize + tileSize := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, exactDot_split]

/-! ### 3. 16-Prime & 17-Prime Eisenstein-Splitting RNS Bank -/

def fp64_15p : List Nat :=
  [241, 229, 223, 211, 199, 193, 181, 163, 157, 151, 139, 127, 109, 103, 97]

def fp64_16p : List Nat := fp64_15p ++ [79]
def fp64_17p : List Nat := fp64_16p ++ [73]

def fp64_17p_omegas : List (Nat × Nat) :=
  [(241, 15), (229, 94), (223, 39), (211, 14),
   (199, 92), (193, 84), (181, 48), (163, 58),
   (157, 12), (151, 32), (139, 42), (127, 19),
   (109, 45), (103, 46), (97, 35), (79, 23), (73, 8)]

def prodList : List Nat → Nat
  | [] => 1
  | p :: ps => p * prodList ps

def allCoprimeWith (a : Nat) : List Nat → Prop
  | [] => True
  | b :: bs => Nat.Coprime a b ∧ allCoprimeWith a bs

def pairwiseCoprime : List Nat → Prop
  | [] => True
  | a :: as => allCoprimeWith a as ∧ pairwiseCoprime as

def checkAllCoprimeWith (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs => (Nat.gcd a b == 1) && checkAllCoprimeWith a bs

def checkPairwiseCoprime : List Nat → Bool
  | [] => true
  | a :: as => checkAllCoprimeWith a as && checkPairwiseCoprime as

theorem checkAllCoprimeWith_sound {a : Nat} {bs : List Nat}
    (h : checkAllCoprimeWith a bs = true) : allCoprimeWith a bs := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
      simp only [checkAllCoprimeWith, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1, ih h.2⟩

theorem checkPairwiseCoprime_sound {ps : List Nat}
    (h : checkPairwiseCoprime ps = true) : pairwiseCoprime ps := by
  induction ps with
  | nil => trivial
  | cons a as ih =>
      simp only [checkPairwiseCoprime, Bool.and_eq_true] at h
      exact ⟨checkAllCoprimeWith_sound h.1, ih h.2⟩

/-- Genuine semantic primality predicate (no non-trivial divisor in `[2, p-1]`). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

/-- Trial division up to `k` (`d in [2, k]`), needing only `k = 16` for all `p <= 241 < 17^2`. -/
def checkNoSmallDivisor (p : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | k + 2 => (decide (p ≤ k + 2) || (p % (k + 2) != 0)) && checkNoSmallDivisor p (k + 1)

def checkPrimeLe256 (p : Nat) : Bool :=
  decide (2 ≤ p) && decide (p ≤ 256) && checkNoSmallDivisor p 16

theorem checkNoSmallDivisor_sound {p k : Nat} (h : checkNoSmallDivisor p k = true) :
    ∀ d, 2 ≤ d → d ≤ k → d < p → p % d ≠ 0 := by
  induction k with
  | zero => intro d h2 hle _; omega
  | succ k' ih =>
      cases k' with
      | zero => intro d h2 hle _; omega
      | succ k'' =>
          simp only [checkNoSmallDivisor, Bool.and_eq_true, Bool.or_eq_true,
                     decide_eq_true_eq, bne_iff_ne] at h
          intro d h2 hle hlt
          by_cases hdeq : d = k'' + 2
          · subst hdeq
            rcases h.1 with hge | hne
            · omega
            · exact hne
          · exact ih h.2 d h2 (by omega) hlt

theorem checkPrimeLe256_sound {p : Nat} (h : checkPrimeLe256 p = true) : IsPrimeNat p := by
  simp only [checkPrimeLe256, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 : 2 ≤ p := h.1.1
  have hle256 : p ≤ 256 := h.1.2
  have hsmall := checkNoSmallDivisor_sound h.2
  refine ⟨h2, ?_⟩
  intro d hd2 hdlt hmod0
  by_cases hd16 : d ≤ 16
  · exact hsmall d hd2 hd16 hdlt hmod0
  · -- If d > 16 and d | p with p <= 256, then q = p / d satisfies 2 <= q <= 16 and q | p
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod0
    obtain ⟨q, hq⟩ := hdvd
    have hq_ge2 : 2 ≤ q := by
      cases q with
      | zero => simp at hq; omega
      | succ q' =>
          cases q' with
          | zero => simp at hq; omega
          | succ _ => omega
    have hq_le16 : q ≤ 16 := by
      apply Nat.le_of_not_lt
      intro hgt16
      have h17d : 17 * 17 ≤ d * q := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hq_lt : q < p := by
      have : 17 * q ≤ d * q := Nat.mul_le_mul_right q (by omega)
      omega
    have hq_mod : p % q = 0 := by
      rw [hq, Nat.mul_mod_left]
    exact hsmall q hq_ge2 hq_le16 hq_lt hq_mod

theorem fp64_17p_all_prime : ∀ p ∈ fp64_17p, IsPrimeNat p := by
  have hall : fp64_17p.all checkPrimeLe256 = true := by decide
  intro p hp
  have hcheck : checkPrimeLe256 p = true := (List.all_eq_true.mp hall) p hp
  exact checkPrimeLe256_sound hcheck

theorem fp64_16p_pairwiseCoprime : pairwiseCoprime fp64_16p :=
  checkPairwiseCoprime_sound (by decide)

theorem fp64_17p_pairwiseCoprime : pairwiseCoprime fp64_17p :=
  checkPairwiseCoprime_sound (by decide)

theorem fp64_17p_all_odd_le_241 : ∀ p ∈ fp64_17p, p % 2 = 1 ∧ p ≤ 241 := by
  have hall : fp64_17p.all (fun p => (p % 2 == 1) && decide (p ≤ 241)) = true := by decide
  intro p hp
  have hc := (List.all_eq_true.mp hall) p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  exact hc

theorem fp64_17p_all_pos : ∀ p ∈ fp64_17p, 0 < p := by
  intro p hp
  have hpr := fp64_17p_all_prime p hp
  have hge2 : 2 ≤ p := hpr.1
  omega

theorem fp64_16p_and_17p_products_exact :
    prodList fp64_16p = 105943441616899929669709957925369947 ∧
    prodList fp64_17p = 7733871238033694865888826928552006131 := by
  decide

theorem fp64_16p_gt_2pow116_and_u128 :
    2 ^ 116 < prodList fp64_16p ∧ prodList fp64_16p < 2 ^ 128 := by
  decide

theorem fp64_17p_gt_2pow122_and_u128 :
    2 ^ 122 < prodList fp64_17p ∧ prodList fp64_17p < 2 ^ 128 := by
  decide

theorem fp64_17p_eisenstein_splitting :
    fp64_17p_omegas.map Prod.fst = fp64_17p ∧
    fp64_17p_omegas.all (fun (p, w) =>
      (p % 6 == 1) && (p ≤ 241) && (1 < w) && (w < p) &&
      ((w * w + w + 1) % p == 0) && (Nat.gcd p 147 == 1)) = true := by
  decide

/-- Dynamic range capacities for uncancelled 53-bit significand GEMM (`|A_k|, |B_k| <= 2^53`):
    * 16-prime bank fits up to `K <= 652` uncancelled (`M_16 > 2 * 652 * 2^106`).
    * 17-prime bank fits up to `K <= 47663` uncancelled (`M_17 > 2 * 47663 * 2^106`),
      covering full `1024x1024`, `2048x2048`, `4096x4096`, and `16384x16384` FP64 GEMM!
    * With Strassen/Eisenstein `st_5` factor 5: `16p` fits `K <= 128`, `17p` fits `K <= 1165` (up to `9532`). -/
theorem fp64_bank_dynamic_range_capacities :
    2 * (652 * (2 ^ 53) * (2 ^ 53)) < prodList fp64_16p ∧
    2 * (47663 * (2 ^ 53) * (2 ^ 53)) < prodList fp64_17p ∧
    2 * (5 * 128 * (2 ^ 53) * (2 ^ 53)) < prodList fp64_16p ∧
    2 * (5 * 1165 * (2 ^ 53) * (2 ^ 53)) < prodList fp64_17p := by
  decide

/-! ### 4. Constructive Bezout / Garner CRT Existence, Uniqueness & Exact Signed Recovery -/

/-- Structurally recursive extended Euclidean algorithm:
    for any `b < fuel`, produces Bezout coefficients `(x, y)` with `a * x + b * y = gcd a b`.
    Using structural recursion guarantees fast kernel reduction in `decide` with zero `Acc.rec`. -/
def xgcdFuel : Nat → Nat → Nat → Int × Int
  | 0, _, _ => (0, 0)
  | fuel + 1, a, b =>
      if b == 0 then (1, 0)
      else
        let res := xgcdFuel fuel b (a % b)
        (res.2, res.1 - ((a / b : Nat) : Int) * res.2)

theorem xgcdFuel_bezout : ∀ (fuel a b : Nat), b < fuel →
    (a : Int) * (xgcdFuel fuel a b).1 + (b : Int) * (xgcdFuel fuel a b).2 = (Nat.gcd a b : Int) := by
  intro fuel
  induction fuel with
  | zero => intro a b h; omega
  | succ f ih =>
      intro a b hlt
      unfold xgcdFuel
      by_cases hb0 : b = 0
      · subst hb0
        simp [Nat.gcd_zero_right]
      · have hbeq : (b == 0) = false := by
          cases b with
          | zero => contradiction
          | succ _ => rfl
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hmod_lt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
        have ih' := ih b (a % b) (by omega)
        have hgcd : Nat.gcd b (a % b) = Nat.gcd a b := by
          rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
        have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
          have hd := Nat.div_add_mod a b
          omega
        have hlin : (a : Int) * (xgcdFuel f b (a % b)).2 +
            (b : Int) * ((xgcdFuel f b (a % b)).1 - ((a / b : Nat) : Int) * (xgcdFuel f b (a % b)).2) =
            (b : Int) * (xgcdFuel f b (a % b)).1 + ((a % b : Nat) : Int) * (xgcdFuel f b (a % b)).2 := by
          have h1 : (b : Int) * ((xgcdFuel f b (a % b)).1 - ((a / b : Nat) : Int) * (xgcdFuel f b (a % b)).2) =
              (b : Int) * (xgcdFuel f b (a % b)).1 - (b : Int) * (((a / b : Nat) : Int) * (xgcdFuel f b (a % b)).2) :=
            Int.mul_sub _ _ _
          have h2 : (a : Int) * (xgcdFuel f b (a % b)).2 =
              ((b : Int) * ((a / b : Nat) : Int)) * (xgcdFuel f b (a % b)).2 +
              ((a % b : Nat) : Int) * (xgcdFuel f b (a % b)).2 := by
            rw [← Int.add_mul, ← hdiv]
          have h3 : (b : Int) * (((a / b : Nat) : Int) * (xgcdFuel f b (a % b)).2) =
              ((b : Int) * ((a / b : Nat) : Int)) * (xgcdFuel f b (a % b)).2 :=
            (Int.mul_assoc _ _ _).symm
          omega
        rw [hlin, ih', hgcd]

def xgcd (a b : Nat) : Int × Int := xgcdFuel (b + 1) a b

theorem xgcd_bezout (a b : Nat) :
    (a : Int) * (xgcd a b).1 + (b : Int) * (xgcd a b).2 = (Nat.gcd a b : Int) :=
  xgcdFuel_bezout (b + 1) a b (Nat.lt_succ_self b)

/-- Constructive modular inverse of `a` modulo `m`, reducing `a % m` first so kernel
    evaluation on small prime moduli `m <= 241` runs in <= 14 steps. -/
def modInv (a m : Nat) : Nat :=
  if m == 0 then 0 else ((xgcd (a % m) m).1 % (m : Int)).toNat

theorem modInv_spec {a m : Nat} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    (a * modInv a m) % m = 1 % m := by
  have hmne : (m == 0) = false := by
    cases m with
    | zero => omega
    | succ _ => rfl
  unfold modInv
  simp only [hmne, Bool.false_eq_true, ↓reduceIte]
  have hbez := xgcd_bezout (a % m) m
  have hg1 : Nat.gcd (a % m) m = 1 := by
    have hrec : Nat.gcd m a = Nat.gcd (a % m) m := Nat.gcd_rec m a
    rw [← hrec, Nat.gcd_comm]
    exact hcop
  rw [hg1] at hbez
  have h0 : 0 ≤ (xgcd (a % m) m).1 % (m : Int) := Int.emod_nonneg _ (by omega)
  have hinv_int : ((((xgcd (a % m) m).1 % (m : Int)).toNat : Int)) = (xgcd (a % m) m).1 % (m : Int) := by
    omega
  have hint : (((a * ((xgcd (a % m) m).1 % (m : Int)).toNat : Nat) : Int) % (m : Int)) = (1 : Int) % (m : Int) := by
    rw [Int.natCast_mul, hinv_int, Int.mul_emod, Int.emod_emod]
    have ham : ((a : Int) % (m : Int)) = ((a % m : Nat) : Int) := by
      rw [Int.natCast_emod]
    rw [ham]
    have hstep : ((a % m : Nat) : Int) * ((xgcd (a % m) m).1 % (m : Int)) % (m : Int) =
        (((a % m : Nat) : Int) * (xgcd (a % m) m).1) % (m : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [hstep]
    have hsub : ((a % m : Nat) : Int) * (xgcd (a % m) m).1 = (1 : Int) - (m : Int) * (xgcd (a % m) m).2 := by omega
    rw [hsub, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]
  have hcast : ((a * ((xgcd (a % m) m).1 % (m : Int)).toNat % m : Nat) : Int) = ((1 % m : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_emod]
    exact hint
  exact Int.ofNat.inj hcast

theorem coprime_prodList {a : Nat} {ps : List Nat} (hc : allCoprimeWith a ps) :
    Nat.Coprime a (prodList ps) := by
  induction ps with
  | nil => simp [prodList]
  | cons b bs ih =>
      simp only [allCoprimeWith] at hc
      simp only [prodList]
      exact Nat.Coprime.mul_right hc.1 (ih hc.2)

theorem dvd_prodList_of_mem {q : Nat} {qs : List Nat} (h : q ∈ qs) : q ∣ prodList qs := by
  induction qs with
  | nil => cases h
  | cons p ps ih =>
      simp only [List.mem_cons] at h
      simp only [prodList]
      rcases h with rfl | ht
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (ih ht) (Nat.dvd_mul_left _ _)

theorem prodList_pos {ps : List Nat} (hpos : ∀ p ∈ ps, 0 < p) : 0 < prodList ps := by
  induction ps with
  | nil => simp [prodList]
  | cons p qs ih =>
      simp only [prodList]
      exact Nat.mul_pos (hpos p (by simp)) (ih (fun q hq => hpos q (by simp [hq])))

theorem prodList_odd {ps : List Nat} (hodd : ∀ p ∈ ps, p % 2 = 1) : prodList ps % 2 = 1 := by
  induction ps with
  | nil => simp [prodList]
  | cons p qs ih =>
      simp only [prodList]
      have h1 : p % 2 = 1 := hodd p (by simp)
      have h2 : prodList qs % 2 = 1 := ih (fun q hq => hodd q (by simp [hq]))
      rw [Nat.mul_mod, h1, h2]

theorem dvd_prodList_of_forall_dvd {d : Nat} {ps : List Nat}
    (hpc : pairwiseCoprime ps) (hdvd : ∀ p ∈ ps, p ∣ d) :
    prodList ps ∣ d := by
  induction ps with
  | nil => simp [prodList]
  | cons p qs ih =>
      simp only [pairwiseCoprime] at hpc
      simp only [prodList]
      have hp : p ∣ d := hdvd p (by simp)
      have hqs : prodList qs ∣ d := ih hpc.2 (fun q hq => hdvd q (by simp [hq]))
      have hcop : Nat.Coprime p (prodList qs) := coprime_prodList hpc.1
      exact hcop.mul_dvd_of_dvd_of_dvd hp hqs

theorem int_mod_eq_diff_dvd {x y m : Int} (h : x % m = y % m) : m ∣ (x - y) := by
  refine ⟨x / m - y / m, ?_⟩
  have hx := Int.mul_ediv_add_emod x m
  have hy := Int.mul_ediv_add_emod y m
  rw [Int.mul_sub]
  omega

/-- Universal CRT Signed Uniqueness Theorem:
    if `ps` is pairwise coprime and `x, y : Int` lie strictly inside `(-M/2, M/2)`
    with identical residues modulo every `p in ps`, then `x = y`. -/
theorem crt_signed_unique {ps : List Nat} (hpc : pairwiseCoprime ps)
    {x y : Int}
    (hres : ∀ p ∈ ps, x % (p : Int) = y % (p : Int))
    (hx : 2 * x.natAbs < prodList ps)
    (hy : 2 * y.natAbs < prodList ps) :
    x = y := by
  have hdvd : ∀ p ∈ ps, p ∣ (x - y).natAbs := by
    intro p hp
    exact Int.ofNat_dvd_left.mp (int_mod_eq_diff_dvd (hres p hp))
  have hM : prodList ps ∣ (x - y).natAbs := dvd_prodList_of_forall_dvd hpc hdvd
  have hzero : (x - y).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hM (by omega)
  omega

/-- Constructive 2-modulus Garner CRT combiner (takes inverse mod `m2`, keeping `m2 = p` small). -/
def crtCombine (r1 m1 r2 m2 : Nat) : Nat :=
  let r1' := r1 % m1
  let r2' := r2 % m2
  let diff := (r2' + m2 - (r1' % m2)) % m2
  let k := (diff * modInv m1 m2) % m2
  r1' + m1 * k

theorem crtCombine_lt {r1 m1 r2 m2 : Nat} (hm1 : 0 < m1) (hm2 : 0 < m2) :
    crtCombine r1 m1 r2 m2 < m1 * m2 := by
  unfold crtCombine
  dsimp only
  have hr1 : r1 % m1 < m1 := Nat.mod_lt r1 hm1
  have hk : ((r2 % m2 + m2 - r1 % m1 % m2) % m2 * modInv m1 m2) % m2 < m2 := Nat.mod_lt _ hm2
  have hle : m1 * (((r2 % m2 + m2 - r1 % m1 % m2) % m2 * modInv m1 m2) % m2) ≤ m1 * (m2 - 1) :=
    Nat.mul_le_mul_left m1 (by omega)
  have hmul_sub : m1 * (m2 - 1) + m1 = m1 * m2 := by
    cases m2 with
    | zero => omega
    | succ m2' => simp [Nat.mul_succ]
  omega

theorem crtCombine_mod_left {r1 m1 r2 m2 : Nat} :
    crtCombine r1 m1 r2 m2 % m1 = r1 % m1 := by
  unfold crtCombine
  dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem crtCombine_mod_right {r1 m1 r2 m2 : Nat} (hm2 : 0 < m2) (hcop : Nat.Coprime m1 m2) :
    crtCombine r1 m1 r2 m2 % m2 = r2 % m2 := by
  unfold crtCombine
  dsimp only
  have hinv := modInv_spec hm2 hcop
  have hmul_mod :
      (m1 * ((((r2 % m2 + m2 - r1 % m1 % m2) % m2) * modInv m1 m2) % m2)) % m2 =
      ((r2 % m2 + m2 - r1 % m1 % m2) % m2) % m2 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hrearr :
        m1 * (((r2 % m2 + m2 - r1 % m1 % m2) % m2) * modInv m1 m2) =
        ((r2 % m2 + m2 - r1 % m1 % m2) % m2) * (m1 * modInv m1 m2) := by
      rw [Nat.mul_left_comm]
    rw [hrearr, Nat.mul_mod, hinv, ← Nat.mul_mod, Nat.mul_one]
  rw [Nat.add_mod, hmul_mod, Nat.mod_mod]
  have hr1m : r1 % m1 % m2 < m2 := Nat.mod_lt (r1 % m1) hm2
  have hr2m : r2 % m2 < m2 := Nat.mod_lt r2 hm2
  have hsum : r1 % m1 % m2 + (r2 % m2 + m2 - r1 % m1 % m2) = r2 % m2 + m2 := by omega
  calc
    (r1 % m1 % m2 + (r2 % m2 + m2 - r1 % m1 % m2) % m2) % m2
        = (r1 % m1 % m2 + (r2 % m2 + m2 - r1 % m1 % m2)) % m2 := by
            have h1 := Nat.add_mod (r1 % m1 % m2) (r2 % m2 + m2 - r1 % m1 % m2) m2
            rw [Nat.mod_mod] at h1
            exact h1.symm
    _   = (r2 % m2 + m2) % m2 := by rw [hsum]
    _   = r2 % m2 % m2 := by rw [Nat.add_mod_right]
    _   = r2 % m2 := Nat.mod_mod r2 m2

/-- Constructive multi-modulus Garner/CRT unsigned reconstruction on `(modulus, residue)` pairs.
    Combines `(subVal, subMod)` on the left with `(r, p)` on the right so `modInv` always
    computes modulo the small prime `p` (`<= 241`), enabling millisecond kernel evaluation. -/
def crtUnsignedPairs : List (Nat × Nat) → Nat
  | [] => 0
  | (p, r) :: rest =>
      let subVal := crtUnsignedPairs rest
      let subMod := prodList (rest.map Prod.fst)
      crtCombine subVal subMod r p

theorem crtUnsignedPairs_lt {prs : List (Nat × Nat)} (hpos : ∀ pr ∈ prs, 0 < pr.1) :
    crtUnsignedPairs prs < prodList (prs.map Prod.fst) := by
  induction prs with
  | nil => simp [crtUnsignedPairs, prodList]
  | cons pr rest ih =>
      rcases pr with ⟨p, r⟩
      simp only [crtUnsignedPairs, List.map, prodList]
      have hp : 0 < p := hpos (p, r) (by simp)
      have hrest_pos : ∀ q ∈ rest.map Prod.fst, 0 < q := by
        intro q hq
        rw [List.mem_map] at hq
        rcases hq with ⟨⟨q', r'⟩, hmem, rfl⟩
        exact hpos (q', r') (by simp [hmem])
      have hsubMod : 0 < prodList (rest.map Prod.fst) := prodList_pos hrest_pos
      have hlt := crtCombine_lt (r1 := crtUnsignedPairs rest) (r2 := r) hsubMod hp
      rw [Nat.mul_comm] at hlt
      exact hlt

theorem crtUnsignedPairs_mod {prs : List (Nat × Nat)}
    (hpc : pairwiseCoprime (prs.map Prod.fst))
    (hpos : ∀ pr ∈ prs, 0 < pr.1) :
    ∀ pr ∈ prs, crtUnsignedPairs prs % pr.1 = pr.2 % pr.1 := by
  induction prs with
  | nil => intro pr hmem; cases hmem
  | cons hd rest ih =>
      rcases hd with ⟨p, r⟩
      simp only [List.map, pairwiseCoprime] at hpc
      have hp : 0 < p := hpos (p, r) (by simp)
      have hcop : Nat.Coprime (prodList (rest.map Prod.fst)) p :=
        (coprime_prodList hpc.1).symm
      intro pr hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · simp only [crtUnsignedPairs]
        exact crtCombine_mod_right hp hcop
      · have ih_pr := ih hpc.2 (fun q hq => hpos q (by simp [hq])) pr htail
        have hcomb_left : crtUnsignedPairs ((p, r) :: rest) % prodList (rest.map Prod.fst) =
            crtUnsignedPairs rest % prodList (rest.map Prod.fst) := by
          simp only [crtUnsignedPairs]
          exact crtCombine_mod_left
        have hdvd_sub : pr.1 ∣ prodList (rest.map Prod.fst) :=
          dvd_prodList_of_mem (List.mem_map.mpr ⟨pr, htail, rfl⟩)
        calc
          crtUnsignedPairs ((p, r) :: rest) % pr.1
              = (crtUnsignedPairs ((p, r) :: rest) % prodList (rest.map Prod.fst)) % pr.1 :=
                  (Nat.mod_mod_of_dvd _ hdvd_sub).symm
          _   = (crtUnsignedPairs rest % prodList (rest.map Prod.fst)) % pr.1 := by
                  rw [hcomb_left]
          _   = crtUnsignedPairs rest % pr.1 := Nat.mod_mod_of_dvd _ hdvd_sub
          _   = pr.2 % pr.1 := ih_pr

/-- Signed balanced CRT reconstruction returning the unique integer in `(-M/2, M/2]`. -/
def crtSignedPairs (prs : List (Nat × Nat)) : Int :=
  let M := prodList (prs.map Prod.fst)
  let u := crtUnsignedPairs prs
  if 2 * u < M then (u : Int) else (u : Int) - (M : Int)

theorem crtSignedPairs_bound {prs : List (Nat × Nat)} (hpos : ∀ pr ∈ prs, 0 < pr.1) :
    2 * (crtSignedPairs prs).natAbs ≤ prodList (prs.map Prod.fst) := by
  unfold crtSignedPairs
  dsimp only
  have hlt : crtUnsignedPairs prs < prodList (prs.map Prod.fst) := crtUnsignedPairs_lt hpos
  split <;> omega

theorem crtSignedPairs_strict_bound_of_odd {prs : List (Nat × Nat)}
    (hodd : ∀ pr ∈ prs, pr.1 % 2 = 1) :
    2 * (crtSignedPairs prs).natAbs < prodList (prs.map Prod.fst) := by
  have hpos : ∀ pr ∈ prs, 0 < pr.1 := fun pr h => by have := hodd pr h; omega
  have hModd : prodList (prs.map Prod.fst) % 2 = 1 := by
    apply prodList_odd
    intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨pr, hmem, rfl⟩
    exact hodd pr hmem
  have hle := crtSignedPairs_bound hpos
  omega

theorem crtSignedPairs_mod {prs : List (Nat × Nat)}
    (hpc : pairwiseCoprime (prs.map Prod.fst))
    (hpos : ∀ pr ∈ prs, 0 < pr.1) :
    ∀ pr ∈ prs, crtSignedPairs prs % (pr.1 : Int) = (pr.2 : Int) % (pr.1 : Int) := by
  intro pr hmem
  have hu := crtUnsignedPairs_mod hpc hpos pr hmem
  have hdvd_M : pr.1 ∣ prodList (prs.map Prod.fst) :=
    dvd_prodList_of_mem (List.mem_map.mpr ⟨pr, hmem, rfl⟩)
  unfold crtSignedPairs
  dsimp only
  split
  · have : ((crtUnsignedPairs prs % pr.1 : Nat) : Int) = ((pr.2 % pr.1 : Nat) : Int) :=
      congrArg Int.ofNat hu
    simpa [Int.natCast_emod] using this
  · rw [Int.sub_emod]
    have hMzero : (prodList (prs.map Prod.fst) : Int) % (pr.1 : Int) = 0 := by
      obtain ⟨k, hk⟩ := hdvd_M
      rw [hk, Int.natCast_mul, Int.mul_emod_right]
    rw [hMzero, Int.sub_zero, Int.emod_emod]
    have : ((crtUnsignedPairs prs % pr.1 : Nat) : Int) = ((pr.2 % pr.1 : Nat) : Int) :=
      congrArg Int.ofNat hu
    simpa [Int.natCast_emod] using this

theorem map_fst_pair_modPos (ps : List Nat) (x : Int) :
    (ps.map (fun p => (p, modPos x p))).map Prod.fst = ps := by
  induction ps with
  | nil => rfl
  | cons p qs ih => simp [ih]

/-- Universal Constructive Signed CRT Exact Recovery Theorem:
    for ANY list of pairwise coprime odd moduli `ps` and ANY integer `x` with `2 * |x| < prodList ps`,
    encoding `x` into residues `modPos x p` and running `crtSignedPairs` recovers `x` identically. -/
theorem crtSigned_recover_exact {ps : List Nat}
    (hpc : pairwiseCoprime ps)
    (hodd : ∀ p ∈ ps, p % 2 = 1)
    (x : Int) (hx : 2 * x.natAbs < prodList ps) :
    crtSignedPairs (ps.map (fun p => (p, modPos x p))) = x := by
  let prs := ps.map (fun p => (p, modPos x p))
  have hfst : prs.map Prod.fst = ps := map_fst_pair_modPos ps x
  have hodd_prs : ∀ pr ∈ prs, pr.1 % 2 = 1 := by
    intro pr hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨p, hp, rfl⟩
    exact hodd p hp
  have hpos_prs : ∀ pr ∈ prs, 0 < pr.1 := fun pr h => by have := hodd_prs pr h; omega
  have hrecon_bnd : 2 * (crtSignedPairs prs).natAbs < prodList ps := by
    rw [← hfst]
    exact crtSignedPairs_strict_bound_of_odd hodd_prs
  apply crt_signed_unique hpc _ hrecon_bnd hx
  intro p hp
  have hmem : (p, modPos x p) ∈ prs := List.mem_map.mpr ⟨p, hp, rfl⟩
  have hmod := crtSignedPairs_mod (by rw [hfst]; exact hpc) hpos_prs (p, modPos x p) hmem
  dsimp only at hmod
  rw [hmod, modPos_coe (by have := hodd p hp; omega), Int.emod_emod]

/-! ### 5. End-to-End 0-ULP FP64-on-BF16-HMMA Theorems (Zero Assumed Oracles!) -/

/-- Run live 17-prime HMMA.16816.F32.BF16 dot product (single tile `K <= 1165`) and CRT recovery. -/
def runRns17HmmaSingleTile (A B : Nat → Int) (K : Nat) : Int :=
  crtSignedPairs (fp64_17p.map (fun p =>
    (p, modPos (hmmaDotFP32 (centerProj A p) (centerProj B p) K) p)))

/-- Run live 17-prime tiled HMMA.16816.F32.BF16 dot product (`numTiles * tileSize <= 47663`) and CRT recovery. -/
def runRns17HmmaTiled (A B : Nat → Int) (tileSize numTiles : Nat) : Int :=
  crtSignedPairs (fp64_17p.map (fun p =>
    (p, modPos (hmmaTiledMod A B p tileSize numTiles) p)))

/-- **FLAGSHIP THEOREM A (Single-Tile 0-ULP FP64 on BF16 HMMA.16816.F32.BF16)**:
    For ANY 53-bit signed integer significand vectors `A, B` (`|A_k|, |B_k| <= 2^53`)
    and ANY inner dimension `K <= 1165` (with ZERO assumed hardware/CRT hypotheses!):
    1. The 17-prime BF16-input / FP32-accumulated HMMA + Garner CRT pipeline recovers
       `exactDot A B K` identically with zero wraparound.
    2. Whenever `|exactDot A B K| <= 2^53` (including extreme catastrophic cancellation
       where intermediate products reach `+-2^106`), the IEEE-754 binary64 cast is
       bit-exact (`0-ULP`, `roundToFP64Int recon = exactDot A B K`), and if nonzero,
       admits an exact normal IEEE-754 binary64 `(E, F)` bit-level encoding.
    3. For ALL exact dot products (even `> 2^53`), the final IEEE-754 binary64 cast is
       0-ULP identical to the infinitely precise RNE-rounded dot product. -/
theorem om_rns_fp64_on_bf16_hmma_0ulp_end_to_end
    (A B : Nat → Int) (K : Nat) (hK : K ≤ 1165)
    (hInputs : ∀ k < K, (A k).natAbs ≤ 2 ^ 53 ∧ (B k).natAbs ≤ 2 ^ 53) :
    let recon := runRns17HmmaSingleTile A B K
    let exact := exactDot A B K
    recon = exact ∧
    (exact.natAbs ≤ 2 ^ 53 →
      roundToFP64Int recon = exact ∧
      (1 ≤ exact.natAbs → HasExactBinary64Encoding exact.natAbs)) ∧
    roundToFP64Int recon = roundToFP64Int exact := by
  have hDotBnd : (exactDot A B K).natAbs ≤ K * ((2 ^ 53) * (2 ^ 53)) :=
    exactDot_bound A B (2 ^ 53) K hInputs K (Nat.le_refl K)
  have hRange : 2 * (exactDot A B K).natAbs < prodList fp64_17p := by
    have hKcap : K * ((2 ^ 53) * (2 ^ 53)) ≤ 47663 * ((2 ^ 53) * (2 ^ 53)) :=
      Nat.mul_le_mul_right ((2 ^ 53) * (2 ^ 53)) (by omega)
    have hM17 : 2 * (47663 * ((2 ^ 53) * (2 ^ 53))) < prodList fp64_17p := by decide
    omega
  have hMapEq :
      fp64_17p.map (fun p => (p, modPos (hmmaDotFP32 (centerProj A p) (centerProj B p) K) p)) =
      fp64_17p.map (fun p => (p, modPos (exactDot A B K) p)) := by
    apply List.map_congr_left
    intro p hp
    have ⟨hodd, hle⟩ := fp64_17p_all_odd_le_241 p hp
    have hmod := hmmaDotFP32_centered_mod_eq A B hodd hle K hK
    congr 1
    unfold modPos
    rw [hmod]
  have hEq : runRns17HmmaSingleTile A B K = exactDot A B K := by
    unfold runRns17HmmaSingleTile
    rw [hMapEq]
    exact crtSigned_recover_exact fp64_17p_pairwiseCoprime
      (fun p hp => (fp64_17p_all_odd_le_241 p hp).1) (exactDot A B K) hRange
  refine ⟨hEq, ?_, ?_⟩
  · intro h53
    rw [hEq]
    refine ⟨(fp64_int_exact_2pow53 (exactDot A B K) h53).1, ?_⟩
    intro hpos
    exact ieee754_binary64_exact_encoding (exactDot A B K).natAbs hpos h53
  · rw [hEq]

/-- **FLAGSHIP THEOREM B (Multi-Tile Arbitrary-`K <= 47663` 0-ULP FP64 GEMM on BF16 HMMA)**:
    Extends exact 0-ULP FP64 recovery to large matrix dimensions `K = numTiles * tileSize <= 47663`
    (covering `1024x1024`, `2048x2048`, `4096x4096`, `16384x16384` live GB10 GEMM) using tile width
    `tileSize <= 1165` with modular reduction between tiles. -/
theorem om_rns_fp64_tiled_hmma_0ulp_end_to_end
    (A B : Nat → Int) (tileSize numTiles : Nat)
    (ht : tileSize ≤ 1165)
    (hK : numTiles * tileSize ≤ 47663)
    (hInputs : ∀ k < numTiles * tileSize, (A k).natAbs ≤ 2 ^ 53 ∧ (B k).natAbs ≤ 2 ^ 53) :
    let recon := runRns17HmmaTiled A B tileSize numTiles
    let exact := exactDot A B (numTiles * tileSize)
    recon = exact ∧
    (exact.natAbs ≤ 2 ^ 53 → roundToFP64Int recon = exact) ∧
    roundToFP64Int recon = roundToFP64Int exact := by
  have hDotBnd : (exactDot A B (numTiles * tileSize)).natAbs ≤
      (numTiles * tileSize) * ((2 ^ 53) * (2 ^ 53)) :=
    exactDot_bound A B (2 ^ 53) (numTiles * tileSize) hInputs (numTiles * tileSize) (Nat.le_refl _)
  have hRange : 2 * (exactDot A B (numTiles * tileSize)).natAbs < prodList fp64_17p := by
    have hKcap : (numTiles * tileSize) * ((2 ^ 53) * (2 ^ 53)) ≤
        47663 * ((2 ^ 53) * (2 ^ 53)) :=
      Nat.mul_le_mul_right ((2 ^ 53) * (2 ^ 53)) hK
    have hM17 : 2 * (47663 * ((2 ^ 53) * (2 ^ 53))) < prodList fp64_17p := by decide
    omega
  have hMapEq :
      fp64_17p.map (fun p => (p, modPos (hmmaTiledMod A B p tileSize numTiles) p)) =
      fp64_17p.map (fun p => (p, modPos (exactDot A B (numTiles * tileSize)) p)) := by
    apply List.map_congr_left
    intro p hp
    have ⟨hodd, hle⟩ := fp64_17p_all_odd_le_241 p hp
    have hmod := hmmaTiledMod_eq_exactDot_mod A B hodd hle tileSize ht numTiles
    congr 1
    unfold modPos
    rw [hmod]
  have hEq : runRns17HmmaTiled A B tileSize numTiles = exactDot A B (numTiles * tileSize) := by
    unfold runRns17HmmaTiled
    rw [hMapEq]
    exact crtSigned_recover_exact fp64_17p_pairwiseCoprime
      (fun p hp => (fp64_17p_all_odd_le_241 p hp).1) (exactDot A B (numTiles * tileSize)) hRange
  refine ⟨hEq, ?_, ?_⟩
  · intro h53
    rw [hEq]
    exact (fp64_int_exact_2pow53 _ h53).1
  · rw [hEq]

/-! ### 6. Ten Genuine Broken-Model Negative Controls (Refuting False Hypotheses) -/

/-- Negative Control 1 (15-prime bank wraparound witness):
    Dropping primes 79 and 73 to 15 primes causes distinct integers `x != y` inside
    the `K = 64` uncancelled 53-bit significand dot-product range to collide modulo ALL
    15 primes AND causes `crtSignedPairs` to wrap around to the wrong integer (`x != y`). -/
theorem neg_ctrl_1_15p_wraparound_witness :
    let m15 := prodList fp64_15p
    let x : Int := 1
    let y : Int := 1 - (m15 : Int)
    x ≠ y ∧
    2 * y.natAbs < prodList fp64_16p ∧
    2 * (2 * 64 * (2 ^ 52) * (2 ^ 52)) ≥ m15 ∧
    (∀ p ∈ fp64_15p, x % (p : Int) = y % (p : Int)) ∧
    crtSignedPairs (fp64_15p.map (fun p => (p, modPos y p))) = x ∧
    crtSignedPairs (fp64_15p.map (fun p => (p, modPos y p))) ≠ y := by
  have hall : fp64_15p.all (fun p => ((1 : Int) % (p : Int) == (1 - (prodList fp64_15p : Int)) % (p : Int))) = true := by
    decide
  have hres : ∀ p ∈ fp64_15p, (1 : Int) % (p : Int) = (1 - (prodList fp64_15p : Int)) % (p : Int) := by
    intro p hp
    have hc := (List.all_eq_true.mp hall) p hp
    simpa [beq_iff_eq] using hc
  have h15pc : pairwiseCoprime fp64_15p := checkPairwiseCoprime_sound (by decide)
  have h15odd : ∀ p ∈ fp64_15p, p % 2 = 1 := by
    have ha : fp64_15p.all (fun p => p % 2 == 1) = true := by decide
    intro p hp
    have hc := (List.all_eq_true.mp ha) p hp
    simpa [beq_iff_eq] using hc
  have hmap : fp64_15p.map (fun p => (p, modPos (1 - (prodList fp64_15p : Int)) p)) =
      fp64_15p.map (fun p => (p, modPos (1 : Int) p)) := by
    apply List.map_congr_left
    intro p hp
    congr 1
    unfold modPos
    rw [← hres p hp]
  have hrec : crtSignedPairs (fp64_15p.map (fun p => (p, modPos (1 - (prodList fp64_15p : Int)) p))) = 1 := by
    rw [hmap]
    exact crtSigned_recover_exact h15pc h15odd 1 (by decide)
  refine ⟨by decide, by decide, by decide, hres, hrec, ?_⟩
  rw [hrec]
  decide

/-- Negative Control 2 (Duplicate prime breaks coprimality & CRT uniqueness):
    Replacing 73 with a duplicate 241 destroys `pairwiseCoprime` AND creates two distinct
    signed integers `x = 0` and `y = M_16` well inside `(-M_dup/2, M_dup/2)` that share
    identical residues across all 17 channels — proving coprimality is genuinely necessary. -/
def fp64_17p_dup : List Nat := fp64_16p ++ [241]

theorem neg_ctrl_2_duplicate_prime_breaks_coprimality :
    ¬ pairwiseCoprime fp64_17p_dup ∧
    ∃ x y : Int, x ≠ y ∧
      2 * x.natAbs < prodList fp64_17p_dup ∧
      2 * y.natAbs < prodList fp64_17p_dup ∧
      (∀ p ∈ fp64_17p_dup, x % (p : Int) = y % (p : Int)) := by
  constructor
  · intro hpc
    simp [fp64_17p_dup, fp64_16p, fp64_15p, pairwiseCoprime, allCoprimeWith] at hpc
  · refine ⟨0, (prodList fp64_16p : Int), by decide, by decide, by decide, ?_⟩
    have hall : fp64_17p_dup.all (fun p => ((0 : Int) % (p : Int) == (prodList fp64_16p : Int) % (p : Int))) = true := by
      decide
    intro p hp
    have hc := (List.all_eq_true.mp hall) p hp
    simpa [beq_iff_eq] using hc

/-- Negative Control 3A (Universal single-channel residue corruption refutation):
    For ANY pairwise coprime prime bank and ANY residue vector, corrupting a single
    channel `(p, r)` to `(p, r')` with `r % p != r' % p` STRICTLY changes `crtSignedPairs`. -/
theorem neg_ctrl_3a_universal_single_residue_corruption
    {p r r' : Nat} {rest : List (Nat × Nat)}
    (hpc : pairwiseCoprime (((p, r) :: rest).map Prod.fst))
    (hpos : ∀ pr ∈ ((p, r) :: rest), 0 < pr.1)
    (hdiff : r % p ≠ r' % p) :
    crtSignedPairs ((p, r) :: rest) ≠ crtSignedPairs ((p, r') :: rest) := by
  intro heq
  have h1 := crtSignedPairs_mod hpc hpos (p, r) (by simp)
  have hpc' : pairwiseCoprime (((p, r') :: rest).map Prod.fst) := hpc
  have hpos' : ∀ pr ∈ ((p, r') :: rest), 0 < pr.1 := by
    intro pr hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | ht
    · exact hpos (p, r) (by simp)
    · exact hpos pr (by simp [ht])
  have h2 := crtSignedPairs_mod hpc' hpos' (p, r') (by simp)
  dsimp only at h1 h2
  rw [heq] at h1
  have hmod_eq : (r : Int) % (p : Int) = (r' : Int) % (p : Int) := h1.symm.trans h2
  have hnat : ((r % p : Nat) : Int) = ((r' % p : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_emod]
    exact hmod_eq
  exact hdiff (Int.ofNat.inj hnat)

/-- Negative Control 3B (Concrete 17-prime 1-bit residue corruption witness):
    Flipping residue channel 0 (`p = 241`) by `+1` on `x = 1` strictly corrupts CRT reconstruction. -/
theorem neg_ctrl_3b_17p_1bit_residue_corruption :
    let clean := fp64_17p.map (fun p => (p, modPos 1 p))
    let corrupt := (241, 2) :: (fp64_17p.tail.map (fun p => (p, modPos 1 p)))
    crtSignedPairs clean = 1 ∧
    crtSignedPairs corrupt ≠ 1 := by
  have hclean : crtSignedPairs (fp64_17p.map (fun p => (p, modPos 1 p))) = 1 :=
    crtSigned_recover_exact fp64_17p_pairwiseCoprime
      (fun p hp => (fp64_17p_all_odd_le_241 p hp).1) 1 (by decide)
  have hne : crtSignedPairs ((241, 1) :: (fp64_17p.tail.map (fun p => (p, modPos 1 p)))) ≠
      crtSignedPairs ((241, 2) :: (fp64_17p.tail.map (fun p => (p, modPos 1 p)))) := by
    apply neg_ctrl_3a_universal_single_residue_corruption
    · have hfst : (((241, 1) :: (fp64_17p.tail.map (fun p => (p, modPos 1 p)))).map Prod.fst) = fp64_17p := by
        decide
      rw [hfst]
      exact fp64_17p_pairwiseCoprime
    · intro pr hmem
      have hfst : pr.1 ∈ fp64_17p := by
        have hm : pr.1 ∈ ((241, 1) :: (fp64_17p.tail.map (fun p => (p, modPos 1 p)))).map Prod.fst :=
          List.mem_map.mpr ⟨pr, hmem, rfl⟩
        have heq : (((241, 1) :: (fp64_17p.tail.map (fun p => (p, modPos 1 p)))).map Prod.fst) = fp64_17p := by
          decide
        rw [heq] at hm
        exact hm
      exact fp64_17p_all_pos pr.1 hfst
    · decide
  have hclean_eq : fp64_17p.map (fun p => (p, modPos 1 p)) =
      (241, 1) :: (fp64_17p.tail.map (fun p => (p, modPos 1 p))) := rfl
  refine ⟨hclean, ?_⟩
  intro hbad
  rw [hclean_eq] at hclean
  exact hne (hclean.trans hbad.symm)

/-- Negative Control 4 (BF16 cutoff sharpness at 257):
    `257` both rounds to `256 != 257` under RNE AND is provably unrepresentable in BF16. -/
theorem neg_ctrl_4_bf16_257_loses_lsb :
    roundToBF16Nat 257 = 256 ∧
    roundToBF16Nat 257 ≠ 257 ∧
    ¬ IsExactFloatNat 8 257 :=
  ⟨by decide, by decide, not_isExactFloatNat_pow_succ (sig := 8) (by omega)⟩

/-- Negative Control 5 (FP32 cutoff sharpness at `2^24 + 1`):
    `16777217` rounds to `16777216` AND is provably unrepresentable in FP32. -/
theorem neg_ctrl_5_fp32_2pow24_plus1_loses_lsb :
    roundToFP32Nat (2 ^ 24 + 1) = 2 ^ 24 ∧
    roundToFP32Nat (2 ^ 24 + 1) ≠ 2 ^ 24 + 1 ∧
    ¬ IsExactFloatNat 24 (2 ^ 24 + 1) :=
  ⟨by decide, by decide, not_isExactFloatNat_pow_succ (sig := 24) (by omega)⟩

/-- Negative Control 6 (FP64 cutoff sharpness at `2^53 + 1`):
    `2^53 + 1` rounds to `2^53`, fails `IsExactFloatNat 53`, AND has NO normal IEEE-754 binary64
    `(E, F)` bit-level encoding. -/
theorem neg_ctrl_6_fp64_2pow53_plus1_unrepresentable :
    roundToFP64Nat (2 ^ 53 + 1) = 2 ^ 53 ∧
    roundToFP64Nat (2 ^ 53 + 1) ≠ 2 ^ 53 + 1 ∧
    ¬ IsExactFloatNat 53 (2 ^ 53 + 1) ∧
    ¬ HasExactBinary64Encoding (2 ^ 53 + 1) := by
  refine ⟨by decide, by decide, not_isExactFloatNat_pow_succ (sig := 53) (by omega), ?_⟩
  rintro ⟨E, F, hElo, hEhi, hFlt, heq⟩
  by_cases h52 : E - 1023 ≤ 52
  · have hpow_le : 2 ^ (E - 1023) ≤ 2 ^ 52 := Nat.pow_le_pow_right (by omega) h52
    have hmul : (2 ^ 52 + F) * 2 ^ (E - 1023) ≤ (2 ^ 52 + (2 ^ 52 - 1)) * 2 ^ 52 :=
      Nat.mul_le_mul (by omega) hpow_le
    have hstrict : (2 ^ 52 + (2 ^ 52 - 1)) * 2 ^ 52 < (2 ^ 53 + 1) * 2 ^ 52 := by decide
    omega
  · have hge53 : 53 ≤ E - 1023 := by omega
    have hdiv53 : 2 ^ 53 ∣ (2 ^ 52 + F) * 2 ^ (E - 1023) := by
      have hd : 2 ^ 53 ∣ 2 ^ (E - 1023) := Nat.pow_dvd_pow 2 hge53
      exact Nat.dvd_mul_left_of_dvd hd _
    rw [heq] at hdiv53
    have h2pow53 : 2 ^ 53 = 2 * 2 ^ 52 := by decide
    rw [h2pow53] at hdiv53
    obtain ⟨q, hq⟩ := hdiv53
    have hcancel : 2 ^ 53 + 1 = 2 * q := by
      have hpos : 0 < 2 ^ 52 := by decide
      have hre : (2 * 2 ^ 52) * q = (2 * q) * 2 ^ 52 := by
        rw [Nat.mul_right_comm]
      rw [hre] at hq
      exact Nat.eq_of_mul_eq_mul_right hpos hq
    have hodd : (2 ^ 53 + 1) % 2 = 1 := by decide
    omega

/-- Negative Control 7 (Sharpness of HMMA `K <= 1165` single-tile cutoff):
    At `K = 1166`, step-by-step `hmmaDotFP32` on valid `[-120, 120]` inputs drifts from `exactDot`
    (`16790160 != 16790161`), proving the `K <= 1165` bound cannot be relaxed by even 1. -/
theorem neg_ctrl_7_hmma_k1166_accumulator_drift :
    let u : Nat → Int := fun k => if k < 1165 then 120 else 119
    let v : Nat → Int := fun k => if k < 1165 then 120 else 119
    exactDot u v 1166 = 16790161 ∧
    hmmaDotFP32 u v 1166 = 16790160 ∧
    hmmaDotFP32 u v 1166 ≠ exactDot u v 1166 := by
  have h1165 : ∀ t ≤ 1165, hmmaDotFP32 (fun k => if k < 1165 then 120 else 119)
      (fun k => if k < 1165 then 120 else 119) t =
      exactDot (fun k => if k < 1165 then 120 else 119)
      (fun k => if k < 1165 then 120 else 119) t := by
    apply hmmaDotFP32_eq_exactDot _ _ 1165 (Nat.le_refl 1165)
    intro k hk
    simp [hk]
  have hex1165 : exactDot (fun k => if k < 1165 then 120 else 119)
      (fun k => if k < 1165 then 120 else 119) 1165 = 1165 * 14400 := by
    suffices h : ∀ t ≤ 1165, exactDot (fun k => if k < 1165 then 120 else 119)
        (fun k => if k < 1165 then 120 else 119) t = (t : Int) * 14400 by
      exact h 1165 (Nat.le_refl 1165)
    intro t ht
    induction t with
    | zero => simp [exactDot]
    | succ t' ih =>
        have hprev := ih (by omega)
        have hlt : t' < 1165 := by omega
        unfold exactDot
        simp only [hlt, ↓reduceIte]
        rw [hprev]
        omega
  have hhmma1165 := h1165 1165 (Nat.le_refl 1165)
  rw [hex1165] at hhmma1165
  dsimp only
  have hex1166 : exactDot (fun k => if k < 1165 then 120 else 119)
      (fun k => if k < 1165 then 120 else 119) 1166 = 16790161 := by
    unfold exactDot
    rw [hex1165]
    decide
  have hhmma1166 : hmmaDotFP32 (fun k => if k < 1165 then 120 else 119)
      (fun k => if k < 1165 then 120 else 119) 1166 = 16790160 := by
    unfold hmmaDotFP32
    rw [hhmma1165]
    decide
  exact ⟨hex1166, hhmma1166, by rw [hex1166, hhmma1166]; decide⟩

/-- Negative Control 8 (16-prime bank overflows `K = 1024` uncancelled 53-bit GEMM):
    An uncancelled `K = 1024` 53-bit significand dot product exceeds `M_16 / 2` and wraps around
    modulo `M_16`, while the 17-prime bank recovers it without wraparound. -/
theorem neg_ctrl_8_16p_overflows_k1024_while_17p_succeeds :
    let target : Int := (1024 : Int) * ((2 ^ 53 : Int) * (2 ^ 53 : Int))
    2 * target.natAbs ≥ prodList fp64_16p ∧
    2 * target.natAbs < prodList fp64_17p ∧
    crtSignedPairs (fp64_16p.map (fun p => (p, modPos target p))) ≠ target ∧
    crtSignedPairs (fp64_17p.map (fun p => (p, modPos target p))) = target := by
  let target : Int := (1024 : Int) * ((2 ^ 53 : Int) * (2 ^ 53 : Int))
  have hge : 2 * target.natAbs ≥ prodList fp64_16p := by decide
  have hlt : 2 * target.natAbs < prodList fp64_17p := by decide
  have h16_bound : 2 * (crtSignedPairs (fp64_16p.map (fun p => (p, modPos target p)))).natAbs <
      prodList fp64_16p := by
    have hfst : (fp64_16p.map (fun p => (p, modPos target p))).map Prod.fst = fp64_16p :=
      map_fst_pair_modPos fp64_16p target
    rw [← hfst]
    apply crtSignedPairs_strict_bound_of_odd
    intro pr hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨p, hp, rfl⟩
    have ha : fp64_16p.all (fun q => q % 2 == 1) = true := by decide
    have hc := (List.all_eq_true.mp ha) p hp
    simpa [beq_iff_eq] using hc
  have h16_ne : crtSignedPairs (fp64_16p.map (fun p => (p, modPos target p))) ≠ target := by
    intro heq
    rw [heq] at h16_bound
    omega
  have h17_eq : crtSignedPairs (fp64_17p.map (fun p => (p, modPos target p))) = target :=
    crtSigned_recover_exact fp64_17p_pairwiseCoprime
      (fun p hp => (fp64_17p_all_odd_le_241 p hp).1) target hlt
  exact ⟨hge, hlt, h16_ne, h17_eq⟩

/-- Negative Control 9 (Catastrophic cancellation: naive FP64 fails while 17-prime RNS-HMMA succeeds):
    Evaluating `2^53 + 1 + (-2^53)` sequentially in IEEE-754 binary64 RNE gives `0` (100% relative error),
    whereas the live 17-prime BF16-HMMA + CRT pipeline recovers the exact `1`. -/
def cancelA : Nat → Int
  | 0 => 2 ^ 53
  | 1 => 1
  | 2 => -(2 ^ 53)
  | _ => 0

def cancelB : Nat → Int
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | _ => 0

theorem neg_ctrl_9_naive_fp64_cancellation_vs_rns_exact :
    let naiveFp64 := roundToFP64Int (roundToFP64Int (cancelA 0 * cancelB 0 + cancelA 1 * cancelB 1) + cancelA 2 * cancelB 2)
    naiveFp64 = 0 ∧
    exactDot cancelA cancelB 3 = 1 ∧
    runRns17HmmaSingleTile cancelA cancelB 3 = 1 ∧
    naiveFp64 ≠ runRns17HmmaSingleTile cancelA cancelB 3 := by
  have hEnd := om_rns_fp64_on_bf16_hmma_0ulp_end_to_end cancelA cancelB 3 (by omega)
    (by
      intro k hk
      match k with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | k + 3 => omega)
  have hex : exactDot cancelA cancelB 3 = 1 := by decide
  have hnaive : roundToFP64Int (roundToFP64Int (cancelA 0 * cancelB 0 + cancelA 1 * cancelB 1) + cancelA 2 * cancelB 2) = 0 := by
    decide
  dsimp only at hEnd ⊢
  rw [hex] at hEnd
  exact ⟨hnaive, hex, hEnd.1, by rw [hnaive, hEnd.1]; decide⟩

end OMRnsFp64LiveGB10Law

#print axioms OMRnsFp64LiveGB10Law.isExactFloatNat_of_le_pow
#print axioms OMRnsFp64LiveGB10Law.not_isExactFloatNat_pow_succ
#print axioms OMRnsFp64LiveGB10Law.bf16_int_exact_256
#print axioms OMRnsFp64LiveGB10Law.fp32_int_exact_2pow24
#print axioms OMRnsFp64LiveGB10Law.fp64_int_exact_2pow53
#print axioms OMRnsFp64LiveGB10Law.msbNat128_exact_u128
#print axioms OMRnsFp64LiveGB10Law.roundToFP64Nat_u128_rne_witnesses
#print axioms OMRnsFp64LiveGB10Law.ieee754_binary64_exact_encoding
#print axioms OMRnsFp64LiveGB10Law.hmmaDotFP32_eq_exactDot
#print axioms OMRnsFp64LiveGB10Law.hmmaDotFP32_centered_mod_eq
#print axioms OMRnsFp64LiveGB10Law.hmmaTiledMod_eq_exactDot_mod
#print axioms OMRnsFp64LiveGB10Law.fp64_17p_all_prime
#print axioms OMRnsFp64LiveGB10Law.fp64_16p_pairwiseCoprime
#print axioms OMRnsFp64LiveGB10Law.fp64_17p_pairwiseCoprime
#print axioms OMRnsFp64LiveGB10Law.fp64_16p_and_17p_products_exact
#print axioms OMRnsFp64LiveGB10Law.fp64_16p_gt_2pow116_and_u128
#print axioms OMRnsFp64LiveGB10Law.fp64_17p_gt_2pow122_and_u128
#print axioms OMRnsFp64LiveGB10Law.fp64_17p_eisenstein_splitting
#print axioms OMRnsFp64LiveGB10Law.fp64_bank_dynamic_range_capacities
#print axioms OMRnsFp64LiveGB10Law.xgcd_bezout
#print axioms OMRnsFp64LiveGB10Law.modInv_spec
#print axioms OMRnsFp64LiveGB10Law.crt_signed_unique
#print axioms OMRnsFp64LiveGB10Law.crtSigned_recover_exact
#print axioms OMRnsFp64LiveGB10Law.om_rns_fp64_on_bf16_hmma_0ulp_end_to_end
#print axioms OMRnsFp64LiveGB10Law.om_rns_fp64_tiled_hmma_0ulp_end_to_end
#print axioms OMRnsFp64LiveGB10Law.neg_ctrl_1_15p_wraparound_witness
#print axioms OMRnsFp64LiveGB10Law.neg_ctrl_2_duplicate_prime_breaks_coprimality
#print axioms OMRnsFp64LiveGB10Law.neg_ctrl_3a_universal_single_residue_corruption
#print axioms OMRnsFp64LiveGB10Law.neg_ctrl_3b_17p_1bit_residue_corruption
#print axioms OMRnsFp64LiveGB10Law.neg_ctrl_4_bf16_257_loses_lsb
#print axioms OMRnsFp64LiveGB10Law.neg_ctrl_5_fp32_2pow24_plus1_loses_lsb
#print axioms OMRnsFp64LiveGB10Law.neg_ctrl_6_fp64_2pow53_plus1_unrepresentable
#print axioms OMRnsFp64LiveGB10Law.neg_ctrl_7_hmma_k1166_accumulator_drift
#print axioms OMRnsFp64LiveGB10Law.neg_ctrl_8_16p_overflows_k1024_while_17p_succeeds
#print axioms OMRnsFp64LiveGB10Law.neg_ctrl_9_naive_fp64_cancellation_vs_rns_exact
