/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
Standalone Lean 4 formalization of the OM-RNS-HMMA Bridge (Wave-4B):
  1. Exact IEEE BF16 (1/8/7) integer grid [-256, 256] & centered F_p [-120, 120]
     plus negative controls at 257 and Mode-B L1 bounds (st_5=472, ss_4=380, st_4=285).
  2. Exact FP32 (1/8/23, 2^24) accumulator partial-sum invariant & HMMA.16816.F32.BF16
     K_tile bounds (K <= 1165 for BF16_4P/FP32_8P; K <= 12945 for SMALL_9P;
     K <= 11030 for SMALL_9P_ST5) plus sharp K=1166 & K=2048 negative controls.
  3. CRT prime-bank dynamic range, Eisenstein roots, st_5 denominator coprimality
     (gcd(p, 147) = 1 vs SMALL_9P p=7 singularity negative control), generalized signed
     CRT uniqueness, and end-to-end exact recovery bridge theorem.
  4. Concrete verified witnesses: ss_2=5 across all 8 primes of FP32_8P (Brent + [-120,120])
     and Spark Wave-4B st_4=20 over F_7 (1,000 triples), plus broken-model neg_ctrl_*.
Constraints: zero sorry, zero native_decide, standard core axioms only.
-/

namespace OmegaRnsHmmaBridge

/-! ### 1. Exact IEEE BF16 (8-bit significand) & FP32 (24-bit significand) Integer Rounding -/

def msbNatFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n ≤ 1 then 0 else 1 + msbNatFuel fuel (n / 2)

def msbNat (n : Nat) : Nat := msbNatFuel 32 n

def rneShiftRightNat (n sh : Nat) : Nat :=
  if sh == 0 then n
  else
    let q := n >>> sh
    let hb := sh - 1
    let half := (n >>> hb) &&& 1
    let sticky := (n % (2 ^ hb)) != 0
    if half == 1 && (sticky || ((q &&& 1) == 1)) then q + 1 else q

def roundToSigNat (sigBits n : Nat) : Nat :=
  if n == 0 then 0
  else
    let h := msbNat n
    if h < sigBits then n
    else
      let sh := (h + 1) - sigBits
      (rneShiftRightNat n sh) <<< sh

def roundToBF16Nat (n : Nat) : Nat := roundToSigNat 8 n
def roundToFP32Nat (n : Nat) : Nat := roundToSigNat 24 n

def roundToBF16Int (x : Int) : Int :=
  if x ≥ 0 then (roundToBF16Nat x.natAbs : Int)
  else -(roundToBF16Nat x.natAbs : Int)

def roundToFP32Int (x : Int) : Int :=
  if x ≥ 0 then (roundToFP32Nat x.natAbs : Int)
  else -(roundToFP32Nat x.natAbs : Int)

def centerFp (r p : Nat) : Int :=
  if r ≤ (p - 1) / 2 then (r : Int)
  else (r : Int) - (p : Int)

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

theorem msbNat_lt_of_lt_pow {k n : Nat} (hk : k ≥ 1) (hk32 : k ≤ 32) (hn : n < 2 ^ k) :
    msbNat n < k :=
  msbNatFuel_lt_of_lt_pow hk hk32 hn

theorem roundToSigNat_exact_of_lt_pow {sig n : Nat} (hs : sig ≥ 1) (hs32 : sig ≤ 32)
    (hn : n < 2 ^ sig) : roundToSigNat sig n = n := by
  unfold roundToSigNat
  by_cases hz : n = 0
  · subst hz; rfl
  · have hne : (n == 0) = false := by
      cases n <;> simp_all
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlt : msbNat n < sig := msbNat_lt_of_lt_pow hs hs32 hn
    simp [hlt]

theorem bf16_exact_256 : ∀ n : Nat, n ≤ 256 → roundToBF16Nat n = n := by
  intro n hle
  by_cases heq : n = 256
  · subst heq; decide
  · have hlt : n < 2 ^ 8 := by omega
    exact roundToSigNat_exact_of_lt_pow (by omega) (by omega) hlt

theorem fp32_exact_2pow24 : ∀ n : Nat, n ≤ 16777216 → roundToFP32Nat n = n := by
  intro n hle
  by_cases heq : n = 16777216
  · subst heq; decide
  · have hlt : n < 2 ^ 24 := by omega
    exact roundToSigNat_exact_of_lt_pow (by omega) (by omega) hlt

theorem bf16_int_exact_256 (x : Int) (hlo : -256 ≤ x) (hhi : x ≤ 256) :
    roundToBF16Int x = x := by
  unfold roundToBF16Int
  have habs : x.natAbs ≤ 256 := by omega
  have hex := bf16_exact_256 x.natAbs habs
  rw [hex]
  split <;> omega

theorem fp32_int_exact_2pow24 (x : Int) (habs : x.natAbs ≤ 16777216) :
    roundToFP32Int x = x := by
  unfold roundToFP32Int
  have hex := fp32_exact_2pow24 x.natAbs habs
  rw [hex]
  split <;> omega

theorem centered_fp_bounded {r p : Nat} (hodd : p % 2 = 1) (hp : p ≤ 241) (hr : r < p) :
    -120 ≤ centerFp r p ∧ centerFp r p ≤ 120 := by
  unfold centerFp
  split <;> omega

theorem centered_fp_exact_bf16 {r p : Nat} (hodd : p % 2 = 1) (hp : p ≤ 241) (hr : r < p) :
    roundToBF16Int (centerFp r p) = centerFp r p := by
  have hb := centered_fp_bounded hodd hp hr
  exact bf16_int_exact_256 (centerFp r p) (by omega) (by omega)

theorem neg_ctrl_bf16_257_loses_lsb :
    roundToBF16Nat 257 = 256 ∧ roundToBF16Nat 257 ≠ 257 := by
  decide

theorem neg_ctrl_modeB_st5_l1_breaks_bf16 :
    roundToBF16Nat 471 = 472 ∧ roundToBF16Nat 471 ≠ 471 ∧
    roundToBF16Nat 379 = 380 ∧ roundToBF16Nat 379 ≠ 379 ∧
    roundToBF16Nat 285 = 284 ∧ roundToBF16Nat 285 ≠ 285 := by
  decide

/-! ### 2. HMMA.16816.F32.BF16 Partial-Sum Exactness & K_tile Cutoffs -/

def dotPartial (u v : Nat → Int) : Nat → Int
  | 0 => 0
  | t + 1 => dotPartial u v t + u t * v t

theorem dotPartial_bound (u v : Nat → Int) (h K : Nat)
    (hb : ∀ k < K, (u k).natAbs ≤ h ∧ (v k).natAbs ≤ h) :
    ∀ t ≤ K, (dotPartial u v t).natAbs ≤ t * (h * h) := by
  intro t ht
  induction t with
  | zero =>
      simp [dotPartial]
  | succ t' ih =>
      have ht' : t' ≤ K := by omega
      have hprev := ih ht'
      have hkt := hb t' (by omega)
      have hmul : (u t' * v t').natAbs ≤ h * h := by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul hkt.1 hkt.2
      change (dotPartial u v t' + u t' * v t').natAbs ≤ (t' + 1) * (h * h)
      have hadd := Int.natAbs_add_le (dotPartial u v t') (u t' * v t')
      have hsucc : (t' + 1) * (h * h) = t' * (h * h) + h * h := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

theorem hmma_partial_fp32_exact (u v : Nat → Int) (h K : Nat)
    (hb : ∀ k < K, (u k).natAbs ≤ h ∧ (v k).natAbs ≤ h)
    (hcut : K * (h * h) ≤ 16777216) :
    ∀ t ≤ K, roundToFP32Int (dotPartial u v t) = dotPartial u v t := by
  intro t ht
  have h1 := dotPartial_bound u v h K hb t ht
  have h2 : t * (h * h) ≤ K * (h * h) := Nat.mul_le_mul_right (h * h) ht
  exact fp32_int_exact_2pow24 (dotPartial u v t) (Nat.le_trans h1 (Nat.le_trans h2 hcut))

theorem hmma_bf16_fp32_banks_kmax_1165 (K : Nat) (hK : K ≤ 1165) :
    K * (120 * 120) ≤ 16777216 := by
  omega

theorem hmma_small9p_kmax_12945 (K : Nat) (hK : K ≤ 12945) :
    K * (36 * 36) ≤ 16777216 := by
  omega

theorem hmma_small9p_st5_kmax_11030 (K : Nat) (hK : K ≤ 11030) :
    K * (39 * 39) ≤ 16777216 := by
  omega

theorem hmma_k1024_all_banks_exact (u v : Nat → Int)
    (hb : ∀ k < 1024, (u k).natAbs ≤ 120 ∧ (v k).natAbs ≤ 120) :
    ∀ t ≤ 1024, roundToFP32Int (dotPartial u v t) = dotPartial u v t :=
  hmma_partial_fp32_exact u v 120 1024 hb (by omega)

theorem neg_ctrl_hmma_k1166_loses_exactness :
    1165 * 14400 + 119 * 119 = 16790161 ∧
    16790161 > 16777216 ∧
    roundToFP32Nat 16790161 = 16790160 ∧
    roundToFP32Nat 16790161 ≠ 16790161 := by
  decide

theorem neg_ctrl_hmma_k2048_overflows :
    2048 * 14400 = 29491200 ∧
    29491200 > 16777216 ∧
    roundToFP32Nat 29491201 = 29491200 ∧
    roundToFP32Nat 29491201 ≠ 29491201 := by
  decide

/-! ### 3. Prime CRT Banks, Dynamic Range, st_5 Coprimality & Signed CRT Uniqueness -/

def bf16_4p : List Nat := [241, 229, 223, 211]
def fp32_8p : List Nat := [241, 229, 223, 211, 199, 193, 181, 163]
def small_9p : List Nat := [7, 13, 19, 31, 37, 43, 61, 67, 73]
def small_9p_st5 : List Nat := [13, 19, 31, 37, 43, 61, 67, 73, 79]

def fp32_8p_omegas : List (Nat × Nat) :=
  [(241, 15), (229, 94), (223, 39), (211, 14),
   (199, 92), (193, 84), (181, 48), (163, 58)]

def small_9p_st5_omegas : List (Nat × Nat) :=
  [(13, 3), (19, 7), (31, 5), (37, 10), (43, 6),
   (61, 13), (67, 29), (73, 8), (79, 23)]

def prodList : List Nat → Nat
  | [] => 1
  | p :: ps => p * prodList ps

def allCoprimeWith (a : Nat) : List Nat → Prop
  | [] => True
  | b :: bs => Nat.Coprime a b ∧ allCoprimeWith a bs

def pairwiseCoprime : List Nat → Prop
  | [] => True
  | a :: as => allCoprimeWith a as ∧ pairwiseCoprime as

def checkPairwiseCoprime : List Nat → Bool
  | [] => true
  | a :: as => as.all (fun b => Nat.gcd a b == 1) && checkPairwiseCoprime as

theorem bank_products_exact :
    prodList bf16_4p = 2596808017 ∧
    prodList fp32_8p = 2942499569329637257 ∧
    prodList small_9p = 25442182561159 ∧
    prodList small_9p_st5 = 287133203190223 := by
  decide

theorem fp32_8p_eisenstein_roots_valid :
    fp32_8p_omegas.all (fun (p, w) => (p % 3 == 1) && (1 < w) && (w < p) && ((w * w + w + 1) % p == 0)) = true := by
  decide

theorem small_9p_st5_eisenstein_roots_valid :
    small_9p_st5_omegas.all (fun (p, w) => (p % 3 == 1) && (1 < w) && (w < p) && ((w * w + w + 1) % p == 0)) = true := by
  decide

theorem fp32_8p_all_odd_le_241 :
    fp32_8p.all (fun p => (p % 2 == 1) && (p ≤ 241)) = true := by
  decide

theorem small_9p_st5_all_odd_le_79 :
    small_9p_st5.all (fun p => (p % 2 == 1) && (p ≤ 79)) = true := by
  decide

theorem st5_denom_coprime_fp32_8p :
    fp32_8p.all (fun p => (Nat.gcd p 147 == 1)) = true := by
  decide

theorem st5_denom_coprime_small_9p_st5 :
    small_9p_st5.all (fun p => (Nat.gcd p 147 == 1)) = true := by
  decide

theorem neg_ctrl_small_9p_fails_st5 :
    (7 ∈ small_9p) ∧ (Nat.gcd 7 147 = 7) ∧ (Nat.gcd 7 147 ≠ 1) := by
  decide

theorem bf16_4p_st5_k1024_dynamic_range :
    5 * 1024 * 256 * 256 < prodList bf16_4p / 2 := by
  decide

theorem fp32_8p_st5_k1024_dynamic_range :
    5 * 1024 * (8388608 * 8388608) < prodList fp32_8p / 2 := by
  decide

theorem fp32_8p_pairwise_coprime_bool :
    checkPairwiseCoprime fp32_8p = true := by
  decide

theorem coprime_prodList {a : Nat} {ps : List Nat} (hc : allCoprimeWith a ps) :
    Nat.Coprime a (prodList ps) := by
  induction ps with
  | nil => simp [prodList]
  | cons b bs ih =>
      simp only [allCoprimeWith] at hc
      simp only [prodList]
      exact Nat.Coprime.mul_right hc.1 (ih hc.2)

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

theorem crt_signed_unique_list {ps : List Nat} (hpc : pairwiseCoprime ps)
    {x y : Int}
    (hres : ∀ p ∈ ps, x % (p : Int) = y % (p : Int))
    (hx : 2 * x.natAbs < prodList ps)
    (hy : 2 * y.natAbs < prodList ps) :
    x = y := by
  have hdvd : ∀ p ∈ ps, p ∣ (x - y).natAbs := by
    intro p hp
    have hd : (p : Int) ∣ (x - y) := int_mod_eq_diff_dvd (hres p hp)
    exact Int.ofNat_dvd_left.mp hd
  have hM : prodList ps ∣ (x - y).natAbs := dvd_prodList_of_forall_dvd hpc hdvd
  have hdiff_lt : (x - y).natAbs < prodList ps := by omega
  have hzero : (x - y).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hM hdiff_lt
  omega

theorem neg_ctrl_dropped_prime_crt_aliasing :
    let m3 := 241 * 229 * 223
    let x : Int := 1
    let y : Int := 1 - (m3 : Int)
    (x % 241 = y % 241) ∧ (x % 229 = y % 229) ∧ (x % 223 = y % 223) ∧
    (2 * y.natAbs < prodList bf16_4p) ∧ x ≠ y := by
  decide

/-! ### 4. End-to-End OM-RNS-HMMA Exact Recovery Bridge Theorem -/

theorem om_rns_hmma_bridge_exact
    (ps : List Nat) (hpc : pairwiseCoprime ps) (hodd : ∀ p ∈ ps, p % 2 = 1 ∧ p ≤ 241)
    (K : Nat) (hK : K ≤ 1165)
    (exactC : Int) (hRange : 2 * exactC.natAbs < prodList ps)
    (uCent vCent : Nat → Nat → Int)
    (hProj : ∀ p ∈ ps, ∀ k < K,
        (uCent p k).natAbs ≤ (p - 1) / 2 ∧ (vCent p k).natAbs ≤ (p - 1) / 2)
    (hwExact : ∀ p ∈ ps,
        ((dotPartial (fun k => roundToBF16Int (uCent p k))
                     (fun k => roundToBF16Int (vCent p k)) K) % (p : Int))
          = exactC % (p : Int))
    (reconstructed : Int)
    (hReconBound : 2 * reconstructed.natAbs < prodList ps)
    (hReconCong : ∀ p ∈ ps,
        reconstructed % (p : Int) =
          (roundToFP32Int (dotPartial (fun k => roundToBF16Int (uCent p k))
                                      (fun k => roundToBF16Int (vCent p k)) K)) % (p : Int)) :
    reconstructed = exactC := by
  apply crt_signed_unique_list hpc _ hReconBound hRange
  intro p hp
  have hpSpec := hodd p hp
  have h120 : ∀ k < K, (uCent p k).natAbs ≤ 120 ∧ (vCent p k).natAbs ≤ 120 := by
    intro k hk
    have hk' := hProj p hp k hk
    omega
  have hbf : ∀ k < K,
      roundToBF16Int (uCent p k) = uCent p k ∧ roundToBF16Int (vCent p k) = vCent p k := by
    intro k hk
    have hk120 := h120 k hk
    exact ⟨bf16_int_exact_256 _ (by omega) (by omega), bf16_int_exact_256 _ (by omega) (by omega)⟩
  have hdot_bound : ∀ k < K,
      (roundToBF16Int (uCent p k)).natAbs ≤ 120 ∧
      (roundToBF16Int (vCent p k)).natAbs ≤ 120 := by
    intro k hk
    have hb := h120 k hk
    rw [(hbf k hk).1, (hbf k hk).2]
    exact hb
  have hfp32 :
      roundToFP32Int (dotPartial (fun k => roundToBF16Int (uCent p k))
                                 (fun k => roundToBF16Int (vCent p k)) K)
      = dotPartial (fun k => roundToBF16Int (uCent p k))
                   (fun k => roundToBF16Int (vCent p k)) K :=
    hmma_partial_fp32_exact _ _ 120 K hdot_bound (by omega) K (Nat.le_refl K)
  have hc := hReconCong p hp
  rw [hfp32] at hc
  rw [hc, hwExact p hp]

/-! ### 5. Concrete Machine-Checked FMM Witnesses (Pure Kernel-Reducible Lists) -/

def symIdx (i j n : Nat) : Nat :=
  let p := min i j
  let q := max i j
  ((2 * n + 1) * p - p * p) / 2 + (q - p)

def ss2Target (a b c : Nat) : Nat :=
  let i := c / 2
  let k := c % 2
  let j0 : Nat := if (symIdx i 0 2 == a) && (symIdx 0 k 2 == b) then 1 else 0
  let j1 : Nat := if (symIdx i 1 2 == a) && (symIdx 1 k 2 == b) then 1 else 0
  j0 + j1

def ss2Raw : List (Nat × Nat × Nat × List (Int × Int) × List (Int × Int) × List (Int × Int)) := [
  (3, 1, 1, [(0,0), (1,-1), (-1,1)], [(0,0), (0,-1), (1,1)], [(0,0), (1,0), (0,0), (0,1)]),
  (3, 1, 1, [(1,2), (-1,-2), (0,0)], [(1,0), (0,1), (0,0)], [(0,-1), (0,0), (1,1), (0,0)]),
  (3, 1, 1, [(-2,-1), (-1,-2), (0,0)], [(1,1), (1,1), (0,0)], [(1,1), (0,0), (1,1), (0,0)]),
  (3, 1, 1, [(0,0), (-2,-1), (-1,-2)], [(0,0), (1,0), (1,0)], [(0,0), (0,1), (0,0), (0,1)]),
  (1, 1, 1, [(1,0), (0,1), (-1,-1)], [(0,0), (1,0), (0,0)], [(0,0), (1,0), (0,1), (0,0)])
]

def modInvSmall (a p : Nat) : Nat :=
  let am := a % p
  if am == 1 then 1
  else if am == 3 && p % 3 == 1 then (2 * p + 1) / 3
  else 0

def fpEisen (r im : Int) (om p : Nat) : Nat :=
  let rm := if r ≥ 0 then r.natAbs % p else (p - (r.natAbs % p)) % p
  let imm := if im ≥ 0 then im.natAbs % p else (p - (im.natAbs % p)) % p
  (rm + imm * om) % p

def projectSS2Terms (ts : List (Nat × Nat × Nat × List (Int × Int) × List (Int × Int) × List (Int × Int)))
    (p om : Nat) : Bool × List (List Nat × List Nat × List Nat) :=
  let invsOk := ts.all fun (du, dv, dw, _, _, _) =>
    ((du * modInvSmall du p) % p == 1) &&
    ((dv * modInvSmall dv p) % p == 1) &&
    ((dw * modInvSmall dw p) % p == 1)
  let projected := ts.map fun (du, dv, dw, us, vs, ws) =>
    let iu := modInvSmall du p
    let iv := modInvSmall dv p
    let iw := modInvSmall dw p
    (us.map (fun (r, im) => (fpEisen r im om p * iu) % p),
     vs.map (fun (r, im) => (fpEisen r im om p * iv) % p),
     ws.map (fun (r, im) => (fpEisen r im om p * iw) % p))
  (invsOk, projected)

def checkSS2InPrime (p om : Nat) : Bool :=
  let (invsOk, proj) := projectSS2Terms ss2Raw p om
  let brentOk := [0, 1, 2].all fun a =>
    [0, 1, 2].all fun b =>
      [0, 1, 2, 3].all fun c =>
        let acc := proj.foldl (fun s (up, vp, wp) =>
          (s + up.getD a 0 * vp.getD b 0 * wp.getD c 0) % p) 0
        acc == ss2Target a b c % p
  let half := (p - 1) / 2
  let bfOk := proj.all fun (up, vp, wp) =>
    (up ++ vp ++ wp).all (fun x =>
      let mag := if x ≤ half then x else p - x
      mag ≤ 120)
  invsOk && brentOk && bfOk

theorem ss2_r5_fp32_8p_certified :
    fp32_8p_omegas.all (fun (p, om) => checkSS2InPrime p om) = true := by
  decide

theorem neg_ctrl_ss2_drop_term0_fails :
    let (_, proj) := projectSS2Terms ss2Raw.tail 241 15
    ([0, 1, 2].all fun a =>
      [0, 1, 2].all fun b =>
        [0, 1, 2, 3].all fun c =>
          let acc := proj.foldl (fun s (up, vp, wp) =>
            (s + up.getD a 0 * vp.getD b 0 * wp.getD c 0) % 241) 0
          acc == ss2Target a b c % 241) = false := by
  decide

/- Spark Wave-4B st_4 = 20 over F_7 (st4_p7.txt, centered_z_err=79) -/
def st4TargetMod7 (a b c : Nat) : Nat :=
  ((List.range 4).foldl (fun acc i =>
    acc + (List.range 4).foldl (fun acc2 k =>
      if i ≤ k && symIdx i k 4 == c then
        acc2 + (List.range 4).foldl (fun acc3 j =>
          if symIdx i j 4 == a && symIdx k j 4 == b then acc3 + 1 else acc3) 0
      else acc2) 0) 0) % 7

def st4F7Terms : List (List Nat × List Nat × List Nat) := [
  ([6,4,0,0,0,0,0,0,0,0], [0,2,5,2,0,0,0,0,0,0], [1,3,0,0,0,0,0,0,0,0]),
  ([0,0,0,0,0,3,3,0,0,0], [0,0,0,0,0,0,6,0,3,0], [0,0,0,0,0,4,4,0,2,0]),
  ([0,0,6,0,0,1,0,5,4,0], [0,0,0,0,0,0,0,0,1,0], [0,0,0,0,0,0,0,2,3,0]),
  ([0,2,0,3,0,0,0,0,0,0], [0,0,0,2,0,0,2,0,0,0], [0,6,0,2,0,0,2,0,0,0]),
  ([6,0,0,0,0,0,0,0,0,0], [3,6,4,3,0,0,0,0,0,0], [2,0,0,0,0,0,0,0,0,0]),
  ([0,0,4,0,0,3,0,3,0,0], [0,0,0,0,0,0,0,4,2,0], [0,0,0,0,0,0,0,3,0,0]),
  ([0,5,0,0,2,3,1,0,0,0], [0,0,0,0,0,0,2,0,0,0], [0,0,0,0,4,6,2,0,0,0]),
  ([0,0,0,6,0,0,0,0,0,0], [0,0,0,3,0,0,6,0,4,3], [0,0,0,2,0,0,4,0,5,2]),
  ([0,6,0,0,4,0,0,0,0,0], [0,0,0,0,2,5,2,0,0,0], [0,0,0,0,1,0,0,0,0,0]),
  ([1,6,6,0,0,0,0,0,0,0], [0,0,4,2,0,0,0,0,0,0], [5,2,2,0,0,0,0,0,0,0]),
  ([0,0,6,0,0,4,0,0,0,0], [0,0,0,0,0,3,0,4,3,0], [0,0,0,0,0,4,0,3,0,0]),
  ([0,0,0,6,0,0,1,0,5,4], [0,0,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,0,2]),
  ([0,1,0,0,0,0,0,0,0,0], [0,1,0,0,2,6,1,0,0,0], [0,4,0,0,1,0,0,0,0,0]),
  ([0,4,1,0,0,0,0,0,0,0], [0,0,2,0,0,2,0,0,0,0], [0,4,1,0,0,1,0,0,0,0]),
  ([0,0,4,0,0,0,0,0,0,0], [0,0,1,0,0,2,0,6,1,0], [0,0,5,0,0,3,0,2,0,0]),
  ([1,6,2,3,0,0,0,0,0,0], [0,0,0,1,0,0,0,0,0,0], [5,2,3,1,0,0,0,0,0,0]),
  ([0,0,0,4,0,0,5,0,0,0], [0,0,0,0,0,0,3,0,4,3], [0,0,0,0,0,0,1,0,6,1]),
  ([0,0,1,1,0,0,0,0,0,0], [0,0,0,5,0,0,0,0,1,0], [0,0,1,1,0,0,0,0,3,0]),
  ([0,0,0,5,0,0,2,0,2,0], [0,0,0,0,0,0,0,0,4,2], [0,0,0,0,0,0,0,0,2,1]),
  ([0,1,0,0,6,6,0,0,0,0], [0,0,0,0,0,6,3,0,0,0], [0,0,0,0,1,1,0,0,0,0])
]

def checkSt4F7List (ts : List (List Nat × List Nat × List Nat)) : Bool :=
  (List.range 10).all fun a =>
    (List.range 10).all fun b =>
      (List.range 10).all fun c =>
        let acc := ts.foldl (fun s (u, v, w) =>
          (s + u.getD a 0 * v.getD b 0 * w.getD c 0) % 7) 0
        acc == st4TargetMod7 a b c

theorem st4_r20_f7_len : st4F7Terms.length = 20 := by
  rfl

theorem st4_r20_f7_brent_verified : checkSt4F7List st4F7Terms = true := by
  decide

theorem st4_r20_f7_bf16_centered_exact :
    st4F7Terms.all (fun (u, v, w) =>
      (u ++ v ++ w).all (fun r => (r < 7) && (roundToBF16Int (centerFp r 7) == centerFp r 7))) = true := by
  decide

theorem neg_ctrl_st4_f7_drop_term0_fails :
    checkSt4F7List st4F7Terms.tail = false := by
  decide

theorem neg_ctrl_st4_f7_not_exact_z :
    let csum := st4F7Terms.foldl (fun s (u, v, w) =>
      s + centerFp (u.getD 1 0) 7 * centerFp (v.getD 1 0) 7 * centerFp (w.getD 1 0) 7) (0 : Int)
    csum ≠ 1 := by
  decide

end OmegaRnsHmmaBridge

#print axioms OmegaRnsHmmaBridge.bf16_exact_256
#print axioms OmegaRnsHmmaBridge.fp32_exact_2pow24
#print axioms OmegaRnsHmmaBridge.centered_fp_exact_bf16
#print axioms OmegaRnsHmmaBridge.hmma_partial_fp32_exact
#print axioms OmegaRnsHmmaBridge.hmma_k1024_all_banks_exact
#print axioms OmegaRnsHmmaBridge.crt_signed_unique_list
#print axioms OmegaRnsHmmaBridge.om_rns_hmma_bridge_exact
#print axioms OmegaRnsHmmaBridge.ss2_r5_fp32_8p_certified
#print axioms OmegaRnsHmmaBridge.st4_r20_f7_brent_verified
#print axioms OmegaRnsHmmaBridge.neg_ctrl_bf16_257_loses_lsb
#print axioms OmegaRnsHmmaBridge.neg_ctrl_hmma_k1166_loses_exactness
#print axioms OmegaRnsHmmaBridge.neg_ctrl_small_9p_fails_st5
#print axioms OmegaRnsHmmaBridge.neg_ctrl_dropped_prime_crt_aliasing
#print axioms OmegaRnsHmmaBridge.neg_ctrl_st4_f7_drop_term0_fails
