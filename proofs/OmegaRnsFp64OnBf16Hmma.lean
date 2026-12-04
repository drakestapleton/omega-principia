/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
Standalone Lean 4 formalization of Wave-5A:
  0-ULP Bit-Exact IEEE-754 binary64 (FP64, 53-bit mantissa) Matrix Multiplication
  on BF16 (1/8/7) HMMA.16816.F32.BF16 Tensor Cores via 16-Prime & 17-Prime
  Eisenstein-Splitting RNS Banks (M16 > 2^116.3, M17 > 2^122.5, all p <= 241).
Constraints: zero sorry, zero native_decide, standard core axioms only.
-/

namespace OmegaRnsFp64OnBf16Hmma

/-! ### 1. Exact IEEE BF16 (8-bit), FP32 (24-bit), and FP64 (53-bit) Integer Grids -/

def msbNatFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n ≤ 1 then 0 else 1 + msbNatFuel fuel (n / 2)

def msbNat64 (n : Nat) : Nat := msbNatFuel 64 n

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
    let h := msbNat64 n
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

theorem roundToSigNat_exact_of_lt_pow {sig n : Nat} (hs : sig ≥ 1) (hs64 : sig ≤ 64)
    (hn : n < 2 ^ sig) : roundToSigNat sig n = n := by
  unfold roundToSigNat
  by_cases hz : n = 0
  · subst hz; rfl
  · have hne : (n == 0) = false := by
      cases n <;> simp_all
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlt : msbNat64 n < sig := msbNatFuel_lt_of_lt_pow hs hs64 hn
    simp [hlt]

theorem bf16_exact_256 : ∀ n : Nat, n ≤ 256 → roundToBF16Nat n = n := by
  intro n hle
  by_cases heq : n = 256
  · subst heq; decide
  · exact roundToSigNat_exact_of_lt_pow (by omega) (by omega) (by omega : n < 2 ^ 8)

theorem fp32_exact_2pow24 : ∀ n : Nat, n ≤ 16777216 → roundToFP32Nat n = n := by
  intro n hle
  by_cases heq : n = 16777216
  · subst heq; decide
  · exact roundToSigNat_exact_of_lt_pow (by omega) (by omega) (by omega : n < 2 ^ 24)

theorem fp64_exact_2pow53 : ∀ n : Nat, n ≤ 9007199254740992 → roundToFP64Nat n = n := by
  intro n hle
  by_cases heq : n = 9007199254740992
  · subst heq; decide
  · exact roundToSigNat_exact_of_lt_pow (by omega) (by omega) (by omega : n < 2 ^ 53)

theorem bf16_int_exact_256 (x : Int) (hlo : -256 ≤ x) (hhi : x ≤ 256) :
    roundToBF16Int x = x := by
  unfold roundToBF16Int
  have hex := bf16_exact_256 x.natAbs (by omega)
  rw [hex]
  split <;> omega

theorem fp32_int_exact_2pow24 (x : Int) (habs : x.natAbs ≤ 16777216) :
    roundToFP32Int x = x := by
  unfold roundToFP32Int
  have hex := fp32_exact_2pow24 x.natAbs habs
  rw [hex]
  split <;> omega

theorem fp64_int_exact_2pow53 (x : Int) (habs : x.natAbs ≤ 9007199254740992) :
    roundToFP64Int x = x := by
  unfold roundToFP64Int
  have hex := fp64_exact_2pow53 x.natAbs habs
  rw [hex]
  split <;> omega

theorem centered_fp_exact_bf16 {r p : Nat} (hodd : p % 2 = 1) (hp : p ≤ 241) (hr : r < p) :
    -120 ≤ centerFp r p ∧ centerFp r p ≤ 120 ∧ roundToBF16Int (centerFp r p) = centerFp r p := by
  have hb : -120 ≤ centerFp r p ∧ centerFp r p ≤ 120 := by
    unfold centerFp
    split <;> omega
  exact ⟨hb.1, hb.2, bf16_int_exact_256 _ (by omega) (by omega)⟩

theorem neg_ctrl_bf16_257_loses_lsb :
    roundToBF16Nat 257 = 256 ∧ roundToBF16Nat 257 ≠ 257 := by
  decide

theorem neg_ctrl_fp32_2pow24_plus1_loses_lsb :
    roundToFP32Nat 16777217 = 16777216 ∧ roundToFP32Nat 16777217 ≠ 16777217 := by
  decide

theorem neg_ctrl_fp64_2pow53_plus1_loses_lsb :
    roundToFP64Nat 9007199254740993 = 9007199254740992 ∧
    roundToFP64Nat 9007199254740993 ≠ 9007199254740993 := by
  decide

/-! ### 2. HMMA.16816.F32.BF16 Exact Partial-Sum Accumulation up to K <= 1165 -/

def dotPartial (u v : Nat → Int) : Nat → Int
  | 0 => 0
  | t + 1 => dotPartial u v t + u t * v t

theorem dotPartial_bound (u v : Nat → Int) (h K : Nat)
    (hb : ∀ k < K, (u k).natAbs ≤ h ∧ (v k).natAbs ≤ h) :
    ∀ t ≤ K, (dotPartial u v t).natAbs ≤ t * (h * h) := by
  intro t ht
  induction t with
  | zero => simp [dotPartial]
  | succ t' ih =>
      have hprev := ih (by omega)
      have hkt := hb t' (by omega)
      have hmul : (u t' * v t').natAbs ≤ h * h := by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul hkt.1 hkt.2
      change (dotPartial u v t' + u t' * v t').natAbs ≤ (t' + 1) * (h * h)
      have hadd := Int.natAbs_add_le (dotPartial u v t') (u t' * v t')
      have hsucc : (t' + 1) * (h * h) = t' * (h * h) + h * h := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

theorem hmma_partial_fp32_exact (u v : Nat → Int) (K : Nat) (hK : K ≤ 1165)
    (hb : ∀ k < K, (u k).natAbs ≤ 120 ∧ (v k).natAbs ≤ 120) :
    ∀ t ≤ K, roundToFP32Int (dotPartial u v t) = dotPartial u v t := by
  intro t ht
  have h1 := dotPartial_bound u v 120 K hb t ht
  have h2 : t * (120 * 120) ≤ K * (120 * 120) := Nat.mul_le_mul_right (120 * 120) ht
  exact fp32_int_exact_2pow24 (dotPartial u v t) (by omega)

theorem neg_ctrl_hmma_k1166_loses_exactness :
    1165 * 14400 + 119 * 119 = 16790161 ∧
    16790161 > 16777216 ∧
    roundToFP32Nat 16790161 = 16790160 ∧
    roundToFP32Nat 16790161 ≠ 16790161 := by
  decide

/-! ### 3. 16-Prime & 17-Prime Eisenstein Banks for 0-ULP FP64 on BF16 HMMA -/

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

def checkPairwiseCoprime : List Nat → Bool
  | [] => true
  | a :: as => as.all (fun b => Nat.gcd a b == 1) && checkPairwiseCoprime as

theorem fp64_16p_and_17p_products_exact :
    prodList fp64_16p = 105943441616899929669709957925369947 ∧
    prodList fp64_17p = 7733871238033694865888826928552006131 := by
  decide

theorem fp64_16p_exceeds_2pow116_and_fits_u128 :
    2 ^ 116 < prodList fp64_16p ∧ prodList fp64_16p < 2 ^ 128 := by
  decide

theorem fp64_17p_exceeds_2pow122_and_fits_u128 :
    2 ^ 122 < prodList fp64_17p ∧ prodList fp64_17p < 2 ^ 128 := by
  decide

theorem fp64_17p_eisenstein_roots_valid :
    fp64_17p_omegas.all (fun (p, w) =>
      (p % 3 == 1) && (p % 2 == 1) && (p ≤ 241) &&
      (1 < w) && (w < p) && ((w * w + w + 1) % p == 0) &&
      (Nat.gcd p 147 == 1)) = true := by
  decide

theorem fp64_17p_pairwise_coprime_bool :
    checkPairwiseCoprime fp64_17p = true := by
  decide

theorem fp64_16p_fits_st5_uncancelled_k128 :
    2 * (5 * 128 * (2 ^ 53) * (2 ^ 53)) < prodList fp64_16p := by
  decide

theorem fp64_17p_fits_st5_uncancelled_k1165 :
    2 * (5 * 1165 * (2 ^ 53) * (2 ^ 53)) < prodList fp64_17p := by
  decide

theorem neg_ctrl_15p_fails_k64_uncancelled :
    let m15 := prodList fp64_15p
    let x : Int := 1
    let y : Int := 1 - (m15 : Int)
    (2 * (2 * 64 * (2 ^ 52) * (2 ^ 52)) ≥ m15) ∧
    (fp64_15p.all (fun p => x % (p : Int) == y % (p : Int)) = true) ∧
    (2 * y.natAbs < prodList fp64_16p) ∧
    x ≠ y := by
  decide

theorem neg_ctrl_16p_uncancelled_k1024_exceeds_m16 :
    2 * (5 * 1024 * (2 ^ 53) * (2 ^ 53)) ≥ prodList fp64_16p := by
  decide

/-! ### 4. Generalized Signed CRT Uniqueness & End-to-End FP64-on-BF16 Bridge Theorem -/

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
    exact Int.ofNat_dvd_left.mp (int_mod_eq_diff_dvd (hres p hp))
  have hM : prodList ps ∣ (x - y).natAbs := dvd_prodList_of_forall_dvd hpc hdvd
  have hzero : (x - y).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hM (by omega)
  omega

theorem om_rns_fp64_on_bf16_hmma_exact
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
    reconstructed = exactC ∧
    (exactC.natAbs ≤ 9007199254740992 → roundToFP64Int reconstructed = exactC) := by
  have heq : reconstructed = exactC := by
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
      hmma_partial_fp32_exact _ _ K hK hdot_bound K (Nat.le_refl K)
    have hc := hReconCong p hp
    rw [hfp32] at hc
    rw [hc, hwExact p hp]
  refine ⟨heq, ?_⟩
  intro h53
  rw [heq]
  exact fp64_int_exact_2pow53 exactC h53

/-! ### 5. Concrete Machine-Checked 17-Prime Witness (ss_2 = 5 across all FP64_17P primes) -/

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

def checkSS2InPrime (p om : Nat) : Bool :=
  let invsOk := ss2Raw.all fun (du, dv, dw, _, _, _) =>
    ((du * modInvSmall du p) % p == 1) &&
    ((dv * modInvSmall dv p) % p == 1) &&
    ((dw * modInvSmall dw p) % p == 1)
  let proj := ss2Raw.map fun (du, dv, dw, us, vs, ws) =>
    let iu := modInvSmall du p
    let iv := modInvSmall dv p
    let iw := modInvSmall dw p
    (us.map (fun (r, im) => (fpEisen r im om p * iu) % p),
     vs.map (fun (r, im) => (fpEisen r im om p * iv) % p),
     ws.map (fun (r, im) => (fpEisen r im om p * iw) % p))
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

theorem ss2_r5_fp64_17p_certified :
    fp64_17p_omegas.all (fun (p, om) => checkSS2InPrime p om) = true := by
  decide

theorem neg_ctrl_ss2_fp64_drop_term0_fails :
    let proj := ss2Raw.tail.map fun (du, dv, dw, us, vs, ws) =>
      let iu := modInvSmall du 241
      let iv := modInvSmall dv 241
      let iw := modInvSmall dw 241
      (us.map (fun (r, im) => (fpEisen r im 15 241 * iu) % 241),
       vs.map (fun (r, im) => (fpEisen r im 15 241 * iv) % 241),
       ws.map (fun (r, im) => (fpEisen r im 15 241 * iw) % 241))
    ([0, 1, 2].all fun a =>
      [0, 1, 2].all fun b =>
        [0, 1, 2, 3].all fun c =>
          let acc := proj.foldl (fun s (up, vp, wp) =>
            (s + up.getD a 0 * vp.getD b 0 * wp.getD c 0) % 241) 0
          acc == ss2Target a b c % 241) = false := by
  decide

end OmegaRnsFp64OnBf16Hmma

#print axioms OmegaRnsFp64OnBf16Hmma.bf16_exact_256
#print axioms OmegaRnsFp64OnBf16Hmma.fp32_exact_2pow24
#print axioms OmegaRnsFp64OnBf16Hmma.fp64_exact_2pow53
#print axioms OmegaRnsFp64OnBf16Hmma.centered_fp_exact_bf16
#print axioms OmegaRnsFp64OnBf16Hmma.hmma_partial_fp32_exact
#print axioms OmegaRnsFp64OnBf16Hmma.fp64_16p_and_17p_products_exact
#print axioms OmegaRnsFp64OnBf16Hmma.fp64_16p_fits_st5_uncancelled_k128
#print axioms OmegaRnsFp64OnBf16Hmma.fp64_17p_fits_st5_uncancelled_k1165
#print axioms OmegaRnsFp64OnBf16Hmma.crt_signed_unique_list
#print axioms OmegaRnsFp64OnBf16Hmma.om_rns_fp64_on_bf16_hmma_exact
#print axioms OmegaRnsFp64OnBf16Hmma.ss2_r5_fp64_17p_certified
#print axioms OmegaRnsFp64OnBf16Hmma.neg_ctrl_bf16_257_loses_lsb
#print axioms OmegaRnsFp64OnBf16Hmma.neg_ctrl_fp32_2pow24_plus1_loses_lsb
#print axioms OmegaRnsFp64OnBf16Hmma.neg_ctrl_fp64_2pow53_plus1_loses_lsb
#print axioms OmegaRnsFp64OnBf16Hmma.neg_ctrl_hmma_k1166_loses_exactness
#print axioms OmegaRnsFp64OnBf16Hmma.neg_ctrl_15p_fails_k64_uncancelled
#print axioms OmegaRnsFp64OnBf16Hmma.neg_ctrl_16p_uncancelled_k1024_exceeds_m16
#print axioms OmegaRnsFp64OnBf16Hmma.neg_ctrl_ss2_fp64_drop_term0_fails
