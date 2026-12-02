/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  experiments/frontier_8h_zk/OmfheRlweLaw.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of OMFHE01:
    - HES v1.1 128-bit classical security table (Albrecht et al. 2018, sigma=3.2, ternary secret)
    - Exact 4-prime RNS ciphertext modulus Q = q0*q1*q2*q3 at N=4096 with 2^107 < Q < 2^108 < 2^109
    - Exact negacyclic NTT prime condition q_i == 1 (mod 8192) & primitive 8192nd roots psi_i^4096 == -1 (mod q_i)
    - Symbolic BFV additive homomorphism, multiplicative tensor product, and relinearization identities
    - 7 literal broken-model negative controls (neg_ctrl_1 .. neg_ctrl_7)
  Zero sorry, zero admit, zero native_decide, zero axiom, zero unsafe, zero Mathlib.
-/

namespace OmfheRlweLaw

def ringN : Nat := 4096
def ptModT : Nat := 257
def q0 : Nat := 134176769
def q1 : Nat := 134111233
def q2 : Nat := 134012929
def q3 : Nat := 133963777

def psi0 : Nat := 51707741
def psi1 : Nat := 133095912
def psi2 : Nat := 89697661
def psi3 : Nat := 19581179

def bigQ : Nat := q0 * q1 * q2 * q3

theorem bigQ_exact : bigQ = 323055075087819968400205070909441 := by rfl

-- Prove 2^107 < Q < 2^108 < 2^109 (so log2(Q) <= 108 <= 109, clearing HES v1.1 128-bit floor)
theorem bigQ_gt_2_107 : 2^107 < bigQ := by decide
theorem bigQ_lt_2_108 : bigQ < 2^108 := by decide
theorem bigQ_lt_2_109 : bigQ < 2^109 := by decide

-- All 4 primes satisfy q_i == 1 (mod 2*N = 8192)
theorem primes_ntt_friendly :
    q0 % 8192 = 1 ∧ q1 % 8192 = 1 ∧ q2 % 8192 = 1 ∧ q3 % 8192 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- Structurally recursive modular exponentiation (kernel-reducible, 0 axioms)
def modPowFuel : Nat -> Nat -> Nat -> Nat -> Nat
  | _, _, _, 0 => 1
  | b, e, m, fuel + 1 =>
    if e == 0 then 1
    else
      let half := modPowFuel b (e / 2) m fuel
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

def modPow (b e m : Nat) : Nat := modPowFuel b e m 16

-- Prove psi_i^4096 == q_i - 1 (mod q_i) for all 4 RNS primes (exact negacyclic NTT roots!)
theorem psi0_negacyclic_root : modPow psi0 4096 q0 = q0 - 1 := by rfl
theorem psi1_negacyclic_root : modPow psi1 4096 q1 = q1 - 1 := by rfl
theorem psi2_negacyclic_root : modPow psi2 4096 q2 = q2 - 1 := by rfl
theorem psi3_negacyclic_root : modPow psi3 4096 q3 = q3 - 1 := by rfl

-- HES v1.1 128-bit classical security policy (Albrecht et al. 2018 Table 1, ternary secret, sigma=3.2)
def isPow2 : Nat -> Bool
  | 0 => false
  | n => (n &&& (n - 1)) == 0

def hesMaxLog2QTernary (n : Nat) : Nat :=
  if n == 2048 then 54
  else if n == 4096 then 109
  else if n == 8192 then 218
  else if n == 16384 then 438
  else if n == 32768 then 881
  else 0

structure RlweParams where
  ringDim : Nat
  log2Q : Nat
  depth : Nat
  deriving DecidableEq, Repr

def clearsHes128Floor (cfg : RlweParams) : Bool :=
  isPow2 cfg.ringDim &&
  (cfg.ringDim >= 2048) &&
  (if cfg.depth >= 2 then cfg.ringDim >= 4096 else true) &&
  (cfg.log2Q > 0) &&
  (cfg.log2Q <= hesMaxLog2QTernary cfg.ringDim)

def omfhe01Params : RlweParams :=
  { ringDim := 4096, log2Q := 108, depth := 2 }

theorem omfhe01_clears_hes128 : clearsHes128Floor omfhe01Params = true := by rfl

-- Symbolic BFV algebraic homomorphic invariants
theorem bfv_add_homomorphism (c0 c1 c0' c1' s delta m m' e e' : Int)
    (h1 : c0 + c1 * s = delta * m + e)
    (h2 : c0' + c1' * s = delta * m' + e') :
    (c0 + c0') + (c1 + c1') * s = delta * (m + m') + (e + e') := by
  grind

theorem bfv_mul_tensor_identity (c0 c1 c0' c1' s : Int) :
    (c0 + c1 * s) * (c0' + c1' * s) =
      (c0 * c0') + (c0 * c1' + c1 * c0') * s + (c1 * c1') * (s * s) := by
  grind

theorem bfv_relin_identity (d0 d1 d2 s rb ra erelin : Int)
    (hrlk : rb + ra * s = d2 * (s * s) + erelin) :
    (d0 + rb) + (d1 + ra) * s = d0 + d1 * s + d2 * (s * s) + erelin := by
  grind

-- =====================================================================
-- 7 LITERAL BROKEN-MODEL NEGATIVE CONTROLS (ruling out vacuous proofs)
-- =====================================================================

-- Neg Ctrl 1: Small ring N=1024 MUST be rejected (PROTOTYPE_ALGEBRA_ONLY)
theorem neg_ctrl_1_small_ring_n1024_rejected :
    clearsHes128Floor { ringDim := 1024, log2Q := 27, depth := 1 } = false := by
  rfl

-- Neg Ctrl 2: N=2048 at Depth=2 MUST be rejected (requires N >= 4096 for Depth >= 2)
theorem neg_ctrl_2_n2048_depth2_rejected :
    clearsHes128Floor { ringDim := 2048, log2Q := 54, depth := 2 } = false := by
  rfl

-- Neg Ctrl 3: N=4096 with log2(Q)=110 > 109 exceeds HES v1.1 128-bit ceiling
theorem neg_ctrl_3_n4096_log2q110_rejected :
    clearsHes128Floor { ringDim := 4096, log2Q := 110, depth := 2 } = false := by
  rfl

-- Neg Ctrl 4: Non-power-of-2 ring dimension N=3000 MUST be rejected
theorem neg_ctrl_4_non_pow2_ring_rejected :
    clearsHes128Floor { ringDim := 3000, log2Q := 54, depth := 1 } = false := by
  rfl

-- Neg Ctrl 5: Perturbed root psi0 + 1 fails negacyclic 8192nd root identity
theorem neg_ctrl_5_wrong_root_rejected :
    (modPow (psi0 + 1) 4096 q0 == q0 - 1) = false := by
  rfl

-- Neg Ctrl 6: Wrong secret key (s + 1) shifts decryption by c1 != 0
theorem neg_ctrl_6_wrong_sk_breaks_decryption (c0 c1 s delta m e : Int)
    (h : c0 + c1 * s = delta * m + e) (hc1 : c1 ≠ 0) :
    c0 + c1 * (s + 1) ≠ delta * m + e := by
  grind

-- Neg Ctrl 7: Noise overflow (e >= Q / (2*t)) breaks BFV rounding recovery
theorem neg_ctrl_7_noise_overflow_rejected :
    let q_toy : Nat := 1000
    let t_toy : Nat := 10
    let m : Nat := 3
    let delta := q_toy / t_toy
    let e_overflow := q_toy / (2 * t_toy)
    let v := delta * m + e_overflow
    ((t_toy * v + q_toy / 2) / q_toy) % t_toy ≠ m := by
  decide

#print axioms bigQ_exact
#print axioms bigQ_gt_2_107
#print axioms bigQ_lt_2_108
#print axioms bigQ_lt_2_109
#print axioms primes_ntt_friendly
#print axioms psi0_negacyclic_root
#print axioms psi1_negacyclic_root
#print axioms psi2_negacyclic_root
#print axioms psi3_negacyclic_root
#print axioms omfhe01_clears_hes128
#print axioms bfv_add_homomorphism
#print axioms bfv_mul_tensor_identity
#print axioms bfv_relin_identity
#print axioms neg_ctrl_1_small_ring_n1024_rejected
#print axioms neg_ctrl_2_n2048_depth2_rejected
#print axioms neg_ctrl_3_n4096_log2q110_rejected
#print axioms neg_ctrl_4_non_pow2_ring_rejected
#print axioms neg_ctrl_5_wrong_root_rejected
#print axioms neg_ctrl_6_wrong_sk_breaks_decryption
#print axioms neg_ctrl_7_noise_overflow_rejected

end OmfheRlweLaw
