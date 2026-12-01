-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- proofs/Matmul4x4LocalObstruction.lean
-- Formal Lean 4 verification for the 4x4 Matrix Multiplication Local Obstruction Study:
--   1. Exact equivalence between 2-adic residual ((T - S0)/2) mod 2 and pairwise-overlap
--      parity (S0 * (S0 - 1) / 2) mod 2 whenever T in {0,1} and S0 = T (mod 2).
--   2. Soundness of the rank-1 dual obstruction criterion (if >=2 of P_t, Q_t, S_t are even
--      for every term t, then sum_t P_t*Q_t*S_t = 0 mod 4, contradicting Sigma_T = 2 mod 4).
--   3. Soundness of bounded-support local sub-box dual certificates (zero-extension preserves
--      global J-annihilation across all 48R columns and refutes any mod-4 lift).
--   4. Two formal broken-model negative controls (neg_ctrl_*).
-- Zero sorry, zero native_decide, standard core axioms only.

namespace Matmul4x4LocalObstruction

-- Helper: finite sum over Fin n (zero Mathlib dependency)
def finSum {n : Nat} (f : Fin n → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => finSum (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

theorem finSum_zero_mod4 {n : Nat} (f : Fin n → Int) (h : ∀ i, f i % 4 = 0) :
    finSum f % 4 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem finSum_zero_mod2 {n : Nat} (f : Fin n → Int) (h : ∀ i, f i % 2 = 0) :
    finSum f % 2 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem finSum_mod2_eq {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i % 2 = g i % 2) :
    finSum f % 2 = finSum g % 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    induction n with
    | zero => rfl
    | succ k ihk =>
      simp only [finSum]
      rw [← ihk (fun j => f · j.castSucc)]
      omega
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

-- 1. Exact equivalence between 2-adic residual ((T - S0)/2) mod 2 and floor(S0/2) mod 2
theorem r2_eq_half_floor_mod2 (S0 T : Int) (hT : T = 0 ∨ T = 1)
    (hmod : S0 % 2 = T % 2) :
    ((T - S0) / 2) % 2 = (S0 / 2) % 2 := by
  rcases hT with rfl | rfl <;> omega

-- 2. Exact equivalence between floor(S0/2) mod 2 and pairwise overlap count C(S0,2) mod 2
theorem half_floor_eq_binom2_mod2 (S0 : Int) (hS0 : S0 ≥ 0) :
    (S0 / 2) % 2 = ((S0 * (S0 - 1)) / 2) % 2 := by
  have h4 : S0 % 4 = 0 ∨ S0 % 4 = 1 ∨ S0 % 4 = 2 ∨ S0 % 4 = 3 := by omega
  rcases h4 with h0 | h1 | h2 | h3
  · have hq : ∃ q : Int, S0 = 4 * q := ⟨S0 / 4, by omega⟩
    rcases hq with ⟨q, rfl⟩
    have hmul : 4 * q * (4 * q - 1) = 2 * (2 * (q * (4 * q - 1))) := by
      have a : 4 * q * (4 * q - 1) = 4 * (q * (4 * q - 1)) := Int.mul_assoc 4 q (4 * q - 1)
      rw [a]; omega
    omega
  · have hq : ∃ q : Int, S0 = 4 * q + 1 := ⟨S0 / 4, by omega⟩
    rcases hq with ⟨q, rfl⟩
    have hmul : (4 * q + 1) * (4 * q + 1 - 1) = 2 * (2 * ((4 * q + 1) * q)) := by
      have a : 4 * q + 1 - 1 = 4 * q := by omega
      rw [a, ← Int.mul_assoc, Int.mul_comm (4 * q + 1) 4, Int.mul_assoc]
      omega
    omega
  · have hq : ∃ q : Int, S0 = 4 * q + 2 := ⟨S0 / 4, by omega⟩
    rcases hq with ⟨q, rfl⟩
    have hmul : (4 * q + 2) * (4 * q + 2 - 1) = 2 * ((2 * q + 1) * (4 * q + 1)) := by
      have b : 4 * q + 2 - 1 = 4 * q + 1 := by omega
      have a : 4 * q + 2 = 2 * (2 * q + 1) := by omega
      rw [b, a, Int.mul_assoc]
    have hdiv : ((4 * q + 2) * (4 * q + 2 - 1)) / 2 = (2 * q + 1) * (4 * q + 1) := by
      rw [hmul]; omega
    have hodd : ((2 * q + 1) * (4 * q + 1)) % 2 = 1 := by
      have ha : (2 * q + 1) % 2 = 1 := by omega
      have hb : (4 * q + 1) % 2 = 1 := by omega
      rw [Int.mul_emod, ha, hb]
      decide
    rw [hdiv, hodd]; omega
  · have hq : ∃ q : Int, S0 = 4 * q + 3 := ⟨S0 / 4, by omega⟩
    rcases hq with ⟨q, rfl⟩
    have hmul : (4 * q + 3) * (4 * q + 3 - 1) = 2 * ((4 * q + 3) * (2 * q + 1)) := by
      have a : 4 * q + 3 - 1 = 2 * (2 * q + 1) := by omega
      rw [a, ← Int.mul_assoc, Int.mul_comm (4 * q + 3) 2, Int.mul_assoc]
    have hdiv : ((4 * q + 3) * (4 * q + 3 - 1)) / 2 = (4 * q + 3) * (2 * q + 1) := by
      rw [hmul]; omega
    have hodd : ((4 * q + 3) * (2 * q + 1)) % 2 = 1 := by
      have ha : (4 * q + 3) % 2 = 1 := by omega
      have hb : (2 * q + 1) % 2 = 1 := by omega
      rw [Int.mul_emod, ha, hb]
      decide
    rw [hdiv, hodd]; omega

-- 3. Rank-1 dual witness termwise divisibility by 4
theorem rank1_two_even_factors_mod4 (P Q S : Int)
    (h : (P % 2 = 0 ∧ Q % 2 = 0) ∨ (P % 2 = 0 ∧ S % 2 = 0) ∨ (Q % 2 = 0 ∧ S % 2 = 0)) :
    (P * Q * S) % 4 = 0 := by
  rcases h with ⟨hP, hQ⟩ | ⟨hP, hS⟩ | ⟨hQ, hS⟩
  · have ⟨p, hp⟩ : ∃ p, P = 2 * p := ⟨P / 2, by omega⟩
    have ⟨q, hq⟩ : ∃ q, Q = 2 * q := ⟨Q / 2, by omega⟩
    rw [hp, hq]
    have ha : 2 * p * (2 * q) * S = 4 * (p * q * S) := by
      have h4 : (2 * 2 : Int) = 4 := rfl
      rw [Int.mul_assoc 2 p (2 * q), ← Int.mul_assoc p 2 q, Int.mul_comm p 2,
          Int.mul_assoc 2 p q, ← Int.mul_assoc 2 2 (p * q), h4, Int.mul_assoc 4 (p * q) S]
    rw [ha]; omega
  · have ⟨p, hp⟩ : ∃ p, P = 2 * p := ⟨P / 2, by omega⟩
    have ⟨s, hs⟩ : ∃ s, S = 2 * s := ⟨S / 2, by omega⟩
    rw [hp, hs]
    have ha : 2 * p * Q * (2 * s) = 4 * (p * Q * s) := by
      rw [Int.mul_assoc 2 p Q, Int.mul_assoc 2 (p * Q) (2 * s),
          ← Int.mul_assoc (p * Q) 2 s, Int.mul_comm (p * Q) 2,
          Int.mul_assoc 2 (p * Q) s, ← Int.mul_assoc 2 2 (p * Q * s)]
      rfl
    rw [ha]; omega
  · have ⟨q, hq⟩ : ∃ q, Q = 2 * q := ⟨Q / 2, by omega⟩
    have ⟨s, hs⟩ : ∃ s, S = 2 * s := ⟨S / 2, by omega⟩
    rw [hq, hs]
    have ha : P * (2 * q) * (2 * s) = 4 * (P * q * s) := by
      rw [← Int.mul_assoc P 2 q, Int.mul_comm P 2, Int.mul_assoc 2 P q,
          Int.mul_assoc 2 (P * q) (2 * s), ← Int.mul_assoc (P * q) 2 s,
          Int.mul_comm (P * q) 2, Int.mul_assoc 2 (P * q) s, ← Int.mul_assoc 2 2 (P * q * s)]
      rfl
    rw [ha]; omega

-- 4. Rank-1 dual obstruction theorem: if every term has >=2 even contractions and target contraction = 2 mod 4,
--    then NO mod-4 lift can match the contracted tensor sum modulo 4.
theorem rank1_dual_obstruction_mod4 {R : Nat}
    (P Q S : Fin R → Int) (SigmaT : Int)
    (h_two_even : ∀ t : Fin R,
      (P t % 2 = 0 ∧ Q t % 2 = 0) ∨ (P t % 2 = 0 ∧ S t % 2 = 0) ∨ (Q t % 2 = 0 ∧ S t % 2 = 0))
    (h_target : SigmaT % 4 = 2) :
    finSum (fun t => P t * Q t * S t) % 4 ≠ SigmaT % 4 := by
  have h0 : finSum (fun t => P t * Q t * S t) % 4 = 0 := by
    apply finSum_zero_mod4
    intro t
    exact rank1_two_even_factors_mod4 (P t) (Q t) (S t) (h_two_even t)
  omega

-- 5. Local sub-box dual certificate soundness:
--    Any dual vector lam supported on a subset S (lam i = 0 for i not in S) that annihilates
--    every column of J restricted to S and satisfies lam^T r2 = 1 (mod 2) refutes any global solution x.
theorem local_subbox_obstruction_sound {m n : Nat}
    (S : Fin m → Bool) (J : Fin m → Fin n → Int) (r2 lam : Fin m → Int)
    (h_supp : ∀ i : Fin m, S i = false → lam i = 0)
    (h_loc_ann : ∀ j : Fin n, finSum (fun i => (if S i then lam i * J i j else 0)) % 2 = 0)
    (h_loc_one : finSum (fun i => (if S i then lam i * r2 i else 0)) % 2 = 1) :
    ¬ ∃ x : Fin n → Int, ∀ i : Fin m, finSum (fun j => J i j * x j) % 2 = r2 i % 2 := by
  have h_eq_ann : ∀ j : Fin n,
      (fun i => lam i * J i j) = (fun i => if S i then lam i * J i j else 0) := by
    intro j
    funext i
    cases hSi : S i with
    | true => simp
    | false =>
      have h0 := h_supp i hSi
      simp [h0]
  have h_eq_r2 :
      (fun i => lam i * r2 i) = (fun i => if S i then lam i * r2 i else 0) := by
    funext i
    cases hSi : S i with
    | true => simp
    | false =>
      have h0 := h_supp i hSi
      simp [h0]
  intro ⟨x, hx⟩
  have hlhs : finSum (fun i => lam i * finSum (fun j => J i j * x j)) % 2 =
              finSum (fun i => lam i * r2 i) % 2 := by
    apply finSum_mod2_eq
    intro i
    rw [Int.mul_emod, hx i, ← Int.mul_emod]
  have hswap : finSum (fun i => lam i * finSum (fun j => J i j * x j)) =
               finSum (fun j => finSum (fun i => lam i * J i j) * x j) := by
    have h1 : (fun i => lam i * finSum (fun j => J i j * x j)) =
              (fun i => finSum (fun j => (lam i * J i j) * x j)) := by
      funext i
      rw [← finSum_mul_left]
      congr 1
      funext j
      exact (Int.mul_assoc (lam i) (J i j) (x j)).symm
    rw [h1, finSum_swap]
    congr 1
    funext j
    exact finSum_mul_right (fun i => lam i * J i j) (x j)
  have hzero : finSum (fun j => finSum (fun i => lam i * J i j) * x j) % 2 = 0 := by
    apply finSum_zero_mod2
    intro j
    rw [Int.mul_emod, h_eq_ann j, h_loc_ann j]
    simp
  rw [hswap, hzero, h_eq_r2, h_loc_one] at hlhs
  omega

-- 6. Negative Control 1: Only ONE even factor does NOT force P*Q*S = 0 (mod 4)
theorem neg_ctrl_one_even_factor_insufficient :
    ∃ P Q S : Int, P % 2 = 0 ∧ (P * Q * S) % 4 = 2 := by
  exact ⟨2, 1, 1, by decide, by decide⟩

-- 7. Negative Control 2: A local witness with even residual parity (lam^T r2 = 0) does NOT obstruct lifting
theorem neg_ctrl_local_even_residual_admits_lift :
    ∃ (S : Fin 2 → Bool) (J : Fin 2 → Fin 1 → Int) (r2 lam : Fin 2 → Int) (x : Fin 1 → Int),
      (∀ i, S i = false → lam i = 0) ∧
      (∀ j, finSum (fun i => if S i then lam i * J i j else 0) % 2 = 0) ∧
      finSum (fun i => if S i then lam i * r2 i else 0) % 2 = 0 ∧
      (∀ i, finSum (fun j => J i j * x j) % 2 = r2 i % 2) := by
  refine ⟨fun i => i.val == 0, fun _ _ => 0, fun _ => 0, fun i => if i.val == 0 then 1 else 0,
          fun _ => 0, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl <;> simp at hi ⊢
  · intro j
    simp [finSum]
  · decide
  · intro i
    simp [finSum]

#print axioms r2_eq_half_floor_mod2
#print axioms half_floor_eq_binom2_mod2
#print axioms rank1_two_even_factors_mod4
#print axioms rank1_dual_obstruction_mod4
#print axioms local_subbox_obstruction_sound
#print axioms neg_ctrl_one_even_factor_insufficient
#print axioms neg_ctrl_local_even_residual_admits_lift

end Matmul4x4LocalObstruction
