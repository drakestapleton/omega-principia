-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- General Zero-Mathlib Lean 4.36.0 Structural Theorems:
-- Non-Prime-Power Tetradecimal (v = 14 = 2 * 7) Binary-Septenary Splitting & Chinese Remainder Theorem Reconstruction.
-- Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
-- 0 sorry, 0 native_decide, zero custom axioms.

namespace CoveringArrayTetradecimalSplittingW24

def IsCA3 (N k v : Nat) (A : Fin N → Fin k → Nat) : Prop :=
  (∀ r c, A r c < v) ∧
  (∀ c0 c1 c2 : Fin k, c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
    ∀ a0 a1 a2 : Nat, a0 < v → a1 < v → a2 < v →
      ∃ r : Fin N, A r c0 = a0 ∧ A r c1 = a1 ∧ A r c2 = a2)

/-- Chinese Remainder Theorem reconstruction `Z/2Z x Z/7Z -> Z/14Z`: `crt14(b, s) = (7*b + 8*s) % 14`. -/
def crt14 (b s : Nat) : Nat := (7 * b + 8 * s) % 14

theorem crt14_left_inv (x : Nat) (hx : x < 14) : crt14 (x % 2) (x % 7) = x := by
  unfold crt14; omega

theorem crt14_mod2 (b s : Nat) (hb : b < 2) : crt14 b s % 2 = b := by
  unfold crt14; omega

theorem crt14_mod7 (b s : Nat) (hs : s < 7) : crt14 b s % 7 = s := by
  unfold crt14; omega

/-- Universal strength-3 surjective alphabet projection. -/
theorem ca3_surjective_projection {N k v1 v2 : Nat} {A : Fin N → Fin k → Nat}
    (f : Nat → Nat)
    (hf_range : ∀ x, x < v1 → f x < v2)
    (hf_surj : ∀ y, y < v2 → ∃ x, x < v1 ∧ f x = y)
    (hA : IsCA3 N k v1 A) :
    IsCA3 N k v2 (fun r c => f (A r c)) := by
  refine ⟨?_, ?_⟩
  · intro r c
    exact hf_range (A r c) (hA.1 r c)
  · intro c0 c1 c2 h01 h02 h12 b0 b1 b2 hb0 hb1 hb2
    rcases hf_surj b0 hb0 with ⟨a0, ha0, rfl⟩
    rcases hf_surj b1 hb1 with ⟨a1, ha1, rfl⟩
    rcases hf_surj b2 hb2 with ⟨a2, ha2, rfl⟩
    rcases hA.2 c0 c1 c2 h01 h02 h12 a0 a1 a2 ha0 ha1 ha2 with ⟨r, hr0, hr1, hr2⟩
    exact ⟨r, congrArg f hr0, congrArg f hr1, congrArg f hr2⟩

/-- Tetradecimal (`v = 14 = 2 * 7`) Binary Projection (`x % 2`). -/
theorem ca3_tetradecimal_mod2 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 14 A) :
    IsCA3 N k 2 (fun r c => A r c % 2) := by
  apply ca3_surjective_projection (v1 := 14) (fun x => x % 2)
  · intro x _; exact Nat.mod_lt x (by decide)
  · intro y hy; exact ⟨y, Nat.lt_trans hy (by decide), Nat.mod_eq_of_lt hy⟩
  · exact hA

/-- Tetradecimal (`v = 14 = 2 * 7`) Septenary Projection (`x % 7`). -/
theorem ca3_tetradecimal_mod7 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 14 A) :
    IsCA3 N k 7 (fun r c => A r c % 7) := by
  apply ca3_surjective_projection (v1 := 14) (fun x => x % 7)
  · intro x _; exact Nat.mod_lt x (by decide)
  · intro y hy; exact ⟨y, Nat.lt_trans hy (by decide), Nat.mod_eq_of_lt hy⟩
  · exact hA

/-- Tetradecimal (`v = 14 = 2 * 7`) Septenary Quotient Projection (`x / 2`). -/
theorem ca3_tetradecimal_div2 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 14 A) :
    IsCA3 N k 7 (fun r c => A r c / 2) := by
  apply ca3_surjective_projection (v1 := 14) (fun x => x / 2)
  · intro x hx; omega
  · intro y hy; exact ⟨2 * y, by omega, by omega⟩
  · exact hA

/-- Tetradecimal (`v = 14 = 2 * 7`) Binary Quotient Projection (`x / 7`). -/
theorem ca3_tetradecimal_div7 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 14 A) :
    IsCA3 N k 2 (fun r c => A r c / 7) := by
  apply ca3_surjective_projection (v1 := 14) (fun x => x / 7)
  · intro x hx; omega
  · intro y hy; exact ⟨7 * y, by omega, by omega⟩
  · exact hA

/-- CRT Product-Row Synthesis: given `A : CA(N1; 3, k, 2)` and `B : CA(N2; 3, k, 7)`,
    their direct product `N1 * N2` array `(r1, r2) |-> crt14 (A r1 c) (B r2 c)` is a valid `CA(N1 * N2; 3, k, 14)`! -/
theorem ca3_crt14_product {N1 N2 k : Nat}
    {A : Fin N1 → Fin k → Nat} {B : Fin N2 → Fin k → Nat}
    (hN2 : 0 < N2)
    (hA : IsCA3 N1 k 2 A) (hB : IsCA3 N2 k 7 B) :
    IsCA3 (N1 * N2) k 14 (fun r c =>
      crt14 (A ⟨r.val / N2, (Nat.div_lt_iff_lt_mul hN2).2 r.isLt⟩ c)
            (B ⟨r.val % N2, Nat.mod_lt r.val hN2⟩ c)) := by
  refine ⟨?_, ?_⟩
  · intro r c
    unfold crt14; exact Nat.mod_lt _ (by decide)
  · intro c0 c1 c2 h01 h02 h12 a0 a1 a2 ha0 ha1 ha2
    rcases hA.2 c0 c1 c2 h01 h02 h12 (a0 % 2) (a1 % 2) (a2 % 2)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) with ⟨r1, h10, h11, h12'⟩
    rcases hB.2 c0 c1 c2 h01 h02 h12 (a0 % 7) (a1 % 7) (a2 % 7)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) with ⟨r2, h20, h21, h22⟩
    have hlt : r1.val * N2 + r2.val < N1 * N2 := by
      have h1 : (r1.val + 1) * N2 ≤ N1 * N2 := Nat.mul_le_mul_right N2 r1.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hdiv : (r1.val * N2 + r2.val) / N2 = r1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hN2, Nat.div_eq_of_lt r2.isLt, Nat.add_zero]
    have hmod : (r1.val * N2 + r2.val) % N2 = r2.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r2.isLt]
    refine ⟨⟨r1.val * N2 + r2.val, hlt⟩, ?_, ?_, ?_⟩
    · dsimp only
      have hr1 : (⟨(r1.val * N2 + r2.val) / N2, (Nat.div_lt_iff_lt_mul hN2).2 hlt⟩ : Fin N1) = r1 := Fin.ext hdiv
      have hr2 : (⟨(r1.val * N2 + r2.val) % N2, Nat.mod_lt _ hN2⟩ : Fin N2) = r2 := Fin.ext hmod
      rw [hr1, hr2, h10, h20]; exact crt14_left_inv a0 ha0
    · dsimp only
      have hr1 : (⟨(r1.val * N2 + r2.val) / N2, (Nat.div_lt_iff_lt_mul hN2).2 hlt⟩ : Fin N1) = r1 := Fin.ext hdiv
      have hr2 : (⟨(r1.val * N2 + r2.val) % N2, Nat.mod_lt _ hN2⟩ : Fin N2) = r2 := Fin.ext hmod
      rw [hr1, hr2, h11, h21]; exact crt14_left_inv a1 ha1
    · dsimp only
      have hr1 : (⟨(r1.val * N2 + r2.val) / N2, (Nat.div_lt_iff_lt_mul hN2).2 hlt⟩ : Fin N1) = r1 := Fin.ext hdiv
      have hr2 : (⟨(r1.val * N2 + r2.val) % N2, Nat.mod_lt _ hN2⟩ : Fin N2) = r2 := Fin.ext hmod
      rw [hr1, hr2, h12', h22]; exact crt14_left_inv a2 ha2

-- Broken-model negative controls (>= 4 literal neg_ctrl_*)

theorem neg_ctrl_empty_not_ca3_v14 :
    ¬ IsCA3 0 3 14 (fun r _ => Fin.elim0 r) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    0 0 0 (by decide) (by decide) (by decide) with ⟨r, _, _, _⟩
  exact Fin.elim0 r

theorem neg_ctrl_bad_tetradecimal_symbol :
    ¬ IsCA3 1 3 14 (fun _ _ => 14) := by
  intro h
  have hlt := h.1 ⟨0, by decide⟩ ⟨0, by decide⟩
  exact Nat.lt_irrefl 14 hlt

theorem neg_ctrl_const_zero_not_ca3_v14 :
    ¬ IsCA3 3370 3 14 (fun _ _ => 0) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    1 0 0 (by decide) (by decide) (by decide) with ⟨r, hr0, _, _⟩
  exact Nat.noConfusion hr0

theorem neg_ctrl_crt14_not_id_at_14 : crt14 (14 % 2) (14 % 7) ≠ 14 := by
  decide

#print axioms crt14_left_inv
#print axioms ca3_tetradecimal_mod2
#print axioms ca3_tetradecimal_mod7
#print axioms ca3_tetradecimal_div2
#print axioms ca3_tetradecimal_div7
#print axioms ca3_crt14_product
#print axioms neg_ctrl_empty_not_ca3_v14
#print axioms neg_ctrl_bad_tetradecimal_symbol
#print axioms neg_ctrl_const_zero_not_ca3_v14
#print axioms neg_ctrl_crt14_not_id_at_14

end CoveringArrayTetradecimalSplittingW24
