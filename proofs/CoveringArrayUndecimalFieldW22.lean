-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- General Zero-Mathlib Lean 4.36.0 Structural Theorems:
-- Universal Prime-Field AGL(1, 11) Column-Wise Affine-Group Symmetry Preservation for Undecimal (v = 11) Strength-3 Covering Arrays.
-- Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
-- 0 sorry, 0 native_decide, zero custom axioms.

namespace CoveringArrayUndecimalFieldW22

def IsCA3 (N k v : Nat) (A : Fin N → Fin k → Nat) : Prop :=
  (∀ r c, A r c < v) ∧
  (∀ c0 c1 c2 : Fin k, c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
    ∀ a0 a1 a2 : Nat, a0 < v → a1 < v → a2 < v →
      ∃ r : Fin N, A r c0 = a0 ∧ A r c1 = a1 ∧ A r c2 = a2)

/-- Universal strength-3 column-wise symbol-bijection invariance. -/
theorem ca3_columnwise_bijection {N k v : Nat} {A : Fin N → Fin k → Nat}
    (f g : Fin k → Nat → Nat)
    (hf : ∀ c x, x < v → f c x < v)
    (hg : ∀ c y, y < v → g c y < v)
    (hfg : ∀ c y, y < v → f c (g c y) = y)
    (hA : IsCA3 N k v A) :
    IsCA3 N k v (fun r c => f c (A r c)) := by
  refine ⟨?_, ?_⟩
  · intro r c
    exact hf c (A r c) (hA.1 r c)
  · intro c0 c1 c2 h01 h02 h12 b0 b1 b2 hb0 hb1 hb2
    rcases hA.2 c0 c1 c2 h01 h02 h12
      (g c0 b0) (g c1 b1) (g c2 b2)
      (hg c0 b0 hb0) (hg c1 b1 hb1) (hg c2 b2 hb2) with ⟨r, hr0, hr1, hr2⟩
    refine ⟨r, ?_, ?_, ?_⟩
    · dsimp only; rw [hr0]; exact hfg c0 b0 hb0
    · dsimp only; rw [hr1]; exact hfg c1 b1 hb1
    · dsimp only; rw [hr2]; exact hfg c2 b2 hb2

/-- Multiplicative inverse modulo 11 in `GF(11)*`. -/
def invMod11 (a : Nat) : Nat :=
  match a % 11 with
  | 1 => 1
  | 2 => 6
  | 3 => 4
  | 4 => 3
  | 5 => 9
  | 6 => 2
  | 7 => 8
  | 8 => 7
  | 9 => 5
  | 10 => 10
  | _ => 0

theorem mul_invMod11_eq (a : Nat) (ha : a % 11 ≠ 0) : (a * invMod11 a) % 11 = 1 := by
  have hlt : a % 11 < 11 := Nat.mod_lt a (by decide)
  rw [Nat.mul_mod]
  match hm : a % 11 with
  | 0 => exact False.elim (ha hm)
  | 1 => simp [invMod11, hm]
  | 2 => simp [invMod11, hm]
  | 3 => simp [invMod11, hm]
  | 4 => simp [invMod11, hm]
  | 5 => simp [invMod11, hm]
  | 6 => simp [invMod11, hm]
  | 7 => simp [invMod11, hm]
  | 8 => simp [invMod11, hm]
  | 9 => simp [invMod11, hm]
  | 10 => simp [invMod11, hm]
  | n + 11 => omega

/-- Universal Undecimal (`v = 11`) `AGL(1, 11)` Affine-Group Symmetry Theorem:
    applying `x |-> (a c * x + b c) % 11` with `a c % 11 != 0` independently on every column
    preserves `IsCA3 N k 11` (generating `110^k` exact symmetries). -/
theorem ca3_undecimal_affine {N k : Nat} {A : Fin N → Fin k → Nat}
    (a b : Fin k → Nat) (ha : ∀ c, a c % 11 ≠ 0)
    (hA : IsCA3 N k 11 A) :
    IsCA3 N k 11 (fun r c => (a c * A r c + b c) % 11) := by
  apply ca3_columnwise_bijection
    (fun c x => (a c * x + b c) % 11)
    (fun c y => (invMod11 (a c) * ((y + (11 - b c % 11)) % 11)) % 11)
  · intro c x _
    exact Nat.mod_lt _ (by decide)
  · intro c y _
    exact Nat.mod_lt _ (by decide)
  · intro c y hy
    have hinv : (a c * invMod11 (a c)) % 11 = 1 := mul_invMod11_eq (a c) (ha c)
    have hmul : (a c * ((invMod11 (a c) * ((y + (11 - b c % 11)) % 11)) % 11)) % 11 =
                (y + (11 - b c % 11)) % 11 := by
      rw [Nat.mul_mod (a c), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
      rw [Nat.mul_mod (a c * invMod11 (a c)), hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_mod]
    rw [Nat.add_mod, hmul, ← Nat.add_mod]
    omega
  · exact hA

/-- Undecimal-to-Decimal (`11 -> 10`) clamping projection preserves strength-3 covering arrays. -/
def clamp10 (x : Nat) : Nat := if x < 10 then x else 0

theorem ca3_undecimal_to_decimal {N k : Nat} {A : Fin N → Fin k → Nat}
    (hA : IsCA3 N k 11 A) :
    IsCA3 N k 10 (fun r c => clamp10 (A r c)) := by
  refine ⟨?_, ?_⟩
  · intro r c
    dsimp only; unfold clamp10; split
    · assumption
    · decide
  · intro c0 c1 c2 h01 h02 h12 a0 a1 a2 ha0 ha1 ha2
    rcases hA.2 c0 c1 c2 h01 h02 h12 a0 a1 a2
      (Nat.lt_trans ha0 (by decide))
      (Nat.lt_trans ha1 (by decide))
      (Nat.lt_trans ha2 (by decide)) with ⟨r, hr0, hr1, hr2⟩
    refine ⟨r, ?_, ?_, ?_⟩
    · simp [clamp10, hr0, ha0]
    · simp [clamp10, hr1, ha1]
    · simp [clamp10, hr2, ha2]

-- Broken-model negative controls (>= 4 literal neg_ctrl_*)

theorem neg_ctrl_empty_not_ca3_v11 :
    ¬ IsCA3 0 3 11 (fun r _ => Fin.elim0 r) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    0 0 0 (by decide) (by decide) (by decide) with ⟨r, _, _, _⟩
  exact Fin.elim0 r

theorem neg_ctrl_bad_undecimal_symbol :
    ¬ IsCA3 1 3 11 (fun _ _ => 11) := by
  intro h
  have hlt := h.1 ⟨0, by decide⟩ ⟨0, by decide⟩
  exact Nat.lt_irrefl 11 hlt

theorem neg_ctrl_zero_not_unit_mod11 : (0 * invMod11 0) % 11 ≠ 1 := by
  decide

theorem neg_ctrl_const_zero_not_ca3_v11 :
    ¬ IsCA3 1870 3 11 (fun _ _ => 0) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    1 0 0 (by decide) (by decide) (by decide) with ⟨r, hr0, _, _⟩
  exact Nat.noConfusion hr0

#print axioms ca3_columnwise_bijection
#print axioms mul_invMod11_eq
#print axioms ca3_undecimal_affine
#print axioms ca3_undecimal_to_decimal
#print axioms neg_ctrl_empty_not_ca3_v11
#print axioms neg_ctrl_bad_undecimal_symbol
#print axioms neg_ctrl_zero_not_unit_mod11
#print axioms neg_ctrl_const_zero_not_ca3_v11

end CoveringArrayUndecimalFieldW22
