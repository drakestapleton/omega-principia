-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- General Zero-Mathlib Lean 4.36.0 Structural Theorems:
-- Complete Hexadecimal (v = 16 = 2^4) 4-Bitplane, 2-Nibble (v = 4), and 2-Octal (v = 8) Projection Tower Theorem.
-- Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
-- 0 sorry, 0 native_decide, zero custom axioms.

namespace CoveringArrayHexadecimalTowerW25

def IsCA3 (N k v : Nat) (A : Fin N → Fin k → Nat) : Prop :=
  (∀ r c, A r c < v) ∧
  (∀ c0 c1 c2 : Fin k, c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
    ∀ a0 a1 a2 : Nat, a0 < v → a1 < v → a2 < v →
      ∃ r : Fin N, A r c0 = a0 ∧ A r c1 = a1 ∧ A r c2 = a2)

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

/-- Hexadecimal (`v = 16 = 2^4`) 4-Bitplane Projections (`bit 0, 1, 2, 3`). -/
theorem ca3_hex_bit0 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 16 A) :
    IsCA3 N k 2 (fun r c => A r c % 2) := by
  apply ca3_surjective_projection (v1 := 16) (fun x => x % 2)
  · intro x _; exact Nat.mod_lt x (by decide)
  · intro y hy; exact ⟨y, by omega, by omega⟩
  · exact hA

theorem ca3_hex_bit1 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 16 A) :
    IsCA3 N k 2 (fun r c => (A r c / 2) % 2) := by
  apply ca3_surjective_projection (v1 := 16) (fun x => (x / 2) % 2)
  · intro x _; exact Nat.mod_lt _ (by decide)
  · intro y hy; exact ⟨2 * y, by omega, by omega⟩
  · exact hA

theorem ca3_hex_bit2 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 16 A) :
    IsCA3 N k 2 (fun r c => (A r c / 4) % 2) := by
  apply ca3_surjective_projection (v1 := 16) (fun x => (x / 4) % 2)
  · intro x _; exact Nat.mod_lt _ (by decide)
  · intro y hy; exact ⟨4 * y, by omega, by omega⟩
  · exact hA

theorem ca3_hex_bit3 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 16 A) :
    IsCA3 N k 2 (fun r c => (A r c / 8) % 2) := by
  apply ca3_surjective_projection (v1 := 16) (fun x => (x / 8) % 2)
  · intro x _; exact Nat.mod_lt _ (by decide)
  · intro y hy; exact ⟨8 * y, by omega, by omega⟩
  · exact hA

/-- Hexadecimal (`v = 16`) Low & High Quaternary (`v = 4`) 2-Bit Nibble Projections. -/
theorem ca3_hex_low_quat {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 16 A) :
    IsCA3 N k 4 (fun r c => A r c % 4) := by
  apply ca3_surjective_projection (v1 := 16) (fun x => x % 4)
  · intro x _; exact Nat.mod_lt _ (by decide)
  · intro y hy; exact ⟨y, by omega, by omega⟩
  · exact hA

theorem ca3_hex_high_quat {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 16 A) :
    IsCA3 N k 4 (fun r c => A r c / 4) := by
  apply ca3_surjective_projection (v1 := 16) (fun x => x / 4)
  · intro x hx; omega
  · intro y hy; exact ⟨4 * y, by omega, by omega⟩
  · exact hA

/-- Hexadecimal (`v = 16`) Low & High Octal (`v = 8`) 3-Bit Projections. -/
theorem ca3_hex_low_octal {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 16 A) :
    IsCA3 N k 8 (fun r c => A r c % 8) := by
  apply ca3_surjective_projection (v1 := 16) (fun x => x % 8)
  · intro x _; exact Nat.mod_lt _ (by decide)
  · intro y hy; exact ⟨y, by omega, by omega⟩
  · exact hA

theorem ca3_hex_high_octal {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 16 A) :
    IsCA3 N k 8 (fun r c => A r c / 2) := by
  apply ca3_surjective_projection (v1 := 16) (fun x => x / 2)
  · intro x hx; omega
  · intro y hy; exact ⟨2 * y, by omega, by omega⟩
  · exact hA

-- Broken-model negative controls (>= 4 literal neg_ctrl_*)

theorem neg_ctrl_empty_not_ca3_v16 :
    ¬ IsCA3 0 3 16 (fun r _ => Fin.elim0 r) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    0 0 0 (by decide) (by decide) (by decide) with ⟨r, _, _, _⟩
  exact Fin.elim0 r

theorem neg_ctrl_bad_hex_symbol :
    ¬ IsCA3 1 3 16 (fun _ _ => 16) := by
  intro h
  have hlt := h.1 ⟨0, by decide⟩ ⟨0, by decide⟩
  exact Nat.lt_irrefl 16 hlt

theorem neg_ctrl_const_zero_not_ca3_v16 :
    ¬ IsCA3 6374 3 16 (fun _ _ => 0) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    1 0 0 (by decide) (by decide) (by decide) with ⟨r, hr0, _, _⟩
  exact Nat.noConfusion hr0

theorem neg_ctrl_hex_shift_overflow : ¬ (16 / 4 < 4) := by
  decide

#print axioms ca3_surjective_projection
#print axioms ca3_hex_bit0
#print axioms ca3_hex_bit1
#print axioms ca3_hex_bit2
#print axioms ca3_hex_bit3
#print axioms ca3_hex_low_quat
#print axioms ca3_hex_high_quat
#print axioms ca3_hex_low_octal
#print axioms ca3_hex_high_octal
#print axioms neg_ctrl_empty_not_ca3_v16
#print axioms neg_ctrl_bad_hex_symbol
#print axioms neg_ctrl_const_zero_not_ca3_v16
#print axioms neg_ctrl_hex_shift_overflow

end CoveringArrayHexadecimalTowerW25
