-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- General Zero-Mathlib Lean 4.36.0 Structural Theorems:
-- Universal Z/vZ Cyclic-Shift & Quinary AGL(1, 5) Affine-Group Symmetry Preservation for Strength-3 Covering Arrays.
-- Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
-- 0 sorry, 0 native_decide, zero custom axioms.

namespace CoveringArrayAffineSymmetryW19

def IsCA3 (N k v : Nat) (A : Fin N → Fin k → Nat) : Prop :=
  (∀ r c, A r c < v) ∧
  (∀ c0 c1 c2 : Fin k, c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
    ∀ a0 a1 a2 : Nat, a0 < v → a1 < v → a2 < v →
      ∃ r : Fin N, A r c0 = a0 ∧ A r c1 = a1 ∧ A r c2 = a2)

/-- Universal strength-3 column-wise symbol-bijection invariance:
    applying an independent bijection `f c` on each column `c` preserves `IsCA3 N k v`. -/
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

/-- Universal cyclic shift `(x + s c) % v` on every column preserves `IsCA3 N k v` for all `v > 0`. -/
theorem ca3_columnwise_cyclic_shift {N k v : Nat} {A : Fin N → Fin k → Nat}
    (hv : 0 < v) (s : Fin k → Nat)
    (hA : IsCA3 N k v A) :
    IsCA3 N k v (fun r c => (A r c + s c) % v) := by
  apply ca3_columnwise_bijection
    (fun c x => (x + s c) % v)
    (fun c y => (y + (v - s c % v)) % v)
  · intro c x _
    exact Nat.mod_lt _ hv
  · intro c y _
    exact Nat.mod_lt _ hv
  · intro c y hy
    have hsm : s c % v < v := Nat.mod_lt (s c) hv
    have h1 : ((y + (v - s c % v)) % v + s c) % v = (y + (v - s c % v) + s c % v) % v := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod (y + (v - s c % v)) (s c), Nat.add_mod (y + (v - s c % v)) (s c % v), Nat.mod_mod]
    rw [h1]
    have h2 : y + (v - s c % v) + s c % v = y + v := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · exact hA

/-- Helper: multiplicative inverse modulo 5 for `a in {1, 2, 3, 4}`. -/
def invMod5 (a : Nat) : Nat :=
  match a % 5 with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4
  | _ => 0

theorem mul_invMod5_eq (a : Nat) (ha : a % 5 ≠ 0) : (a * invMod5 a) % 5 = 1 := by
  have hlt : a % 5 < 5 := Nat.mod_lt a (by decide)
  rw [Nat.mul_mod]
  match hm : a % 5 with
  | 0 => exact False.elim (ha hm)
  | 1 => simp [invMod5, hm]
  | 2 => simp [invMod5, hm]
  | 3 => simp [invMod5, hm]
  | 4 => simp [invMod5, hm]
  | n + 5 => omega

/-- Universal Quinary (`v = 5`) Affine-Group `AGL(1, 5)` Symmetry Theorem:
    applying `x |-> (a c * x + b c) % 5` with `a c % 5 != 0` on every column preserves `IsCA3 N k 5`. -/
theorem ca3_quinary_affine {N k : Nat} {A : Fin N → Fin k → Nat}
    (a b : Fin k → Nat) (ha : ∀ c, a c % 5 ≠ 0)
    (hA : IsCA3 N k 5 A) :
    IsCA3 N k 5 (fun r c => (a c * A r c + b c) % 5) := by
  apply ca3_columnwise_bijection
    (fun c x => (a c * x + b c) % 5)
    (fun c y => (invMod5 (a c) * ((y + (5 - b c % 5)) % 5)) % 5)
  · intro c x _
    exact Nat.mod_lt _ (by decide)
  · intro c y _
    exact Nat.mod_lt _ (by decide)
  · intro c y hy
    have hbm : b c % 5 < 5 := Nat.mod_lt (b c) (by decide)
    have hinv : (a c * invMod5 (a c)) % 5 = 1 := mul_invMod5_eq (a c) (ha c)
    have hmul : (a c * ((invMod5 (a c) * ((y + (5 - b c % 5)) % 5)) % 5)) % 5 =
                (y + (5 - b c % 5)) % 5 := by
      rw [Nat.mul_mod (a c), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
      rw [Nat.mul_mod (a c * invMod5 (a c)), hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_mod]
    rw [Nat.add_mod, hmul, ← Nat.add_mod]
    omega
  · exact hA

-- Broken-model negative controls (>= 4 literal neg_ctrl_*)

theorem neg_ctrl_empty_not_ca3_v5 :
    ¬ IsCA3 0 3 5 (fun r _ => Fin.elim0 r) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    0 0 0 (by decide) (by decide) (by decide) with ⟨r, _, _, _⟩
  exact Fin.elim0 r

theorem neg_ctrl_bad_quinary_symbol :
    ¬ IsCA3 1 3 5 (fun _ _ => 5) := by
  intro h
  have hlt := h.1 ⟨0, by decide⟩ ⟨0, by decide⟩
  exact Nat.lt_irrefl 5 hlt

theorem neg_ctrl_zero_multiplier_not_inv :
    (0 * invMod5 0) % 5 ≠ 1 := by
  decide

theorem neg_ctrl_const_zero_not_ca3_v5 :
    ¬ IsCA3 321 3 5 (fun _ _ => 0) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    1 0 0 (by decide) (by decide) (by decide) with ⟨r, hr0, _, _⟩
  exact Nat.noConfusion hr0

#print axioms ca3_columnwise_bijection
#print axioms ca3_columnwise_cyclic_shift
#print axioms ca3_quinary_affine
#print axioms neg_ctrl_empty_not_ca3_v5
#print axioms neg_ctrl_bad_quinary_symbol
#print axioms neg_ctrl_zero_multiplier_not_inv
#print axioms neg_ctrl_const_zero_not_ca3_v5

end CoveringArrayAffineSymmetryW19
