-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- General Zero-Mathlib Lean 4.36.0 Structural Theorems:
-- Universal Strength-5 Column-Wise Bijection, Ternary AGL(1, 3) Affine Symmetry, and Strength-5 -> Strength-4 Reduction.
-- Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
-- 0 sorry, 0 native_decide, zero custom axioms.

namespace CoveringArrayStrength5TernaryW20

def IsCA5 (N k v : Nat) (A : Fin N → Fin k → Nat) : Prop :=
  (∀ r c, A r c < v) ∧
  (∀ c0 c1 c2 c3 c4 : Fin k,
    c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 → c0 ≠ c4 →
    c1 ≠ c2 → c1 ≠ c3 → c1 ≠ c4 →
    c2 ≠ c3 → c2 ≠ c4 → c3 ≠ c4 →
    ∀ a0 a1 a2 a3 a4 : Nat,
      a0 < v → a1 < v → a2 < v → a3 < v → a4 < v →
      ∃ r : Fin N, A r c0 = a0 ∧ A r c1 = a1 ∧ A r c2 = a2 ∧ A r c3 = a3 ∧ A r c4 = a4)

def IsCA4 (N k v : Nat) (A : Fin N → Fin k → Nat) : Prop :=
  (∀ r c, A r c < v) ∧
  (∀ c0 c1 c2 c3 : Fin k,
    c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 →
    c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
    ∀ a0 a1 a2 a3 : Nat,
      a0 < v → a1 < v → a2 < v → a3 < v →
      ∃ r : Fin N, A r c0 = a0 ∧ A r c1 = a1 ∧ A r c2 = a2 ∧ A r c3 = a3)

/-- Universal strength-5 column-wise symbol-bijection invariance. -/
theorem ca5_columnwise_bijection {N k v : Nat} {A : Fin N → Fin k → Nat}
    (f g : Fin k → Nat → Nat)
    (hf : ∀ c x, x < v → f c x < v)
    (hg : ∀ c y, y < v → g c y < v)
    (hfg : ∀ c y, y < v → f c (g c y) = y)
    (hA : IsCA5 N k v A) :
    IsCA5 N k v (fun r c => f c (A r c)) := by
  refine ⟨?_, ?_⟩
  · intro r c
    exact hf c (A r c) (hA.1 r c)
  · intro c0 c1 c2 c3 c4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 b0 b1 b2 b3 b4 hb0 hb1 hb2 hb3 hb4
    rcases hA.2 c0 c1 c2 c3 c4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      (g c0 b0) (g c1 b1) (g c2 b2) (g c3 b3) (g c4 b4)
      (hg c0 b0 hb0) (hg c1 b1 hb1) (hg c2 b2 hb2) (hg c3 b3 hb3) (hg c4 b4 hb4) with
      ⟨r, hr0, hr1, hr2, hr3, hr4⟩
    refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hr0]; exact hfg c0 b0 hb0
    · dsimp only; rw [hr1]; exact hfg c1 b1 hb1
    · dsimp only; rw [hr2]; exact hfg c2 b2 hb2
    · dsimp only; rw [hr3]; exact hfg c3 b3 hb3
    · dsimp only; rw [hr4]; exact hfg c4 b4 hb4

/-- Universal Strength-5 Ternary (`v = 3`) `AGL(1, 3)` Affine-Group Symmetry Theorem:
    applying `x |-> (a c * x + b c) % 3` with `a c % 3 != 0` independently on every column preserves `IsCA5 N k 3`. -/
theorem ca5_ternary_affine {N k : Nat} {A : Fin N → Fin k → Nat}
    (a b : Fin k → Nat) (ha : ∀ c, a c % 3 ≠ 0)
    (hA : IsCA5 N k 3 A) :
    IsCA5 N k 3 (fun r c => (a c * A r c + b c) % 3) := by
  apply ca5_columnwise_bijection
    (fun c x => (a c * x + b c) % 3)
    (fun c y => (a c * ((y + (3 - b c % 3)) % 3)) % 3)
  · intro c x _
    exact Nat.mod_lt _ (by decide)
  · intro c y _
    exact Nat.mod_lt _ (by decide)
  · intro c y hy
    have hac := ha c
    have ha_sq : (a c * a c) % 3 = 1 := by
      have hlt : a c % 3 < 3 := Nat.mod_lt (a c) (by decide)
      rw [Nat.mul_mod]
      match hm : a c % 3 with
      | 0 => exact False.elim (hac hm)
      | 1 => simp
      | 2 => simp
      | n + 3 => omega
    have hmul : (a c * ((a c * ((y + (3 - b c % 3)) % 3)) % 3)) % 3 = (y + (3 - b c % 3)) % 3 := by
      rw [Nat.mul_mod (a c), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
      rw [Nat.mul_mod (a c * a c), ha_sq, Nat.one_mul, Nat.mod_mod, Nat.mod_mod]
    rw [Nat.add_mod, hmul, ← Nat.add_mod]
    omega
  · exact hA

/-- Strength-5 to Strength-4 Projection: dropping the last column of `CA(N; 5, k + 1, v)` (for `v > 0`)
    yields a valid `CA(N; 4, k, v)`. -/
theorem ca5_drop_last_col_is_ca4 {N k v : Nat} {A : Fin N → Fin (k + 1) → Nat}
    (hv : 0 < v) (hA : IsCA5 N (k + 1) v A) :
    IsCA4 N k v (fun r c => A r ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩) := by
  refine ⟨?_, ?_⟩
  · intro r c
    exact hA.1 r ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩
  · intro c0 c1 c2 c3 h01 h02 h03 h12 h13 h23 a0 a1 a2 a3 ha0 ha1 ha2 ha3
    let d0 : Fin (k + 1) := ⟨c0.val, Nat.lt_succ_of_lt c0.isLt⟩
    let d1 : Fin (k + 1) := ⟨c1.val, Nat.lt_succ_of_lt c1.isLt⟩
    let d2 : Fin (k + 1) := ⟨c2.val, Nat.lt_succ_of_lt c2.isLt⟩
    let d3 : Fin (k + 1) := ⟨c3.val, Nat.lt_succ_of_lt c3.isLt⟩
    let dk : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    have liftNe : ∀ {x y : Fin k}, x ≠ y →
        (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (k + 1)) ≠ ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ := by
      intro x y hxy heq
      exact hxy (Fin.ext (congrArg (fun z : Fin (k + 1) => z.val) heq))
    have neK : ∀ (x : Fin k), (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (k + 1)) ≠ dk := by
      intro x heq
      have hval : x.val = k := congrArg (fun z : Fin (k + 1) => z.val) heq
      exact Nat.ne_of_lt x.isLt hval
    rcases hA.2 d0 d1 d2 d3 dk
      (liftNe h01) (liftNe h02) (liftNe h03) (neK c0)
      (liftNe h12) (liftNe h13) (neK c1)
      (liftNe h23) (neK c2) (neK c3)
      a0 a1 a2 a3 0 ha0 ha1 ha2 ha3 hv with ⟨r, hr0, hr1, hr2, hr3, _⟩
    exact ⟨r, hr0, hr1, hr2, hr3⟩

-- Broken-model negative controls (>= 4 literal neg_ctrl_*)

theorem neg_ctrl_empty_not_ca5_v3 :
    ¬ IsCA5 0 5 3 (fun r _ => Fin.elim0 r) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    0 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) with ⟨r, _, _, _, _, _⟩
  exact Fin.elim0 r

theorem neg_ctrl_bad_ternary_symbol_t5 :
    ¬ IsCA5 1 5 3 (fun _ _ => 3) := by
  intro h
  have hlt := h.1 ⟨0, by decide⟩ ⟨0, by decide⟩
  exact Nat.lt_irrefl 3 hlt

theorem neg_ctrl_const_zero_not_ca5_v3 :
    ¬ IsCA5 902 5 3 (fun _ _ => 0) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    1 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) with ⟨r, hr0, _, _, _, _⟩
  exact Nat.noConfusion hr0

theorem neg_ctrl_zero_mult_not_unit_mod3 : (0 * 0) % 3 ≠ 1 := by
  decide

#print axioms ca5_columnwise_bijection
#print axioms ca5_ternary_affine
#print axioms ca5_drop_last_col_is_ca4
#print axioms neg_ctrl_empty_not_ca5_v3
#print axioms neg_ctrl_bad_ternary_symbol_t5
#print axioms neg_ctrl_const_zero_not_ca5_v3
#print axioms neg_ctrl_zero_mult_not_unit_mod3

end CoveringArrayStrength5TernaryW20
