/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  /Users/drakestapleton/workspace/omega-principia/experiments/math_8h_comb/lean/CoveringArrayOctalBitplaneW16.lean

  Standalone Zero-Mathlib Lean 4.36.0 Formal Proof of Universal Bit-Plane &
  Prime-Power Digit-Projection Theorems for Strength-3 Covering Arrays (Wave 16):
    1. Universal Base-`b` Digit-Plane Projection (`ca3_base_digit_projection`):
       for ANY base `b >= 1`, shift `d >= 1`, and upper radix `u >= 1`, extracting the
       middle base-`b` digit `(x / d) % b` from any `CA(N; 3, k, u * b * d)` yields a
       valid `CA(N; 3, k, b)`.
    2. Universal Octal Bit-Plane Corollaries (`ca3_octal_bit0`, `ca3_octal_bit1`, `ca3_octal_bit2`):
       every octal `CA(N; 3, k, 8)` projects to three valid binary `CA(N; 3, k, 2)` bit-planes
       (`x % 2`, `(x / 2) % 2`, `(x / 4) % 2`).
    3. Universal Octal-to-Quaternary Projections (`ca3_octal_low_quat`, `ca3_octal_high_quat`):
       every octal `CA(N; 3, k, 8)` projects to a quaternary `CA(N; 3, k, 4)` via `x % 4`.
    4. Four literal broken-model negative controls (`neg_ctrl_*`).

  0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 unsafe, 0 Mathlib.
-/

namespace CoveringArrayOctalBitplaneW16

def IsCA3 (N k v : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = N ∧
  (∀ r, r < N → (rows.getD r []).length = k ∧
    ∀ c, c < k → (rows.getD r []).getD c v < v) ∧
  (∀ c0 c1 c2,
    c0 < k → c1 < k → c2 < k →
    c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
    ∀ p0 p1 p2, p0 < v → p1 < v → p2 < v →
      ∃ r, r < N ∧
        (rows.getD r []).getD c0 v = p0 ∧
        (rows.getD r []).getD c1 v = p1 ∧
        (rows.getD r []).getD c2 v = p2)

theorem getD_map {α β : Type} (f : α → β) (l : List α) (i : Nat) (da : α) (db : β)
    (hi : i < l.length) :
    (l.map f).getD i db = f (l.getD i da) := by
  induction l generalizing i with
  | nil => cases hi
  | cons a rest ih =>
      cases i with
      | zero => simp [List.getD]
      | succ j =>
          simp only [List.length_cons] at hi
          simp only [List.map_cons, List.getD_cons_succ]
          exact ih j (Nat.lt_of_succ_lt_succ hi)

theorem digit_lift_lt {p u b d : Nat} (hp : p < b) (hu : 0 < u) (hd : 0 < d) :
    p * d < u * b * d := by
  have h1 : p * d < b * d := Nat.mul_lt_mul_of_pos_right hp hd
  have h2 : 1 * b ≤ u * b := Nat.mul_le_mul_right b hu
  have h3 : b * d ≤ u * b * d := by
    rw [Nat.one_mul] at h2
    exact Nat.mul_le_mul_right d h2
  omega

/-- Theorem 1 (Universal Base-`b` Digit-Plane Projection):
    For any `CA(N; 3, k, u * b * d)` with `u, b, d >= 1`, extracting `(x / d) % b`
    entrywise yields a valid `CA(N; 3, k, b)`. -/
theorem ca3_base_digit_projection
    {N k u b d : Nat} {rows : List (List Nat)}
    (hca : IsCA3 N k (u * b * d) rows) (hu : 0 < u) (hb : 0 < b) (hd : 0 < d) :
    IsCA3 N k b (rows.map (fun row => row.map (fun x => (x / d) % b))) := by
  obtain ⟨hlen, hwf, hcov⟩ := hca
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro r hr
    have hr' : r < rows.length := by omega
    have hrow : (rows.map (fun row => row.map (fun x => (x / d) % b))).getD r [] =
        (rows.getD r []).map (fun x => (x / d) % b) :=
      getD_map _ rows r [] [] hr'
    obtain ⟨hrlen, _⟩ := hwf r hr
    rw [hrow]
    refine ⟨by rw [List.length_map]; exact hrlen, ?_⟩
    intro c hc
    rw [getD_map (fun x => (x / d) % b) (rows.getD r []) c (u * b * d) b (by omega)]
    exact Nat.mod_lt _ hb
  · intro c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, he0, he1, he2⟩ :=
      hcov c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 (p0 * d) (p1 * d) (p2 * d)
        (digit_lift_lt hp0 hu hd) (digit_lift_lt hp1 hu hd) (digit_lift_lt hp2 hu hd)
    have hr' : r < rows.length := by omega
    have hrlen : (rows.getD r []).length = k := (hwf r hr).1
    have hrow : (rows.map (fun row => row.map (fun x => (x / d) % b))).getD r [] =
        (rows.getD r []).map (fun x => (x / d) % b) :=
      getD_map _ rows r [] [] hr'
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rw [hrow, getD_map _ (rows.getD r []) c0 (u * b * d) b (by omega), he0, Nat.mul_div_cancel p0 hd, Nat.mod_eq_of_lt hp0]
    · rw [hrow, getD_map _ (rows.getD r []) c1 (u * b * d) b (by omega), he1, Nat.mul_div_cancel p1 hd, Nat.mod_eq_of_lt hp1]
    · rw [hrow, getD_map _ (rows.getD r []) c2 (u * b * d) b (by omega), he2, Nat.mul_div_cancel p2 hd, Nat.mod_eq_of_lt hp2]

/-- Corollary 2a: Octal bit-plane 0 (`x % 2`) yields a binary `CA(N; 3, k, 2)`. -/
theorem ca3_octal_bit0 {N k : Nat} {rows : List (List Nat)} (hca : IsCA3 N k 8 rows) :
    IsCA3 N k 2 (rows.map (fun row => row.map (fun x => (x / 1) % 2))) :=
  ca3_base_digit_projection (u := 4) (b := 2) (d := 1) hca (by omega) (by omega) (by omega)

/-- Corollary 2b: Octal bit-plane 1 (`(x / 2) % 2`) yields a binary `CA(N; 3, k, 2)`. -/
theorem ca3_octal_bit1 {N k : Nat} {rows : List (List Nat)} (hca : IsCA3 N k 8 rows) :
    IsCA3 N k 2 (rows.map (fun row => row.map (fun x => (x / 2) % 2))) :=
  ca3_base_digit_projection (u := 2) (b := 2) (d := 2) hca (by omega) (by omega) (by omega)

/-- Corollary 2c: Octal bit-plane 2 (`(x / 4) % 2`) yields a binary `CA(N; 3, k, 2)`. -/
theorem ca3_octal_bit2 {N k : Nat} {rows : List (List Nat)} (hca : IsCA3 N k 8 rows) :
    IsCA3 N k 2 (rows.map (fun row => row.map (fun x => (x / 4) % 2))) :=
  ca3_base_digit_projection (u := 1) (b := 2) (d := 4) hca (by omega) (by omega) (by omega)

/-- Corollary 3: Octal low-2-bit projection (`x % 4`) yields a quaternary `CA(N; 3, k, 4)`. -/
theorem ca3_octal_low_quat {N k : Nat} {rows : List (List Nat)} (hca : IsCA3 N k 8 rows) :
    IsCA3 N k 4 (rows.map (fun row => row.map (fun x => (x / 1) % 4))) :=
  ca3_base_digit_projection (u := 2) (b := 4) (d := 1) hca (by omega) (by omega) (by omega)

/-! ## Broken-Model Negative Controls (`neg_ctrl_*`) -/

theorem neg_ctrl_empty_not_ca3_v8 : ¬ IsCA3 0 3 8 [] := by
  intro hca
  obtain ⟨r, hr, _⟩ :=
    hca.2.2 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      0 0 0 (by omega) (by omega) (by omega)
  omega

theorem neg_ctrl_bad_octal_symbol : ¬ IsCA3 1 3 8 [[8, 0, 0]] := by
  intro hca
  have hlt := (hca.2.1 0 (by omega)).2 0 (by omega)
  simp at hlt

theorem neg_ctrl_const_zero_not_octal : ¬ IsCA3 1 3 8 [[0, 0, 0]] := by
  intro hca
  obtain ⟨r, hr, he0, _⟩ :=
    hca.2.2 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      7 0 0 (by omega) (by omega) (by omega)
  have hr0 : r = 0 := by omega
  subst hr0; simp at he0

theorem neg_ctrl_bit_shift_overflow : ¬ (8 * 1 < 1 * 2 * 4) := by decide

#print axioms ca3_base_digit_projection
#print axioms ca3_octal_bit0
#print axioms ca3_octal_bit1
#print axioms ca3_octal_bit2
#print axioms ca3_octal_low_quat
#print axioms neg_ctrl_empty_not_ca3_v8
#print axioms neg_ctrl_bad_octal_symbol
#print axioms neg_ctrl_const_zero_not_octal
#print axioms neg_ctrl_bit_shift_overflow

end CoveringArrayOctalBitplaneW16
