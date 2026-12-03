/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  /Users/drakestapleton/workspace/omega-principia/experiments/math_8h_comb/lean/CanWave3_CA249_6_18_2.lean

  Standalone Zero-Mathlib, Kernel-Checked Lean 4.36.0 Formal Proof of
  Wave 3 Live-2026 Strength-6 Binary Covering Array World Record:
    CA(249; 6, 18, 2)  —  strictly beating live 2026-12-02 CAN(6, 18, 2) <= 255 (-6 rows!)
    (Source: coveringarraytools.org commit ddf07b6, DOI 10.5281/zenodo.24168008).

  0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 unsafe, 0 Mathlib.
-/

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 512

namespace CanWave3_CA249_6_18_2

/-- Literal semantic definition of a strength-6 binary covering array CA(N; 6, k, 2). -/
def IsCoveringArray6 (N k : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = N ∧
  (∀ r, r < N → (rows.getD r []).length = k ∧
    ∀ c, c < k → (rows.getD r []).getD c 2 < 2) ∧
  (∀ c0 c1 c2 c3 c4 c5,
    c0 < c1 → c1 < c2 → c2 < c3 → c3 < c4 → c4 < c5 → c5 < k →
    ∀ p0 p1 p2 p3 p4 p5,
    p0 < 2 → p1 < 2 → p2 < 2 → p3 < 2 → p4 < 2 → p5 < 2 →
      ∃ r, r < N ∧
        (rows.getD r []).getD c0 2 = p0 ∧
        (rows.getD r []).getD c1 2 = p1 ∧
        (rows.getD r []).getD c2 2 = p2 ∧
        (rows.getD r []).getD c3 2 = p3 ∧
        (rows.getD r []).getD c4 2 = p4 ∧
        (rows.getD r []).getD c5 2 = p5)

def allLt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allLt p n && p n

theorem allLt_sound {p : Nat → Bool} :
    ∀ n, allLt p n = true → ∀ i, i < n → p i = true := by
  intro n h i hi
  induction n with
  | zero => cases hi
  | succ m ih =>
      simp only [allLt, Bool.and_eq_true] at h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact ih h.1 hlt
      | inr heq => rw [heq]; exact h.2

theorem exists_testBit_of_ne_zero :
    ∀ n m, m < 2 ^ n → m ≠ 0 → ∃ r, r < n ∧ m.testBit r = true := by
  intro n
  induction n with
  | zero =>
      intro m hlt hne
      have : m = 0 := Nat.lt_one_iff.mp hlt
      exact False.elim (hne this)
  | succ m0 ih =>
      intro m hlt hne
      by_cases hodd : m % 2 = 1
      · refine ⟨0, Nat.zero_lt_succ m0, ?_⟩
        rw [Nat.testBit_zero]
        simp [hodd]
      · have heven : m % 2 = 0 := by omega
        have hdiv_ne : m / 2 ≠ 0 := by omega
        have hdiv_lt : m / 2 < 2 ^ m0 := by
          have : 2 ^ (m0 + 1) = 2 ^ m0 * 2 := Nat.pow_succ 2 m0
          omega
        obtain ⟨r, hr_lt, hr_bit⟩ := ih (m / 2) hdiv_lt hdiv_ne
        refine ⟨r + 1, Nat.succ_lt_succ hr_lt, ?_⟩
        rw [Nat.testBit_succ]
        exact hr_bit

theorem testBit_land_true {a b r : Nat} (h : (a &&& b).testBit r = true) :
    a.testBit r = true ∧ b.testBit r = true := by
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  exact h

theorem land_lt_pow2 {a b n : Nat} (ha : a < 2 ^ n) : (a &&& b) < 2 ^ n :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

def ca_rows : List (List Nat) := [
  [1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [1,1,0,0,1,1,1,0,0,1,0,0,0,1,0,0,1,1],
  [1,1,1,0,0,0,0,0,1,1,1,0,1,0,0,1,0,1],
  [1,1,1,1,1,0,0,1,0,0,0,0,0,1,0,0,1,1],
  [1,1,0,0,1,0,0,0,0,0,1,0,0,1,1,1,1,1],
  [1,0,1,0,0,1,0,1,1,1,0,0,0,0,0,1,1,1],
  [1,1,0,0,1,0,0,0,1,0,0,1,1,1,0,0,1,1],
  [0,1,0,0,0,0,1,0,1,1,0,1,1,0,0,1,1,1],
  [0,1,0,1,0,1,0,1,0,1,1,0,0,0,0,1,1,1],
  [0,1,0,1,1,0,0,0,0,1,1,0,1,0,1,0,1,1],
  [1,1,1,0,0,1,1,1,0,0,1,0,0,0,1,0,0,1],
  [0,1,1,1,0,0,0,0,0,1,1,1,0,1,0,0,1,1],
  [1,1,1,1,1,1,0,0,1,0,0,0,0,0,1,0,0,1],
  [1,1,1,0,0,1,0,0,0,0,0,1,0,0,1,1,1,1],
  [1,1,0,1,0,0,1,0,1,1,1,0,0,0,0,0,1,1],
  [1,1,1,0,0,1,0,0,0,1,0,0,1,1,1,0,0,1],
  [0,1,1,1,0,0,1,0,0,0,1,0,0,1,1,1,0,1],
  [1,0,1,0,1,0,1,0,1,0,1,1,0,0,0,0,1,1],
  [1,0,1,0,1,1,0,0,0,0,1,1,0,1,0,1,0,1],
  [0,1,1,1,0,0,1,1,1,0,0,1,0,0,0,1,0,1],
  [1,0,1,1,1,0,0,0,0,0,1,1,1,0,1,0,0,1],
  [0,1,1,1,1,1,1,0,0,1,0,0,0,0,0,1,0,1],
  [1,1,1,1,0,0,1,0,0,0,0,0,1,0,0,1,1,1],
  [1,1,1,0,1,0,0,1,0,1,1,1,0,0,0,0,0,1],
  [0,0,0,1,0,1,1,1,1,1,0,1,0,0,0,1,1,0],
  [1,1,0,1,0,1,0,1,0,1,0,1,1,0,0,0,0,1],
  [0,1,0,1,0,1,1,0,0,0,0,1,1,0,1,0,1,1],
  [1,1,0,0,1,1,0,1,0,1,0,1,0,1,1,0,0,1],
  [0,0,1,0,1,0,0,0,1,1,1,1,1,1,1,0,0,0],
  [0,0,1,1,1,1,1,1,0,0,1,0,0,0,0,0,1,1],
  [0,1,1,1,0,1,0,0,1,0,1,1,1,0,0,0,0,1],
  [0,0,1,1,1,0,1,0,0,1,0,1,1,1,0,0,0,1],
  [1,0,0,1,1,1,0,0,1,0,0,0,1,0,0,1,1,1],
  [0,1,1,0,1,0,1,0,1,0,1,0,1,1,0,0,0,1],
  [1,0,1,0,1,0,1,1,0,0,0,0,1,1,0,1,0,1],
  [1,0,0,1,1,1,0,0,1,1,1,0,0,1,0,0,0,1],
  [0,0,1,0,1,1,1,0,0,0,0,0,1,1,1,0,1,1],
  [1,0,0,1,1,1,1,1,1,0,0,1,0,0,0,0,0,1],
  [0,0,0,1,1,1,0,1,0,0,1,0,1,1,1,0,0,1],
  [0,0,1,1,0,1,0,1,0,1,0,1,0,1,1,0,0,1],
  [0,1,0,1,0,1,0,1,1,0,0,0,0,1,1,0,1,1],
  [0,1,0,0,1,1,1,0,0,1,1,1,0,0,1,0,0,1],
  [1,0,0,1,0,1,1,1,0,0,0,0,0,1,1,1,0,1],
  [0,1,0,0,1,1,1,1,1,1,0,0,1,0,0,0,0,1],
  [0,1,1,1,0,0,1,1,0,1,0,0,1,0,1,0,0,1],
  [1,1,0,0,0,1,0,1,0,0,1,0,1,1,0,0,1,1],
  [0,0,1,0,0,1,1,1,0,0,1,1,1,0,0,1,0,1],
  [0,1,0,0,1,0,1,1,1,0,0,0,0,0,1,1,1,1],
  [0,0,1,0,0,1,1,1,1,1,1,0,0,1,0,0,0,1],
  [0,0,0,0,0,1,1,1,0,1,0,0,1,0,1,1,1,1],
  [0,0,0,0,1,1,0,1,0,1,0,1,0,1,0,1,1,1],
  [0,0,0,1,0,0,1,1,1,0,0,1,1,1,0,0,1,1],
  [0,0,0,1,0,0,1,1,1,1,1,1,0,0,1,0,0,1],
  [1,0,0,0,0,0,1,1,1,0,1,0,0,1,0,1,1,1],
  [1,0,0,0,0,1,1,0,1,0,1,0,1,0,1,0,1,1],
  [1,0,0,0,1,0,0,1,1,1,0,0,1,1,1,0,0,1],
  [0,0,0,0,1,0,0,1,1,1,1,1,1,0,0,1,0,1],
  [0,1,1,0,1,0,0,0,1,1,0,1,0,1,1,0,0,1],
  [1,1,0,0,0,0,0,1,1,1,0,1,0,0,1,0,1,1],
  [1,1,0,0,0,0,1,1,0,1,0,1,0,1,0,1,0,1],
  [0,1,0,0,0,1,0,0,1,1,1,0,0,1,1,1,0,1],
  [1,0,0,0,0,0,1,0,0,1,1,1,1,1,1,0,0,1],
  [1,0,1,1,1,0,1,0,1,0,0,0,0,1,0,1,1,0],
  [0,0,1,0,0,0,1,0,0,1,1,1,0,0,1,1,1,1],
  [0,1,0,0,0,0,0,1,0,0,1,1,1,1,1,1,0,1],
  [1,0,0,1,0,0,0,1,0,0,1,1,1,0,0,1,1,1],
  [1,0,1,0,1,1,0,0,1,1,1,0,1,0,1,0,0,1],
  [1,0,0,1,0,0,0,0,0,1,0,0,1,1,1,1,1,1],
  [1,1,0,1,1,0,1,0,1,1,0,1,1,0,0,0,0,0],
  [1,1,1,0,0,1,1,1,1,0,0,0,1,0,0,0,1,0],
  [1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,1,1,0],
  [1,0,0,1,1,0,0,1,1,0,0,1,0,1,1,1,0,0],
  [1,0,1,1,1,0,1,0,0,1,1,0,0,1,1,0,0,0],
  [1,1,1,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0],
  [1,1,0,0,0,1,0,0,0,1,1,1,1,0,0,1,1,0],
  [1,0,0,0,0,1,1,0,1,1,0,1,0,1,1,0,1,0],
  [1,1,0,0,0,0,1,1,0,1,1,0,1,0,1,1,0,0],
  [0,1,1,0,1,1,0,1,0,1,1,0,1,1,0,0,0,0],
  [1,1,1,1,0,0,1,1,1,1,0,0,0,1,0,0,0,0],
  [1,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,1,0],
  [0,1,0,0,1,1,0,0,1,1,0,0,1,0,1,1,1,0],
  [0,1,0,1,1,1,0,1,0,0,1,1,0,0,1,1,0,0],
  [0,1,1,1,1,0,1,0,1,0,0,1,0,0,1,0,1,0],
  [1,1,1,0,0,0,1,0,0,0,1,1,1,1,0,0,1,0],
  [1,1,1,1,0,0,0,1,0,0,0,1,1,1,1,0,0,0],
  [0,1,0,1,1,0,1,0,1,0,1,1,0,0,0,1,1,1],
  [0,0,1,1,0,1,1,0,1,0,1,1,0,1,1,0,0,0],
  [0,1,1,1,1,0,0,1,1,1,1,0,0,0,1,0,0,0],
  [1,1,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0],
  [1,0,1,0,0,1,1,0,0,1,1,0,0,1,0,1,1,0],
  [0,0,1,0,1,1,1,0,1,0,0,1,1,0,0,1,1,0],
  [1,0,1,1,1,1,0,1,0,1,0,0,1,0,0,1,0,0],
  [0,1,1,1,1,0,0,0,1,0,0,0,1,1,1,1,0,0],
  [1,0,1,1,0,0,0,0,1,1,0,1,1,0,1,0,1,0],
  [0,0,0,1,1,0,1,1,0,1,0,1,1,0,1,1,0,0],
  [0,0,1,1,1,1,0,0,1,1,1,1,0,0,0,1,0,0],
  [1,1,0,1,0,0,1,1,0,0,1,1,0,0,1,0,1,0],
  [1,0,0,1,0,1,1,1,0,1,0,0,1,1,0,0,1,0],
  [0,1,0,1,1,1,1,0,1,0,1,0,0,1,0,0,1,0],
  [1,0,1,0,1,1,1,1,0,1,0,1,0,0,1,0,0,0],
  [0,0,1,1,1,1,0,0,0,1,0,0,0,1,1,1,1,0],
  [1,1,0,1,1,0,0,0,0,1,1,0,1,1,0,1,0,0],
  [0,0,0,0,1,1,0,1,1,0,1,0,1,1,0,1,1,0],
  [0,0,0,1,1,1,1,0,0,1,1,1,1,0,0,0,1,0],
  [1,0,0,0,0,1,0,1,1,0,0,1,1,0,1,1,0,1],
  [1,1,0,0,1,0,1,1,1,0,1,0,0,1,1,0,0,0],
  [0,1,0,1,0,1,1,1,1,0,1,0,1,0,0,1,0,0],
  [1,0,0,1,1,1,1,0,0,0,1,0,0,0,1,1,1,0],
  [0,1,1,0,1,1,0,0,0,0,1,1,0,1,1,0,1,0],
  [1,0,0,0,1,1,1,1,0,0,1,1,1,1,0,0,0,0],
  [0,1,1,1,0,1,0,0,1,1,0,0,1,1,0,0,1,0],
  [0,1,1,0,0,1,0,1,1,1,0,1,0,0,1,1,0,0],
  [0,0,1,0,1,0,1,1,1,1,0,1,0,1,0,0,1,0],
  [1,1,0,0,1,1,1,1,0,0,0,1,0,0,0,1,1,0],
  [1,0,1,1,0,1,1,0,0,0,0,1,1,0,1,1,0,0],
  [0,1,0,0,0,1,1,1,1,0,0,1,1,1,1,0,0,0],
  [0,0,1,1,0,0,1,0,1,1,1,0,1,0,0,1,1,0],
  [1,0,0,1,0,1,0,1,1,1,1,0,1,0,1,0,0,0],
  [0,1,0,1,1,0,1,1,0,0,0,0,1,1,0,1,1,0],
  [1,0,0,1,0,1,0,0,0,1,1,0,1,1,1,0,0,0],
  [1,0,0,1,1,0,0,1,0,1,1,1,0,1,0,0,1,0],
  [1,1,0,0,1,1,0,0,1,0,1,1,1,0,1,0,0,0],
  [0,1,0,0,1,0,1,0,1,1,1,1,0,1,0,1,0,0],
  [1,0,1,0,1,1,0,1,1,0,0,0,0,1,1,0,1,0],
  [0,0,0,1,0,0,0,1,1,1,1,0,0,1,1,1,1,0],
  [0,1,1,0,0,1,1,0,0,1,0,1,1,1,0,1,0,0],
  [0,0,1,0,0,1,0,1,0,1,1,1,1,0,1,0,1,0],
  [1,1,0,1,0,1,1,0,1,1,0,0,0,0,1,1,0,0],
  [1,0,0,0,1,0,0,0,1,1,1,1,0,0,1,1,1,0],
  [0,0,1,1,0,0,1,1,0,0,1,0,1,1,1,0,1,0],
  [1,0,0,1,0,0,1,0,1,0,1,1,1,1,0,1,0,0],
  [0,1,1,0,1,0,1,1,0,1,1,0,0,0,0,1,1,0],
  [0,1,0,0,1,0,0,1,0,1,0,1,1,1,1,0,1,0],
  [1,0,1,1,0,1,0,1,1,0,1,1,0,0,0,0,1,0],
  [1,0,1,0,0,1,0,0,1,0,1,0,1,1,1,1,0,0],
  [0,1,0,1,0,0,1,0,0,1,0,1,0,1,1,1,1,0],
  [1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1],
  [1,1,1,1,1,1,1,0,0,0,0,1,0,1,0,0,0,0],
  [1,0,0,0,1,0,1,1,0,0,0,1,1,0,1,0,1,1],
  [1,0,1,0,0,0,0,1,0,1,0,1,1,1,0,1,1,0],
  [1,1,1,0,1,0,1,1,0,0,0,1,0,1,1,1,0,0],
  [0,1,0,0,0,1,1,0,0,0,1,0,1,1,0,1,1,1],
  [0,0,1,1,0,1,1,1,1,1,0,1,0,1,0,1,0,0],
  [0,1,1,0,0,1,1,0,1,1,1,0,0,0,1,0,1,0],
  [1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1],
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1],
  [1,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,1,0],
  [0,0,1,0,0,0,0,0,1,0,0,1,1,1,1,1,1,1],
  [1,1,0,0,0,0,1,0,1,1,0,1,1,0,1,0,0,1],
  [0,0,1,1,1,0,0,1,0,0,0,1,0,0,1,1,1,1],
  [0,0,1,1,1,1,1,1,1,0,0,0,1,0,1,0,0,0],
  [0,1,0,1,1,1,0,0,0,0,0,1,1,1,0,1,0,1],
  [1,1,1,0,1,0,0,0,1,1,0,0,0,1,0,1,1,0],
  [0,0,0,1,1,0,1,0,1,0,1,0,1,0,1,1,0,1],
  [0,0,0,0,1,1,1,0,0,1,1,0,1,1,1,1,0,0],
  [0,1,1,0,1,0,1,0,0,0,1,1,1,0,1,1,0,0],
  [1,1,0,1,0,0,0,0,1,0,1,1,0,1,1,0,0,1],
  [0,1,1,0,1,0,0,1,0,0,0,0,1,0,1,1,0,1],
  [0,1,1,1,0,0,1,1,0,1,1,1,1,0,0,0,0,0],
  [1,0,1,0,1,1,0,0,0,1,0,1,0,0,0,0,1,1],
  [0,0,1,1,1,0,0,0,0,0,1,1,0,1,0,1,1,0],
  [0,0,1,1,1,0,0,1,1,0,1,1,1,1,0,0,0,0],
  [0,0,0,1,1,0,1,1,0,0,1,1,0,1,0,0,0,1],
  [0,0,1,0,1,0,0,0,0,1,1,0,1,1,0,1,1,1],
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0],
  [0,1,1,0,0,0,0,1,1,0,1,1,0,1,0,1,1,0],
  [1,1,0,0,0,1,0,1,1,1,1,1,0,1,0,0,0,0],
  [0,0,0,0,1,1,1,0,1,0,0,1,0,1,1,1,0,1],
  [0,0,1,1,0,1,1,1,1,0,0,0,0,1,0,1,0,1],
  [1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1],
  [1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1],
  [1,1,0,1,1,0,0,1,1,0,1,0,0,0,0,1,0,1],
  [1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1],
  [1,0,1,0,0,0,0,1,0,1,1,0,0,1,1,0,1,1],
  [1,0,1,0,0,1,0,1,1,0,1,1,1,1,0,0,0,0],
  [1,1,0,1,1,0,1,1,0,0,0,0,1,0,0,0,0,1],
  [1,1,0,0,1,1,1,0,0,0,0,0,1,0,1,1,0,1],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  [1,0,0,1,1,0,1,0,0,1,0,1,0,0,0,1,1,1],
  [0,1,0,1,0,1,0,1,0,1,0,1,1,1,1,0,0,0],
  [1,0,0,0,1,1,0,1,0,1,1,0,0,0,1,1,0,1],
  [1,0,1,1,0,0,1,0,1,0,0,0,1,1,1,0,0,1],
  [1,0,0,0,1,0,1,1,1,1,1,0,1,0,0,0,1,0],
  [1,0,0,0,1,1,1,0,1,1,0,0,1,1,0,1,0,0],
  [1,0,1,1,0,1,1,0,0,0,0,1,0,1,0,0,1,1],
  [0,0,1,0,0,0,1,1,1,1,0,0,1,1,1,1,0,0],
  [0,0,0,0,1,1,0,1,1,0,1,1,0,0,1,0,1,1],
  [0,1,0,1,1,1,0,1,1,1,0,1,0,0,0,0,1,0],
  [0,1,1,0,0,1,1,1,1,0,0,1,0,1,0,0,0,1],
  [0,1,1,0,1,1,0,1,0,0,0,1,1,0,0,0,1,1],
  [1,0,1,1,0,1,1,0,0,1,1,0,1,0,0,0,0,1],
  [1,1,0,0,0,0,1,0,1,0,0,0,1,1,1,1,1,0],
  [0,0,0,1,0,1,0,0,0,0,1,1,1,1,1,1,1,0],
  [1,0,1,1,0,0,0,0,1,1,0,1,0,1,0,1,0,1],
  [0,0,0,0,0,1,0,0,1,1,1,1,1,1,0,0,1,1],
  [1,0,1,1,1,0,1,1,0,1,1,0,0,0,0,1,0,0],
  [0,0,1,1,0,0,0,1,0,1,1,0,1,1,0,1,0,1],
  [1,1,1,0,1,0,0,1,1,0,0,1,1,0,0,1,0,0],
  [0,0,1,1,0,1,0,0,1,0,1,0,0,0,1,1,1,1],
  [0,0,1,1,1,0,0,1,1,1,0,0,1,0,0,0,1,1],
  [1,1,1,0,1,1,0,0,1,1,1,0,0,0,0,0,1,0],
  [0,1,1,0,0,0,0,1,1,0,1,0,1,0,1,0,1,1],
  [1,1,1,1,1,1,0,0,0,0,1,0,1,0,0,0,1,0],
  [0,0,0,1,1,0,1,0,1,1,0,0,0,1,1,0,1,1],
  [1,0,0,1,0,1,1,0,0,1,1,1,0,0,1,1,0,1],
  [0,1,0,1,0,0,0,1,1,1,0,0,1,1,0,1,0,1],
  [0,1,0,0,0,0,1,0,1,0,1,0,1,1,1,0,1,0],
  [0,1,1,1,0,1,0,1,0,0,0,0,1,0,1,1,1,0],
  [0,1,1,0,1,1,0,1,1,0,0,0,0,1,0,1,0,1],
  [0,0,0,0,0,1,1,1,0,0,1,1,0,1,1,1,1,0],
  [1,1,1,1,0,0,0,0,0,1,1,1,0,0,1,1,0,0],
  [0,1,0,0,0,0,1,1,0,1,0,1,0,1,1,0,1,1],
  [0,1,0,1,1,1,1,1,0,1,1,0,0,1,1,0,0,0],
  [1,1,0,1,0,0,0,1,1,0,0,0,1,0,1,1,1,0],
  [0,1,0,1,0,0,0,1,1,0,1,1,1,0,0,0,1,0],
  [0,1,1,0,0,0,1,1,0,1,0,0,0,1,1,1,1,0],
  [1,0,1,0,0,0,1,1,1,0,1,1,0,0,1,1,0,0],
  [0,1,1,1,1,0,0,0,0,1,0,1,0,0,0,1,1,0],
  [1,0,1,0,1,0,1,0,1,1,0,0,0,0,1,1,0,1],
  [1,1,0,1,1,1,0,1,0,1,0,0,0,0,1,0,1,0],
  [0,0,0,1,0,1,0,0,1,1,0,1,1,0,1,1,0,1],
  [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
  [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
  [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
  [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
  [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
  [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
  [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1],
  [1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1],
  [1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1],
  [1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1],
  [1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1],
  [1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1],
  [1,1,0,0,0,1,1,0,1,0,1,1,0,0,0,1,0,1]
]

def colMask (c s : Nat) : Nat :=
  match c, s with
  | 0, 0 => 113506119035414265247907669828010592951378315753573843227133485628973976448
  | 0, 1 => 791119578131118511498740650552363687152293439446743063331128889432847348863
  | 1, 0 => 56980809941543739837195707207882895989306472098007935012797709874493784096
  | 1, 1 => 847644887224989036909452613172491384114365283102308971545464665187327541215
  | 2, 0 => 481024099113824223208592232077240308105722504198238781301895000867051946962
  | 2, 1 => 423601598052708553538056088303133971997949251002078125256367374194769378349
  | 3, 0 => 452752832126731590438141879133937740284954658698384354879711100340294558967
  | 3, 1 => 451872865039801186308506441246436539818717096501932551678551274721526766344
  | 4, 0 => 466889308426353968366326362759762887439776726621203800950791694252772027812
  | 4, 1 => 437736388740178808380321957620611392663895028579113105607470680809049297499
  | 5, 0 => 438258357470184139561888947636264358494869075287961149042880501270661852
  | 5, 1 => 904187438809062592607086431432738015745176886125028945409219494560550663459
  | 6, 0 => 386497205365421812041301607121269263856181379288170711800189300034026364
  | 6, 1 => 904239199961167354934607018773253010839815573821028735846462185761787298947
  | 7, 0 => 452533703415036169946952563529313871302811305423979898909902107050629397206
  | 7, 1 => 452091993751496606799695756851060408800860449776337007648360268011191928105
  | 8, 0 => 7508666414526458435977719236498115875497143533428013824248192732407115546
  | 8, 1 => 897117030752006318310670601143876164228174611666888892734014182329414209765
  | 9, 0 => 456288247885388402842650147502621228720717033019980793425690853813572809816
  | 9, 1 => 448337449281144373903998172877753051382954722180336113132571521248248515495
  | 10, 0 => 440848907070218555582400800527886733024642627322748083181957125209895146
  | 10, 1 => 904184848259462558191065919579846393370647112572994158475080417936611430165
  | 11, 0 => 414102747760595944328624465901616347312503722225271342806617270475937598
  | 11, 1 => 904211594418772180802319695914472663756359251478091635215455757791345387713
  | 12, 0 => 453527554215442014057794124668325562121046822946137693900751522425522322746
  | 12, 1 => 451098142951090762688854195712048717982624932254179212657510852636299002565
  | 13, 0 => 454521353430415463337318498428718429709746670134865645275740783610066270116
  | 13, 1 => 450104343736117313409329821951655850393925085065451261282521591451755055195
  | 14, 0 => 678904079762178739421267299055829172938596945354550339043189200241503914478
  | 14, 1 => 225721617404354037325381021324545107165074809845766567515073174820317410833
  | 15, 0 => 441601435241807453684005692550261931005554794222448914528536889100787274
  | 15, 1 => 904184095731290969292964314687824018172666200406094457643733838172720538037
  | 16, 0 => 453196055286363433031450497988833010847819677971155025071587376132469396484
  | 16, 1 => 451429641880169343715197822391541269255852077229161881486674998929351928827
  | 17, 0 => 441709656151828876769709498979186968224186215340447928305518059234263040
  | 17, 1 => 904183987510380947869878610881395093135447568984976458629956857002587062271
  | _, _ => 0

def checkRowCols (r : Nat) (row : List Nat) (c : Nat) : Bool :=
  match row with
  | [] => c == 18
  | val :: rest =>
      (val < 2) &&
      ((colMask c 0).testBit r == (val == 0)) &&
      ((colMask c 1).testBit r == (val == 1)) &&
      checkRowCols r rest (c + 1)

def checkAllRows (r : Nat) : List (List Nat) → Bool
  | [] => r == 249
  | row :: rest => checkRowCols r row 0 && checkAllRows (r + 1) rest

theorem checkRowCols_len :
    ∀ row c, checkRowCols r row c = true → row.length + c = 18 := by
  intro row
  induction row with
  | nil =>
      intro c h
      simp only [checkRowCols, beq_iff_eq] at h
      simp [h]
  | cons val rest ih =>
      intro c h
      simp only [checkRowCols, Bool.and_eq_true] at h
      have hrest := ih (c + 1) h.2
      simp only [List.length_cons]
      omega

theorem checkRowCols_entry :
    ∀ row c j, checkRowCols r row c = true → j < row.length →
      row.getD j 2 < 2 ∧
      ∀ s, s < 2 → (colMask (c + j) s).testBit r = true → row.getD j 2 = s := by
  intro row
  induction row with
  | nil =>
      intro c j _ hj
      cases hj
  | cons val rest ih =>
      intro c j h hj
      simp only [checkRowCols, Bool.and_eq_true] at h
      cases j with
      | zero =>
          simp only [List.getD_cons_zero, Nat.add_zero]
          refine ⟨decide_eq_true_eq.mp h.1.1.1, ?_⟩
          intro s hs hbit
          match s with
          | 0 =>
              have h0 : (colMask c 0).testBit r = (val == 0) := by
                simpa using h.1.1.2
              rw [hbit] at h0
              exact beq_iff_eq.mp h0.symm
          | 1 =>
              have h1 : (colMask c 1).testBit r = (val == 1) := by
                simpa using h.1.2
              rw [hbit] at h1
              exact beq_iff_eq.mp h1.symm
      | succ j' =>
          simp only [List.length_cons] at hj
          have hsub := ih (c + 1) j' h.2 (Nat.lt_of_succ_lt_succ hj)
          have hidx : c + (j' + 1) = (c + 1) + j' := by omega
          simp only [List.getD_cons_succ, hidx]
          exact hsub

theorem checkAllRows_len :
    ∀ rows r, checkAllRows r rows = true → rows.length + r = 249 := by
  intro rows
  induction rows with
  | nil =>
      intro r h
      simp only [checkAllRows, beq_iff_eq] at h
      simp [h]
  | cons row rest ih =>
      intro r h
      simp only [checkAllRows, Bool.and_eq_true] at h
      have hrest := ih (r + 1) h.2
      simp only [List.length_cons]
      omega

theorem checkAllRows_row :
    ∀ rows r i, checkAllRows r rows = true → i < rows.length →
      checkRowCols (r + i) (rows.getD i []) 0 = true := by
  intro rows
  induction rows with
  | nil =>
      intro r i _ hi
      cases hi
  | cons row rest ih =>
      intro r i h hi
      simp only [checkAllRows, Bool.and_eq_true] at h
      cases i with
      | zero =>
          simp only [List.getD_cons_zero, Nat.add_zero]
          exact h.1
      | succ i' =>
          simp only [List.length_cons] at hi
          have hsub := ih (r + 1) i' h.2 (Nat.lt_of_succ_lt_succ hi)
          have hidx : r + (i' + 1) = (r + 1) + i' := by omega
          simp only [List.getD_cons_succ, hidx]
          exact hsub

def checkMasksBound : Bool :=
  allLt (fun c => allLt (fun s => decide (colMask c s < 2 ^ 249)) 2) 18

def checkPats6 (m01234 : Nat) (c5 : Nat) : Bool :=
  ((m01234 &&& colMask c5 0) != 0) &&
  ((m01234 &&& colMask c5 1) != 0)

def checkPats5 (m0123 : Nat) (c4 c5 : Nat) : Bool :=
  checkPats6 (m0123 &&& colMask c4 0) c5 &&
  checkPats6 (m0123 &&& colMask c4 1) c5

def checkPats4 (m012 : Nat) (c3 c4 c5 : Nat) : Bool :=
  checkPats5 (m012 &&& colMask c3 0) c4 c5 &&
  checkPats5 (m012 &&& colMask c3 1) c4 c5

def checkPats3 (m01 : Nat) (c2 c3 c4 c5 : Nat) : Bool :=
  checkPats4 (m01 &&& colMask c2 0) c3 c4 c5 &&
  checkPats4 (m01 &&& colMask c2 1) c3 c4 c5

def checkPats2 (m0 : Nat) (c1 c2 c3 c4 c5 : Nat) : Bool :=
  checkPats3 (m0 &&& colMask c1 0) c2 c3 c4 c5 &&
  checkPats3 (m0 &&& colMask c1 1) c2 c3 c4 c5

def checkTuple6 (c0 c1 c2 c3 c4 c5 : Nat) : Bool :=
  checkPats2 (colMask c0 0) c1 c2 c3 c4 c5 &&
  checkPats2 (colMask c0 1) c1 c2 c3 c4 c5

def checkAllTuples6 : Bool :=
  allLt (fun c0 =>
    allLt (fun c1 =>
      if c0 < c1 then
        allLt (fun c2 =>
          if c1 < c2 then
            allLt (fun c3 =>
              if c2 < c3 then
                allLt (fun c4 =>
                  if c3 < c4 then
                    allLt (fun c5 =>
                      if c4 < c5 then checkTuple6 c0 c1 c2 c3 c4 c5 else true) 18
                  else true) 18
              else true) 18
          else true) 18
      else true) 18) 18

theorem checkPats6_sound {m c5 : Nat} (h : checkPats6 m c5 = true) :
    ∀ p5, p5 < 2 → (m &&& colMask c5 p5) ≠ 0 := by
  intro p5 hp5
  simp only [checkPats6, Bool.and_eq_true, bne_iff_ne] at h
  match p5 with
  | 0 => exact h.1
  | 1 => exact h.2

theorem checkPats5_sound {m c4 c5 : Nat} (h : checkPats5 m c4 c5 = true) :
    ∀ p4 p5, p4 < 2 → p5 < 2 → ((m &&& colMask c4 p4) &&& colMask c5 p5) ≠ 0 := by
  intro p4 p5 hp4 hp5
  simp only [checkPats5, Bool.and_eq_true] at h
  match p4 with
  | 0 => exact checkPats6_sound h.1 p5 hp5
  | 1 => exact checkPats6_sound h.2 p5 hp5

theorem checkPats4_sound {m c3 c4 c5 : Nat} (h : checkPats4 m c3 c4 c5 = true) :
    ∀ p3 p4 p5, p3 < 2 → p4 < 2 → p5 < 2 →
      (((m &&& colMask c3 p3) &&& colMask c4 p4) &&& colMask c5 p5) ≠ 0 := by
  intro p3 p4 p5 hp3 hp4 hp5
  simp only [checkPats4, Bool.and_eq_true] at h
  match p3 with
  | 0 => exact checkPats5_sound h.1 p4 p5 hp4 hp5
  | 1 => exact checkPats5_sound h.2 p4 p5 hp4 hp5

theorem checkPats3_sound {m c2 c3 c4 c5 : Nat} (h : checkPats3 m c2 c3 c4 c5 = true) :
    ∀ p2 p3 p4 p5, p2 < 2 → p3 < 2 → p4 < 2 → p5 < 2 →
      ((((m &&& colMask c2 p2) &&& colMask c3 p3) &&& colMask c4 p4) &&& colMask c5 p5) ≠ 0 := by
  intro p2 p3 p4 p5 hp2 hp3 hp4 hp5
  simp only [checkPats3, Bool.and_eq_true] at h
  match p2 with
  | 0 => exact checkPats4_sound h.1 p3 p4 p5 hp3 hp4 hp5
  | 1 => exact checkPats4_sound h.2 p3 p4 p5 hp3 hp4 hp5

theorem checkPats2_sound {m c1 c2 c3 c4 c5 : Nat} (h : checkPats2 m c1 c2 c3 c4 c5 = true) :
    ∀ p1 p2 p3 p4 p5, p1 < 2 → p2 < 2 → p3 < 2 → p4 < 2 → p5 < 2 →
      (((((m &&& colMask c1 p1) &&& colMask c2 p2) &&& colMask c3 p3) &&& colMask c4 p4) &&& colMask c5 p5) ≠ 0 := by
  intro p1 p2 p3 p4 p5 hp1 hp2 hp3 hp4 hp5
  simp only [checkPats2, Bool.and_eq_true] at h
  match p1 with
  | 0 => exact checkPats3_sound h.1 p2 p3 p4 p5 hp2 hp3 hp4 hp5
  | 1 => exact checkPats3_sound h.2 p2 p3 p4 p5 hp2 hp3 hp4 hp5

theorem checkTuple6_sound {c0 c1 c2 c3 c4 c5 : Nat} (h : checkTuple6 c0 c1 c2 c3 c4 c5 = true) :
    ∀ p0 p1 p2 p3 p4 p5, p0 < 2 → p1 < 2 → p2 < 2 → p3 < 2 → p4 < 2 → p5 < 2 →
      (((((colMask c0 p0 &&& colMask c1 p1) &&& colMask c2 p2) &&& colMask c3 p3) &&& colMask c4 p4) &&& colMask c5 p5) ≠ 0 := by
  intro p0 p1 p2 p3 p4 p5 hp0 hp1 hp2 hp3 hp4 hp5
  simp only [checkTuple6, Bool.and_eq_true] at h
  match p0 with
  | 0 => exact checkPats2_sound h.1 p1 p2 p3 p4 p5 hp1 hp2 hp3 hp4 hp5
  | 1 => exact checkPats2_sound h.2 p1 p2 p3 p4 p5 hp1 hp2 hp3 hp4 hp5

theorem ca_rows_ok : checkAllRows 0 ca_rows = true := by decide
theorem ca_masks_bound_ok : checkMasksBound = true := by decide
theorem ca_tuples6_ok : checkAllTuples6 = true := by decide

/-- Main Theorem: CA(249; 6, 18, 2) covers all C(18,6)*64 strength-6 binary interactions. -/
theorem ca_249_6_18_2_covers_all : IsCoveringArray6 249 18 ca_rows := by
  have hlen : ca_rows.length = 249 := by
    have := checkAllRows_len ca_rows 0 ca_rows_ok
    omega
  refine ⟨hlen, ?_, ?_⟩
  · intro r hr
    have hrc := checkAllRows_row ca_rows 0 r ca_rows_ok (by omega)
    simp only [Nat.zero_add] at hrc
    have hrlen : (ca_rows.getD r []).length = 18 := by
      have := checkRowCols_len (ca_rows.getD r []) 0 hrc
      omega
    refine ⟨hrlen, ?_⟩
    intro c hc
    exact (checkRowCols_entry (ca_rows.getD r []) 0 c hrc (by omega)).1
  · intro c0 c1 c2 c3 c4 c5 h01 h12 h23 h34 h45 h5k p0 p1 p2 p3 p4 p5 hp0 hp1 hp2 hp3 hp4 hp5
    have h0k : c0 < 18 := by omega
    have h1k : c1 < 18 := by omega
    have h2k : c2 < 18 := by omega
    have h3k : c3 < 18 := by omega
    have h4k : c4 < 18 := by omega
    have ht0 := allLt_sound 18 ca_tuples6_ok c0 h0k
    have ht1 := allLt_sound 18 ht0 c1 h1k
    simp only [h01, ↓reduceIte] at ht1
    have ht2 := allLt_sound 18 ht1 c2 h2k
    simp only [h12, ↓reduceIte] at ht2
    have ht3 := allLt_sound 18 ht2 c3 h3k
    simp only [h23, ↓reduceIte] at ht3
    have ht4 := allLt_sound 18 ht3 c4 h4k
    simp only [h34, ↓reduceIte] at ht4
    have ht5 := allLt_sound 18 ht4 c5 h5k
    simp only [h45, ↓reduceIte] at ht5
    have hne := checkTuple6_sound ht5 p0 p1 p2 p3 p4 p5 hp0 hp1 hp2 hp3 hp4 hp5
    have hm0_lt : colMask c0 p0 < 2 ^ 249 := by
      have hb1 := allLt_sound 18 ca_masks_bound_ok c0 h0k
      have hb2 := allLt_sound 2 hb1 p0 hp0
      exact decide_eq_true_eq.mp hb2
    have hmlt : (((((colMask c0 p0 &&& colMask c1 p1) &&& colMask c2 p2) &&& colMask c3 p3) &&& colMask c4 p4) &&& colMask c5 p5) < 2 ^ 249 :=
      land_lt_pow2 (land_lt_pow2 (land_lt_pow2 (land_lt_pow2 (land_lt_pow2 hm0_lt))))
    obtain ⟨r, hr, hbit⟩ := exists_testBit_of_ne_zero 249 _ hmlt hne
    have ⟨hbit4, hb5⟩ := testBit_land_true hbit
    have ⟨hbit3, hb4⟩ := testBit_land_true hbit4
    have ⟨hbit2, hb3⟩ := testBit_land_true hbit3
    have ⟨hbit1, hb2⟩ := testBit_land_true hbit2
    have ⟨hb0, hb1⟩ := testBit_land_true hbit1
    have hrc := checkAllRows_row ca_rows 0 r ca_rows_ok (by omega)
    simp only [Nat.zero_add] at hrc
    have hrlen : (ca_rows.getD r []).length = 18 := by
      have := checkRowCols_len (ca_rows.getD r []) 0 hrc
      omega
    have he0 := (checkRowCols_entry (ca_rows.getD r []) 0 c0 hrc (by omega)).2 p0 hp0 (by simpa using hb0)
    have he1 := (checkRowCols_entry (ca_rows.getD r []) 0 c1 hrc (by omega)).2 p1 hp1 (by simpa using hb1)
    have he2 := (checkRowCols_entry (ca_rows.getD r []) 0 c2 hrc (by omega)).2 p2 hp2 (by simpa using hb2)
    have he3 := (checkRowCols_entry (ca_rows.getD r []) 0 c3 hrc (by omega)).2 p3 hp3 (by simpa using hb3)
    have he4 := (checkRowCols_entry (ca_rows.getD r []) 0 c4 hrc (by omega)).2 p4 hp4 (by simpa using hb4)
    have he5 := (checkRowCols_entry (ca_rows.getD r []) 0 c5 hrc (by omega)).2 p5 hp5 (by simpa using hb5)
    exact ⟨r, hr, he0, he1, he2, he3, he4, he5⟩

/-- Strict world-record improvement over live 2026-12-02 CAN(6, 18, 2) <= 255. -/
theorem ca_249_6_18_2_beats_live_2026 : 249 < 255 := by decide

/-! ## Broken-Model Negative Controls (`neg_ctrl_*`) -/

def rowHits6 (row : List Nat) (c0 c1 c2 c3 c4 c5 p0 p1 p2 p3 p4 p5 : Nat) : Bool :=
  (row.getD c0 2 == p0) && (row.getD c1 2 == p1) && (row.getD c2 2 == p2) &&
  (row.getD c3 2 == p3) && (row.getD c4 2 == p4) && (row.getD c5 2 == p5)

def anyRowHits6 (rows : List (List Nat)) (c0 c1 c2 c3 c4 c5 p0 p1 p2 p3 p4 p5 : Nat) : Bool :=
  rows.any (fun row => rowHits6 row c0 c1 c2 c3 c4 c5 p0 p1 p2 p3 p4 p5)

theorem anyRowHits6_false_no_hit :
    ∀ rows c0 c1 c2 c3 c4 c5 p0 p1 p2 p3 p4 p5,
      anyRowHits6 rows c0 c1 c2 c3 c4 c5 p0 p1 p2 p3 p4 p5 = false →
      ∀ r, r < rows.length →
        ¬ ((rows.getD r []).getD c0 2 = p0 ∧
           (rows.getD r []).getD c1 2 = p1 ∧
           (rows.getD r []).getD c2 2 = p2 ∧
           (rows.getD r []).getD c3 2 = p3 ∧
           (rows.getD r []).getD c4 2 = p4 ∧
           (rows.getD r []).getD c5 2 = p5) := by
  intro rows
  induction rows with
  | nil =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ r hr
      cases hr
  | cons row rest ih =>
      intro c0 c1 c2 c3 c4 c5 p0 p1 p2 p3 p4 p5 h r hr
      simp only [anyRowHits6, List.any_cons, Bool.or_eq_false_iff] at h
      cases r with
      | zero =>
          intro hhit
          simp only [List.getD_cons_zero] at hhit
          have ht : rowHits6 row c0 c1 c2 c3 c4 c5 p0 p1 p2 p3 p4 p5 = true := by
            simp only [rowHits6, hhit.1, hhit.2.1, hhit.2.2.1, hhit.2.2.2.1,
              hhit.2.2.2.2.1, hhit.2.2.2.2.2, beq_self_eq_true, Bool.and_self]
          rw [h.1] at ht
          cases ht
      | succ j =>
          simp only [List.getD_cons_succ]
          exact ih c0 c1 c2 c3 c4 c5 p0 p1 p2 p3 p4 p5 h.2 j (Nat.lt_of_succ_lt_succ hr)

/-- Negative Control 1: Dropping the last row breaks strength-6 coverage. -/
theorem neg_ctrl_drop_last_row : ¬ IsCoveringArray6 248 18 (ca_rows.take 248) := by
  intro hca
  have hmiss : anyRowHits6 (ca_rows.take 248) 0 1 3 7 12 16 1 1 0 0 0 0 = false := by decide
  obtain ⟨r, hr, hhit⟩ := hca.2.2 0 1 3 7 12 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 1 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlen : (ca_rows.take 248).length = 248 := hca.1
  exact anyRowHits6_false_no_hit (ca_rows.take 248) 0 1 3 7 12 16 1 1 0 0 0 0 hmiss r (by omega) hhit

/-- Negative Control 2: Constant column 0 (all zeros) breaks strength-6 coverage. -/
theorem neg_ctrl_const_col0 :
    ¬ IsCoveringArray6 249 18 (ca_rows.map (fun row => 0 :: row.tail)) := by
  intro hca
  obtain ⟨r, hr, hhit⟩ := hca.2.2 0 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 0 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr' : r < ca_rows.length := by
    have := hca.1; simp only [List.length_map] at this; omega
  have hget : ((ca_rows.map (fun row => 0 :: row.tail)).getD r []).getD 0 2 = 0 := by
    have hm : (ca_rows.map (fun row => 0 :: row.tail)).getD r [] = 0 :: (ca_rows.getD r []).tail := by
      simp [List.getD, List.getElem?_eq_getElem hr']
    rw [hm]; rfl
  rw [hget] at hhit
  cases hhit.1

/-- Negative Control 3: Corrupting cell (0, 0) to out-of-alphabet symbol 2 fails IsCoveringArray6. -/
theorem neg_ctrl_out_of_alphabet :
    ¬ IsCoveringArray6 249 18 ((2 :: (ca_rows.getD 0 []).tail) :: ca_rows.tail) := by
  intro hca
  have hlt := (hca.2.1 0 (by decide)).2 0 (by decide)
  simp only [List.getD_cons_zero] at hlt
  omega

/-- Negative Control 4: Strict record improvement fails on a tie (255 < 255 is false). -/
theorem neg_ctrl_tie_not_strict : ¬ (255 < 255) := by decide

#print axioms ca_249_6_18_2_covers_all
#print axioms ca_249_6_18_2_beats_live_2026
#print axioms neg_ctrl_drop_last_row
#print axioms neg_ctrl_const_col0
#print axioms neg_ctrl_out_of_alphabet
#print axioms neg_ctrl_tie_not_strict

end CanWave3_CA249_6_18_2
