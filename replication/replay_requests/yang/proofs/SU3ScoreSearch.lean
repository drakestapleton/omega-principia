-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-!
# Exact integer model of su3_score_collider.om

The guard is part of the model. It precedes the subtraction in the
executable. The largest product in either cost is below 2^62.
-/
set_option autoImplicit false
namespace YangMills.Score

variable {n m a b k : Nat}

def accepts (n r : Nat) : Bool :=
  n ≤ 5452 && 800000 ≤ r && r ≤ 1000000 &&
    (96080000+14*n)*(1000000-r)^2 ≤ 2*(752480-138*n)*(r*1000000)

theorem border : accepts 5452 998531 = true ∧ accepts 5452 998530 = false ∧
    accepts 5453 1000000 = false := by decide +kernel

theorem parts {r : Nat} (h : accepts n r = true) :
    n ≤ 5452 ∧ 800000 ≤ r ∧ r ≤ 1000000 ∧
    (96080000+14*n)*(1000000-r)^2 ≤ 2*(752480-138*n)*(r*1000000) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem word_bounds {r : Nat} (hn : n ≤ 5452) (hl : 800000 ≤ r) (hr : r ≤ 1000000) :
    138*n < 752480 ∧ (96080000+14*n)*(1000000-r)^2 < 2^62 ∧
    2*(752480-138*n)*(r*1000000) < 2^62 := by
  refine ⟨by omega,?_,?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : 96080000+14*n ≤ 96156328)
      (Nat.pow_le_pow_left (by omega : 1000000-r ≤ 200000) 2)) (by decide)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : 2*(752480-138*n) ≤ 1504960)
    (Nat.mul_le_mul_right 1000000 hr)) (by decide)

theorem easier (h : accepts n a = true) (hn : m ≤ n)
    (ha : a ≤ b) (hb : b ≤ 1000000) : accepts m b = true := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨hl,hv⟩,_⟩,hd⟩ := h
  refine ⟨⟨⟨by omega,by omega⟩,hb⟩,?_⟩
  exact Nat.le_trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (by omega) 2))
    (Nat.le_trans hd (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 1000000 ha)))

def search (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | k+1, l, r =>
    if r ≤ l+1 then r else
      let m := (l+r)/2
      if accepts n m then search n k l m else search n k m r

theorem bracket (hl : accepts n a = false) (hr : accepts n b = true)
    (ht : a < b) (hw : b ≤ a+2^k) :
    accepts n (search n k a b) = true ∧ accepts n (search n k a b - 1) = false := by
  induction k generalizing a b with
  | zero =>
    have hh : b-1 = a := by simp only [Nat.pow_zero] at hw; omega
    simp only [search,hh,hl,hr,and_self]
  | succ k ih =>
    rw [search]
    split
    · have hh : b-1 = a := by omega
      simp only [hh,hl,hr,and_self]
    dsimp only
    rw [Nat.pow_succ] at hw
    split
    · next h => exact ih hl h (by omega) (by omega)
    · next h => exact ih (Bool.eq_false_iff.mpr h) hr (by omega) (by omega)

def microRate (n : Nat) := search n 20 800000 1000000

theorem optimal (hn : n ≤ 5452) :
    accepts n (microRate n) = true ∧ microRate n ≤ 998531 ∧
    ∀ r, accepts n r = true → microRate n ≤ r := by
  have hl : accepts n 800000 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact (by decide +kernel : accepts 0 800000 ≠ true)
      (easier h (Nat.zero_le n) (Nat.le_refl _) (by decide))
  have he := easier border.1 hn (Nat.le_refl _) (by decide)
  have hr : accepts n 1000000 = true := easier he (Nat.le_refl _) (by decide) (Nat.le_refl _)
  have hb : accepts n (microRate n) = true ∧ accepts n (microRate n - 1) = false :=
    bracket (k:=20) hl hr (by decide) (by decide)
  have hu := (parts hb.1).2.2.1
  have hlo (r) (h : accepts n r = true) : microRate n ≤ r := by
    apply Nat.le_of_not_lt
    intro hlt
    have hh : accepts n (microRate n - 1) = true :=
      easier h (Nat.le_refl _) (by omega) (by omega)
    simp [hb.2] at hh
  exact ⟨hb.1,hlo _ he,hlo⟩

theorem no_free_rounding : ¬ accepts 5000 964593 = true := by decide +kernel
theorem negative_margin : 752480 < 138 * 5453 := by decide +kernel

#print axioms border
#print axioms parts
#print axioms word_bounds
#print axioms easier
#print axioms bracket
#print axioms optimal
#print axioms no_free_rounding
#print axioms negative_margin
end YangMills.Score
