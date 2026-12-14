-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import LoopShadows
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

namespace LoopShadowsReal
open LoopShadows Set

def Ordered (x y : ℝ → ℝ) :=
  ∀ u v, 0 ≤ u → u < v → v ≤ 1 → 0 < det (x u) (y u) (x v) (y v)

noncomputable def reading (a b : ℝ) (x y : ℝ → ℝ) (t : ℝ) := proj a b (x t) (y t)

theorem strict_negative {x y : ℝ → ℝ} {a b : ℝ} (ho : Ordered x y)
    (h0 : reading a b x y 0 < 0) (h1 : reading a b x y 1 < 0)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : reading a b x y t < 0 := by
  rcases ht.1.eq_or_lt with h|h
  · exact h ▸ h0
  rcases ht.2.eq_or_lt with h'|h'
  · rw [h']
    exact h1
  exact projective_order _ _ _ _ _ _ _ _
    (ho 0 t le_rfl h ht.2) (ho t 1 ht.1 h' le_rfl) (ho 0 1 le_rfl zero_lt_one le_rfl) h0 h1

theorem at_most_one {x y : ℝ → ℝ} {a b : ℝ} (ho : Ordered x y)
    (hab : ¬ (a = 0 ∧ b = 0)) (t u : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (h : reading a b x y t = 0) (k : reading a b x y u = 0) : t = u := by
  rcases lt_trichotomy t u with q|q|q
  · exact (hab (unique_zero _ _ _ _ _ _ (ho t u ht.1 q hu.2) h k)).elim
  · exact q
  · exact (hab (unique_zero _ _ _ _ _ _ (ho u t hu.1 q ht.2) k h)).elim

theorem crossing {x y : ℝ → ℝ} {a b : ℝ} (ho : Ordered x y)
    (hab : ¬ (a = 0 ∧ b = 0)) (hc : ContinuousOn (reading a b x y) (Icc 0 1))
    (he : (reading a b x y 0 ≤ 0 ∧ 0 ≤ reading a b x y 1) ∨
          (reading a b x y 1 ≤ 0 ∧ 0 ≤ reading a b x y 0)) :
    ∃! t : ℝ, t ∈ Icc (0:ℝ) 1 ∧ reading a b x y t = 0 := by
  have hz : 0 ∈ reading a b x y '' Icc 0 1 :=
    he.elim (fun w => intermediate_value_Icc zero_le_one hc w)
      (fun w => intermediate_value_Icc' zero_le_one hc w)
  obtain ⟨t,ht,h⟩ := hz
  exact ⟨t,⟨ht,h⟩,fun u hu => at_most_one ho hab u t hu.1 ht hu.2 h⟩

theorem margin {x y : ℝ → ℝ}
    (h : ∀ u v, 0 ≤ u → u < v → v ≤ 1 →
      100000000000000000*(v-u) < det (x u) (y u) (x v) (y v)) : Ordered x y := by
  intro u v hu huv hv
  linarith [h u v hu huv hv]

theorem strict_positive {x y : ℝ → ℝ} {a b : ℝ} (ho : Ordered x y)
    (h0 : 0 < reading a b x y 0) (h1 : 0 < reading a b x y 1)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < reading a b x y t := by
  have rev (s : ℝ) : reading (-a) (-b) x y s = -reading a b x y s := by
    simp only [reading,proj,neg_mul,neg_add]
  have h := strict_negative (a := -a) (b := -b) ho
    (by rw [rev]; exact neg_lt_zero.mpr h0)
    (by rw [rev]; exact neg_lt_zero.mpr h1) t ht
  rw [rev] at h
  exact neg_lt_zero.mp h

#print axioms strict_negative
#print axioms at_most_one
#print axioms crossing
#print axioms margin
#print axioms strict_positive
end LoopShadowsReal
