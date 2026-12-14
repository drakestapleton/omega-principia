import Std
namespace CatalogTopics

def index (paper suffix : Nat) : Nat := paper + 1024 * suffix

theorem disjoint (a b u v : Nat) (ha : a < 1024) (hb : b < 1024)
    (h : index a u = index b v) : a = b ∧ u = v := by
  unfold index at h
  omega

theorem index_bound (a u : Nat) (ha : a < 1024) (hu : u ≤ 1) :
    index a u < 2048 := by
  unfold index
  omega

theorem new_totals (systems complexity ym physics fmm codes designs nt n : Nat)
    (h : systems + complexity + ym + physics + fmm + codes + designs + nt = n) :
    systems + 2 + complexity + (ym + 3) + physics + fmm + codes + designs + nt = n + 5 := by
  omega

theorem concrete :
    75 + 58 + 160 + 71 + 58 + 32 + 76 + 79 = (609 : Nat) ∧
    77 + 58 + 163 + 71 + 58 + 32 + 76 + 79 = (614 : Nat) ∧
    614 * 672 + 4 = (412612 : Nat) ∧ 412612 ≤ (524288 : Nat) := by decide

theorem neg_ctrl : index 1025 0 = index 1 1 := by decide

#print axioms disjoint
#print axioms index_bound
#print axioms new_totals
#print axioms concrete
#print axioms neg_ctrl
end CatalogTopics
