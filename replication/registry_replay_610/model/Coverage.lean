import Std
namespace URLCoverage
-- Each natural represents a complete URL under an injective, order-preserving
-- numbering of the finite set. Byte comparison is tested separately.
def Covered (expected observed : List Nat) : Prop :=
  expected = observed ∧ expected.Pairwise (· < ·) ∧ expected ≠ []

theorem rows_exact {xs ys : List Nat} (h : Covered xs ys) :
    xs.length = ys.length ∧ ys.Nodup ∧ ∀ x, x ∈ xs ↔ x ∈ ys := by
  rcases h with ⟨rfl, inc, _⟩
  exact ⟨rfl, inc.imp (by intro a b h; exact Nat.ne_of_lt h), by intro; rfl⟩

theorem extra_row {xs : List Nat} {x : Nat} : ¬ Covered xs (x :: xs) := by
  intro h
  have hl := (rows_exact h).1
  simp at hl

theorem mismatch {xs ys : List Nat} (p : Nat) (h : p ∈ xs) (k : p ∉ ys) :
    ¬ Covered xs ys := fun valid => k (((rows_exact valid).2.2 p).mp h)

theorem repeated : ¬ Covered [1, 1] [1, 1] := by simp [Covered]
theorem duplicate_count_only : [1, 2].length = [1, 1].length ∧ ¬ Covered [1, 2] [1, 1] := by
  simp [Covered]
#print axioms rows_exact
#print axioms extra_row
#print axioms mismatch
#print axioms repeated
#print axioms duplicate_count_only
end URLCoverage
