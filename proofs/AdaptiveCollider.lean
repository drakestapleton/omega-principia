import Init

namespace AdaptiveCollider

-- An entry is an executable ID and its measured prediction on this input.
abbrev Votes := List (Nat × Nat)
def survivors (votes : Votes) (label : Nat) : Votes :=
  votes.filter fun v => v.2 == label

def accepts (votes after : Votes) (reference recorded : Nat) : Prop :=
  recorded = reference ∧ after = survivors votes recorded

instance (vs after : Votes) (ref label : Nat) : Decidable (accepts vs after ref label) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem label_sound {vs after ref label} (h : accepts vs after ref label) :
    label = ref := h.1

theorem elimination_exact {vs after ref label} (h : accepts vs after ref label) :
    after = survivors vs ref := h.1 ▸ h.2

theorem correct_preserved {vs after ref label} (h : accepts vs after ref label)
    (id : Nat) (present : (id, ref) ∈ vs) : (id, ref) ∈ after := by
  rw [elimination_exact h]
  simp [survivors, present]

def oneEdge : Votes := [(0, 1), (1, 2)]
example : accepts oneEdge [(1, 2)] 2 2 := by decide
theorem rehashed_wrong : ¬ accepts oneEdge [(0, 1)] 2 1 := by decide
theorem dropped_correct : ¬ accepts oneEdge [] 2 2 := by decide

#print axioms label_sound
#print axioms elimination_exact
#print axioms correct_preserved
#print axioms rehashed_wrong
#print axioms dropped_correct
end AdaptiveCollider
