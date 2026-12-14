-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3ScoreGrid

/-!
# A conditional score estimate for periodic SU(3) Wilson transfer

Run this index with the supplied ym-proofs archive and its pinned manifest.
The imported modules contain all proofs. Each statement is followed in the
transcript by the final audit of the transitive axioms for all declarations.
-/
set_option autoImplicit false

#check YangMills.Score.derive
#check YangMills.Score.change
#check YangMills.Score.compare
#check YangMills.Score.upper_den
#check YangMills.Score.lower_den
#check YangMills.Score.upper_w
#check YangMills.Score.lower_w
#check YangMills.Score.bounds
#check YangMills.Score.evaluate
#check YangMills.Score.Panel.clear
#check YangMills.Score.Panel.majorant
#check YangMills.Score.lowU
#check YangMills.Score.lowL
#check YangMills.Score.midU
#check YangMills.Score.midL
#check YangMills.Score.highU
#check YangMills.Score.highL
#check YangMills.Score.low_bound
#check YangMills.Score.mid_bound
#check YangMills.Score.high_bound
#check YangMills.Score.trace_range
#check YangMills.Score.fourth
#check YangMills.Score.fourteenth
#check YangMills.Score.linear
#check YangMills.Score.paid
#check YangMills.Score.low_sign
#check YangMills.Score.mid_sign
#check YangMills.Score.high_sign
#check YangMills.Score.wrong_center
#check YangMills.Score.reference
#check YangMills.Score.tilt
#check YangMills.Score.exp_error
#check YangMills.Score.window
#check YangMills.Score.weight_pos
#check YangMills.Score.unit
#check YangMills.Score.total
#check YangMills.Score.difference
#check YangMills.Score.incident
#check YangMills.Score.match_weight
#check YangMills.Score.density_identity
#check YangMills.Score.trial
#check YangMills.Score.cost_norm
#check YangMills.Score.best
#check YangMills.Score.Trial.local_bound
#check YangMills.Score.Trial.project
#check YangMills.Score.one
#check YangMills.Score.four
#check YangMills.Score.move
#check YangMills.Score.margin
#check YangMills.Score.joint
#check YangMills.Score.budget_four
#check YangMills.Score.budget_pair
#check YangMills.Score.advance
#check YangMills.Score.initial
#check YangMills.Score.grow
#check YangMills.Score.weaker
#check YangMills.Score.data
#check YangMills.Score.positive_margin
#check YangMills.Score.root
#check YangMills.Score.rate
#check YangMills.Score.interval
#check YangMills.Score.mass
#check YangMills.Score.covariance
#check YangMills.Score.open_range
#check YangMills.Score.border
#check YangMills.Score.parts
#check YangMills.Score.word_bounds
#check YangMills.Score.easier
#check YangMills.Score.bracket
#check YangMills.Score.optimal
#check YangMills.Score.no_free_rounding
#check YangMills.Score.negative_margin
#check YangMills.Score.right_test
#check YangMills.Score.certified
#check YangMills.Score.staircase
#check YangMills.Score.mass_grid
#check YangMills.Score.through11500000
#check YangMills.Score.through11502143
#check YangMills.Score.through11505000
#check YangMills.Score.through11505452
#check YangMills.Score.next_fails

#print axioms YangMills.Score.derive
#print axioms YangMills.Score.change
#print axioms YangMills.Score.compare
#print axioms YangMills.Score.upper_den
#print axioms YangMills.Score.lower_den
#print axioms YangMills.Score.upper_w
#print axioms YangMills.Score.lower_w
#print axioms YangMills.Score.bounds
#print axioms YangMills.Score.evaluate
#print axioms YangMills.Score.Panel.clear
#print axioms YangMills.Score.Panel.majorant
#print axioms YangMills.Score.lowU
#print axioms YangMills.Score.lowL
#print axioms YangMills.Score.midU
#print axioms YangMills.Score.midL
#print axioms YangMills.Score.highU
#print axioms YangMills.Score.highL
#print axioms YangMills.Score.low_bound
#print axioms YangMills.Score.mid_bound
#print axioms YangMills.Score.high_bound
#print axioms YangMills.Score.trace_range
#print axioms YangMills.Score.fourth
#print axioms YangMills.Score.fourteenth
#print axioms YangMills.Score.linear
#print axioms YangMills.Score.paid
#print axioms YangMills.Score.low_sign
#print axioms YangMills.Score.mid_sign
#print axioms YangMills.Score.high_sign
#print axioms YangMills.Score.wrong_center
#print axioms YangMills.Score.reference
#print axioms YangMills.Score.tilt
#print axioms YangMills.Score.exp_error
#print axioms YangMills.Score.window
#print axioms YangMills.Score.weight_pos
#print axioms YangMills.Score.unit
#print axioms YangMills.Score.total
#print axioms YangMills.Score.difference
#print axioms YangMills.Score.incident
#print axioms YangMills.Score.match_weight
#print axioms YangMills.Score.density_identity
#print axioms YangMills.Score.trial
#print axioms YangMills.Score.cost_norm
#print axioms YangMills.Score.best
#print axioms YangMills.Score.Trial.local_bound
#print axioms YangMills.Score.Trial.project
#print axioms YangMills.Score.one
#print axioms YangMills.Score.four
#print axioms YangMills.Score.move
#print axioms YangMills.Score.margin
#print axioms YangMills.Score.joint
#print axioms YangMills.Score.budget_four
#print axioms YangMills.Score.budget_pair
#print axioms YangMills.Score.advance
#print axioms YangMills.Score.initial
#print axioms YangMills.Score.grow
#print axioms YangMills.Score.weaker
#print axioms YangMills.Score.data
#print axioms YangMills.Score.positive_margin
#print axioms YangMills.Score.root
#print axioms YangMills.Score.rate
#print axioms YangMills.Score.interval
#print axioms YangMills.Score.mass
#print axioms YangMills.Score.covariance
#print axioms YangMills.Score.open_range
#print axioms YangMills.Score.border
#print axioms YangMills.Score.parts
#print axioms YangMills.Score.word_bounds
#print axioms YangMills.Score.easier
#print axioms YangMills.Score.bracket
#print axioms YangMills.Score.optimal
#print axioms YangMills.Score.no_free_rounding
#print axioms YangMills.Score.negative_margin
#print axioms YangMills.Score.right_test
#print axioms YangMills.Score.certified
#print axioms YangMills.Score.staircase
#print axioms YangMills.Score.mass_grid
#print axioms YangMills.Score.through11500000
#print axioms YangMills.Score.through11502143
#print axioms YangMills.Score.through11505000
#print axioms YangMills.Score.through11505452
#print axioms YangMills.Score.next_fails
