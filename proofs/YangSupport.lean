-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3SupportProbes
import SU3SupportFamily
import SU3SupportWilson

/-!
# Four periodic SU(3) correlators and the limits of spectral inference

This is the proof index. The accompanying Yang source archive contains the
22 new proof modules and their entire project dependency tree. Use the
pinned Lake manifest and the commands in REPRODUCE.md.
-/
set_option autoImplicit false

#check YangMills.Support.passes_sound
#check YangMills.Support.fails_sound
#check YangMills.Support.off_diagonal_control
#check YangMills.Support.dual_pos
#check YangMills.Support.caps_negative
#check YangMills.Support.bad_pivot
#check YangMills.Support.applies
#check YangMills.Support.excludes
#check YangMills.Support.swapped_control
#check YangMills.Support.basePublished
#check YangMills.Support.baseCandidate
#check YangMills.Support.positivePublished
#check YangMills.Support.fixed
#check YangMills.Support.alternative_pos
#check YangMills.Support.alternative_upper
#check YangMills.Support.scalar0
#check YangMills.Support.scalar1
#check YangMills.Support.scalar2
#check YangMills.Support.rounding_control
#check YangMills.Support.trace_price
#check YangMills.Support.simultaneous
#check YangMills.Support.support_test
#check YangMills.Support.balance
#check YangMills.Support.incompatible
#check YangMills.Support.poly_eq
#check YangMills.Support.unfolded
#check YangMills.Support.necessary
#check YangMills.Support.recover
#check YangMills.Support.columns
#check YangMills.Support.four_moments
#check YangMills.Support.atomic
#check YangMills.Support.characterize
#check YangMills.Support.minimum
#check YangMills.Support.upper
#check YangMills.Support.lower
#check YangMills.Support.rescale
#check YangMills.Support.published_agrees
#check YangMills.Support.frozen_pair
#check YangMills.Support.frozen
#check YangMills.Support.all_fits_obstruction
#check YangMills.Support.alternative_admits
#check YangMills.Support.robust
#check YangMills.Support.sites_inverse
#check YangMills.Support.solvable
#check YangMills.Support.tune_response
#check YangMills.Support.corrected_bound
#check YangMills.Support.prior_pos
#check YangMills.Support.corrected_pos
#check YangMills.Support.corrected_response
#check YangMills.Support.amplitudes
#check YangMills.Support.Chain.stochastic
#check YangMills.Support.Chain.powers
#check YangMills.Support.Chain.positive
#check YangMills.Support.Chain.definite
#check YangMills.Support.Chain.centered_bound
#check YangMills.Support.Chain.block_rate
#check YangMills.Support.Chain.trace_diff
#check YangMills.Support.Chain.partition
#check YangMills.Support.Chain.tall
#check YangMills.Support.Chain.slow
#check YangMills.Support.Chain.contrast
#check YangMills.Support.Chain.visible_gram
#check YangMills.Support.Chain.norm_bounds
#check YangMills.Support.Chain.bounded
#check YangMills.Support.Chain.active
#check YangMills.Support.Chain.exact_cycle
#check YangMills.Support.Chain.realization
#check YangMills.Support.Chain.interval
#check YangMills.Support.Chain.every_rate
#check YangMills.Support.Chain.same_space
#check YangMills.Support.Chain.rate_is_visible
#check YangMills.Support.one_probe
#check YangMills.Support.joint_gain
#check YangMills.Support.candidate_ticks
#check YangMills.Support.robust_grid
#check YangMills.Support.Contrast.check0
#check YangMills.Support.Contrast.check1
#check YangMills.Support.Contrast.bounds
#check YangMills.Support.Contrast.obstruction
#check YangMills.Support.Contrast.excess_lower
#check YangMills.Support.Contrast.next_excess_fails
#check YangMills.Support.Contrast.cost_table
#check YangMills.Support.Contrast.rate_bound
#check YangMills.Support.Contrast.one_percent

#print axioms YangMills.Support.passes_sound
#print axioms YangMills.Support.fails_sound
#print axioms YangMills.Support.off_diagonal_control
#print axioms YangMills.Support.dual_pos
#print axioms YangMills.Support.caps_negative
#print axioms YangMills.Support.bad_pivot
#print axioms YangMills.Support.applies
#print axioms YangMills.Support.excludes
#print axioms YangMills.Support.swapped_control
#print axioms YangMills.Support.basePublished
#print axioms YangMills.Support.baseCandidate
#print axioms YangMills.Support.positivePublished
#print axioms YangMills.Support.fixed
#print axioms YangMills.Support.alternative_pos
#print axioms YangMills.Support.alternative_upper
#print axioms YangMills.Support.scalar0
#print axioms YangMills.Support.scalar1
#print axioms YangMills.Support.scalar2
#print axioms YangMills.Support.rounding_control
#print axioms YangMills.Support.trace_price
#print axioms YangMills.Support.simultaneous
#print axioms YangMills.Support.support_test
#print axioms YangMills.Support.balance
#print axioms YangMills.Support.incompatible
#print axioms YangMills.Support.poly_eq
#print axioms YangMills.Support.unfolded
#print axioms YangMills.Support.necessary
#print axioms YangMills.Support.recover
#print axioms YangMills.Support.columns
#print axioms YangMills.Support.four_moments
#print axioms YangMills.Support.atomic
#print axioms YangMills.Support.characterize
#print axioms YangMills.Support.minimum
#print axioms YangMills.Support.upper
#print axioms YangMills.Support.lower
#print axioms YangMills.Support.rescale
#print axioms YangMills.Support.published_agrees
#print axioms YangMills.Support.frozen_pair
#print axioms YangMills.Support.frozen
#print axioms YangMills.Support.all_fits_obstruction
#print axioms YangMills.Support.alternative_admits
#print axioms YangMills.Support.robust
#print axioms YangMills.Support.sites_inverse
#print axioms YangMills.Support.solvable
#print axioms YangMills.Support.tune_response
#print axioms YangMills.Support.corrected_bound
#print axioms YangMills.Support.prior_pos
#print axioms YangMills.Support.corrected_pos
#print axioms YangMills.Support.corrected_response
#print axioms YangMills.Support.amplitudes
#print axioms YangMills.Support.Chain.stochastic
#print axioms YangMills.Support.Chain.powers
#print axioms YangMills.Support.Chain.positive
#print axioms YangMills.Support.Chain.definite
#print axioms YangMills.Support.Chain.centered_bound
#print axioms YangMills.Support.Chain.block_rate
#print axioms YangMills.Support.Chain.trace_diff
#print axioms YangMills.Support.Chain.partition
#print axioms YangMills.Support.Chain.tall
#print axioms YangMills.Support.Chain.slow
#print axioms YangMills.Support.Chain.contrast
#print axioms YangMills.Support.Chain.visible_gram
#print axioms YangMills.Support.Chain.norm_bounds
#print axioms YangMills.Support.Chain.bounded
#print axioms YangMills.Support.Chain.active
#print axioms YangMills.Support.Chain.exact_cycle
#print axioms YangMills.Support.Chain.realization
#print axioms YangMills.Support.Chain.interval
#print axioms YangMills.Support.Chain.every_rate
#print axioms YangMills.Support.Chain.same_space
#print axioms YangMills.Support.Chain.rate_is_visible
#print axioms YangMills.Support.one_probe
#print axioms YangMills.Support.joint_gain
#print axioms YangMills.Support.candidate_ticks
#print axioms YangMills.Support.robust_grid
#print axioms YangMills.Support.Contrast.check0
#print axioms YangMills.Support.Contrast.check1
#print axioms YangMills.Support.Contrast.bounds
#print axioms YangMills.Support.Contrast.obstruction
#print axioms YangMills.Support.Contrast.excess_lower
#print axioms YangMills.Support.Contrast.next_excess_fails
#print axioms YangMills.Support.Contrast.cost_table
#print axioms YangMills.Support.Contrast.rate_bound
#print axioms YangMills.Support.Contrast.one_percent
