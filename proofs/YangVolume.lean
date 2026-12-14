-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3VolumeDyadic

/-!
# Volume growth of the thermal partition ratio in SU(3) lattice gauge theory

The Yang source archive contains all 44 new modules and their project
dependencies. REPRODUCE.md gives the Lake command and explains the
difference between a threshold for the bound and one for the true ratio.
-/
set_option autoImplicit false

#check YangMills.VolumeTrace.gram_onto
#check YangMills.VolumeTrace.dual
#check YangMills.VolumeTrace.each
#check YangMills.VolumeTrace.stairs
#check YangMills.VolumeTrace.count
#check YangMills.VolumeTrace.from_probes
#check YangMills.VolumeTrace.centered_le
#check YangMills.VolumeTrace.local_control
#check YangMills.VolumeTrace.cross_eq
#check YangMills.VolumeTrace.vec_orth
#check YangMills.VolumeTrace.cross_limit
#check YangMills.VolumeTrace.channel_bound
#check YangMills.VolumeTrace.assemble
#check YangMills.VolumeTrace.all_lower
#check YangMills.VolumeTrace.total
#check YangMills.VolumeTrace.absorb
#check YangMills.VolumeTrace.one_step
#check YangMills.VolumeTrace.lower_trace
#check YangMills.VolumeTrace.volume_trace
#check YangMills.VolumeTrace.volume_excess
#check YangMills.VolumeTrace.band
#check YangMills.VolumeTrace.price
#check YangMills.VolumeTrace.time_barrier
#check YangMills.VolumeTrace.short_circles
#check YangMills.VolumeTrace.Cone.mul
#check YangMills.VolumeTrace.Cone.exp_sub
#check YangMills.VolumeTrace.Dom.mul
#check YangMills.VolumeTrace.Dom.three
#check YangMills.VolumeTrace.dom_prod
#check YangMills.VolumeTrace.block
#check YangMills.VolumeTrace.block_cs
#check YangMills.VolumeTrace.Covers.inv
#check YangMills.VolumeTrace.Covers.mul
#check YangMills.VolumeTrace.Covers.trace
#check YangMills.VolumeTrace.reserve
#check YangMills.VolumeTrace.reserved
#check YangMills.VolumeTrace.bridge_cone
#check YangMills.VolumeTrace.bridge_tiles
#check YangMills.VolumeTrace.heavy_bound
#check YangMills.VolumeTrace.links_bound
#check YangMills.VolumeTrace.unproject
#check YangMills.VolumeTrace.physical_action
#check YangMills.VolumeTrace.energy_order
#check YangMills.VolumeTrace.energy_rank
#check YangMills.VolumeTrace.energy_physical
#check YangMills.VolumeTrace.energy_ground
#check YangMills.VolumeTrace.covers_face
#check YangMills.VolumeTrace.used_card
#check YangMills.VolumeTrace.covers_loops
#check YangMills.VolumeTrace.loops_physical
#check YangMills.VolumeTrace.heavy_vacuum
#check YangMills.VolumeTrace.light_test
#check YangMills.VolumeTrace.reserved_test
#check YangMills.VolumeTrace.mark_square
#check YangMills.VolumeTrace.mark_mean
#check YangMills.VolumeTrace.peel_loops
#check YangMills.VolumeTrace.ground_regular
#check YangMills.VolumeTrace.cauchy_haar
#check YangMills.VolumeTrace.fresh_cost
#check YangMills.VolumeTrace.misses
#check YangMills.VolumeTrace.remainders_orthogonal
#check YangMills.VolumeTrace.remainder_pair
#check YangMills.VolumeTrace.extract
#check YangMills.VolumeTrace.rate_pos
#check YangMills.VolumeTrace.col_test
#check YangMills.VolumeTrace.represent
#check YangMills.VolumeTrace.orth_mass
#check YangMills.VolumeTrace.orth_diagonal
#check YangMills.VolumeTrace.count_all
#check YangMills.VolumeTrace.rayleigh_sum
#check YangMills.VolumeTrace.board_packed
#check YangMills.VolumeTrace.board_card
#check YangMills.VolumeTrace.binomial_sum
#check YangMills.VolumeTrace.trace_of_diagonal
#check YangMills.VolumeTrace.packed_trace
#check YangMills.VolumeTrace.pressure
#check YangMills.VolumeTrace.aperture_le
#check YangMills.VolumeTrace.aperture_pair
#check YangMills.VolumeTrace.aperture_floor
#check YangMills.VolumeTrace.stride_balance
#check YangMills.VolumeTrace.one_sided
#check YangMills.VolumeTrace.space_bend
#check YangMills.VolumeTrace.time_bend
#check YangMills.VolumeTrace.bond_bend
#check YangMills.VolumeTrace.lift_square
#check YangMills.VolumeTrace.column_bend
#check YangMills.VolumeTrace.ground_bend
#check YangMills.VolumeTrace.choose_two
#check YangMills.VolumeTrace.choice
#check YangMills.VolumeTrace.shelf_peel
#check YangMills.VolumeTrace.affine_move
#check YangMills.VolumeTrace.affine_trace
#check YangMills.VolumeTrace.delta_sq
#check YangMills.VolumeTrace.delta_cost
#check YangMills.VolumeTrace.stencil
#check YangMills.VolumeTrace.pair_test
#check YangMills.VolumeTrace.pay
#check YangMills.VolumeTrace.trail_mass
#check YangMills.VolumeTrace.bill_mass
#check YangMills.VolumeTrace.turn_cost
#check YangMills.VolumeTrace.rate_eq
#check YangMills.VolumeTrace.cost_cap
#check YangMills.VolumeTrace.rational_pressure
#check YangMills.VolumeTrace.entropy_floor
#check YangMills.VolumeTrace.excess_floor
#check YangMills.VolumeTrace.safe_weak
#check YangMills.VolumeTrace.time_coupling
#check YangMills.VolumeTrace.budget
#check YangMills.VolumeTrace.logarithmic_coupling
#check YangMills.VolumeTrace.RowTest.checked
#check YangMills.VolumeTrace.RowTest.neg_ctrl_previous
#check YangMills.VolumeTrace.RowTest.neg_ctrl_next
#check YangMills.VolumeTrace.RowTest.neg_ctrl_denom
#check YangMills.VolumeTrace.RowTest.neg_ctrl_period
#check YangMills.VolumeTrace.RowTest.beta6_h4
#check YangMills.VolumeTrace.catalogue_ok
#check YangMills.VolumeTrace.catalogue_size
#check YangMills.VolumeTrace.RowTest.mass_eq
#check YangMills.VolumeTrace.RowTest.above_first
#check YangMills.VolumeTrace.RowTest.below_previous
#check YangMills.VolumeTrace.RowTest.early
#check YangMills.VolumeTrace.RowTest.slow_change
#check YangMills.VolumeTrace.RowTest.mass_mono
#check YangMills.VolumeTrace.RowTest.log_bracket
#check YangMills.VolumeTrace.RowTest.before
#check YangMills.VolumeTrace.RowTest.after
#check YangMills.VolumeTrace.RowTest.crossing
#check YangMills.VolumeTrace.RowTest.all_rows
#check YangMills.VolumeTrace.RowTest.compare_wilson
#check YangMills.VolumeTrace.RowTest.forced
#check YangMills.VolumeTrace.RowTest.certified
#check YangMills.VolumeTrace.RowTest.six

#print axioms YangMills.VolumeTrace.gram_onto
#print axioms YangMills.VolumeTrace.dual
#print axioms YangMills.VolumeTrace.each
#print axioms YangMills.VolumeTrace.stairs
#print axioms YangMills.VolumeTrace.count
#print axioms YangMills.VolumeTrace.from_probes
#print axioms YangMills.VolumeTrace.centered_le
#print axioms YangMills.VolumeTrace.local_control
#print axioms YangMills.VolumeTrace.cross_eq
#print axioms YangMills.VolumeTrace.vec_orth
#print axioms YangMills.VolumeTrace.cross_limit
#print axioms YangMills.VolumeTrace.channel_bound
#print axioms YangMills.VolumeTrace.assemble
#print axioms YangMills.VolumeTrace.all_lower
#print axioms YangMills.VolumeTrace.total
#print axioms YangMills.VolumeTrace.absorb
#print axioms YangMills.VolumeTrace.one_step
#print axioms YangMills.VolumeTrace.lower_trace
#print axioms YangMills.VolumeTrace.volume_trace
#print axioms YangMills.VolumeTrace.volume_excess
#print axioms YangMills.VolumeTrace.band
#print axioms YangMills.VolumeTrace.price
#print axioms YangMills.VolumeTrace.time_barrier
#print axioms YangMills.VolumeTrace.short_circles
#print axioms YangMills.VolumeTrace.Cone.mul
#print axioms YangMills.VolumeTrace.Cone.exp_sub
#print axioms YangMills.VolumeTrace.Dom.mul
#print axioms YangMills.VolumeTrace.Dom.three
#print axioms YangMills.VolumeTrace.dom_prod
#print axioms YangMills.VolumeTrace.block
#print axioms YangMills.VolumeTrace.block_cs
#print axioms YangMills.VolumeTrace.Covers.inv
#print axioms YangMills.VolumeTrace.Covers.mul
#print axioms YangMills.VolumeTrace.Covers.trace
#print axioms YangMills.VolumeTrace.reserve
#print axioms YangMills.VolumeTrace.reserved
#print axioms YangMills.VolumeTrace.bridge_cone
#print axioms YangMills.VolumeTrace.bridge_tiles
#print axioms YangMills.VolumeTrace.heavy_bound
#print axioms YangMills.VolumeTrace.links_bound
#print axioms YangMills.VolumeTrace.unproject
#print axioms YangMills.VolumeTrace.physical_action
#print axioms YangMills.VolumeTrace.energy_order
#print axioms YangMills.VolumeTrace.energy_rank
#print axioms YangMills.VolumeTrace.energy_physical
#print axioms YangMills.VolumeTrace.energy_ground
#print axioms YangMills.VolumeTrace.covers_face
#print axioms YangMills.VolumeTrace.used_card
#print axioms YangMills.VolumeTrace.covers_loops
#print axioms YangMills.VolumeTrace.loops_physical
#print axioms YangMills.VolumeTrace.heavy_vacuum
#print axioms YangMills.VolumeTrace.light_test
#print axioms YangMills.VolumeTrace.reserved_test
#print axioms YangMills.VolumeTrace.mark_square
#print axioms YangMills.VolumeTrace.mark_mean
#print axioms YangMills.VolumeTrace.peel_loops
#print axioms YangMills.VolumeTrace.ground_regular
#print axioms YangMills.VolumeTrace.cauchy_haar
#print axioms YangMills.VolumeTrace.fresh_cost
#print axioms YangMills.VolumeTrace.misses
#print axioms YangMills.VolumeTrace.remainders_orthogonal
#print axioms YangMills.VolumeTrace.remainder_pair
#print axioms YangMills.VolumeTrace.extract
#print axioms YangMills.VolumeTrace.rate_pos
#print axioms YangMills.VolumeTrace.col_test
#print axioms YangMills.VolumeTrace.represent
#print axioms YangMills.VolumeTrace.orth_mass
#print axioms YangMills.VolumeTrace.orth_diagonal
#print axioms YangMills.VolumeTrace.count_all
#print axioms YangMills.VolumeTrace.rayleigh_sum
#print axioms YangMills.VolumeTrace.board_packed
#print axioms YangMills.VolumeTrace.board_card
#print axioms YangMills.VolumeTrace.binomial_sum
#print axioms YangMills.VolumeTrace.trace_of_diagonal
#print axioms YangMills.VolumeTrace.packed_trace
#print axioms YangMills.VolumeTrace.pressure
#print axioms YangMills.VolumeTrace.aperture_le
#print axioms YangMills.VolumeTrace.aperture_pair
#print axioms YangMills.VolumeTrace.aperture_floor
#print axioms YangMills.VolumeTrace.stride_balance
#print axioms YangMills.VolumeTrace.one_sided
#print axioms YangMills.VolumeTrace.space_bend
#print axioms YangMills.VolumeTrace.time_bend
#print axioms YangMills.VolumeTrace.bond_bend
#print axioms YangMills.VolumeTrace.lift_square
#print axioms YangMills.VolumeTrace.column_bend
#print axioms YangMills.VolumeTrace.ground_bend
#print axioms YangMills.VolumeTrace.choose_two
#print axioms YangMills.VolumeTrace.choice
#print axioms YangMills.VolumeTrace.shelf_peel
#print axioms YangMills.VolumeTrace.affine_move
#print axioms YangMills.VolumeTrace.affine_trace
#print axioms YangMills.VolumeTrace.delta_sq
#print axioms YangMills.VolumeTrace.delta_cost
#print axioms YangMills.VolumeTrace.stencil
#print axioms YangMills.VolumeTrace.pair_test
#print axioms YangMills.VolumeTrace.pay
#print axioms YangMills.VolumeTrace.trail_mass
#print axioms YangMills.VolumeTrace.bill_mass
#print axioms YangMills.VolumeTrace.turn_cost
#print axioms YangMills.VolumeTrace.rate_eq
#print axioms YangMills.VolumeTrace.cost_cap
#print axioms YangMills.VolumeTrace.rational_pressure
#print axioms YangMills.VolumeTrace.entropy_floor
#print axioms YangMills.VolumeTrace.excess_floor
#print axioms YangMills.VolumeTrace.safe_weak
#print axioms YangMills.VolumeTrace.time_coupling
#print axioms YangMills.VolumeTrace.budget
#print axioms YangMills.VolumeTrace.logarithmic_coupling
#print axioms YangMills.VolumeTrace.RowTest.checked
#print axioms YangMills.VolumeTrace.RowTest.neg_ctrl_previous
#print axioms YangMills.VolumeTrace.RowTest.neg_ctrl_next
#print axioms YangMills.VolumeTrace.RowTest.neg_ctrl_denom
#print axioms YangMills.VolumeTrace.RowTest.neg_ctrl_period
#print axioms YangMills.VolumeTrace.RowTest.beta6_h4
#print axioms YangMills.VolumeTrace.catalogue_ok
#print axioms YangMills.VolumeTrace.catalogue_size
#print axioms YangMills.VolumeTrace.RowTest.mass_eq
#print axioms YangMills.VolumeTrace.RowTest.above_first
#print axioms YangMills.VolumeTrace.RowTest.below_previous
#print axioms YangMills.VolumeTrace.RowTest.early
#print axioms YangMills.VolumeTrace.RowTest.slow_change
#print axioms YangMills.VolumeTrace.RowTest.mass_mono
#print axioms YangMills.VolumeTrace.RowTest.log_bracket
#print axioms YangMills.VolumeTrace.RowTest.before
#print axioms YangMills.VolumeTrace.RowTest.after
#print axioms YangMills.VolumeTrace.RowTest.crossing
#print axioms YangMills.VolumeTrace.RowTest.all_rows
#print axioms YangMills.VolumeTrace.RowTest.compare_wilson
#print axioms YangMills.VolumeTrace.RowTest.forced
#print axioms YangMills.VolumeTrace.RowTest.certified
#print axioms YangMills.VolumeTrace.RowTest.six
