-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3DetectionClock
import SU3DetectionFailure
import SU3DetectionTorus
import SU3ChordCriterion
import SU3ChordNoise
import SU3VacuumSlopeWords
import SU3VacuumSlopeEnergy
import SU3VacuumSlopeEscape
import SU3VacuumSlopeFraction
import SU3VacuumSlopeGap
import SU3VacuumSlopeWindow
import SU3VacuumSlopePartition
import SU3DetectionWords

/-!
# Testing a proposed spectral gap with sparse Euclidean differences and long ratios

Place this file next to lakefile.toml from ym-proofs.tar.gz.
The imports contain the proofs. This index prints the precise types and
transitive axiom dependencies of the claims used in the paper.
-/
set_option autoImplicit false
set_option format.width 2048

#check YangMills.Detection.gap_iff
#check YangMills.Detection.failure_iff
#check YangMills.Detection.forced
#check YangMills.Detection.forced_scaling
#check YangMills.Detection.pair_gap
#check YangMills.Detection.periodic_iff
#check YangMills.Chord.criterion
#check YangMills.Chord.one_sided
#check YangMills.VacuumSlope.gap
#check YangMills.VacuumSlope.necessary
#check YangMills.VacuumSlope.sufficient
#check YangMills.VacuumSlope.escape
#check YangMills.VacuumSlope.fraction
#check YangMills.VacuumSlope.residual
#check YangMills.VacuumSlope.gap_of_seen
#check YangMills.VacuumSlope.window_gap
#check YangMills.VacuumSlope.partition_gap
#check YangMills.Detection.word_iff

#print axioms YangMills.Detection.gap_iff
#print axioms YangMills.Detection.failure_iff
#print axioms YangMills.Detection.forced
#print axioms YangMills.Detection.forced_scaling
#print axioms YangMills.Detection.pair_gap
#print axioms YangMills.Detection.periodic_iff
#print axioms YangMills.Chord.criterion
#print axioms YangMills.Chord.one_sided
#print axioms YangMills.VacuumSlope.gap
#print axioms YangMills.VacuumSlope.necessary
#print axioms YangMills.VacuumSlope.sufficient
#print axioms YangMills.VacuumSlope.escape
#print axioms YangMills.VacuumSlope.fraction
#print axioms YangMills.VacuumSlope.residual
#print axioms YangMills.VacuumSlope.gap_of_seen
#print axioms YangMills.VacuumSlope.window_gap
#print axioms YangMills.VacuumSlope.partition_gap
#print axioms YangMills.Detection.word_iff
