-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3ProbeVacuum
import SU3ProbePlate
import SU3ProbeLimit
import SU3ProbeRate
import SU3ProbeComparison
import SU3ProbeEscape
import SU3ProbeCover
import SU3LocalTestUniform
import SU3LocalTestApproximate
import SU3LocalTestTransfer
import SU3HaarBlockExchange

/-!
# A local Wilson loop and two-sided bounds on the SU(3) lattice mass

Place this file next to lakefile.toml from ym-proofs.tar.gz.
The imports contain the proofs. This index prints the precise types and
transitive axiom dependencies of the claims used in the paper.
-/
set_option autoImplicit false
set_option format.width 2048

#check YangMills.Probe.lower_norm
#check YangMills.Probe.nontrivial
#check YangMills.Probe.vacuum
#check YangMills.Probe.concrete
#check YangMills.Probe.interval
#check YangMills.Probe.face_retains
#check YangMills.Probe.uniform_asymptotic
#check YangMills.Probe.adjacent
#check YangMills.Probe.all_even
#check YangMills.Probe.vacuum_even
#check YangMills.Probe.zero_control
#check YangMills.Probe.length
#check YangMills.Probe.escape
#check YangMills.Probe.size_constraint
#check YangMills.LocalTest.uniform
#check YangMills.LocalTest.near
#check YangMills.LocalTest.transfer
#check YangMills.HaarBlock.comparison

#print axioms YangMills.Probe.lower_norm
#print axioms YangMills.Probe.nontrivial
#print axioms YangMills.Probe.vacuum
#print axioms YangMills.Probe.concrete
#print axioms YangMills.Probe.interval
#print axioms YangMills.Probe.face_retains
#print axioms YangMills.Probe.uniform_asymptotic
#print axioms YangMills.Probe.adjacent
#print axioms YangMills.Probe.all_even
#print axioms YangMills.Probe.vacuum_even
#print axioms YangMills.Probe.zero_control
#print axioms YangMills.Probe.length
#print axioms YangMills.Probe.escape
#print axioms YangMills.Probe.size_constraint
#print axioms YangMills.LocalTest.uniform
#print axioms YangMills.LocalTest.near
#print axioms YangMills.LocalTest.transfer
#print axioms YangMills.HaarBlock.comparison
