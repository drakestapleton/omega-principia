-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3JointPhysical
import SU3JointValue
import SU3JointUpper
import SU3JointWilson
import SU3JointIdentity
import SU3JointAmbiguity
import SU3JointResponse
import SU3JointSwap
import SU3ThermalReal
import SU3DoubleGramContrast
import SU3ChannelPrecision
import SU3DetectionTerms
import SU3ChannelGram

/-!
# What 68 SU(3) chains determine about a common matrix of Wilson correlators

Place this file next to lakefile.toml from ym-proofs.tar.gz.
The imports contain the proofs. This index prints the precise types and
transitive axiom dependencies of the claims used in the paper.
-/
set_option autoImplicit false
set_option format.width 2048

#check YangMills.Joint.archive
#check YangMills.Joint.bracket
#check YangMills.Joint.common
#check YangMills.Joint.wilson_psd
#check YangMills.Joint.nine
#check YangMills.Joint.separate
#check YangMills.Joint.twin_fit
#check YangMills.Joint.subexponential
#check YangMills.Joint.arbitrarily_large
#check YangMills.Joint.not_constant
#check YangMills.Joint.exact_mix
#check YangMills.Joint.breaks
#check YangMills.Thermal.Archive.excludes
#check YangMills.Thermal.Archive.admissible
#check YangMills.DoubleGram.matched_case
#check YangMills.DoubleGram.path_case
#check YangMills.DoubleGram.test_case
#check YangMills.Channel.mismatch
#check YangMills.Detection.sixteen
#check YangMills.Channel.identity
#check YangMills.Channel.restore

#print axioms YangMills.Joint.archive
#print axioms YangMills.Joint.bracket
#print axioms YangMills.Joint.common
#print axioms YangMills.Joint.wilson_psd
#print axioms YangMills.Joint.nine
#print axioms YangMills.Joint.separate
#print axioms YangMills.Joint.twin_fit
#print axioms YangMills.Joint.subexponential
#print axioms YangMills.Joint.arbitrarily_large
#print axioms YangMills.Joint.not_constant
#print axioms YangMills.Joint.exact_mix
#print axioms YangMills.Joint.breaks
#print axioms YangMills.Thermal.Archive.excludes
#print axioms YangMills.Thermal.Archive.admissible
#print axioms YangMills.DoubleGram.matched_case
#print axioms YangMills.DoubleGram.path_case
#print axioms YangMills.DoubleGram.test_case
#print axioms YangMills.Channel.mismatch
#print axioms YangMills.Detection.sixteen
#print axioms YangMills.Channel.identity
#print axioms YangMills.Channel.restore
