-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3WilsonSumBounds
import SU3WilsonSumRates
import SU3WilsonSumAverage
import SU3WilsonSumVacuum
import SU3SeamUniform
import SU3SeamVacuum
import SU3SeamControl
import SU3SmearingLimit
import SU3SmearingEscape
import SU3SmearingCollapse
import SU3SmearingCenter
import SU3RetentionWightman

/-!
# Coercive plaquette covariance and two-step retention in periodic SU(3) gauge theory

Place this file next to lakefile.toml from ym-proofs.tar.gz.
The imports contain the proofs. This index prints the precise types and
transitive axiom dependencies of the claims used in the paper.
-/
set_option autoImplicit false
set_option format.width 2048

#check YangMills.WilsonSum.lower
#check YangMills.WilsonSum.upper
#check YangMills.WilsonSum.average_lower
#check YangMills.WilsonSum.average_upper
#check YangMills.WilsonSum.vacuum
#check YangMills.WilsonSum.vacuum_upper
#check YangMills.Seam.uniform
#check YangMills.Seam.vacuum
#check YangMills.Seam.no_inverse
#check YangMills.Seam.direct_fails
#check YangMills.Smearing.orthogonal
#check YangMills.Smearing.distance
#check YangMills.Smearing.fractional
#check YangMills.Smearing.escape
#check YangMills.Smearing.suppression
#check YangMills.Smearing.explained
#check YangMills.Retention.loss_of_correlation
#check YangMills.WilsonSum.floor

#print axioms YangMills.WilsonSum.lower
#print axioms YangMills.WilsonSum.upper
#print axioms YangMills.WilsonSum.average_lower
#print axioms YangMills.WilsonSum.average_upper
#print axioms YangMills.WilsonSum.vacuum
#print axioms YangMills.WilsonSum.vacuum_upper
#print axioms YangMills.Seam.uniform
#print axioms YangMills.Seam.vacuum
#print axioms YangMills.Seam.no_inverse
#print axioms YangMills.Seam.direct_fails
#print axioms YangMills.Smearing.orthogonal
#print axioms YangMills.Smearing.distance
#print axioms YangMills.Smearing.fractional
#print axioms YangMills.Smearing.escape
#print axioms YangMills.Smearing.suppression
#print axioms YangMills.Smearing.explained
#print axioms YangMills.Retention.loss_of_correlation
#print axioms YangMills.WilsonSum.floor
