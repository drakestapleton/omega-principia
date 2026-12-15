# Can the same spectrum hide two different local laws?

Fixed 14 December 2026 before running the finite example. Use the signed transform from the zeta and model tests on a seven-square lattice. This is an exact problem with a known answer. The cases are constructed, the rule and alternatives are specified in advance, and a deterministic relabeling is no substitute for an independent sample.

## Transfers

Make an open strip of seven squares in one case. In the other put five in one row and two above the middle square. Label the first row from left to right starting with zero and the extra squares from bottom to top. Give each distinct link an independent flip of weight 1 and no flip of weight 3. For each square record the parity of its four link flips. Use the resulting 128 weights, divided by their total, as the probabilities of adding that pattern modulo two to the current seven parities. This is a finite electric transfer model with no magnetic term.

Enumerate every configuration of the 22 links. Compare with a second enumeration by successive convolution. Verify strict positivity, normalization and nonnegative eigenvalues. Apply twelve labelings per shape. For each rotation by zero through five positions modulo seven use both the original labeling and one with labels zero and two exchanged before the rotation. Keep every labeling, including any symmetry repetitions, in the denominator.

For each of those 24 cases make one control by adding a signed perturbation to the transition probabilities that interchanges the Fourier eigenvalues of the two triples {0,1,2} and {0,1,3} before relabeling. One triple has eight uncanceled boundary links and the other has ten. Use the exact inverse transform of just those two differences. Reject the construction if any count becomes negative, any denominator changes or any other mode moves. These controls are general stochastic transfers. They need not have independent link flips.

## Measurements and predictions

1. Use only single and pair expectations to infer which labels share an edge. For independent link flips the sign correlation of a subset with b boundary links is two to the power −b. A single has four links. A pair has six if adjacent, eight otherwise. The inferred graph must have six edges, be connected and match the construction. Predict all remaining modes using only this graph and the independent link rule. Save the complete predictions before reading the higher modes for grading.
2. Withhold the remaining modes from that step. The independent examples should match all of them. Each altered example should disagree at exactly two triples. Check that every labeled mode through pairs stays fixed. Require equality of the sorted full spectra and corresponding traces at every positive integer time by an explicit permutation. There is no statistical confidence claim.
3. Check the returned transform against an independent signed integer sum on the unsplit counts. Recover each original count with the inverse. Fit the 48 complete inputs in one packet by assigning three base-131,072 digits to each case. Use the existing 128 by 144 instruction layout, sign convention, inverse, packet check and OM-3 channel tests. Exercise altered counts, labels, prediction, omitted bytes, wrong local claims and a false proof. Keep the proof of exact arithmetic separate from observed program behavior.
4. No new hardware requirement. The packet can run only after all the earlier guarded requests have completed in their original order, with spare time in the same exclusive window, using the exact same image, guard and worker. No further lifecycle. A host check can never stand in for a chip result.

The target is to identify a specific observation which distinguishes two laws after matching all their partition sums. Neither a continuum field theory nor a claim about solving the Yang–Mills problem is being modeled.
