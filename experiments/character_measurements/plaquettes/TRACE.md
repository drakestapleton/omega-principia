# Direct checks of the finite transfer

Follow-up fixed after the first comparisons and proof, before computing these tables. For every measured transition law, build the full action of the matrix on all 128 characters. Check every output component against the measured eigenvalues times the corresponding character. Check the sign table is orthogonal, row sums are exact, entries are positive and all eigenvalues are positive powers of one half including exponent zero. Compare labeled eigenvalues and the multiplicity histogram across each pair. A swap of two distinct eigenvector assignments should be visible in the matrix action even though the trace cannot see it.

Report the exact polynomial H(y) whose coefficient of y to the power b counts eigenvalues equal to two to the power −b. At time t use y equal to two to the power −t. Compute the partition excess (H(y) squared minus H(y squared)) divided by H(y squared) at t = 1, 2, 4, 8, 16. Sum the ordered off-diagonal terms separately to avoid losing small contributions when the vacuum term cancels. Check the diagonal terms independently. Keep exact integers and truncated decimal expansions with a remainder flag. Use broken matrix and altered histogram controls.

These computations concern the same finite transfers and use host arithmetic only. Time is an integer number of steps. The spectrum is dimensionless.
