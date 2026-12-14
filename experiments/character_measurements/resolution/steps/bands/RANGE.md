# What happened at the twelfth endpoint

The original magnitude check stopped the first calculation of block 12 with code 87. The first eleven primary blocks on the Mac had already been saved. No new arithmetic labels have been generated. We repeated the failure with a marker before each call to the solver and recorded the position, update, raw binary64 bits and signed value truncated toward zero in billionths.

In both orders, on both hosts, the calculation stops in the first solve. At integer 32,558 in the unscored context, update 84 proposes a value below −10,000 before projecting onto the nonnegative half-line. A large negative proposal is a warning that the lower-only end of this particular iteration is unstable. A failed computation gives no decision for that block.

## Fixed response before grading

Keep the original failure. Also run a separate version that raises only the two magnitude guards on proposals and output conversion from 10,000 to 1,000,000. Do not change any arithmetic operation, row, initial value, frequency, threshold or iteration count. Keep the bound on the input observations. Compare every estimate in all successful original blocks to the amended computation. Require an exact match. Use the same version for both methods and both orders. Keep all observed large values. Report results for the first eleven blocks under the original checks and all twelve under the wider checks. If either wider computation fails, record that failure and retain all available outputs.

An integer representation in billionths must fit a signed 64-bit word. The scoring program checks the new range and its worst sum over 1,536 positions. These guards allow us to examine what the iteration actually does. Passing the guards does not establish numerical stability or a bound on approximation error.
