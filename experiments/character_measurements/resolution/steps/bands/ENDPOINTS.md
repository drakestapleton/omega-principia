# Repeat the boundary comparison at twelve unseen endpoints

## Why another test

We chose the extra context after seeing the 35 false alarms, and it cleared 32 of them. A single endpoint selected that way cannot establish a general benefit. This last test freezes a comparison before computing either the new measurements or the new labels. It does not replace the earlier transfer or the diagnostic. There are no further parameter searches.

## Equal-sized blocks

Use the next 1,536 previously unmeasured integers, 30,977 through 32,512. Divide them in order into twelve blocks of 128. The rightmost 128 positions from 32,513 to 32,640 are for context only. For each block with last integer b, the reconstruction domain is 2 through b + 128. Only its last 128 scored positions from b − 127 through b count. A later block can include values first used as right context for an earlier one. Each scored integer contributes once per method. No label is available in either input. The blocks overlap in their inputs and are not independent trials.

## Vary one choice

Use exactly the two rules already tested. Both give the low reading to every position. The first adds the high reading from 15,233 through b. The second adds it from 15,233 through b + 128. Use the same observations and matrix up to b, including the same neighbors on both sides. The rows to the right keep their truncated neighborhoods. The higher band and all earlier choices stay fixed. Use 96 updates, radius 128, strict threshold 346,573,590 billionths and the original area weighting. Run both numerical orders. Avoid a comparison at just a single large endpoint by repeating the pair on each growing prefix. Inputs beyond the current domain may be validated but must not enter its updates.

Use the known endpoint 30,848 as a positive control. Require exact reproduction of the earlier two-band and extended estimates in its last 128 positions, even with later inputs present. Verify the overlap for both bands and both numerical orders. Save every new estimate and hash the two output tables on both hosts before generating any new answers. Require a trial division and sieve match through 32,512, including the earlier keys and the intervening 128 positions. Compare all results in the original order. No positions are removed. Include all blocks, totals, changed decisions and errors in the record.

## Predictions

Expect fewer false alarms with higher-band context in at least nine blocks, no more misses in total, fewer errors in total, and a lower total absolute weight error. Expect at least one error to survive. Report both orders and failures. Do not choose a stopping point or adjust the algorithm in response to this test. This assesses repeated right boundaries at these scales. It cannot support a claim about arbitrarily large integers.
