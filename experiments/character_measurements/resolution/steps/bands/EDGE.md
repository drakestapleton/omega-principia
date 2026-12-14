# Does ending the higher band distort the last answers?

This is a diagnostic **after** grading. The fresh score remains 35 false alarms and zero misses. Its first wrong call is 27,690. Its largest absolute error is at 30,844, close to the end of the scored interval. Several other errors occur in the last few positions. The lower measurements already cover the 128 extra positions to the right. The higher ones end at the last scored integer, 30,848.

## A single change

Compute the higher readings for 30,849 through 30,976 as well. Repeat the block starting at 30,721, verify its first 128 readings against the original and append the other 128. Keep the domain, 128-neighbor radius, all lower readings, height lists, weights, 96 updates, cutoff and labels as they were. Only the final 128 equations switch from lower alone to the two-band formula. Their rightmost rows still lack neighbors beyond 30,976. No extra positions will be scored. Save both orders.

Compare the resulting estimates at the original 10,240 positions. Keep all errors, including any new ones. Separately count errors in the last 128 scored positions, 30,721 through 30,848, and the earlier 10,112. Report scores at 27,690 and 30,844 even if nothing changes. Show how many false alarms have prime neighbors on both sides, using the saved key only when both neighbors are present. Count all eligible nonpowers with two prime neighbors so the frequency has a denominator. Being at the midpoint is descriptive and does not prove a cause.

Expect a smaller error at 30,844, fewer false alarms in the last 128 and the same decision at 27,690. Extending the equations might instead move the largest error or make the answers worse. This comparison cannot replace the frozen transfer or establish a convergence theorem.
