# Which paths carry a digit to the next quote?

Follow up the two natural quotes and the observed A3 vs A4 difference. Use only the predeclared digit streams 3, 4, 13 and 14, all canonical encodings. Freeze the earlier declaration at its natural 4/4 for the later comparison. Keep all checkpoint weights, head vectors and readout copies fixed. Intervene on internal activations only. The endpoints have identical positions and bytes apart from the one d3/d4 digit token. The linguistic interpretation of the intervention is local.

At every step record all 256 keys and values from each of the two original forward passes. Require the same hidden states as Helix after all 16 calls. Verify that the earlier states agree before the digit. At each step replace only specified 32-element head keys and/or values at that digit. Leave states for all earlier positions untouched. Recompute Q, K, V, attention, the feed-forward path and every later state at the four intervening spaces. The digit itself cannot depend on later positions under causal attention. The four later inputs are identical. Their only cross-position access to the digit at each step is through its attention keys and values. The intervention tests this information channel, not the effect of deleting a checkpoint head.

For both sites require all 384 final channels at all four later positions to match the recipient with no substitutions and the donor with all substitutions. Score all 4,096 logits at the fourth space under frozen, math and physics readouts. Require the full last score hashes and ranks at the two endpoints to match the full-window runs. At every intervention record at least the top ID, best non-quote, rank, score of quote minus space, true gap and the state hashes. Keep all wrong-to-wrong changes.

Compare digit 3 to digit 4. Run the following from a fixed starting state per site. No tuning.

1. None, all, all keys only, all values only.
2. Each of the 192 step/head pairs alone with both, only key, and only value. Test every pair left out of full replacement as well.
3. Prefix replacements in step then head order and suffix replacements in reverse order. Check both sums of differences against the exact endpoint change in integer nanologits. Neither order should be treated as unique. Test a deliberately mismatched endpoint.
4. Group each of the 96 physical heads across all of its invocations. Substitute the group alone and remove the group from all substitutions. Compare these effects to sums over separate invocations of a repeated head. Report any differences, including sign and winner changes. Do not call a head necessary or sufficient outside a specified intervention family.

For disagreements with the independent linear approximation use the full score replay. Do not generalize from this template to unobserved inputs or attribute all downstream change to one head's weights.
