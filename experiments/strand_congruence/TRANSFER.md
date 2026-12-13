# Transfer check on a new text

I fixed this check after selecting the edit on the Mertens source and before scoring the proof text. I wrote that text while studying the problem. This is a prospective diagnostic on one different source, with possible overlap in vocabulary and syntax. It is not the independent sealed panel.

Use the archived native proof `OmegaStrandCongruence.evp` with SHA256 `bb35c3fcbbb50582e40f89320f48980912076c126563b179ced1f21277fdfaf9`. Encode with the same Helix merges as for the Mertens blocks. Verify the full decode. Take two disjoint consecutive blocks of 257 tokens beginning at token offsets 0 and 257. Score 256 next-token predictions per block from a fresh reset. Do not use other offsets, tune any parameter or modify the file after scoring.

Compare the initial registry with exactly the eighth-scale version of group 488 of strand 105. Check every mask under both tables. Reuse original outputs only for masks with 105 absent. Require direct Helix agreement on both state and logit digests for each distinct block and configuration. Report all of the following, including any null or negative findings.

* Count corrected and lost individual predictions across the 64 affected masks and 512 sites. Report the number of distinct sites involved. Overlapping masks are paired observations and share sites.
* Check whether the inclusion from 4 to 20 is a strict immediate gain. Test it with every common enable on both tables. Check the stronger condition that adding 105 alone preserves every existing success in every context.
* Count current winner vectors and continuation classes. Count proper extensions with immediate and persistent individual retention. Report mean cross-entropy changes for the affected masks with the runtime's displayed precision. Keep the scale selected on the discovery table even if the diagnostic fails.
