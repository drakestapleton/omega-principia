# Public evidence for Paper 603

[Zenodo record 25174894](https://zenodo.org/records/25174894) is version 1.0.0 of [concept 25174893](https://doi.org/10.5281/zenodo.25174893). The [publication receipt](../../../paper/sorting_interval_counts.publication.json) records the DOI. The [nine discovery checks](../discovery/fulfill_result.tsv) ended in a dry run before the live submission. The [earlier failure](../discovery/initial/fulfill_result.tsv) is described in the [guide](../REPRODUCE.md).

## Release and readback

* The [layout test](layout.log) used the two-column checker from Omega Harness revision `65a51afd40ec3f476515d3bbbb255facec9bb6d5`. The four-page article follows Paper 591. Its [typesetting log](../discovery/paper/sorting_interval_counts.log.gz) has no overfull boxes. I also compared the four pages rendered independently on Spark and Apple Silicon at 92 dpi. The images agreed pixel for pixel.
* The [publisher tests](self-test.log), [bundle rehearsal](publish-dry.log) and [last local replay](last-replay.log) preceded [publication](publish.log). The publisher found no matching title in the depositing account. Zenodo returned three transient errors on upload. The same deposit recovered, and its files were checked before release. The public log replaces the draft bucket identifier with `[bucket]`.
* The [public checks](verification.log) cover DOI resolution, the PDF preview and all 19 downloads. The 18 payloads matched the release inputs byte for byte and passed the downloaded [SHA-256 manifest](SHA256SUMS.txt). Its paths refer to files saved together under their Zenodo filenames.
* The [archive listing](order.list) begins with the reviewed PDF and source. The [downloaded replay](download-replay.log) verified all 99 entries of `FILES.sha256`. The separate [Lean 4.33.1](proof-rebuild-433.log) and [Lean 4.36.0](proof-rebuild-436.log) replays of the release archive regenerated both exported proofs byte for byte.

## Scope

The [proof](../../../proofs/IntervalCounts.lean) fixes an alphabet, length, suffix and order check. It counts interval answers needed to rule out all other histograms, including after erasures at known positions. I used the public sorting generator from omega-immortal revision `584595b08ba489fb919e46258851271094ecf40e`. The length-four counterexample applies to the public example panel. It says nothing about a sealed evaluation or the method used to produce the upstream model. See the [panel evidence](../REPRODUCE.md) for the exact experiment.

Both Lean exports use axiom mask 7. The separate native certificate uses no axioms and covers fourteen arithmetic implications. The stricter Evidentia kernel accepts the 4.33.1 export with the standard axioms enabled and rejects the 4.36.0 primitive profile. Zinga independently verified the downloaded capsule. The public release used the existing Principia publisher.
