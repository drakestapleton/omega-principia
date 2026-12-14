# Public evidence for Paper 604

[Zenodo record 25176017](https://zenodo.org/records/25176017) is version 1.0.0 of [concept 25176016](https://doi.org/10.5281/zenodo.25176016). The [publication receipt](../../../paper/weighted_batch_schedules.publication.json) records the DOI. The [nine discovery checks](../discovery/fulfill_result.tsv) ended in a dry run before the live submission.

## Release and readback

* The [layout test](layout.log) used the two-column checker from Omega Harness revision `65a51afd40ec3f476515d3bbbb255facec9bb6d5`. The four-page article follows Paper 591. Its [typesetting log](../discovery/paper/weighted_batch_schedules.log.gz) has no overfull boxes. I compared the pages from the Mac and Spark at 92 dpi. The extracted text matched. Pages 1, 3 and 4 gave identical images. Word positions differed slightly on a single line on page 2. The deposited PDF is the one built on Spark.
* The [publisher tests](self-test.log), [bundle rehearsal](publish-dry.log) and [last local replay](last-replay.log) preceded [publication](publish.log). The isolated self-test first lacked the repository's sample capsule. The [initial output](without-fixture.log) stops after the title checks. Adding the unmodified `paper/inaugural.omp` test fixture gave the full pass. The sample capsule is outside the release. The Principia publisher verified the files on a single Zenodo draft before publication.
* The [public checks](verification.log) cover DOI resolution, the PDF preview and all 19 downloads. The 18 payloads matched the release inputs byte for byte and passed the downloaded [SHA-256 manifest](SHA256SUMS.txt). Its paths refer to files saved together under their Zenodo filenames.
* The [archive listing](order.list) begins with the reviewed PDF and source. The [downloaded replay](download-replay.log) verified all 74 entries of `FILES.sha256`. The separate [Lean 4.33.1](proof-rebuild-433.log) and [Lean 4.36.0](proof-rebuild-436.log) replays of the release archive regenerated both exported proofs byte for byte.

## Scope

The [formal model](../../../proofs/BatchSchedules.lean) permits one resident and a freely chosen order of the required labels in each nonempty batch. The first and last tags of an interval determine whether an outside request fits. Retaining four witnesses is sufficient and sometimes necessary. The unit-price tuple ordering problem and the relation to Alon's set pair bound are discussed in the paper. The examples concern the public scheduling functions of omega-immortal revision `f9a86aa09e94c07d081880ce596b25daeaf9d649`. See the [guide](../REPRODUCE.md) for the two original functions, proof boundaries and tests.

Both Lean exports use axiom mask 7. The separate native certificate uses no axioms and covers eleven arithmetic implications. The stricter Evidentia kernel accepts the 4.33.1 export with the standard axioms enabled and rejects the 4.36.0 primitive profile. Zinga independently verified the downloaded capsule. The public release used the existing Principia publisher.
