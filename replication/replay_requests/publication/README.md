# Public evidence for Paper 605

[Zenodo record 25177653](https://zenodo.org/records/25177653) is version 1.0.0 of [concept 25177652](https://doi.org/10.5281/zenodo.25177652). The [publication receipt](../../../paper/replay_requests.publication.json) identifies the version. The [nine discovery checks](../discovery/fulfill_result.tsv) ran with public upload disabled. The existing Principia publisher handled the release.

## Release and readback

* The [layout test](layout.log) uses the two-column checker from Omega Harness revision `65a51afd40ec3f476515d3bbbb255facec9bb6d5`. I inspected all four pages. The text extracted from the Mac and Spark PDFs agreed. I used the Spark copy. Its [typesetting log](../discovery/paper/replay_requests.log.gz) has no overfull boxes. The [first run](../discovery/first/gate8_lint.log) records the punctuation error I corrected.
* The [publisher tests](self-test.log), [bundle rehearsal](publish-dry.log) and [last replay](last-replay.log) preceded [publication](publish.log). The publisher checked draft sizes, checksums and the manifest before release.
* The [public checks](verification.log) cover DOI resolution, the PDF preview and all 19 downloads. The 18 payloads matched the release inputs byte for byte and passed the downloaded [SHA-256 manifest](SHA256SUMS.txt) under their Zenodo filenames.
* The [archive](order.list) begins with the reviewed PDF and source. The [downloaded replay](download-replay.log) checked all 186 entries of `FILES.sha256`. The [Lean 4.33.1](proof-rebuild-433.log) and [Lean 4.36.0](proof-rebuild-436.log) rebuilds from the release ZIP regenerated both proof exports byte for byte.

## Independent checks

I followed the [export instructions](../EXPORTS.md) from a new extraction on the Mac. I recompiled the 29 source modules with Lean 4.32.0 and regenerated the request list, the three exports and the rank projection including omission 12. The [transcript](article-rebuild.log.gz) includes all 186 checksum checks. I replaced the local temporary directory prefix in one signing message with `$OUT`. The [request lists](request-hashes.log) regenerated from the archive matched the hashes of all 822 omissions and both sets of 256 variants.

For a second check, I reran twenty omissions and eight settings with each background. The [sample](selected.log) compares the request, raw export and proof-file SHA-256 values and the complete projections. I omitted requests 1, 12, 13, 194, 195, 270, 295, 303, 309, 545, 562, 672, 673, 674, 711, 739, 740, 741, 742 and 822 in separate trials. I selected settings 0, 1, 2, 3, 11, 71, 128 and 255. The full [comparison](../data/comparison.log) and [second background](../data/comparison-full.log) are part of the released data.

## Scope

The [Lean file](../../../proofs/ReplayRequests.lean) gives the word model, the interval algorithm, the conditions on the five links and the concrete table. The 284-request set certificate uses the exclusive ranks in [certificate.log](../data/certificate.log). The byte agreement is an observation for the pinned exporter and inputs. The paper studies the 29 public modules in stage 2 of the M2B replay, with no new conclusion about the mass gap or a live proof-store deployment.

The [integer certificate](../../../proofs/ReplayRequests.espec) and the [native counting proof](../native/ReplayMasks.evp) require no axioms. The two imported article proofs use mask 7. Revision `61ed15d6` accepts the 4.33.1 export with standard axioms enabled and rejects the 4.36.0 primitive profile. Zinga verified the downloaded capsule and the separate native proof offline. See the [guide](../REPRODUCE.md) for the exact commands.
