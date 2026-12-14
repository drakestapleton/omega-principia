# Publication record for Paper #600

[M. Drake Stapleton, *Minimum Repairs for Composed Weight Edits*, version 1.0.0](https://doi.org/10.5281/zenodo.25170635). Zenodo published this preprint on 14 December 2026. [Read the article](../../../paper/omega_strand_congruence.pdf) or [download the public replication ZIP](https://zenodo.org/records/25170635/files/02-Strand-Congruence-Replication.zip).

## What the public files establish

The [nine Collider gates](../../../receipts/strand_congruence/collider.log) checked the study at `73d6c83bb33ece4a282d83ab543c8c258413f059`. The monitor stopped at the requested dry run. Its console excerpt shortens a working directory prefix. I retained the PDF it built, so the deposited article can be checked byte for byte even if a later typesetting run has a different timestamp.

The [complete dry run](dryrun.log) covered 30 files including 12 Omega units. The manifest itself brought the [live upload](publish.log) to 31 files. The DOI, record and public API each returned HTTP 200. The [public check](verification.log) verifies the author, license, DOI, default preview and download set, then compares sizes, transport digests and SHA-256 digests. The [public replay](download-replay.log) used the downloaded ZIP, compared all entries with the inputs to the deposit and replayed the measurements offline.

| Artifact | SHA-256 |
| --- | --- |
| PDF | `4466fb2003c5d5e92febe0c8608c9f5dd3376223f02abe73cafd49375b2a50be` |
| ZIP | `bbd57a0a14398436a82f621bf8e427263299c1eb636a504ee99ccae637167810` |
| Download manifest | `0b27e1c790a8a52b05ff18ac18d2009583f742a7df1a9b3874aa681b0ae2a7d5` |

## How to verify the three layouts

* If you have the 31 public downloads in one directory, use the `SHA256SUMS.txt` from Zenodo there. Its exact bytes are [zenodo.sha256](zenodo.sha256).
* Inside the ZIP use the enclosed `SHA256SUMS.txt`. It covers 130 files. With the manifest there are [131 entries](archive-order.txt). See the [archive manifest](archive.sha256), [archive introduction](Archive-README.txt) and [file checks](check.log).
* In a Principia checkout run `shasum -a 256 -c replication/strand_congruence/INPUTS.sha256` from the project root. This [path mapping](../INPUTS.sha256) checks the same 130 files, placing the PDF and TeX under `paper/` and the introductory file here.

Then run `sh verify_node.sh --strand`. The [reproduction guide](../REPRODUCE.md) distinguishes public evidence replay from a new inference run with separately held weights. [Mac](retest.log), [Spark CPU](spark-retest.log) and [Pi 5](pi-retest.log) replays exercised the extracted release. A separate [live guide check](guide-live.log) tested a measured case. The selection notes and the full table of outcomes include the unsuccessful transfer test.
