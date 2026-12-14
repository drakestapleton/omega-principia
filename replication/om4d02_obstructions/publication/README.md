# Release evidence for OM4D02

[Zenodo record 25169460](https://zenodo.org/records/25169460) is the first public version. The identifier for the series of versions is [10.5281/zenodo.25169459](https://doi.org/10.5281/zenodo.25169459).

The proof, example and binary capsule were fixed before the manuscript review. The review corrected the theorem counts, attribution and the description of how the checksum is formed. The OM4D02 file has 23 public theorems including four controls. The companion has 86 public theorems including seven controls.

## Which files describe the release?

* [Publication receipt](../../../paper/om4d02_obstructions.publication.json) records the final DOI. The earlier [gate result](../discovery/fulfill_result.tsv) is a dry run.
* [Publish log](publish.log) records the upload and verification of the draft. [Download checks](verification.log) compare the public files against the local originals. The [SHA-256 list](SHA256SUMS.txt) uses the flat file names on Zenodo. Run it from a directory with the individual downloads.
* [Downloaded archive replay](download-replay.log) records a fresh run after extraction. Use the [instructions](../REPRODUCE.md) to repeat it.
* [Release scan](inspector.log) matches the block in the [published receipt](../../../receipts/omega_inspector_om4d02_obstructions_checks.md). It names the released publisher source with SHA-256 `59305045101f7fcc2b9b6db72266988e77ea867417df73731c8ecd550a60974a`. The [earlier log](../inspector.log) inside the ZIP includes the draft publisher digest beginning `8d71b076`. Both scans were clean. Use the release manifest to check source identity.
