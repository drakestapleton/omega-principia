---
audit_metadata:
  scope: PlaquetteUpdates and PlaquetteUpdatesReal
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_full, broken_model: "A full update leaves at least one side", refuted: true}
    - {name: neg_ctrl_single, broken_model: "The sign mask 1 closes the plaquette", refuted: true}
    - {name: neg_ctrl_equal, broken_model: "With four equal angles a single retained sign identifies the entire closing pattern", refuted: true}
    - {name: neg_ctrl_unrestricted, broken_model: "The difference condition yields the ratio bound without an upper bound on variance", refuted: true}
---

# Public checks for Paper 606

[Sign constraints for partial updates of a plaquette](https://zenodo.org/records/25188354) is version 1.0.0, released on 14 December 2026. The [version DOI](https://doi.org/10.5281/zenodo.25188354) identifies this file set. The [concept DOI](https://doi.org/10.5281/zenodo.25188353) can follow later versions. The [Principia receipt](../../../paper/ym_link_obstruction.publication.json) records both identifiers.

## What ran

1. I submitted the calculation, outer translator and claim-specific Lean proof to the [nine official discovery gates](../discovery/fulfill_result.tsv). The first monitor check at intake covered provenance alone. The supplied proof replaced that provisional test. The proof file is named by the Collider during intake. Its contents match [PlaquetteUpdates.lean](../../../proofs/PlaquetteUpdates.lean). Gate 9 held the publication action for the final attachment list.
2. I inspected all four pages, checked the [two-column source](../discovery/layout.log) and repeated the [article build](article-rebuild.log) from the extracted ZIP. The rebuilt PDF matched the gate 7 PDF. The [publisher tests](self-test.log) and [rehearsal](publish-dry.log) preceded [publication](publish.log). The release contained 15 files and one generated manifest.
3. Zenodo's scheduled storage maintenance interrupted the [public readback](maintenance.log) after the first four files. I verified the previously downloaded files by hash and retrieved the rest after service returned.
4. The [public record and manifest checks](verification.log) cover the file list, Zenodo transport hashes, local SHA-256 and archive contents. I read the [PDF viewer's actual URL and DOI redirects](doi.log). The previewed PDF and the separate download both matched the reviewed copy. See [the remote file table](zenodo-files.tsv), [Zenodo SHA-256 manifest](SHA256SUMS.txt), [outer release checksums](archive.sha256) and [entry order](order.list).
5. I ran the downloaded archive on [Apple Silicon](download-replay.log) and [Linux ARM64](download-linux.log). On Linux I compared each packaged proof input, encoding and goal table to the full replay set and ran `window` again. I also rebuilt the [native checker on the Mac](download-mac-kernel.log) and replayed that bundle, including the root and statement checks. The Mac kernel uses an external executable hash. A misspelled bundle was refused. The [native study index](../../ym_studies/README.md) distinguishes shared methods from the proof sets assigned to each article.

## Independent checks

* [Short calculation and refusal cases](archive-spark.log) on the archive before upload. The [inspector receipt](../../../receipts/omega_inspector_ym_link_obstruction_checks.md) preserves the machine and negative-control details.
* [Core Lean 4.36.0](replay436.log), [core Lean 4.32.0](replay432.log) and [Mathlib companion](real432.log) rebuilt after unpacking. The logs list the printed dependencies of each theorem. Three deliberately false propositions were rejected. See [the inputs](../controls/Rejected.lean.in) and [the diagnostics](../controls/rejected.log).
* [Reproduction instructions](../REPRODUCE.md) give the precise assumptions and limitations. The paper is a preprint. The continuum Yang Mills mass gap remains open.
