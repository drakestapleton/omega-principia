---
audit_metadata:
  scope: TransferWindows and TransferWindowsReal
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_eighth, broken_model: "The eighth reading preserves the moment equality", refuted: true}
    - {name: neg_ctrl_drop_tail, broken_model: "The seven atoms of the second table already have the full mass", refuted: true}
    - {name: neg_ctrl_equal_atoms, broken_model: "The atomic parts agree at the first power before the tail correction", refuted: true}
    - {name: neg_ctrl_extend, broken_model: "Equality persists through degree seven", refuted: true}
---

# Public checks for Paper 607

[Moment matching in finite observation windows](https://zenodo.org/records/25188446) is version 1.0.0, released on 14 December 2026. The [version DOI](https://doi.org/10.5281/zenodo.25188446) identifies this file set. The [concept DOI](https://doi.org/10.5281/zenodo.25188445) can follow later versions. The [Principia receipt](../../../paper/ym_transfer_windows.publication.json) records both identifiers.

## What ran

1. I submitted the calculation, outer translator and claim-specific Lean proof to the [nine official discovery gates](../discovery/fulfill_result.tsv). The first monitor check at intake covered provenance alone. The supplied proof replaced that provisional test. The proof file is named by the Collider during intake. Its contents match [TransferWindows.lean](../../../proofs/TransferWindows.lean). Gate 9 held the publication action for the final attachment list.
2. I inspected all four pages, checked the [two-column source](../discovery/layout.log) and repeated the [article build](article-rebuild.log) from the extracted ZIP. The rebuilt PDF matched the gate 7 PDF. The [publisher tests](self-test.log) and [rehearsal](publish-dry.log) preceded [publication](publish.log). The release contained 15 files and one generated manifest.
3. The first upload was [interrupted](upload-interrupted.log) during the storage maintenance window. I checked the matching draft and used [the recovery path](resume-dry.log). The publisher verified its existing files before resuming. Both attempts used the same deposition.
4. The [public record and manifest checks](verification.log) cover the file list, Zenodo transport hashes, local SHA-256 and archive contents. I read the [PDF viewer's actual URL and DOI redirects](doi.log). The previewed PDF and the separate download both matched the reviewed copy. See [the remote file table](zenodo-files.tsv), [Zenodo SHA-256 manifest](SHA256SUMS.txt), [outer release checksums](archive.sha256) and [entry order](order.list).
5. I ran the downloaded archive on [Apple Silicon](download-replay.log) and [Linux ARM64](download-linux.log). On Linux I compared each packaged proof input, encoding and goal table to the full replay set and ran `law` again. I also rebuilt the [native checker on the Mac](download-mac-kernel.log) and replayed that bundle, including the root and statement checks. The Mac kernel uses an external executable hash. A misspelled bundle was refused. The [native study index](../../ym_studies/README.md) distinguishes shared methods from the proof sets assigned to each article.

## Independent checks

* [Short calculation and refusal cases](archive-spark.log) on the archive before upload. The [inspector receipt](../../../receipts/omega_inspector_ym_transfer_windows_checks.md) preserves the machine and negative-control details.
* [Core Lean 4.36.0](replay436.log), [core Lean 4.32.0](replay432.log) and [Mathlib companion](real432.log) rebuilt after unpacking. The logs list the printed dependencies of each theorem. Three deliberately false propositions were rejected. See [the inputs](../controls/Rejected.lean.in) and [the diagnostics](../controls/rejected.log).
* [Reproduction instructions](../REPRODUCE.md) give the precise assumptions and limitations. The paper is a preprint. The continuum Yang Mills mass gap remains open.
