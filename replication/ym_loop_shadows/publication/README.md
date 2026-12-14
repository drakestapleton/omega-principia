---
audit_metadata:
  scope: LoopShadows and LoopShadowsReal
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_107, broken_model: "The neighboring fraction exclusion still holds at denominator 107", refuted: true}
    - {name: neg_ctrl_equal, broken_model: "Equal weights have the same strict sign at both endpoints", refuted: true}
    - {name: neg_ctrl_curve, broken_model: "A nonzero curve with positive endpoint projections cannot have an interior zero", refuted: true}
    - {name: neg_ctrl_alias, broken_model: "Different nonzero vectors always have independent directions", refuted: true}
---

# Public checks for Paper 608

[Signed projections of paired winding responses](https://zenodo.org/records/25188834) is version 1.0.0, released on 14 December 2026. The [version DOI](https://doi.org/10.5281/zenodo.25188834) identifies this file set. The [concept DOI](https://doi.org/10.5281/zenodo.25188833) can follow later versions. The [Principia receipt](../../../paper/ym_loop_shadows.publication.json) records both identifiers.

## What ran

1. I submitted the calculation, outer translator and claim-specific Lean proof to the [nine official discovery gates](../discovery/fulfill_result.tsv). The first monitor check at intake covered provenance alone. The supplied proof replaced that provisional test. The proof file is named by the Collider during intake. Its contents match [LoopShadows.lean](../../../proofs/LoopShadows.lean). Gate 9 held the publication action for the final attachment list.
2. I inspected all five pages, checked the [two-column source](../discovery/layout.log) and repeated the [article build](article-rebuild.log) from the extracted ZIP. The rebuilt PDF matched the gate 7 PDF. The [publisher tests](self-test.log) and [rehearsal](publish-dry.log) preceded [publication](publish.log). The release contained 15 files and one generated manifest.
3. During sequential testing I found that a previous Lean search path could select [incompatible library headers](mixed-toolchains.log). The released guide clears the variable and isolates the second toolchain. All three guides passed in sequence after that change.
4. The [public record and manifest checks](verification.log) cover the file list, Zenodo transport hashes, local SHA-256 and archive contents. I read the [PDF viewer's actual URL and DOI redirects](doi.log). The previewed PDF and the separate download both matched the reviewed copy. See [the remote file table](zenodo-files.tsv), [Zenodo SHA-256 manifest](SHA256SUMS.txt), [outer release checksums](archive.sha256) and [entry order](order.list).
5. I ran the downloaded archive on [Apple Silicon](download-replay.log) and [Linux ARM64](download-linux.log). On Linux I compared each packaged proof input, encoding and goal table to the full replay set and ran `axis` again. I also rebuilt the [native checker on the Mac](download-mac-kernel.log) and replayed that bundle, including the root and statement checks. The Mac kernel uses an external executable hash. A misspelled bundle was refused. The [native study index](../../ym_studies/README.md) distinguishes shared methods from the proof sets assigned to each article.

## Independent checks

* [Short calculation and refusal cases](archive-spark.log) on the archive before upload. The [inspector receipt](../../../receipts/omega_inspector_ym_loop_shadows_checks.md) preserves the machine and negative-control details.
* [Core Lean 4.36.0](replay436.log), [core Lean 4.32.0](replay432.log) and [Mathlib companion](real432.log) rebuilt after unpacking. The logs list the printed dependencies of each theorem. Three deliberately false propositions were rejected. See [the inputs](../controls/Rejected.lean.in) and [the diagnostics](../controls/rejected.log).
* [Reproduction instructions](../REPRODUCE.md) give the precise assumptions and limitations. The paper is a preprint. The continuum Yang Mills mass gap remains open.
