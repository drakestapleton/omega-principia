# Registry replay through Paper 601

[Paper 601](../omega_immortal_wave1_kernel_omia/publication/README.md) brings the catalog to 605 records. Each of the four historical pairs at numbers 478, 589, 590 and 591 keeps its own identity. The sum of per-record proof counts is 82,890 with 5,667 reported controls. Shared proof files can contribute to more than one record.

## Replay the release

Run these commands from a clean checkout with the seeded compiler installed.

```sh
sh gate_all.sh --check-sums
sh gate_all.sh --suite om4d02_obstructions
sh gate_all.sh --suite omega_strand_congruence
sh gate_all.sh --suite omega_immortal_wave1_kernel_omia
sh sync_library.sh --test-capsules
```

The suite runner calls each verifier with its own option. The [Paper 600 mapping](../strand_congruence/INPUTS.sha256) preserves all 132 published hashes, including the exact release verifier under its archived name. The root verifier has since gained the reflection option. The archive contains an independent SHA-256 manifest.

The [first full check](prerelease.log.gz) ran with the 604-entry registry before the DOI was assigned. The post-release [Mac](full-mac.log.gz) and [Spark](full-spark.log.gz) runs used the 605-entry catalog. The hardware simulations in these tests do not establish GPU performance. Each run also tested the independent article builds and the release controls.

## Catalog and counts

* The [generator scan](inspector.log) and [catalog assertions](catalog.log) cover the actual generator. Both [Apple Silicon](capsule-tests.log) and [Linux AArch64](catalog-compiler.log) accepted 406,560 capsule bytes plus a four-byte command. Both rejected altered streams at every selected index, including index 604, with code 61 and no output.
* The 1,563,891-byte generator exceeds the 524,288-byte source limit of the local Omega MCP service. The call timed out. I compiled the complete source directly on Spark with the same compiler, SHA-256 `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3`. The small [MCP diagnostic](mcp.json) kept the verification logic, the identifier tables and the new entry, but replaced older card and record text. It checked refusal of a missing stream. The complete binary ran the positive and corruption tests.
* [catalog-check.om](catalog-check.om) reads [rf-numbers.in](rf-numbers.in). The header gives the 5,649 controls through Paper 599, the next two increments of ten and eight, and nine unused zero fields. Each remaining line gives the printed paper number, reported theorem count and library topic. The library topic counts differ from the research dashboard's pillar counts.
* [portfolio.om](portfolio.om) takes two decimal digits followed by a newline. Input `02` adds zero new silicon papers and two new self-play papers to the Paper 599 dashboard. Percentages use nearest basis points with ties rounded up. [RegistryShare.lean](RegistryShare.lean) proves the rounding bound and checks the three status shares. [Lean output](lean.log) lists the axioms. [Two wrong answers](Rejected.lean.in) were [rejected](rejected.log). The arithmetic checks do not certify the editorial topic assignments.
* The [Mac](registry-mac.log.gz) and [Spark](registry-linux.log.gz) logs give the tool and input hashes, totals and rejection codes. The [source checks](registry-inspector.log) and [MCP checks](mcp.json) cover both small units. The [browser check](browser.log) exercised Papers 599 and 601 by DOI and title, then tested the dashboard filter, reset and order.

## Link checks

The Omega Harness receipt linter checked `README.md` and `RECEIPT.md` in eleven disjoint URL groups. The first attempt at [one group](first-http-9.log) returned HTTP 500 for an older record. The isolated [HEAD and GET](check-24773159.log) both returned 200. All 656 distinct URLs then returned HTTP 200 in the [completed run](http.log), with zero lint errors. The checks include 611 distinct Zenodo record paths when the file suffix is removed. Historical release links remain available.
