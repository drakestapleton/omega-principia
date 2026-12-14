# Registry replay through Paper 603

[Paper 603](../sorting_interval_counts/publication/README.md) brings the library to 607 records. The printed numbers 478, 589, 590 and 591 still each have two distinct papers. Summing each record's declaration count gives 83,157, including 5,691 reported controls. Some records share the same proofs.

## Replaying a clean checkout

```sh
sh gate_all.sh --check-sums
sh gate_all.sh --suite om4d02_obstructions
sh gate_all.sh --suite omega_strand_congruence
sh gate_all.sh --suite omega_immortal_wave1_kernel_omia
sh gate_all.sh --suite artisan_symbolic_probes
sh gate_all.sh --suite sorting_interval_counts
sh sync_library.sh --test-capsules
```

The [prerelease run](prerelease.log.gz) checked the new article alongside 606 catalog entries. The [Mac](full-mac.log.gz) and [Spark](full-spark.log.gz) logs cover the updated 607 entries. Both used CPU simulation where applicable. The gate now counts its typesetting arguments. There are 163 manuscripts in its batch and separate checks for Papers 600 through 603. The old message quoted 150 regardless of the number of inputs.

## Catalog

* The [generator scan](inspector.log) covers all 1,568,331 bytes. [Apple Silicon](capsule-tests.log) and [Linux AArch64](catalog-compiler.log) both accepted the 407,904 bytes of capsules plus a four-byte command. Their positive and negative cases agreed. Each corruption, including index 606, returned code 61 with no output. The two log headers use relative checkout paths.
* The complete generator exceeds the 524,288-byte input limit of the local Omega MCP. I compiled the full source directly with that same pinned Linux compiler and with the Mac compiler. The [MCP diagnostic](mcp.json) keeps the verification code, lookup tables and new entry but shortens earlier card and record literals. It checks the missing-capsule refusal. The [catalog replay](catalog.log) and the two full runs above cover every entry.
* [sq-numbers.in](sq-numbers.in) adds twelve controls to 5,679. Each later line gives a printed number, a declaration count and a library topic. The [catalog checker](../registry_replay_601/catalog-check.om) consumes this file. The [portfolio checker](../registry_replay_601/portfolio.om) reads `04` and one newline, adding four self-play papers to the snapshot through Paper 599. Its research pillars differ from the library topics. [RegistryShare](../registry_replay_601/RegistryShare.lean) supplies the rounding lemma for [the totals](Counts603.lean).
* [Mac](registry-mac.log.gz) and [Spark](registry-linux.log.gz) retain inputs, outputs, control failures and hashes. Both small units passed [Inspector](registry-inspector.log). The [Lean log](lean.log) lists dependencies. Both [false statements](Rejected.lean.in) were [rejected](rejected.log). The [browser run](browser.log) exercised Papers 599, 601, 602 and 603 by title and DOI, then checked the filters, order and reset.
* The receipt sections for Papers 601 and 602 now follow Paper 600. Their text and evidence links are unchanged.

## Links

I checked `README.md` and `RECEIPT.md` with the Omega Harness receipt linter. The [first pass](first-http.log.gz) covers disjoint URL groups. The static checks passed, and 21 older Zenodo links returned HTTP 500 or 504. Every affected link passed a [targeted linter check](second-http.log) and a [direct GET](gets.log). The GET of 24897687 took a second attempt after HTTP 500. The [successful probes](http.log) retain one actual HTTP 200 line for each of the 658 unique URLs, including every Zenodo record referenced in the two documents.
