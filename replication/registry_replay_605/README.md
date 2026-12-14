# Registry replay through Paper 605

[Paper 605](../replay_requests/publication/README.md) brings the library to 609 records. The printed numbers 478, 589, 590 and 591 still each have two distinct papers. Summing each record's declaration count gives 83,359, including 5,716 reported controls. Some records share the same proofs.

## Replaying a clean checkout

```sh
sh gate_all.sh --check-sums
sh gate_all.sh --suite om4d02_obstructions
sh gate_all.sh --suite omega_strand_congruence
sh gate_all.sh --suite omega_immortal_wave1_kernel_omia
sh gate_all.sh --suite artisan_symbolic_probes
sh gate_all.sh --suite sorting_interval_counts
sh gate_all.sh --suite weighted_batch_schedules
sh gate_all.sh --suite replay_requests
sh sync_library.sh --test-capsules
```

The [prerelease run](prerelease.log.gz) checked the new article alongside 608 catalog entries. The [Mac](full-mac.log.gz) and [Spark](full-spark.log.gz) logs cover the updated 609 entries. Both used CPU simulation where applicable. The typesetting run covers a batch of 163 manuscripts and separate checks for Papers 600 through 605.

## Catalog

* The [generator scan](inspector.log) covers all 1,572,571 bytes. [Apple Silicon](capsule-tests.log) and [Linux AArch64](catalog-compiler.log) both accepted the 409,248 bytes of capsules plus a four-byte command. Their positive and negative cases agreed. Each corruption, including index 608, returned code 61 with no output. The two log headers use relative checkout paths.
* The complete generator exceeds the 524,288-byte input limit of the local Omega MCP. I compiled the full source directly with that same pinned Linux compiler and with the Mac compiler. The [MCP diagnostic](mcp.json) keeps the verification code, lookup tables and new entry but shortens earlier card and record literals. It checks the missing-capsule refusal. The [catalog replay](catalog.log) and the two full runs above cover every entry.
* [rq-numbers.in](rq-numbers.in) adds thirteen controls to 5,703. Each later line gives a printed number, a declaration count and a library topic. The [catalog checker](../registry_replay_601/catalog-check.om) consumes this file. The [portfolio checker](../registry_replay_601/portfolio.om) reads `15` and one newline, adding one systems paper and five self-play papers to the snapshot through Paper 599. Its research pillars differ from the library topics. [RegistryShare](../registry_replay_601/RegistryShare.lean) supplies the rounding lemma for [the totals](Counts605.lean).
* [Mac](registry-mac.log.gz) and [Spark](registry-linux.log.gz) retain inputs, outputs, control failures and hashes. Both small units passed [Inspector](registry-inspector.log). The [Lean log](lean.log) lists dependencies. Both [false statements](Rejected.lean.in) were [rejected](rejected.log). The [browser run](browser.log) exercised Papers 599, 601, 602, 603, 604 and 605 by title and DOI, then checked the filters, order and reset.

## Links

I checked `README.md` and `RECEIPT.md` with the Omega Harness receipt linter. The [first pass](first-http.log.gz) covers disjoint URL groups. The static checks passed. One Hexagon link returned HTTP 500. A [second linter check](second-http.log) and a [direct GET](gets.log) both returned HTTP 200. The [successful probes](http.log) retain one HTTP 200 result for each of the 660 direct links. I also checked [nine parent pages](parent-pages.log) for records the documents link to through individual files.

The 609 entries are the sealed library in this revision. An author search includes earlier and separately released work. A stable DOI and its concept history identify a publication. Use the exact file hash when comparing two capsules.
