# Registry replay through Paper 602

[Paper 602](../artisan_symbolic_probes/publication/README.md) brings the catalog to 606 records. The printed numbers 478, 589, 590 and 591 still each have two distinct papers. The sum of per-record proof counts is 83,040, including 5,679 reported controls. Some records share proofs.

## Reproducing the checks

From a clean checkout with the seeded compiler installed, run the following commands.

```sh
sh gate_all.sh --check-sums
sh gate_all.sh --suite om4d02_obstructions
sh gate_all.sh --suite omega_strand_congruence
sh gate_all.sh --suite omega_immortal_wave1_kernel_omia
sh gate_all.sh --suite artisan_symbolic_probes
sh sync_library.sh --test-capsules
```

The [first full check](prerelease.log.gz) exercised the new comparison and the previous 605 records. The [Mac](full-mac.log.gz) and [Spark](full-spark.log.gz) runs repeated the checks with 606 entries. Both used CPU simulation where applicable. The Paper 600 mapping still preserves the hashes of all its original files including the historical verifier.

## Catalog

* The [generator scan](inspector.log) covers the complete source. [Apple Silicon](capsule-tests.log) and [Linux AArch64](catalog-compiler.log) both accepted 407,232 bytes of capsules plus a four-byte command. The first comparison included the host-specific compiler paths. Comparing the actual test lines gave identical results for the positive case and every corruption, including index 605. Each corruption produced zero bytes of output and code 61.
* The 1,566,168-byte source exceeds the 524,288-byte input limit of the local Omega MCP. I compiled the full source directly with the [pinned compiler](catalog-compiler.log) on Spark and the native compiler on Apple Silicon. The [MCP diagnostic](mcp.json) replaces earlier card and record literals while keeping the verification logic, identifiers, header and new entry. The diagnostic checked rejection of missing input. The two full builds exercised the whole library.
* [ap-numbers.in](ap-numbers.in) adds the twelve controls of Paper 602 to the 5,667 through Paper 601. The remaining fields on its first line are zero. Each subsequent line records a printed number, reported theorem count and library topic. They were matched to the generator and to [the resulting metadata](catalog.log).
* The [catalog checker](../registry_replay_601/catalog-check.om) reads that file. The [portfolio check](../registry_replay_601/portfolio.om) reads `03` and one newline, adding three self-play papers to the Paper 599 snapshot. Its research pillars differ from the library topics. [RegistryShare](../registry_replay_601/RegistryShare.lean) supplies the rounding lemma used to interpret [the new totals](Counts602.lean). The [Lean run](lean.log) lists dependencies. The [false cases](Rejected.lean.in) both [failed](rejected.log).
* [Mac](registry-mac.log.gz) and [Spark](registry-linux.log.gz) report source hashes, inputs, outputs and failures. Both small units passed [Inspector](registry-inspector.log). The [browser checks](browser.log) exercised Papers 599, 601 and 602 by title and DOI, then checked filters, ordering and reset.

## Public links

I used the Omega Harness receipt linter on `README.md` and `RECEIPT.md` in disjoint groups. Zenodo rate-limited [the first pass](first-http.log.gz). After I spaced out the groups, [one older record](second-http-1.log) returned HTTP 500. Its [isolated checks](check-24848111.log) returned 200 on both HEAD and GET. A [further attempt](third-http-1.log) in that group received four 500 responses. I rechecked [24766421](isolated-24766421.log), [24812371](isolated-24812371.log), [24813891](isolated-24813891.log) and [24848111](isolated-24848111.log) individually. Each HEAD and GET returned 200. I split that group by the last two digits. Three smaller groups ([11](first-11.log), [21](first-21.log) and [91](first-91.log)) still had intermittent failures. I checked all nineteen URLs in those groups individually with the same linter. The [completed check](http.log) covers 657 distinct URLs, all HTTP 200 with zero lint errors. Removing file suffixes gives 612 Zenodo record paths, including historical versions.
