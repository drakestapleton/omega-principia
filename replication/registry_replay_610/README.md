---
audit_metadata:
  scope: "Library release through Paper 610"
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: "TallyBad.lean.in", broken_model: "The old frame size fits 614 papers", rejected: true}
    - {name: "TopicsBad.lean.in", broken_model: "A stride of 1024 permits both endpoints", rejected: true}
    - {name: "CoverageBad.lean.in", broken_model: "A matching number of links implies matching lists", rejected: true}
---

# Registry replay through Paper 610

I added [the Qwen4 router study](../qwen4_router_replay/publication/README.md) and [the channel erasure study](../channel_retention/publication/README.md) after the three Yang-Mills papers. Each publication directory has the public file list, the proof exports and the observations needed for the replay. The archive links and input hashes refer to version 1.0.0.

I assembled the reader and synthetic fixture from review revision `17a2c3f2d19081f730eb5e4018585891bdf8b320` of omega-mv with its Makefile. [Both source files](logs/intake-source.log) matched `wSearch.om` and `wSynthetic.om` from the public ZIP byte for byte. Its separate `Offline.mk` builds the already assembled inputs. The revision identifies the source snapshot under review.

I [compared both extracted ZIPs](logs/standalone.log) with this release. All 208 and 636 files passed the downloaded manifests. After mapping the numbered PDF and TeX filenames and the reproduction guides to their repository paths, 206 and 634 files matched here. Two shared scripts in the repository also support the three Yang-Mills studies added in parallel. I compared the entire stdout of each archive replay with its integrated Collider run on the Mac. Both pairs were byte-identical. Mixing either study with a Yang-Mills command returned status 2.

## What I checked

I tested the temporary combined tree at `79f58bb1e75dfe4147dde5c5deb663b7e946bf8e` before adding these logs. The [input manifests](logs/manifest-full.log) covered 55 lists and 14,441 entries. Each build used a separate checkout because the historical batch rewrites PDFs. The [Spark log](logs/gate-spark.log.gz) records the 163 batch PDFs and the additional manuscript checks. I fixed the two creation timestamps to the values in the public PDFs. Tectonic 0.17.0 on Spark then reproduced the PDFs byte for byte. I checked the [searchable card changes](logs/build-final.log) in a [second Spark build](logs/gate-final.log.gz) at `4adbd262ad25ebb886676db4f26c536a06e67e94`. The combined review ID denotes a temporary checkout. The public history includes the article files and the generator revision.

### One platform difference

The [first Mac run](logs/gate-mac-first.log.gz) stopped at a byte comparison for Paper 609. The [isolated test](logs/mac-pdf.log) showed that Paper 610 reproduced exactly. I built 609 twice on this Mac using Tectonic 0.17.0, once from the repository and once from the downloaded TeX. The two Mac renders matched exactly. At 120 dpi the first two pages matched the public PDF. I inspected the changed third page. Its text, links, fonts, line breaks and vertical word coordinates agreed. A [comparison of word boxes](logs/positions.diff.gz) showed a horizontal spacing difference. I kept the original Zenodo PDF and source.

The [render log](logs/position-audit.log) records this comparison. I used `pdftotext -layout`, `pdffonts`, `pdfinfo -url`, and `pdftotext -bbox`. For the check marked `nox`, I removed only the xMin and xMax attributes from both word lists. The remaining bytes matched. I rendered the pages separately with `pdftoppm -r 120` and compared the PNGs. Checkout paths in build logs are abbreviated.

The gate checks the exact source and deposited PDF hashes. For Paper 609 on Apple Silicon only, it also recognizes the specific digest of the reproducible second render. The [controls](logs/pdf-controls.log) reject a change to any of the three files and reject the Mac variant on other targets. I ran the full gate on [Mac](logs/gate-mac.log.gz) and [Spark](logs/gate-linux.log.gz) at `447c732280f137c3bc5e544e76ed4ec6771e3201`.

### Library and research views

I compared the release with `26d1a33d0ffa45b879a3dff3f5aaa71b23ab50c3`. The [preservation check](logs/integrity-release.log) found identical HTML for the 612 earlier cards and identical ordered records after compact JSON serialization. Each new card appeared once with six links. The [generator](../../src/omsci_library_gen.om) verifies all 614 ordered capsules. The [test stream](logs/capsules.log) includes a one-bit change in each new slot. Both mutations returned 61 and emitted no output. The 614 records run through Paper 610 because 478, 589, 590 and 591 each have a second historical identifier. The [catalog](audit/current.catalog.out) has 83,537 per-paper Lean results and 5,741 controls. I carried forward the prior reported controls and added the controls for the new papers. I did not count the proofs in this directory as paper theorems.

The [topic recount](audit/current.topic.out) puts 77 papers in Systems & AI. I checked the actual section and card tags, including historical suffixes, and corrected the search pills, section counts and browse links. The [research categories](audit/portfolio.next.out) use a separate classification. I also checked [snapshot selection](logs/reader-test.log) and the [14 Cortex supply capsules](logs/supply.log).

## Replay the checks

Run these commands at the repository root. Use a clean temporary checkout for the last command.

```sh
set -eu
sh gate_all.sh --suite qwen4_router_replay
sh gate_all.sh --suite channel_retention
sh gate_all.sh --check-sums
sh sync_library.sh --test-capsules
bash scripts/test_library_snapshot.sh
sh gate.sh
```

The [Mac](logs/native-mac.log) and [Spark](logs/native-spark.log) logs give the input source hashes, binary hashes, results and negative controls. I used the Mac compiler `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72` with target `a64macos` and ad hoc signing. The pinned Linux compiler at Omega revision `6c562dd1` has SHA-256 `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3`. Its outputs for all four small units matched the Omega MCP digests in [audit](audit/). For the full generator I used the compilers directly on both hosts. The 1,584,343-byte source exceeded the MCP input limit. The [smaller MCP input](audit/generator-final.om.gz) retained the executable code and both new cards, replacing older per-paper string literals with placeholders. Its [MCP digest](logs/generator-final.mcp.json) matched the pinned Linux binary. I compared the complete generated JSON, HTML, CSS and search script on the [Mac](logs/build-mac.log) and [Spark](logs/build-final.log) full builds.

From this directory on AArch64 Linux with the pinned compiler selected in `OMC`, I can replay the archived inputs as follows.

```sh
set -eu
out=$(mktemp -d)
for unit in catalog topics portfolio coverage
do
  "$OMC" <"audit/$unit.om" >"$out/$unit"
  chmod +x "$out/$unit"
done
"$out/catalog" <audit/current.catalog.tsv | cmp - audit/current.catalog.out
"$out/topics" <audit/current.topic.tsv | cmp - audit/current.topic.out
"$out/portfolio" <audit/portfolio.next.in | cmp - audit/portfolio.next.out
paste audit/links.txt audit/http200.txt | "$out/coverage" | cmp - logs/coverage.out
```

The two `current` tables come from the generated JSON and HTML. The projection starts at the 609-record snapshot through Paper 605. The [formal checks](logs/formal.log) cover the counter arithmetic, suffix separation, bounds and ordered comparison under an injective ordering of URLs. They do not prove the HTTP client, parser or compiler correct. Lean 4.36.0 rejected all three altered statements. The native Evidentia checker accepted the three sets of linear bounds without axioms and rejected each truncated certificate.

## Link verification

I ran the [receipt linter](logs/lint-reviewing.log) on the articles and the two repository documents. I [repeated the static checks](logs/static.log) with this report included. The [URL log](logs/http.log.gz) preserves the first failures and paced retries, including the additional links from the preceding release. I compared the [complete URL list](audit/links.txt) from the Harness extractor against the [distinct HTTP 200 results](audit/http200.txt). The two sorted lists matched at all 667 positions across the runs. The checker rejects duplicates, omissions and short inputs. This is a point-in-time observation. I checked file contents separately against the public manifests. All [12 links on the two cards](logs/card-http.log) returned HTTP 200. I compared [the ten linked downloads](logs/card-files.log) byte for byte with the archived files and checked the preview PDF on both records. The [DataCite readback](logs/datacite.log) lists both version DOIs as findable preprints. I checked the titles, version, author identifier, license and parent DOIs against the release metadata.
