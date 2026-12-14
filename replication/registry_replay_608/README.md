---
audit_metadata:
  scope: RegistryShare and Counts608
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: "Rejected.lean.in line 4", broken_model: "stale pillar share", rejected: true}
    - {name: "Rejected.lean.in line 5", broken_model: "stale frame length", rejected: true}
    - {name: "Rejected.lean.in line 6", broken_model: "double counted companion statements", rejected: true}
---

# Registry replay through Paper 608

[Three Yang-Mills studies](../ym_studies/README.md) bring the sealed library to 612 records. The printed numbers 478, 589, 590 and 591 each identify two different papers. I use the record ID and DOI to distinguish them. The sum of the reported core declaration counts is 83,421, including 5,728 controls. Some papers share proofs.

The three new papers contribute 62 core declarations, including twelve controls. I report the fourteen companion statements separately. The [scope table](../ym_studies/scope.tsv) separates what the native proofs check from the other arguments each result needs. The publication receipts for [606](../ym_link_obstruction/publication/README.md), [607](../ym_transfer_windows/publication/README.md) and [608](../ym_loop_shadows/publication/README.md) cover the official gates, deposited files, previews and checks of the downloaded archives.

## Replay from the repository root

```sh
sh gate_all.sh --check-sums
sh gate_all.sh --suite ym_link_obstruction
sh gate_all.sh --suite ym_transfer_windows
sh gate_all.sh --suite ym_loop_shadows
sh verify_node.sh --yang-series
sh sync_library.sh --test-capsules
```

* I ran the full gate on [Mac](preflight-mac.log.gz) and [Spark](preflight-spark.log.gz) with all three new manuscripts and the previous 609 records. The [final Spark run](full-spark.log.gz) used the Principia compiler with digest beginning `6ac2b1e7` and all 612 records. It rebuilt the 163 manuscripts on the batch list and tested each new article separately. All three passed the layout check with zero overfull boxes.
* On [Mac](scoped-mac.log) and [Linux](scoped-linux.log) I ran the three individual suites and tested a request for an unknown suite. The [host runs](hosts.log.gz) cover Apple Silicon, Spark and Raspberry Pi 5. The last two produced identical series logs. The file lists both hashes and stores those bytes once. The twelve capsule digests agree across the three hosts. The separate x86 checks in the articles' machine logs used QEMU.
* I checked out the release input `c1adb2a56b4137a9c8d64fa1da12eadefa99d1a1` in a clean directory. Its [integrity log](input-integrity.log) records 53 manifests, 12,813 pinned artifacts and the regenerated library hashes. The source revision in the dashboard identifies that input. The [repeat series run](series.log) begins with the compiler digest. Its remaining bytes match the earlier pin-series hash in the host log. See also the [snapshot controls](snapshot.log) and [Cortex supply checks](cortex-supply.log).

In a disposable copy I replaced one file at a time with the corresponding file from another study. The [substitution test](substitution.log) covers a core proof, input manifest, control output, capsule and TeX source for each paper. All fifteen substitutions failed. Each study passed again with its original files. I shortened temporary paths in the transcripts.

## What I checked in the catalog

1. [Inspector](inspector.log) reported one register warning, no spills and a clean verdict. [Mac](compiler-mac.log) and [Linux](compiler-linux.log) compiled the full 1,580,003 byte generator. They accepted 411,264 bytes of capsules, or 411,268 bytes with the command. Every tested corruption, including indices 609, 610 and 611, returned 61 with empty output. The HTML, catalog, search script and stylesheet had identical [Mac](catalog-mac.log) and [Linux](catalog-linux.log) hashes.
2. The full Omega MCP request [timed out after 300 seconds](mcp.json). A shorter diagnostic kept the verification code and new entries and refused missing input. [Seven diagnostic compilations](parts-mcp.json) between them retained all 1,836 original card and record literals. The two direct builds above check the complete program together.
3. I aligned each `h_p` card by its numeric index with the corresponding JSON record before pairing printed numbers, declaration counts and topics. The [earlier projection](../registry_replay_605/rq-numbers.in) used different orders for cards and counts. The totals survived that mismatch, but the individual pairs could be wrong. In the [current input](ym-numbers.in) the first line adds four controls per article to 5,716. Subsequent lines give one triple per record for the [catalog checker](../registry_replay_601/catalog-check.om). The library topic lists 163 Yang-Mills papers.
4. [The portfolio counter](shares608.om) takes the digit `3` and a newline. It adds three articles to the research pillar, bringing that pillar to 172. The dashboard groups 216 active, 103 paused and 293 archived entries. [Mac](registry-mac.log.gz) and [Linux](registry-linux.log.gz) retain the counts, hashes and rejection cases. The [independent arithmetic checks](Counts608.lean) use [RegistryShare](../registry_replay_601/RegistryShare.lean). See the [dependency list](lean.log) and the [rejection](rejected.log) of [three false claims](Rejected.lean.in).
5. In the [recent feed](feed.in), `Y` means Yang-Mills, `A` closed loop AI, `S` silicon and `B` both AI and silicon. [The counter](feed608.om) finds 42 papers, with 22 in Yang-Mills, 10 in AI and 12 in silicon. Two belong to both AI and silicon. The [Mac](feed-mac.log) and [Linux](feed-linux.log) controls include unknown letters, a missing newline and overlong input.
6. The [local browser check](browser.log) matched each new paper once by title and once by DOI number. I checked the expanded details, six links per record, the topic filter, an empty result, the reset and the recent feed.

## Public links

I ran the Omega Harness receipt linter on README.md and RECEIPT.md. I extended the [static checks](static-check.log) to the three Inspector receipts and five evidence guides. Those guides initially linked to the logs without listing the proof dependencies and control outcomes in their own headers. I added the checked dependency unions and the controls. The [guide links](guides.log) include both DOI forms for each paper. The first network pass returned HTTP 200 for 385 of 663 addresses, HTTP 429 for 269 and HTTP 500 for nine. I kept the [full probe history](probes.log.gz) and retried the outstanding links in smaller groups.

The [successful probes](http.log) cover exactly the 663 original addresses. Each returned HTTP 200 at least once. I also checked [nine record pages](parent-pages.log) for individually linked files. The last outstanding link, the [Paper 595 PDF](score.log), passed a repeat probe and a byte comparison with the archived PDF.

The library count describes this revision. A search by author can include additional works. Use the version DOI and file hashes for an exact comparison.
