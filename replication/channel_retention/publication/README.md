---
audit_metadata:
  paper_stem: channel_retention
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/ChannelRetention.lean
  lean_verified: true
  lean_public_theorems: 73
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_trade, broken_model: "An equal count guarantees preservation of the protected positions", refuted: true}
    - {name: neg_ctrl_parent_only, broken_model: "A success unique to the parent can be ignored", refuted: true}
    - {name: neg_ctrl_empty, broken_model: "An empty window passes by its scores alone", refuted: true}
    - {name: neg_ctrl_net, broken_model: "Equal totals preclude a lost hit", refuted: true}
    - {name: neg_ctrl_growth, broken_model: "A larger total precludes a lost hit", refuted: true}
    - {name: neg_ctrl_both, broken_model: "The two interventions ending at 114 must have the same loss count", refuted: true}
    - {name: neg_ctrl_keyword, broken_model: "The two keyword contexts give identical digit contrasts", refuted: true}
    - {name: neg_ctrl_cancel, broken_model: "Three selected rounded terms alone recover the measured total", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 11f8973b2ad22b23607de83cb4e3b9acf38454a2e5c76a76dbb7d2961c52ad57
  omh08_x0: "0xdee781d8866074d7"
  root_digest: "0xff72f177e40bf3bf"
---

# Release checks for Paper 610

[Paired Channel Erasure and Individual Retention](https://zenodo.org/records/25188329) is version 1.0.0 of [the concept](https://doi.org/10.5281/zenodo.25188328). The [publication response](../../../paper/channel_retention.publication.json) and [Discovery Board event](board.log) identify this specific release.

## What I verified

* I supplied the witness, claim proof and S9 program to the [nine gates](../discovery/fulfill_result.tsv) under `DISC-20261214-007`. The held run left the live submission to a single publisher. I checked the [article layout](layout.log), the [repository gate](gate-summary.log) and the [publisher controls](self-test.log). The [full gate log](repository-gate.log.gz) includes older papers under the same checkout. It records their original diagnostics.
* I checked the actual [dry run](publish-dry.log) and [publication](publish.log) with 19 payloads. The [public readback](verification.log) covers DOI resolution, the default preview, the metadata and all 20 files. The 19 payloads matched both the [downloaded manifest](SHA256SUMS.txt) and the local release inputs. The manifest does not hash itself.
* I rebuilt the downloaded TeX and compared the rendered pages. [The comparison](render-diff.log) covers every page at 120 dpi, plus the extracted text. I retained the [typesetting log](article-rebuild.log.gz).
* I compared the [package order](order.list) and ran [the guide](../REPRODUCE.md) on the [repository files](guide-pre.log), the [unpacked release](guide-zip.log) and the [public download](guide-public.log). I replaced scratch directory names in these logs. Compare the export and proof digest pairs [before packaging](pre.sha), [from the archive](zip.sha) and [from Zenodo](public.sha) with the [original export](../export/436.transcript).

## Scope

I proved equality of two ways of erasing an attention coordinate in an integer projection. In a separate physical check on one CPU15M block all 32 pairs agreed. Twelve of 17 edits that lowered mean cross entropy lost prior hits. I rejected both distinct M13 transfers on the same 54,272 development labels. Math lost 13 and gained 13. Physics lost five and gained six. The archive keeps the complete window and change ledgers, the failed restorations and the assumptions behind the scalar bound.

Lean checked 73 named results. I also checked the [dependency report](../checks/spark.axioms), [false statements](../invalid.lean.in), [compiler diagnostics](../checks/spark.invalid) and [strict inspections](../../../receipts/omega_inspector_channel_retention_checks.md). The later Evidentia profile passed the [4.33.1 export](../export/433.transcript) and refused the [4.36.0 export](../export/436.transcript) with status 75. The earlier kernel accepted both. The three physical hosts ran on CPUs. The x86-64 replay used QEMU.

[Download the replication ZIP](https://zenodo.org/records/25188329/files/02-ChannelRetention-Replication.zip?download=1) and check its SHA-256 before unpacking.

```text
5ae801d7e9eef7bd26fd7c4682cc963d39fed01b04b90189c47222902d35d6f8  02-ChannelRetention-Replication.zip
```
