---
audit_metadata:
  paper_stem: qwen4_router_replay
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/RouterReplay.lean
  lean_verified: true
  lean_public_theorems: 43
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_eight, broken_model: "Eight leaders before the removal always protect a top eight test", refuted: true}
    - {name: neg_ctrl_tied, broken_model: "The ID of a tied competitor is immaterial", refuted: true}
    - {name: neg_ctrl_omit, broken_model: "Dropping a higher competitor leaves the rank unchanged", refuted: true}
    - {name: neg_ctrl_unsigned, broken_model: "Negating a positive contribution can leave its score unchanged", refuted: true}
    - {name: neg_ctrl_union, broken_model: "The two changed counts can be added without subtracting their intersection", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 488508a33ebbbacf39595f46981d8b997fbec677e0b08243aea7ef9b669bc0ce
  omh08_x0: "0xce4c0c84c052a6bf"
  root_digest: "0x7d34fbcaf5652c26"
---

# Release checks for Paper 609

[When Can a Router Reuse a Single Row Test?](https://zenodo.org/records/25188254) is version 1.0.0 of [the concept](https://doi.org/10.5281/zenodo.25188253). The [publication response](../../../paper/qwen4_router_replay.publication.json) and [Discovery Board event](board.log) identify this specific release.

## What I verified

* I supplied the witness, claim proof and S9 program to the [nine gates](../discovery/fulfill_result.tsv) under `DISC-20261214-006`. The held run left the live submission to a single publisher. I checked the [article layout](layout.log), the [repository gate](gate-summary.log) and the [publisher controls](self-test.log). The [full gate log](repository-gate.log.gz) includes older papers under the same checkout. It records their original diagnostics.
* I checked the actual [dry run](publish-dry.log) and [publication](publish.log) with 19 payloads. The [public readback](verification.log) covers DOI resolution, the default preview, the metadata and all 20 files. The 19 payloads matched both the [downloaded manifest](SHA256SUMS.txt) and the local release inputs. The manifest does not hash itself.
* I rebuilt the downloaded TeX and compared the rendered pages. [The comparison](render-diff.log) covers every page at 120 dpi, plus the extracted text. I retained the [typesetting log](article-rebuild.log.gz).
* I compared the [package order](order.list) and ran [the guide](../REPRODUCE.md) on the [repository files](guide-pre.log), the [unpacked release](guide-zip.log) and the [public download](guide-public.log). I replaced scratch directory names in these logs. Compare the export and proof digest pairs [before packaging](pre.sha), [from the archive](zip.sha) and [from Zenodo](public.sha) with the [original export](../export/436.transcript).

## Scope

I proved when a one-row decision survives edits to its competitors. The top-eight test needs nine unchanged leaders in the worst case when the tested row counts toward the bound. For Qwen4-35B-A3B-FP8 I recorded 69,689 changes of first place or top-eight membership in 33,554,432 one-sign tests on 64 forms. I also compared three chosen signs on a separate 512-rank panel. The archive includes the masks, physical address directory, paired CPU times and a synthetic checkpoint fixture.

Lean checked 43 named results. I also checked the [dependency report](../checks/spark.axioms), [false statements](../invalid.lean.in), [compiler diagnostics](../checks/spark.invalid) and [strict inspections](../../../receipts/omega_inspector_qwen4_router_replay_checks.md). The later Evidentia profile passed the [4.33.1 export](../export/433.transcript) and refused the [4.36.0 export](../export/436.transcript) with status 75. The earlier kernel accepted both. The three physical hosts ran on CPUs. The x86-64 replay used QEMU.

[Download the replication ZIP](https://zenodo.org/records/25188254/files/02-RouterReplay-Replication.zip?download=1) and check its SHA-256 before unpacking.

```text
57a2c7b160a2a3d4beabce25c3a59e379714cde5a49cab178ca70ca12ae72f70  02-RouterReplay-Replication.zip
```
