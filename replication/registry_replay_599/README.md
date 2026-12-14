# Registry replay through paper 599

The [catalog](../../docs/library.json) has 603 records through paper 599. The historical pairs with numbers 478, 589, 590 and 591 keep their DOIs and printed numbers. Each has its own record ID and HTML anchor. The [Yang series](../../experiments/yang_series/README.md) has nine entries. The last two additions are [Conductor](../../receipts/omega_inspector_omega_conductor_zero_baseline_rank1_checks.md) and [OM4D02](../om4d02_obstructions/publication/README.md).

## Check the records

Run these commands from the repository root in a clean checkout.

```sh
sh gate_all.sh --check-sums
sh sync_library.sh --test-capsules
sh gate_all.sh --suite om4d02_obstructions
sh verify_node.sh --yang-series
```

## Release checks

The [Mac run](full-mac.log.gz) and the [Spark run](full-spark.log.gz) contain the complete output of `sh gate.sh`, compressed with gzip. Both completed the full CPU gate and built the 150 gate PDFs. These runs exercised the SM121 examples in simulation only. The physical GB10 workload has status `NOT_RUN` for both.

I ran the receipt linter on README.md and RECEIPT.md in disjoint batches to respect Zenodo's request limit. One batch covered the links outside the numeric record groups. The other ten grouped records by their final digit. Together the [reports](http.log) cover all 650 distinct links exactly once. Each returned HTTP 200.

The catalog test supplies 603 capsules in order and mutates the stage index in selected slots, including the final one. Each altered stream must fail with exit 61 and empty output. See [capsule-tests.log](capsule-tests.log). The [Mac](yang-mac.log), [Spark](yang-spark.log) and [Pi 5](yang-pi5.log) replays give a digest for every Yang paper.

The catalog source exceeded the MCP server's 524,288-byte input limit. I compiled the full source on Spark with the server's own seeded compiler, compared its binary with the harness build and ran the catalog tests. The [compiler log](catalog-compiler.log) gives the hashes. Apple Silicon produced the same HTML and JSON. A smaller MCP diagnostic used blank text for the earlier articles while retaining the complete functions and new entries. The full source builds supply the release evidence.

## Legacy checksum repair

On Apple Silicon, all six witnesses in [base.log](base.log) exited 61 on `CAPS` at revision `4d732ad26b8467e20e37e22a3aaab99b2b0b74cb`. The [pinned Linux runs](six-spark.log) reproduced the archived capsules from that revision. The fix writes the ten-step checksum in the same prefix form used by the other witnesses. It applies in the builder, verifier and test that recomputes the chain after a deliberate mutation. No archived capsule changed.

The [Mac comparison](native.log) records both the diagnostic with empty input tables and the full calculation. The first Inspector result for a capsule in each block is the diagnostic. The second uses the published file. The final `MATCH` requires byte equality of the complete run with that file.

## Permutation checks

Two old permutation routines called themselves. Each now iterates over the bounded words in lexicographic order. A word of length b qualifies exactly when its mask covers all b symbols. The asymmetric case uses b in {3,4,5}. The four-symbol packed case retains the low nibble for the first entry. The [table test](table.log) compared every generated row with the original order and the pinned Linux result. Breaking the mask caused exit 50 on both targets. The final [Mac](mac-final.log) and [Spark](two-spark.log) runs match both archived capsules. [Inspector](inspector.log) reports the final source hashes and checks for all changed Omega units.

The [Lean model](../../proofs/PermutationsMask.lean) proves the acceptance criterion given the digit list. The [axiom audit](mask.log) and [rejected repeated digit](mask-false.log) cover that model. The list induction is outside the linear certificate checks used for OM4D02. Enumeration, packing, compilation and checksum generation are covered by execution.

```yaml
audit_metadata:
  checked_on: "2026-12-13"
  subject: proofs/PermutationsMask.lean
  lean_version: 4.36.0
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  negative_control: rejected
  broken_model_controls:
    - { name: wrong_mask, refuted: true }
    - { name: wrong_width, refuted: true }
```
