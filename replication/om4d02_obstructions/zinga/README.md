# Replay the OM4D02 examples in Zinga

[Paper 599](https://zenodo.org/records/25169460) and this supplement have separate evidence. The 672-byte OMSC01 file is the published capsule. The native OMEV02 proof below was written later. The published capsule does not commit to this supplement. The checked mathematical statements concern the public [ring](../ring.tsv) and two explicit sign tables. The [graph reader](../../../docs/OM4D02.md) handles separate user inputs.

## Run locally

Start at the root of omega-principia. Use absolute paths to Zinga from bazinga `b826fc7bf69a12c3e53ff504594ee650a3872a51` and to the two Evidentia binaries built from omega-evidentia `61ed15d6327b2b7d549f6ea6c8b55175175ea467`. With those versions on PATH run

```sh
make -f replication/om4d02_obstructions/zinga/Makefile verify
```

Set `ZINGA`, `STORE` and `KERNEL` on the make command line to override PATH. The last line on success is `OM4D02_ZINGA_PASS`. The checks use temporary files and an empty environment for each native verifier. No store installation, signing, network connection or deposition is involved.

* `verify-capsule` checks the downloaded OMSC01 at `0xf653d8a80c2712a5`. [inputs.sha256](inputs.sha256) fixes the exact file, native source, proof, manifest, theorem inventory and mutations.
* `derive-evp-manifest` checks the source module. `evidentia_store author` must rebuild the entire [slab](../../../proofs/Om4d02Native/Om4d02Ring.omev2) byte for byte. Encoding alone leaves a slab unchecked. Compare the [goal digests](../../../proofs/Om4d02Native/goals.txt) and replay it with both the kernel and Zinga at root `5e5f8907a330a5b56a2769682feff5fe74143b5e6b6d484068762992e58132b1`.
* The kernel and Zinga must both reject a wrong root (74) and [an imported proof with standard axioms](../lean-export/PrefixCRC.omev2.gz) under the native policy (73). The other controls change the capsule, its expected fold, the proof bytes, the expected proof root and the source manifest. Three further [edits](mutations/) claim a minimum of eleven, permit row three and invert the joint sign. Each edited proof is re-encoded. Both verifiers reject each false statement with code 76 **at the root of that edited proof**.

## What is proved

The [native source](../../../proofs/Om4d02Native/Om4d02Ring.evp) starts in an empty environment and uses no axioms. It contains 188 checked declarations. Of the 61 theorems, 16 are basic lemmas from a modified excerpt of `proofs/BazingaProtocolLaw.evp` at the Zinga revision above. The 45 additional theorems cover these examples. Counts include supporting lemmas and controls. They do not increase the paper's Lean theorem count.

1. **Walks.** A phase is one of four residues. A walk starts empty and can be extended by a legal move. Induction telescopes the phase shifts when a label fits. The ten directed steps from A around the ring back to A have sum two. Hence no label fits every step.
2. **Shortest witness.** Fix any starting point. Let a be the absolute difference of the linear indices of that point and the current point. Use height a at residue zero, 10 minus a at residue two and 10 at either odd residue. Each legal step raises height by at most one. A closed nonzero walk must therefore take at least ten steps. `Ring.witness` attains ten and `Ring.shortest` supplies the bound for arbitrary starts and lengths, including repeated traversals.
3. **Single omissions.** Rows 11 through 17 run in reverse on links C–D through I–J with gain zero. Each represents the same equality as its forward copy. `Row.repair_iff` distinguishes the 17 identities. Only omissions 1, 2 and 10 work. The respective labels put two on A, on A and B, or nowhere, and zero elsewhere. Every other omission leaves all ten link equations represented. The 15 measured rows fit together.
4. **Joint sign.** Enumerate all four ordered pairs of signs x and y. Set z equal to pxy for a fixed sign p. Every pair projection contains each pair once for either p, yet xyz always equals p. The general classification of sign tables belongs to the [Lean development](../../../proofs/Om4d02Obstructions.lean).

The model assumes the stated row mapping. These proofs do not validate the parser, a running graph, the scientific interpretation of its links, or a proposed deletion. The [separate Lean export](../lean-export/) retains Lean's standard axiom dependencies.

## Execution evidence

| Host | Published capsule | Native proof | Integrity checks | False statements |
| --- | --- | --- | --- | --- |
| Apple Silicon | [log](capsule-mac.log) | [log](zinga-native-mac.log) | [log](negative-mac.log) | [log](mutations-mac.log) |
| Linux AArch64 | [log](capsule-spark.log) | [log](zinga-native-spark.log) | [log](negative-spark.log) | [log](mutations-spark.log) |

The source, manifest, theorem inventory, proof bytes and root agree across the two builds. The logs identify each host's binaries. The source excerpt retains its [notice](../../../proofs/Om4d02Native/NOTICE) under the [repository license](../../../LICENSE).

## Original Lean comparison

The following metadata describes the independent [original proof](../../../proofs/Om4d02Obstructions.lean) used to compare the two mathematical models. Its [Lean axiom checks](../lean.log) and [rejected controls](../rejections.log) are independent of the native verifier above.

```yaml
audit_metadata:
  subject: proofs/Om4d02Obstructions.lean
  lean_version: 4.36.0
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  negative_control: rejected
  broken_model_controls:
    - { name: neg_ctrl_pair_determination, refuted: true }
    - { name: neg_ctrl_overgeneralize, refuted: true }
    - { name: neg_ctrl_short_scan, refuted: true }
    - { name: neg_ctrl_any_edge, refuted: true }
```
