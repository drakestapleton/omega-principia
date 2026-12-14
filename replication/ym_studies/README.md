---
audit_metadata:
  scope: Papers 606, 607 and 608 core and companion statements
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: PlaquetteUpdates.neg_ctrl_full, broken_model: "A full update leaves at least one side", refuted: true}
    - {name: PlaquetteUpdates.neg_ctrl_single, broken_model: "The sign mask 1 closes the plaquette", refuted: true}
    - {name: PlaquetteUpdates.neg_ctrl_equal, broken_model: "With four equal angles a single retained sign identifies the entire closing pattern", refuted: true}
    - {name: PlaquetteUpdates.neg_ctrl_unrestricted, broken_model: "The difference condition yields the ratio bound without an upper bound on variance", refuted: true}
    - {name: TransferWindows.neg_ctrl_eighth, broken_model: "The eighth reading preserves the moment equality", refuted: true}
    - {name: TransferWindows.neg_ctrl_drop_tail, broken_model: "The seven atoms of the second table already have the full mass", refuted: true}
    - {name: TransferWindows.neg_ctrl_equal_atoms, broken_model: "The atomic parts agree at the first power before the tail correction", refuted: true}
    - {name: TransferWindows.neg_ctrl_extend, broken_model: "Equality persists through degree seven", refuted: true}
    - {name: LoopShadows.neg_ctrl_107, broken_model: "The neighboring fraction exclusion still holds at denominator 107", refuted: true}
    - {name: LoopShadows.neg_ctrl_equal, broken_model: "Equal weights have the same strict sign at both endpoints", refuted: true}
    - {name: LoopShadows.neg_ctrl_curve, broken_model: "A nonzero curve with positive endpoint projections cannot have an interior zero", refuted: true}
    - {name: LoopShadows.neg_ctrl_alias, broken_model: "Different nonzero vectors always have independent directions", refuted: true}
---

# Three tests of a common response

I started with two questions. If changing one input moves several readings, which readings carry the same information? Can a complex exponent distinguish cases that a real reading misses?

| Public article | What distinguishes the cases | Where the argument stops |
|---|---|---|
| [Sign constraints for partial updates of a plaquette](https://zenodo.org/records/25188354) | One surviving sign distinguishes two closing patterns. A full replacement removes the surviving sign. | The scalar limit uses a local energy estimate. Passing from the physical exterior to that estimate requires the analytic argument. |
| [Moment matching in finite observation windows](https://zenodo.org/records/25188446) | In the constructed renewal models every visible word of length seven has the same probability. The correlation at lag seven differs. | The intervention may only use the common window. Queries about hidden states or longer spans can change the answer. |
| [Signed projections of paired winding responses](https://zenodo.org/records/25188834) | Single exponential means agree for every integer winding and complex argument. A product at windings five and two on one draw separates the specified laws. | Independent draws lose the signal. The determinant argument uses a uniform derivative bound. Sampling error and Wilson dynamics require separate work. |

A four-link conditional comparison, a pair of transfer models and a pair of one-loop laws answer different questions. None gives a positive bound in physical units along a continuum limit. I do not infer that a perturbed law still obeys the Wilson specification.

## Reproduce a result

From the repository root run one of the following commands. The checks need a seeded Omega compiler. Each reproduces the calculation, sealed capsule, article source and control decisions. The full kernel and formal checks have their own instructions.

```sh
sh verify_node.sh --ym-link
sh verify_node.sh --ym-windows
sh verify_node.sh --ym-windings
```

| Article | Native objects | Independent core | Real companion | Public file checks |
|---|---|---|---|---|
| [Paper 606](../ym_link_obstruction/REPRODUCE.md) | [Plaquette](../ym_link_obstruction/native/BUNDLES) | [21 including four controls](../../proofs/PlaquetteUpdates.lean) | [5 statements](../ym_link_obstruction/formal/PlaquetteUpdatesReal.lean) | [Zenodo readback](../ym_link_obstruction/publication/README.md) |
| [Paper 607](../ym_transfer_windows/REPRODUCE.md) | [Windows](../ym_transfer_windows/native/BUNDLES) | [18 including four controls](../../proofs/TransferWindows.lean) | [4 statements](../ym_transfer_windows/formal/TransferWindowsReal.lean) | [Zenodo readback](../ym_transfer_windows/publication/README.md) |
| [Paper 608](../ym_loop_shadows/REPRODUCE.md) | [Windings](../ym_loop_shadows/native/BUNDLES) | [23 including four controls](../../proofs/LoopShadows.lean) | [5 statements](../ym_loop_shadows/formal/LoopShadowsReal.lean) | [Zenodo readback](../ym_loop_shadows/publication/README.md) |

I checked [the record identifiers and deposited files](identity.log) against the catalog and counted the named core and companion statements separately. Each public archive includes the supporting proofs. For the uniform projection test, the determinant comparison requires the derivative error as well as the value error.

The same [Methods.zip](Methods.zip) accompanies each record. A single copy suffices. The three certificate archives contain disjoint sets of objects. To replay all of them unpack the four archives together. Follow the Linux ARM64 instructions in the extracted README.md, then run `bash replay/all-v6-command.txt` without any arguments. The full replay compares the assembled input terms, encoding, expected SHA-256, root, no-axiom check and ordered list of goals for each bundle. See [the first clean replay](recheck-zip.log) and [the final archive replay](recheck-final.log). The changes between those runs were confined to the checker build instructions and transcript. The counts of named goals overlap. I rebuilt the checker and repeated [the combined Linux run](combined-public.log) using the three ZIP files downloaded from Zenodo. All 37 bundle names, reported goal counts and kernel receipts matched the earlier run.

## Check a proposed argument

The [scope table](scope.tsv) records thirteen questions, the required data, what the checker establishes, the separate mathematical argument and a way to test an alternative. Join its first three columns to [the statement table](statements.tsv). For each selected goal, look up the name and hash in `native/bench/<bundle>Study.goals` and read the theorem with its binders in `native/bench/<bundle>Study.evp`. The first table is a guide. The proof term gives the precise quantifiers. See the [check against the downloaded archives](statement-check.log).

* **Local updates.** In the setting of Paper 606 a fixed mixture has limiting quotient equal to its full replacement rate. For a varying mixture the excess still tends to zero if the total proper rate times $e^{-\beta/131072}$ tends to zero. The proof needs a positive local mass and a test class that admits localization. A new move that changes every link could still preserve the sign. At the chosen exterior compare its probability of switching the sign on two good endpoints with the lower bound in Section 5 of the paper.
* **Histories.** The seven-reading example is a restriction on time span. Two observations at times zero and seven suffice to distinguish the given models. In the extension to arbitrary finite windows I fix one gapped law. The alternative can depend on the requested span. There is no single gapless comparison law matching it at all orders.
* **Paired observations.** The change vanishes for separate exponential means at every complex parameter. The product uses the same draw and conjugates the second factor. The determinant test controls every pair of distinct settings on the segment. Equal endpoint signs alone do not suffice.
* **Continuum target.** In the transfer reduction I would need a common positive mass in physical units along a scaling sequence, with the required convergence for all spacings in that sequence. The fixed lattice implications leave this estimate open.

I repeated the axis, probe and word test cases and the sign, renewal and complex power controls on [Apple Silicon](calculations-mac.log) and [Linux ARM64](calculations-linux.log). I compared each generated table to the supplied evidence. The [local file and directory references](methods-links.txt) use the combined extraction. The [citation replay](graph.log) shows the effect of dropping the two references to an unresolved region.

## Follow the investigation

These file names refer to the extracted methods directory.

* **REPORT.md and INDEX.md** give the shorter experiments. In one direction two complex readings respond identically. A second intervention gives opposite responses. The distinction matters when inferring the number of independent directions from an experiment.
* **BLOCKS.md, THEOREM.md and VOLUME.md** specify the local tests, the permitted predictors and the order of limits. The first two include a failing full update and a symmetric control.
* **RENEWAL.md and LOGTIME.md** give the finite history example and the positive spectrum condition for a family of complex powers. Positivity, monotonicity and log convexity alone admit both tested modulations. A sixth finite difference rules one out.
* **JOINT.md, AXIS.md and explore.html** follow the matched and paired measurements. The archive includes exact coefficient tables and the sign tests for 28 and 17. The plot is illustrative. The integer certificates retain the endpoint bounds.
* **LOOPS.md** spells out the transfer, positivity and approximation hypotheses in the proposed reduction. The missing input remains a suitable decay estimate with the required uniformity.
* **FAST.md** compares different encodings of the two disk checks under matched CPU conditions. The compact proof still depends on the identified inputs. Read the controls before reusing a timing.
* **GRAPH.md** distinguishes citation paths from proof dependencies. The two frozen citation projections each have 96 longest paths of 61 papers and 60 links. Of the 74 links in the first projection's union, 53 occur in every maximum. Two references to an unresolved region change the maximum. [The formatter](citationGraph.om) and the traversal program in the methods archive reproduce this sensitivity check.
* **CORTEX.md** gives the offline retrieval tests, including missed paraphrases and out-of-scope inputs. Live service payloads, credentials and unrelated graph data are excluded. The test fixtures identify a snapshot. They confer no authority on a mathematical claim.

M. Drake Stapleton proposed the shared motion and complex exponent tests and requested native verification. OpenAI Codex (GPT-6) developed the constructions, calculations, independent formal checks and drafts. The working notes identify their AI contributions. The preprints are open for mathematical review.
