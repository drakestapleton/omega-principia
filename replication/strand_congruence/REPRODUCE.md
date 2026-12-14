# Minimum Repairs for Composed Weight Edits

M. Drake Stapleton, AIEN. Version 1.0.1, 14 December 2026 UTC.

This edition restores the standard two-column article layout used for Papers #589 through #591. It adds the ten OMSC01 frame values to the printed article. The [first edition](https://zenodo.org/records/25170635) and this edition have identical inputs, measurements, rule tables, proofs and capsule. I reran the publisher and replay checks for the revised typesetting.

## Start with a particular failure

The question is whether a later common edit can break a promise already made. Look up the line beginning `rule 4 20 0` in `receipts/strand_congruence/rules.tsv` (the fields are tab separated). The new mask retains every old success and adds one. The smallest common enable that spoils this promise is 64. It changes the two masks to 68 and 84. At position 451 the first gets label 34 right, the second predicts 32.

In phase 3 that failure disappears. Look up `rule 84 86 3`. The new success at 84 creates a new obligation. Mask 86 fails it immediately. In phase 6 both rules hold. The data let you ask the same question of every proper inclusion, including a rule that was never used to choose an edit.

## Repeat the calculation without a model

Download the replication ZIP and extract it. Work at its root. These same instructions work in the Omega Principia checkout except that the checkout has a repository-wide manifest and the paper is under `paper/`. Use the manifest inside the ZIP to verify the extracted files. The separate manifest beside the Zenodo record checks the downloadable files, including the ZIP.

```sh
shasum -a 256 -c SHA256SUMS.txt
sh verify_node.sh --strand
```

On Linux `sha256sum -c SHA256SUMS.txt` is equivalent. The shell driver assembles inputs, compiles and compares bytes. All calculations run in seeded Omega. Set `OMC` to the absolute path of an executable Omega compiler to keep this entirely offline. If there is no installed compiler the verifier can fetch the pinned distribution from Interplane. Check it against `TOOLCHAIN_PIN.sha256`. Use a POSIX shell with gzip, split, the standard text and byte utilities, and codesign on macOS. No model service, account, attestation or GPU is needed for replay.

A passing run ends with `STRAND_CONGRUENCE_NODE_PASS`. The exact SHA-256 digests are

| Object | SHA-256 |
| --- | --- |
| 672-byte OMSC01 capsule | `e13ca90e019f5bb12e66b6332448f8da097c469d063ae5368163e57ba9409862` |
| Eight winner tables, 1,056,768 bytes | `a0e6c9ab120c1f0244ee9964a9f47d402db3fae009b1b481d08a07f0bf235335` |
| Lean source | `f36031d50f303113cf32e53af5fcbd477b72bcf284ad35f18a7b9f9ee46f747c` |

The node checks the header and frame chain, reconstructs the tapes, repacks them independently from the prediction rows, links labels to shifted inputs, checks the two runtime digests for each direct result, replays the pair comparisons and the tradeoff, recovers all five hexadecimal tables in the Lean file, and regenerates the article, metadata and citation from the capsule. It compares the emitted bytes to the supplied files. A bit flip, an invalid mode, a short or extended message, exchanged tables, an observation from another block and an incorrect fill must be refused. PDF builds can differ in metadata. To typeset the article use `tectonic --keep-logs 01-omega_strand_congruence.tex` in the archive.

## Read the measurements

Paths below refer to `replication/strand_congruence/` for inputs and `receipts/strand_congruence/` for outputs. A mask enables a subset of seven IDs. The low bit is 101. The other bits, in order, are 102, 103, 104, 105, 106 and 108. The schedule in `inputs/all.tsv` gives the actual filenames. Each block holds 257 unsigned little-endian 16-bit token IDs. Prediction zero is for token one. Each text uses two blocks of 256 predictions with a reset between them. The mask order within a block is 0 through 127.

| Phase | Text | Change to the original registry | Direct blocks | Reused blocks |
| --- | --- | --- | ---: | ---: |
| 0 | Mertens source | None | 256 | 0 |
| 1 | Mertens source | Half of scale 488 | 128 | 128 |
| 2 | Mertens source | Quarter of scale 488 | 128 | 128 |
| 3 | Mertens source | Eighth of scale 488 | 128 | 128 |
| 4 | Proof source | None | 256 | 0 |
| 5 | Proof source | Eighth of scale 488 | 128 | 128 |
| 6 | Mertens source | Conditional factor 64 on scale 683 | 32 | 224 |
| 7 | Proof source | Conditional factor 64 on scale 683 | 32 | 224 |

The first three interventions use ID 105 when active. The last two use the original copy of 105 with just one scale changed, and only if 103 and 108 are both on. Reuse requires exactly the same active input as the corresponding unmodified run on the same text. There are 1,088 direct block evaluations and 960 reused blocks. Each direct block also has an independently implemented final-layer replay. The forward cache comes from Helix, so the two executions share the upstream network. Neither count is an independent sample size.

* `oracles.log.gz` contains direct Helix output. `runtime.tsv.gz` prefixes each SPCHORD line with its mask. The two fields at one-based positions 13 and 14 of the original line are the state and logit digests. These are consistency checks over binary64 words. They are not cryptographic proofs of the model.
* `replays.tsv.gz` has 256 T records and an S record per block and mask, in phase, block and mask order. A T record gives local position, label, winner, highest scoring nonlabel and the binary64 bits of label minus that rival. S gives the number of active strands, hits and both digests. `winners.u16le` packs 129 rows of 256 16-bit little-endian integers per block, labels first then the 128 winner vectors. `strand_pack.om` checks token ranges, signs, ties, positions, labels and hits before writing.
* `scores.tsv` contains the runtime's cross-entropies in millionths of a nat per token. A comparison gives phase, sum of paired changes of the displayed block means, counts lower, equal and higher, then denominator. For a mean divide the signed sum by the denominator. Baselines use the 105-active subset. Changed registries use their affected subset. The conditional edit raised cross-entropy in 32 of 32 selected blocks on each text. The eighth raised it in 128 of 128 discovery blocks and in 64 of 128 proof blocks, with 64 lower on the latter. The totals use rounded inputs.
* The pair files `half.tsv`, `quarter.tsv`, `eighth.tsv`, `transfer.tsv`, `full.tsv` and `full-transfer.tsv` compare phases (0,1), (0,2), (0,3), (4,5), (0,6) and (4,7). In `edits` the fields are changed predictions, distinct affected sites, losses, gains and wrong-to-wrong changes. In `classes` they are side, present vectors, response classes and maximum classes at one present vector. In `stable transitions` the counts are neither, added, lost and retained.
* `rules.tsv` contains a checksum, the Lean literals, a header and one row per discovery rule per phase. `stable0` is the original commitment. `immediate` is present inclusion and `strict` means present strict inclusion. A failure records the numerically first common enable u, both resulting masks x and y, then the first lost site, its label and the new winner. The value 128 is a sentinel for a stable rule. All 512 sites are used to make each correctness mask. `frontier.tsv` reports all 4,096 fills and the minimum lost-rule count by exact size. The budget curve takes the best size up to the budget.
* `margins.tsv.gz` includes the contrasts and contribution reports grouped by run. `bracket.tsv` uses integer billionths with both bounds multiplied by the denominator. `selection.tsv` records the eligible choices and the selected scale. The octal difference reports give one-based byte positions and old and new bytes as printed by `cmp -l`. Paper offsets start at zero. The separate `controls/` directory holds both blocks for the neighboring feature and the two selector controls. The five `m13/` interventions use a different input and a different copy of strand 102.

## Which claim passed which test

The proof and the measurements have different scopes.

| Claim | Where to check |
| --- | --- |
| General least completion | Lean `leastRepair` and the Evidentia `Repair` declarations. The union law turns any newly added antecedent into its own consequent. |
| Four and sixteen required changes | Lean `minimumSupport`, `fullMinimum` and `fillSupport`. The first two give lower bounds over all admissible finite tables and exhibit attaining tables. |
| Sharp fixed and adaptive test counts | Lean `optimum`, `adaptiveUpper`, `adaptiveLower`. Each test resets to the same unknown mask and the initial observation is free. |
| Margin and selector conditions | Lean `margin_shift`, `dyadicBoundary`, `insufficient86`, `requiredInputs`, `twoBitsSuffice` and `chosenScale`. These are algebraic or integer implications with stated hypotheses. They do not bound all rounding error in Helix. |
| Full loss frontier | Omega `strand_frontier.om` and the OMSC01 witness check a direct enumeration and an implication count. The intermediate points need not be realizable by a particular weight change. |
| Measured endpoints | The two score digests, winner tapes, label comparisons and history log link the finite encoding to the supplied experiments. The digest, the publisher and the formal kernels do not establish the origin of model outputs. |

### Lean

```yaml
audit_metadata:
  paper_stem: omega_strand_congruence
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/OmegaStrandCongruence.lean
  lean_verified: true
  lean_public_theorems: 83
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_present_only, broken_model: "Equal winners identify the response", refuted: true}
    - {name: neg_ctrl_three_bits, broken_model: "Three extra bits suffice", refuted: true}
    - {name: neg_ctrl_six_probes, broken_model: "Six fixed tests suffice", refuted: true}
    - {name: neg_ctrl_shallow, broken_model: "Three adaptive tests suffice", refuted: true}
    - {name: neg_ctrl_pairs, broken_model: "Pairwise probes separate every class", refuted: true}
    - {name: neg_ctrl_correctness, broken_model: "Correctness identifies all winners", refuted: true}
    - {name: neg_ctrl_parent_only, broken_model: "A present gain survives every continuation", refuted: true}
    - {name: neg_ctrl_equal_partition, broken_model: "The eighth preserves the partition", refuted: true}
    - {name: neg_ctrl_fifteen, broken_model: "Fifteen changes preserve every required rule", refuted: true}
    - {name: neg_ctrl_unconditional, broken_model: "The same always-on increment separates the required contrasts", refuted: true}
```

Use Lean 4.36.0 and its bundled Std library. No extra project dependency is needed. Run from the archive root.

```sh
lean --version
lean proofs/OmegaStrandCongruence.lean
```

The file contains 83 theorems, including ten named negative controls, and a dependency report for every theorem. The standalone reports use at most propext, Classical.choice and Quot.sound. A second Lean check has a separate JSON receipt. For ten intentionally false claims copy `replication/strand_congruence/Countermodels.lean.txt` to a fresh temporary directory as `Countermodels.lean` and run Lean on that file. Expect a nonzero exit and ten false propositions, as in `countermodels.log`. A missing import would not be the intended rejection.

### Evidentia

I used omega-evidentia revision `61ed15d6327b2b7d549f6ea6c8b55175175ea467`. The public inputs contain a frozen response proof, a separate extension and two encoded proof graphs. With the corresponding standalone kernel on the search path, run

```sh
evidentia_kernel_v2 --verify-v2 proofs/OmegaStrandCongruence.omev2 --no-axioms --require-root 3a0c1bce9c434fca4f4bf77ddd9cff1ec36f69ba2aa3da4ba886c7dab14ee0a6
evidentia_kernel_v2 --verify-v2 proofs/OmegaStrandRepair.omev2 --no-axioms --require-root 94ebe91f5cf2fe8dda8803ebc12a347422abfca5d24409607c58dd562a4bda85
```

To rebuild the larger graph in a fresh directory, concatenate `proofs/OmegaStrandCongruence.evp` and `proofs/OmegaStrandRepair.evp` in that order into a new text file. Run `evidentia_store author combined.evp new.omev2` with a new output path. Compare the bytes and verify the required root again. The extension shares the first nine theorems. There are sixteen theorem declarations in the combined graph. The kernel reports 21 declarations including definitions, with zero declared axioms. The two wrong proof terms under `replication/strand_congruence/` are negative controls. Encode `wrong-argument.evp.txt` by itself. Prepend `proofs/OmegaStrandCongruence.evp` to `wrong-subset.evp.txt` before encoding the second graph. Check both with `--verify-v2` and `--no-axioms`. The expected status is 76. Checking the good combined graph with the first root instead must fail with 74. These proofs address the generic logical steps. The finite counts and the formation of the physical interventions have separate checks.

## Repeat the forward passes when the model files are available

The archive does not redistribute the checkpoint, tokenizer, strand weights or private hidden caches. The included token blocks are enough to identify the exact evaluation inputs. The frozen network is a 15,833,472-parameter CPU Helix CK03 with a 4,096-token output and 384 hidden coordinates. I used the Helix checkout at `6a214cffd24ca2bfc99b8755773b828e237f11d2`. Identify the actual bytes by the following SHA-256 values.

| Input | SHA-256 |
| --- | --- |
| CK03 | `4139c5fb673b936a8ace1d0a041e1de0bb9e398dba66a3f11b1a3d38583798cb` |
| CPU executable | `3bbd80e7f101ebcd77bc397aafa52acfad163cd365df96a601037dc61d571a85` |
| Tokenizer merges | `889fe7f7a44c737ef2b475ac08abb9a7e735c3534d48eb54ef8a7f712c85e7a5` |
| Discovery source | `44574453ddb3d0e60bf7e1ee7ae9714dba8c5a595ca2e803c0862b08f075d292` |
| Diagnostic source | `bb35c3fcbbb50582e40f89320f48980912076c126563b179ced1f21277fdfaf9` |

The discovery source is `src/omsci_mertens_chebyshev_prime.om` at Omega Principia revision `049c1a96eb7188500604d7dac7347e8e7f05ce4b`. The proof source is the frozen first .evp file. The zero-based start offsets in the token streams are 771 and 1028 for the former and 0 and 257 for the latter. The registry hashes are in `inputs/inference.sha256`. Use the already scaled copies listed there. The factor of 1/128 relative to the source strands has already been applied.

Compile `experiments/strand_congruence/strand_*.om` as in `verify_node.sh`. Use new temporary output paths. In the example below `helix` stands for the identified CPU executable. The example uses discovery block 2, mask 84, local site 195, global site 451. Set CK to the checkpoint path, TOK to the block path and S to the initial directory of seven files. The other inputs use the same order and gain.

```sh
helix fcache "$CK" "$TOK" 1 block.fh
strand_replay "$CK" block.fh "$TOK" "$S/sci_verify.sp2" "$S/sci_evidentia.sp2" "$S/sci_comb.sp2"
strand_margin "$CK" block.fh "$TOK" 195 34 32 "$S/sci_verify.sp2" "$S/sci_evidentia.sp2" "$S/sci_comb.sp2"
helix spchord "$CK" "$TOK" 1 "$S/sci_verify.sp2" 0.25 "$S/sci_evidentia.sp2" 0.25 "$S/sci_comb.sp2" 0.25
```

Use no strand argument in the replay at mask zero. For the direct runtime use a single math strand at gain zero there. Each strand-enabled run uses ascending IDs, not filename order. The five `.fcache` files in the archive are the creation messages. Recreate the caches from the checkpoint before evaluating.

* Make the first alternative by running `strand_scale "$S/sci_evidentia.sp2" 3 40 8 > eighth.sp2`. The second argument is the number of exponent steps down. Use 1 and 2 for half and quarter, and 0 for the identity control. Group 488 has within-row index 8. The adjacent-row control uses row 41 with the same within-row index and shift 1.
* For the independent alternative use `strand_select "$CK" A.fh A.tok B.fh B.tok "$S/sci_evidentia.sp2" 0`, with A and B the two discovery blocks. Compare to `selection.tsv`. Mode 1 emits the edited file, mode 2 the preceding exponent, mode 3 the identity. Apply the mode 1 file only for masks in `inputs/selected.tsv`, including when scoring the second text. The other 112 masks per block keep their original inputs. The override at 80 and the weaker intervention at 126 are controls only.
* The ID 102 example uses `inputs/feature52.u16le` and the different hashes in `m13/feature52-scales.sha256`. The contrast is local position 47, target 338, rival 3251. Try `strand_scale "$MATH" 10 52 7`, `strand_scale "$MATH" 10 52`, `strand_scale "$MATH" 10 51` and `strand_scale "$MATH" 1 52` separately. Compare each output to the specified hash, then compare the new contrast and direct digests with the five archived conditions, including the original. The M13 queue and 32-window development summaries are earlier laboratory records supplied as context. The broad evaluations were not repeated in this study.

## Interpretation

I chose the discovery windows after finding interference. The decision notes in `experiments/strand_congruence/` are ordered DESIGN, FOLLOWUP, TRANSFER, FULL. Only the eighth-scale check was fixed before the first measurement on the proof text. On that text the original, eighth and conditional tables have 7, 7 and 9 present vectors and 127, 127 and 126 response classes. Both the target rule and the single-addition check retain successes in all 128 continuations or contexts on each table. Mask 4 and mask 20 each get 95 right, so the target has no strict gain here. The conditional intervention changes sixteen wrong predictions to other wrong predictions across three positions. Neither intervention gains a correct answer there.

The proof text is a diagnostic with unknown overlap. No sealed examples were used. The result establishes neither a general-purpose correction nor a shared language between models. Neuralese could be tested against a fixed code for the same response classes with the same visible information. A model accepting a vector is a different observation.

The paper and figures are licensed CC BY 4.0. The Omega programs carry their source license, Apache-2.0 WITH LLVM-exception. OpenAI Codex (GPT-6) developed the arguments, wrote the new proofs and programs, ran the experiments and prepared the manuscript and artifacts for the sole human author.
