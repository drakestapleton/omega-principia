# Minimum Repairs for Composed Weight Edits

Version 1.0.1 uses the standard Omega Principia article template. [Table 6 was checked against the capsule](receipts/strand_congruence/format.log). The proofs, experimental results and OMSC01 bytes are unchanged from the [first deposit](https://zenodo.org/records/25170635).

Read [the paper](00-omega_strand_congruence.pdf) and [the replication guide](replication/strand_congruence/REPRODUCE.md). A first failed inclusion, its physical correction and the separate proof-text test can all be traced from the [rule history](receipts/strand_congruence/rules.tsv).

From the extracted directory, check the manifest with `shasum -a 256 -c SHA256SUMS.txt`, then run `sh verify_node.sh --strand`. With an installed Omega compiler this replay is offline. The proof checks and the additional inputs needed for fresh model inference are documented in the guide.

The deposited article is a preprint. The study uses a finite development panel and a diagnostic text. The release includes the unsuccessful transfer result and the cross-entropy cost.

| Directory | Contents |
| --- | --- |
| `paper` | OMSC01 capsule, citation and original metadata |
| `proofs` | Lean source, Evidentia sources and verified OMEV02 graphs |
| `src` | Omega witness and capsule-gated publication program |
| `experiments/strand_congruence` | Decision notes and ten Omega experiment programs |
| `replication/strand_congruence` | Evaluation inputs, raw direct runs and cached replays, full winner tapes and controls |
| `receipts/strand_congruence` | Detailed results, proof logs, platform checks and collider evidence |

The first two archive entries are the final PDF and its TeX source. The SHA-256 manifest covers every other regular file as well as those first two files. A manifest cannot include its own digest. Canonical source and evidence are in [Omega Principia on Interplane](https://interplane.io/drakestapleton/omega-principia).
