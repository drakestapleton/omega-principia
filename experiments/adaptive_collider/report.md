# Adaptive Collider pilot · November 30, 2026

**Decision: do not advance this Council adapter.** With recorded rules, adaptive selection reached 17/17 exact hidden predictions after its first verified query. Fixed order reached the same score after its second. The adaptive arm spent more CPU overall. The real math and verifier strands ran, but produced no admissible rival pair or accepted round. The registered structural-twin search found zero unequal-depth twins.

## What ran

The target was the exact number of additional worst-case comparisons needed to resolve a poset. One seeded Omega solver enumerated and partitioned its linear extensions. A second independently extended the relation in both directions, memoizing ternary pair orientations. They agreed on all 404 naturally labeled cases, the canonical representatives, the public Fredman witness and both forced first comparisons of the G5 fixture. Size six was outside the registered cohort.

| Elements | Raw cases | Classes under relabeling and duality | Development | Hidden |
|---:|---:|---:|---:|---:|
| 3 | 7 | 4 | 3 | 1 |
| 4 | 40 | 12 | 8 | 4 |
| 5 | 357 | 39 | 27 | 12 |
| **All** | **404** | **55** | **38** | **17** |

The split reserved the public fixtures and chains for development. It deduplicated complete permutation and order-dual orbits before assigning classes. The scorer released results after every discovery arm was locked and the frozen candidate predictions were sealed. The 17 hidden classes recur across ten seeds. This gives 17 distinct hidden puzzles and ten paired runs. Inspection of the released training examples found zero literal mentions of posets, linear extensions, minimax or pred_mask in 257 math and 244 verifier source files. Semantic pretraining overlap is unknown.

## Recorded rules

Each pair used identical binaries for floor/ceiling of log2(extension count), greedy first-split balance and depth-two lookahead. Adaptive order used size, relation count and canonical adjacency. Fixed order used size, decreasing relation count and packed code. A query counted twice, once to compute its label and once to replay it in a fresh process. The cap was four attempts and 60 aggregate CPU seconds per arm. A result became eligible for elimination only after replay succeeded. The accounting includes builds, proposal validation, Lean checking, search, candidate execution, failed attempts and replay. Final scoring and the independent post-run audit have separate ledgers.

| Final result across ten seeds | Adaptive | Fixed |
|---|---:|---:|
| Exact hidden predictions | 170/170 | 170/170 |
| Wrong consensus / unresolved | 0 / 0 | 0 / 0 |
| Charged oracle attempts | 40 | 40 |
| First elimination, median attempts / CPU seconds | 2 / 0.568 | 4 / 0.811 |
| Total charged CPU seconds | 17.572 | 8.020 |
| Total charged wall seconds, including shared work in both arms | 61.76 | 22.55 |

All ten final comparisons tied. After two attempts the adaptive arm scored 17/17 and the fixed arm scored 6/17 on each seed. At the four-attempt stop both scored 1/1, 4/4 and 12/12 at sizes 3, 4 and 5. Adaptive selection also found a development counterexample with predecessor masks `[0,0,0,6,5]`. Greedy predicted 5, ceiling and lookahead predicted 4, and both exact solvers returned 4. Fixed order kept greedy. That extra elimination did not change the final hidden score.

## Real Science Council

The CPU Helix sampler called the released `sci_math` and `sci_verify` strands with their matching checkpoints. The exact prompt, sampling parameters, raw output and artifact digests are in each seed's frozen record. Each call used 32 tokens, top-k 1 and temperature 0.7. Training and GPU execution were unnecessary for these native inference calls.

- **Math:** 20/20 calls returned bytes. All began with OMG token 67 (cast), outside the preregistered unsigned-expression subset. None yielded an admissible program. This measures the strand-plus-adapter contract.
- **Verifier:** With no admitted pair, the adapter issued ten separate conformance probes with the M1 fixture as the only candidate. In all ten it decoded literal index 1, outside the zero-based pool. There were zero verifier decisions on a real math-proposed disagreement.
- **Paired outcome:** 0/10 seeds admitted rivals, 0/10 started discovery and 0 oracle calls were made. By the registered shared-failure rule each arm received 0/170 correct, 0 wrong consensus and 170 unresolved. Each spent 41.956 charged CPU seconds including the full shared proposal cost. The shared proposal failure makes the live selection-policy effect unmeasurable. No live bytes qualified for the deterministic-selector attribution arm.

## Structural twins

The full signature was (element count, number of extensions, four initial executable rule predictions). The separately registered weak calibration used only the first two entries. The first-split baseline predicted that the harder member had the larger minimum worst-child extension count. Class membership included order duality, and development and hidden pairs were constructed only within their own partitions. Both exact solvers labeled each eligible member before deciding whether the pair had different depths.

| Signature | Split | Equal-signature pairs audited | Different verified depths | Family-disjoint unequal-depth pairs |
|---|---|---:|---:|---:|
| Full | Development | 8 | 0 | 0 |
| Full | Hidden | 3 | 0 | 0 |
| Weak calibration | Development | 8 | 0 | 0 |
| Weak calibration | Hidden | 3 | 0 | 0 |

Development used 32 metered solver invocations in 3.693 CPU seconds. The private twin scorer used 12 in 1.698 CPU seconds. Every eligible pair was audited. With zero qualifying development twins there was no data for a Council measurement proposal. The four rules, first-split baseline and Council measurement each had zero scorable hidden pairs. Accuracy, ties and abstention rates on that empty denominator are undefined. No structural discovery claim follows.

## Reproduction and limits

The Linux run used one Spark CPU core, Linux AArch64, the Harness-pinned `omc` and Lean 4.35.0. All ten assembled study binaries matched the digests returned by the Omega MCP compiler. On Apple Silicon the components were compiled and ad-hoc signed with the separately identified macOS compiler. Python's standard library handled process control, scoring logistics, class enumeration and accounting. The executable depth solvers, hypotheses, acceptance decision and scoring rule ran as seeded Omega programs. Linux candidate processes ran in a private filesystem with a syscall filter. Native Mac checks cover trusted fixtures.

- **Replay.** The one-edge receipt reproduced byte-for-byte across clean processes. A rehashed corrupt label, a changed binary digest, cyclic, out-of-range and trailing-byte inputs, and forced solver timeouts were rejected. The corpus certification consumed 0.676 CPU seconds. Private score production, including the hidden twin audit, consumed 14.424 CPU seconds.
- **Independent replay.** A fresh build reproduced 40/40 study receipts and all 2,040 checkpoint-by-class scores. All 30 eliminations removed a rule that disagreed with the independently verified label. A second inference pass reproduced all 30 raw strand outputs byte-for-byte. The maximum sampler RSS in that pass was 29,904 KiB. These audit costs are outside the study arms.
- **Proof.** Lean accepted label soundness, exact elimination, preservation of a correct rule, wrong-label rejection and rejection of a falsely dropped correct rule. The Lean MCP reported standard trust for all five. The model takes a finite reference label and measured predictions as inputs. Its link to the binaries is the executable fixture projection and exhaustive pilot parity.
- **Repetitions.** Seeds 0–9 share the deterministic offline panel and split. They measure run-to-run costs on this host. A preliminary wiring run preceded publication of the measured run. Before inspecting hidden scores we tightened isolation, tested a real readable canary and registered the referee source hashes. The reported run used the original hypotheses, split, thresholds and decision rule.
- **Evidence.** See [the protocol](protocol.tsv), [one-edge receipt](fixtures/one-edge.receipt), [compiler and Lean checks](compiler-checks.json), [per-seed ledger](paired-seeds.tsv) and [the measured archive](registered-v2.tar.gz). Its `scores.json` contains all checkpoints by size, including empty, invalid, split and wrong predictions. `frozen.json` files preserve raw model responses. `programs/` contains the executable bytes, and each arm directory holds its receipts and search order. The registered source manifest also hashed three inert AppleDouble metadata sidecars during transfer. The replay checker verifies all executable source entries and ignores those three sidecars.

From the repository root, set `OMC` and `LEAN` to the matching executable paths. The full study requires Linux AArch64, Python 3.10+, bubblewrap, prlimit, and the pinned Council artifacts at the paths in `scripts/adaptive_collider/council.py`. Keep each output directory fresh.

```sh
sh scripts/test_adaptive_collider.sh replay
sh scripts/test_adaptive_collider.sh parity
sh scripts/test_adaptive_collider.sh proof
sh scripts/test_adaptive_collider.sh council
sh scripts/test_adaptive_collider.sh study
sh scripts/study_adaptive_collider.sh protocol experiments/adaptive_collider/protocol.tsv

mkdir -p build/evidence
tar xzf experiments/adaptive_collider/registered-v2.tar.gz -C build/evidence
python3 scripts/adaptive_collider/archive.py build/evidence/registered-v2
python3 scripts/replay_adaptive_samples.py build/evidence/registered-v2
```
