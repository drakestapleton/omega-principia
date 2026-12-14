# What the record establishes

The [plan](PLAN.md) fixed the range, rule and predictions. The later comparisons using the correct weights to predict the readings are retrospective. The [numerical results](README.md), including the failed prediction, use all the planned integers. No labels enter the Omega reconstruction.

## From observations to the score table

1. Start with the [parent inputs](../REPLAY.md). The positive zero ordinates are fixed at nine decimal places, with the final ordinate 27,835.686158284. Append [E-new.tsv](evidence/E-new.tsv) to the parent window and E rows. The companion [F-new.tsv](evidence/F-new.tsv) extends the reverse accumulation. Regeneration repeats block 15, compares its first 128 rows with the old endpoint and keeps only new rows. The new span is 15,489–20,608.
2. Forward rows contain $n$, $m$, the cap flag, two nonnegative OM-3 channel totals in trillionths and three readings in billionths. Those readings use the taper, the rectangle and the shift. The reverse rows omit the flag, $m$ and channel totals. The original arithmetic of the contributions is [documented here](../REPLAY.md). The largest permitted scale is now three. The individual magnitude bound is still four. Geometry, cutoff and radius are unchanged.
3. The [old input length](evidence/original.tsv), [primary predictions](evidence/P.tsv) and [reversed neighbor predictions](evidence/R.tsv) give $n$ and the seven methods in the [documented order](README.md#which-change-helped). All three are computed from forward readings. Only the final scores are rounded to billionths during iteration. The input readings have already been rounded. Method 2 is a snapshot after 12 steps of method 3. The reversed pass uses $\log k-\log n$ in place of $\log(k/n)$.
4. Compare the signed sums, the two orders and the two endpoints. Check both dated prediction manifests before computing labels. Trial division and a sieve each generate all 20,479 labels. Their byte streams must match each other, the previous two label files and [keys.tsv](evidence/keys.tsv) for the 5,120 additional integers. Label rows give $n$, the prime base or zero, and its log weight in billionths or zero. The two constructions share the logarithm and rounding code.
5. [audit.om](audit.om) checks the labels again while grading. [record.om](record.om) emits the errors, paired changes, forward predictions and representative [examples](evidence/examples.tsv). [local.om](local.om) computes the [central case](evidence/counterexample.tsv), sums at each radius and agreement counts. A site contributes to the local comparison only if all 128 right neighbors have labels. The left endpoint is 2. [picture.om](picture.om) generates the eight views directly from the readings, estimates and arithmetic key.

The prediction manifests were created at 21:31:36 UTC on Linux and 21:33:42 UTC on Apple Silicon. The grading logs show the first key generation steps at 21:34:15 and 21:34:01 respectively on 14 December 2026. The original operating systems supplied the clocks.

## Exact arithmetic and observed values

The certificate uses the Omega Evidentia kernel with `--no-axioms`. The [store](proofs/Steps.omev2) has 61 declarations including [46 theorems](proofs/goals.txt). Its required root is `a65ac62b5b02459dd29fd9bb0a7c371ce059afaa7fc5a88fbf708eddb8e81d7d`. The 24 shared theorems on induction and arithmetic are counted once in that total. The other 22 split into two groups.

- [Carry.evp](proofs/Carry.evp) proves three identities about digit addition and carries. The other three give an exact midpoint cancellation, a squared-error identity and a rearrangement for momentum with the denominator cleared. These are arithmetic over natural numbers with the displayed premises.
- [emit.om](emit.om) reads four regenerated tables, checks their shapes and emits [sixteen closed equalities](proofs/Replay.evp). Each equality is proved digit by digit. Strict comparisons use a witness $d$ in $a+d+1=b$. For example, the two residuals at the center satisfy $504371+16125292+1=16629664$. This certifies a difference of 16,125,293 billionths between the saved errors. The paired classification counts include $1539+147=1686$ and $147+5=152$.

These proofs check exact statements about the saved integers. They give no formal bound on transcendental evaluation, iteration, the omitted tail or the correctness of the programs that computed the integers. The replay checks the connection to the files. It rebuilds the terms and proof object, compares the bytes, verifies the kernel root and compares the entire goal list.

OM-4 assigns tier 2 to the [arithmetic](Steps.om4cap) and tier 1 to the [observations](Recovery.om4cap). The Linux encoder rebuilds and checks both 128-byte objects. On both processors [seal.om](seal.om) uses the parent streaming SHA-256 implementation and [fixed hashes](pins.om) to check the two specifications and objects, proof, goal list, local proof terms, observed outcomes, plan, four input tables and both frozen prediction manifests. It checks the tier bytes and verifies the actual artifact hash against the one inside each capsule. It rejects short or extra input.

## Rejection tests and initial diagnostics

- [BadWeight](proofs/BadWeight.evp) changes the units digit of a conclusion and the local proof step. [BadCarry](proofs/BadCarry.evp) corrupts a carry in a proof of a true equation. [BadHalf](proofs/BadHalf.evp) omits the squared difference. All three are encoded successfully and must be rejected by the independent kernel with status 76. A separate valid addition must pass.
- The [initial one-tick control](logs/OriginalBadWeight.evp) retained the original proof and asked the kernel to compare large unequal numerals directly. The [Linux attempt](logs/Linux-comparison.txt) hit a resource bound with code 80. The [Apple attempt](logs/Apple-comparison.txt) was [stopped at 80 seconds](logs/Apple-test-bound.txt). Neither counts as a logical rejection. The revised control compares small unequal digits.
- The [Makefile](Makefile) requires a specific failure code for altered inputs, changed proof terms, a wrong diagonal, invalid evidence tiers and other controls. A timeout does not count. The [logs](logs/) retain the early compiler diagnostics as well as the accepted sources’ build records. Two identical diagnostics for the first versions of steps and audit share [one record](logs/steps-and-audit-line479.mcp).

## Implementation and raw records

All computation, numerical controls, proof generation, chart values and proof verification use seeded Omega. The host assembles checked units, compiles and signs Mac executables, runs commands and compares bytes. See the [assembled unit hashes](assembled.sha256) and [Linux executable hashes](linux.sha256). The build uses the Linux ARM64 seed `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3` and the Apple Silicon compiler `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72` with target `a64macos`.

| Stage | Apple Silicon | Linux ARM64 |
| --- | --- | --- |
| Extension and overlap | [Run](logs/Apple-expand.txt) | [Run](logs/Linux-expand.txt) |
| Original context | [Run](logs/Apple-original.txt) | [Run](logs/Linux-original.txt) |
| Prediction | [Run](logs/Apple-prediction.txt) | [Run](logs/Linux-prediction.txt) |
| Key generation and grading | [Run](logs/Apple-grading.txt) | [Run](logs/Linux-grading.txt) |
| Reapplying the response | [Run](logs/Apple-diagnostic.txt) | [Run](logs/Linux-diagnostic.txt) |
| Radii and incidence | [Run](logs/Apple-local.txt) | [Run](logs/Linux-local.txt) |
| Kernel | [Run](logs/Apple-kernel.txt) | [Run](logs/Linux-kernel.txt) |
| OM-4 | [Binder](logs/Apple-seal.txt) | [Binder](logs/Linux-seal.txt) and [profile checker](logs/Linux-OM4.txt) |
| Chart output and controls | [Run](logs/Apple-picture.txt) | [Run](logs/Linux-picture.txt) |
| Complete CPU replay | [Run](logs/Apple-full.txt) | [Run](logs/Linux-full.txt) |

The original replay logs record the first rendered guide. A wording revision clarified that the rectangular window discards higher frequencies. The eight generated panels and every numerical record stayed unchanged. The root manifest pins the current HTML source fragments.
