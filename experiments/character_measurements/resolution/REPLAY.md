# Replay the finite measurement

From this directory, export the absolute paths `MV` and `EV` and build the native Evidentia tools as described in [the OM-3 and OM-4 instructions](../om34/README.md#replay). On Linux ARM64, set `OMC` to the absolute path of the experiment compiler. On Apple Silicon, `MAC_OMC` defaults to `~/.local/bin/omc`. Use paths without spaces. The host performs file operations, compilation, ad hoc signing of Mac executables, byte comparisons and hashing. All mathematical programs and both proof tools run in seeded Omega.

```sh
make -s check
make -s replay
```

Each target prints its own fresh directory under `build`. Open `reading.html` there for the interactive example. The default per-process limit is GNU `timeout -k 3 115`. On a Mac without that command the per-process limit is empty. Use an outer time limit in that case. The optional `make -s inspect` requires `omega-inspector` on the path. Its `INSPECTOR` variable also accepts an absolute path.

- **Check** assembles all twelve programs, verifies source digests, compiles, checks the frozen observations, constructs the arithmetic keys by trial division and a sieve, compares all grades and controls, rebuilds the charts and verifies the proof and both evidence bindings.
- **Replay** includes those checks and regenerates the additional search blocks, observations, average and both neighborhood calculations. The input to each predictor contains only the designated measurements and, where required, a block number. The score tables must agree byte for byte. To regenerate the earlier search input too, use `make native-base` in the [parent directory](../README.md) before this command. The parent `make native` runs both stages.
- **Proof** alone can be run with `make -s proof`. It builds the object from source and requires rejection of three false conclusions.

The two CPU targets use the same assembled units with an extra target line on Apple Silicon. See [assembled hashes](assembled.sha256), [Linux binary hashes](linux.sha256), [compiler and inspector records](logs/Compile.txt) and the [earlier compilation records](logs/Initial-compile.txt). The pinned Linux compiler SHA-256 is `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3`. The Mac compiler SHA-256 is `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72`.

| What to inspect | Apple Silicon | Linux ARM64 |
| --- | --- | --- |
| Search, all predictions and comparisons | [Numerical replay](logs/Apple-full.txt) | [Numerical replay](logs/Linux-full.txt) |
| Final build including the chart program, key checks and negative controls | [Verification](logs/Apple-verification.txt) | [Verification](logs/Linux-verification.txt) |
| Native proof from the empty environment | [Kernel](logs/Apple-kernel.txt) | [Kernel](logs/Linux-kernel.txt) |
| Chart rows with altered-key rejection | [Gallery](logs/Apple-view.txt) | [Gallery](logs/Linux-view.txt) |

The complete [raw log directory](logs/) includes the original runs. The numerical replay began before the chart unit was added. The final verification includes that unit. No GPU is needed or exercised.

## Order of evidence

These are UTC times on 14 December 2026. The first host saved SHA-256 values for each prediction stream before the extended key for that stage was generated. Replaying a public protocol can test consistency with that record. It cannot establish independent priority or blindness.

| Protocol and digest | Predictions frozen | Grading started | Newly graded integers |
| --- | --- | --- | --- |
| [Window](PLAN.md) · [20:37:06](plan.pin) | [20:41:26](logs/Linux-freeze.pin) | [20:41:54](logs/Linux-grade.txt) | 4,097–8,192 |
| [More heights](EXTENSION.md) · [20:45:21](extension.pin) | [20:50:24](logs/Linux-extended.pin) | [20:50:34](logs/Linux-grade32.txt) | 8,193–10,240 |
| [Neighbors](NEIGHBORS.md) · [20:53:00](neighbors.pin) | [20:55:10](logs/Linux-local.pin) | [20:55:16](logs/Linux-scoring.txt) | 10,241–15,360 |

## Reading the tables

All intervals include both endpoints. The [evidence directory](evidence/) contains tab-separated integers. Scores, targets and errors are in billionths of the natural-log weight, except where a different scale is stated. A zero in a first-failure field means none occurred. The mean absolute error discards the remainder after dividing the sum of absolute errors by the number of observations.

- **Heights.** Append [heights.tsv](evidence/heights.tsv) to the earlier [search.tsv](../evidence/waves/search.tsv). The fields give the positive height in billionths and the estimated complex residual before rounding in trillionths. The search duplicates the final 1,266 old candidates in block 14 as a byte check, then appends only blocks 15 through 27. There are 33,887 candidates. Use the first 16,384 or 32,768. [caps.tsv](evidence/caps.tsv) gives the number of heights, final height in billionths, first capped integer and $C/n$ there in billionths.
- **Raw observations.** [P.tsv](evidence/P.tsv) uses 16,384 heights through integer 8,192. [window.tsv](evidence/window.tsv) uses 32,768 through 10,240. [E.tsv](evidence/E.tsv) continues the latter through 15,488. Each row gives $n$, $m$, a cap indicator, positive and negative OM-3 totals in **trillionths**, then the trapezoid, rectangle and shifted-height scores. [R.tsv](evidence/R.tsv), [reverse.tsv](evidence/reverse.tsv) and [F.tsv](evidence/F.tsv) give $n$ and the same three estimates using interval overlap, split phases, reversed summation and compensation.
- **Original average and labels.** Append [average-more.tsv](evidence/average-more.tsv) to [taper.tsv](../evidence/waves/taper.tsv) for the old six estimates. The fifth estimate, column six including $n$, is the unshifted 16,384-pair baseline. Append [labels-more.tsv](evidence/labels-more.tsv) to [labels.tsv](../evidence/waves/labels.tsv) for $n$, the single prime base or zero, and its target weight. The key ends at 15,360.
- **Neighbor estimates.** [local-P.tsv](evidence/local-P.tsv) and [local-R.tsv](evidence/local-R.tsv) each contain $n$, raw, one round, twelve rounds, twelve without projection and twelve on the shifted readings. These are methods 0 through 4 respectively. Both use the same recorded raw observations. The second reverses the neighbor order and uses a difference of logarithms instead of a log ratio.
- **Sensitivity.** [compare.tsv](evidence/compare.tsv), [compare32.tsv](evidence/compare32.tsv) and [compareFull.tsv](evidence/compareFull.tsv) compare the three raw estimates to the other summation. [compareLocal.tsv](evidence/compareLocal.tsv) compares the two neighbor calculations. Across the full 15,487 positions the maximum discrepancy was one billionth, with zero changed decisions. [same.tsv](evidence/same.tsv) counts the input scores also reproduced exactly in the neighbor stream. Both methods share code and inputs. Agreement cannot rule out common errors.

### Range codes

[detail.tsv](evidence/detail.tsv) and [detail32.tsv](evidence/detail32.tsv) use method 0 for the window, 1 for the rectangle and 2 for the shift. [prior.tsv](evidence/prior.tsv) uses method 3 for the old average. The [neighbor report](evidence/local-report.tsv) uses the five neighbor methods above.

| Range | 16,384 and prior | 32,768 raw | Neighbors |
| ---: | --- | --- | --- |
| 0 | 2–2,048 | 2–4,608 | 2–8,583 |
| 1 | 2,049–4,096 | 4,609–8,192 | 8,584–10,240 |
| 2 | 4,097–4,608 | 8,193–8,448 | 10,241–12,288 |
| 3 | 4,609–8,192 | 8,449–10,240 | 12,289–15,360 |
| 4 | 2–8,192 | 2–10,240 | 2–10,240 |
| 5 | 2–4,096 | 2–8,192 | 10,241–15,360 |
| 6 | 2–4,608 | 2–8,448 | 2–15,360 |
| 7 | 2–4,675 | 2–8,583 | — |
| 8 | 4,676–8,192 | 8,584–10,240 | — |

[leakage.tsv](evidence/leakage.tsv) uses 0 for 2–8,583, 1 for 8,584–15,232 and 2 for the union. It uses true weights out to a distance of 128. The [individual contributions](evidence/examples.tsv) and these errors are retrospective.

## Where exact arithmetic starts and ends

The decoder uses binary64 for each wave. Its principal signed sum rounds individual terms to trillionths and records the nonnegative totals $P,N$ separately. Rounding $P-N$ to billionths, nearest with ties away from zero, gives a positive decision exactly when $P\ge N+346573590500$. A negative decision has $P\le N+346573590499$. The last integer in each condition is part of the specification.

[stability.tsv](evidence/stability.tsv) lists height count, row count, total perturbation budget, count of negative decisions, least remaining integer distance to the negative boundary and its location, then the corresponding three fields for positive decisions. The distances are measured **before** spending the budget. Allow one trillionth per contribution including the smooth term, all against the decision. The closest boundaries are 232,256,769 ticks away with 16,385 available to spend and 5,042,159,023 away with 32,769 available. [stability.om](stability.om) verifies both endpoints and a one-tick violation. This test covers perturbations of the quantized sums in the first two experiments. It supplies no interval enclosure for trigonometry, missing zeros, the infinite series or the iterative correction.

The [native source](proofs/Window.evp) adds ten statements to shared induction and arithmetic declarations. [The kernel object](proofs/Window.omev2) has 48 declarations and [34 theorem statements](proofs/goals.txt), checked with `--no-axioms`. Four statements concern the cleared ramp and signed channels, three concern integer margins, and three give square and sum identities for nonnegative integers. Moving a negative estimate $-d$ to zero reduces squared error at a nonnegative target $y$ by $d^2+2yd$. Exchanging alternating entries preserves their total, although an alternating measurement can distinguish them. These are exact arithmetic facts. They do not verify the full floating-point program or convergence. [NoMargin](proofs/NoMargin.evp), [BadRamp](proofs/BadRamp.evp) and [FalseProjection](proofs/FalseProjection.evp) must each fail with status 76.

The [Window capsule](Window.om4cap) carries a tier 2 proof claim. The [Neighbors capsule](Neighbors.om4cap) carries a tier 1 observation through 15,360. [bind.om](bind.om) checks the exact text, binary objects, digests, evidence and associated source or protocol. Linux also [recreates the two OM-4 objects](logs/Linux-capsules.txt) and rejects an inflated tier, self-certification and extension of the claim beyond the measured range.

## Follow the next test

From here, `make -s -C steps replay` extends the calculation through 20,480, checks the earlier predictions at their original endpoint and builds a second offline guide. The [fourth plan](steps/PLAN.md) and [evidence record](steps/EVIDENCE.md) describe its fresh integers, the lost power of three and the exact scope of the proofs. The top-level `make native` runs this after the three experiments above.

## Optional independent tables

Neither source feeds the prediction. To repeat the recorded reference comparisons with matching downloads, run

```sh
mkdir -p build
curl -fsSL 'https://www.lmfdb.org/zeros/zeta/list?N=1&t=&limit=32768&download=yes' -o build/Platt32
curl -fsSL 'https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros1' -o build/zeros1
make -s references PLATT=build/Platt32 ODLYZKO=build/zeros1
```

The [Makefile](Makefile) pins the complete indexed Platt response and the first 32,768 rows from Odlyzko. The six fields are count, exact matches at nine places, maximum gap in billionths, first differing index, maximum unrounded comparison bound and its index. For [Platt](evidence/platt32.tsv) the bound uses $10^{-15}$ units with outward rounding. For [Odlyzko](evidence/od32.tsv) both comparisons are in billionths. The Platt count is 32,768 exact. The Odlyzko count is 25,687 exact with a largest difference of three billionths.
