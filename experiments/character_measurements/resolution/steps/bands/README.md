# What brought 19,683 back?

The [previous calculation](../README.md) almost erased $3^9$. It assigned 19,683 a weight of 0.000114925 where arithmetic gives $\log 3$, about 1.098612289. Yet at this point the resulting list predicted the measured signal **more accurately** than the arithmetic list did. Could that same wrong answer predict a second measurement?

We froze the predictions, then searched for 34,291 higher zeros on the critical line. The higher frequencies favored the arithmetic list at **all 143 positions where our earlier decision was wrong**. A new reconstruction from both sets of readings put the weight at 19,683 back at **1.083038593**.

## First test the prediction

For a prime power $p^a$ with $a\ge1$ the desired weight is $\log p$. For every other integer it is zero. A reading at $n$ mixes the weights at many nearby integers. Our [plan](PLAN.md) specified a triangular frequency window from 28,672 to 53,248 with its peak at 40,960. Its local model gives a neighbor $k$ the coefficient

$$
B(n,k)=\sqrt{n/k}\cos(40960u)\operatorname{sinc}^2(6144u),\qquad u=\log(k/n).
$$

Here $\operatorname{sinc}(x)=\sin(x)/x$ away from zero and $\operatorname{sinc}(0)=1$ by continuity. The coefficient at $k=n$ stays one. The other coefficients change, even in sign. The two lists stay fixed.

| Reading at 19,683 | Observed | Arithmetic prediction | Earlier fit | Arithmetic error | Earlier fit error |
| --- | ---: | ---: | ---: | ---: | ---: |
| Lower | 1.003107206 | 1.019736870 | 1.003611577 | 0.016629664 | **0.000504371** |
| Higher | −6.642649750 | −6.632649052 | −7.789549880 | **0.010000698** | 1.146900130 |

See the [33 neighboring readings](evidence/case.tsv) and [all comparisons](evidence/predictions.tsv). The new measurement picked the arithmetic list at 31 of the 33 and 4,415 of the 4,992 familiar positions with complete neighborhoods. On the 143 earlier errors, arithmetic won 17 times using the lower band, 143 using the higher band and 26 after shifting every higher frequency up by one while holding the weights fixed.

## Now hide both lists

We gave the decoder only the observations and the response formula. Where both were available we averaged the readings and the matching rows of the local model in proportion to the areas of their positive frequency windows. We held the [96 updates](../README.md#which-change-helped), radius of 128 and strict decision threshold of 0.346573590 fixed.

On the [4,992 familiar positions](evidence/recovery.tsv), the two bands recovered all 512 powers including primes, with no false alarms. The lower band alone missed one and raised 142 false alarms. A perfect result on known integers was reason to run a fresh test.

## The next 10,240 integers

The [transfer plan](TRANSFER.md) starts at 20,609, just beyond all previous context. Both computers saved the estimates before we generated the new keys. [All decisions count](evidence/outcomes.tsv), including at the far end.

| Measurement | Hits | False alarms | Misses | Correct rejections | Mean absolute weight error |
| --- | ---: | ---: | ---: | ---: | ---: |
| Lower | 965 | 3,385 | 46 | 5,844 | 5.394718070 |
| Both | **1,011** | **35** | **0** | **9,194** | **0.024114163** |
| Lower and shifted higher | 281 | 3,373 | 730 | 5,856 | 2.132650349 |

The two bands corrected 3,416 decisions, kept 15 errors and introduced 20. The first 5,120 decisions were all correct. All 35 false alarms occurred in the second half. The first was 27,690, between two primes. The largest weight error was 7.536888774 at 30,844. See [the changed and incorrect cases](evidence/changed.tsv).

## Where the measurement ends

Thirty-two of the 35 errors were in the last 128 positions. The lower band extended 128 positions past 30,848. The higher one stopped there. **After seeing the results** we [extended the higher band](EDGE.md) over the same unscored context. All 32 late errors disappeared. No new ones appeared. The [three remaining errors](evidence/exceptions-P.tsv) were at 27,690, 30,490 and 30,492. Two lie between primes, as do 126 of the 9,227 eligible nonpowers. Across the first 10,112 positions the mean absolute weight error actually rose from 0.016693975 to 0.016777750. See the [paired scores](evidence/border-P.tsv).

We then fixed [twelve more endpoints](ENDPOINTS.md). Each comparison scores 128 new positions twice, once stopping the higher band at the last scored integer and once including its right context. The scored blocks cover 30,977 through 32,512. They share inputs.

| Completed comparisons | Include higher band to the right | Hits | False alarms | Misses | Correct rejections |
| --- | --- | ---: | ---: | ---: | ---: |
| Original limit, 11 blocks | No | 83 | 557 | 56 | 712 |
| Original limit, 11 blocks | Yes | 139 | 28 | 0 | 1,241 |
| Wider limit, 12 blocks | No | 89 | 607 | 63 | 777 |
| Wider limit, 12 blocks | Yes | 152 | 33 | 0 | 1,351 |

**The original run failed at the twelfth endpoint.** At update 84 the first method proposed −10,388.351044007 at the unscored position 32,558 before projection, truncated to billionths. We [recorded the failure and specified a second run](RANGE.md) before grading. We raised two magnitude checks, kept the input limit and arithmetic unchanged and reproduced the completed estimates byte for byte.

With the wider checks, higher frequencies in the context reduced false alarms in every block. Of the 670 original errors, 650 disappeared, 20 remained and 13 new errors appeared. The first remaining false alarm in the new list was 31,148. The original method was unstable near the end. Its mean error of 16.834360119 is heavily influenced by very large estimates. The context version averaged 0.073074042. See the [per-block results](evidence/trials-P.tsv), [totals](evidence/totals-P.tsv) and [individual weights](evidence/weights.tsv).

## What we learned

The first reading let weight move between neighbors with little penalty. A new measurement separated these particular alternatives. Even then the choice of where to stop measuring changed estimates inside the scored region. These finite tests establish neither uniqueness of the inverse nor its convergence. They do not decide the Riemann Hypothesis.

## Replay

Use the [tool setup](../../REPLAY.md) and run these commands here. Each prints a fresh directory under `build/`. Open its `reading.html` to compare the readings and scores offline.

```sh
make -s check
make -s replay
```

The first command uses saved observations. The second repeats the search and the numerical reconstruction. Both regenerate the keys and score tables, check the proof objects and run adverse cases. For the complete chain including the earlier search use `make native` in [character_measurements](../../../README.md). The [evidence guide](EVIDENCE.md) explains what the Omega kernels check and how to repeat the optional comparison to independent decimals.

Drake Stapleton posed the question and chose native Omega verification. OpenAI Codex designed these comparisons, wrote the code and proofs, ran the CPU calculations and prepared this guide.
