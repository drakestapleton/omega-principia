# Seven squares and a missing label

Suppose you know the probability of getting back to your starting pattern after one step, two steps, or any number of steps you choose. Can you deduce which squares tend to flip together?

**Two rules agree on every return probability.** They even agree when you measure any one square or any pair. Measuring A, B and C together separates them by a factor of four.

## Make the measurement

Draw seven squares in a line, labeled A through G. Give each edge a one-in-four chance to flip, independently. A square changes if an odd number of its four edges flip. Give it a sign of −1 when it changes and +1 otherwise. Multiply the signs of the squares you selected and take the mean.

When two selected squares touch, their shared edge appears twice. Its sign squares to one. Each remaining edge contributes a mean of ½. This predicts the first column. We constructed a second rule that trades the readings of two triples.

| Squares | Independent edges | Modified rule | Edges counted once |
| --- | ---: | ---: | ---: |
| A | 1/16 | 1/16 | 4 |
| A B | 1/64 | 1/64 | 6 |
| A C | 1/256 | 1/256 | 8 |
| A B C | **1/256** | **1/1,024** | 8 |
| A B D | **1/1,024** | **1/256** | 10 |

The change in each of the last two rows has magnitude 3/1,024. These are means of signs. The chance that the product equals +1 is half of one plus the mean.

## Why waiting cannot work

Write $p(x)$ for the probability of a particular pattern of changes. There are 128 such patterns. Write $\\chi_S(x)$ for the product of signs on a set of squares $S$. Its mean $a_S$ is the signed sum of $p(x)$ against $\\chi_S(x)$. In each step we add the new pattern modulo two.

The transition matrix has entries $T_{xy}=p(x\\mathbin{\\oplus} y)$. A sign product on consecutive steps multiplies. Hence $T\\chi_S=a_S\\chi_S$. These 128 sign vectors are orthogonal and each entry has absolute value one. The return probability from **any** starting pattern after $t$ steps is therefore

$$
(T^t)_{xx}=\\frac{Z(t)}{128},\\qquad Z(t)=\\operatorname{tr}(T^t)=\\sum_S a_S^t.
$$

The modified rule uses

$$
p'(x)=p(x)+\\frac{3}{1024\\cdot128}\\bigl(\\chi_{ABD}(x)-\\chi_{ABC}(x)\\bigr).
$$

Orthogonality makes the two named means exchange places and leaves all other means fixed. Both added sign functions have sum zero. Omega checked every modified probability is strictly positive. The sum for $Z(t)$ forgets which group contributed each term. A different order of addition makes no difference at any positive integer $t$.

The [earlier two boxes](../README.md) agree on two sums, so a third sum can help. These two rules agree on **every power sum**. Even a perfect instrument that could report them all would still need the name of a group of squares to settle the question.

## Try a different shape

Make a row of five squares and place F and G above C. Pair measurements recover the six shared edges of this fork as well. The two rules again agree within the shape. Between shapes, the number of groups with eight exposed edges changes from 20 to 21. See the [complete multiplicities](evidence/hist.tsv).

The dimensionless quantity $Z(t)^2/Z(2t)-1$ measures how far the effective count of eigenvalues at time $t$ lies above one. At eight steps the two shapes give the following values. The bold digit is the first difference.

| Shape | Partition excess at eight steps, truncated |
| --- | --- |
| Strip | 0.000000003259671648**1**636585091885484269988218685948766 |
| Fork | 0.000000003259671648**2**720803809245459583714224286342587 |

[Exact fractions and all 52 places](evidence/mass.tsv) are available for times 1, 2, 4, 8 and 16. A different question can require a different instrument. Here a global count can distinguish the two shapes, while a labeled measurement detects the exchange within a shape.

## What Omega tested

For each shape [Samples](Samples.om) traversed all 4,194,304 assignments of 22 links and checked the resulting counts against a second construction adding one link at a time. We kept twelve relabelings per shape and both rules, for 48 cases. These are deliberate examples. The extra labels check the implementation without providing independent statistical trials.

[Recover](Recover.om) received only the empty group, single squares and pairs. It recovered all 24 labeled graphs. Assuming independent edges, it predicted all larger groups. Of 4,752 withheld readings it missed exactly 48, the two exchanged triples in each of the 24 modified cases. The [scores](evidence/scores.tsv) identify both groups before the answer key is checked. The rule for making controls was known in advance.

This open, finite model uses two possible values on each link and has no magnetic term. The modified probability law need not come from independent links. The obstruction applies when both kinds of law are possible. If the independent link model is guaranteed, the pair readings already suffice. This experiment supplies no limit in volume or lattice spacing and no proof of a Yang–Mills mass gap.

## Replay

See [the checks, source pins and raw evidence](EVIDENCE.md). With the dependencies used for the [native experiment](../om34/README.md#replay), run `make -s check` in this directory. Open `reading.html` in the new `build/run.*` directory printed by Make. Its controls switch among values generated by Omega and work offline.

Drake Stapleton requested the investigation and the Omega verification route. OpenAI Codex designed this finite comparison and wrote the programs, proof terms and explanation.
