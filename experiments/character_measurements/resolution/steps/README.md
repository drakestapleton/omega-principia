# The missing power of three

Nine threes multiplied together give 19,683. At this integer the true prime-power weight is $\log 3$, about 1.098612289. Our reconstruction gave **0.000114925**. When we put the whole reconstructed list back through the local model, it reproduced the reading at 19,683 **more closely** than the true list did.

This is a useful failure. We can change which list fits better by changing how we measure it. To try that yourself, [build the interactive guide](#replay) and switch from one reading to 33.

[What brought 19,683 back?](bands/README.md) In the next experiment we froze both lists and asked each to predict a different set of frequencies. That result and the subsequent tests on new integers are separate from the original calculation below.

## What we asked before we checked the answers

The [previous experiment](../README.md) mistook 10,938 for a prime power. Could a better way of combining the same information fix the mistake? We kept the 32,768 heights, the frequency window, the decision rule and the radius of 128. We fixed a [plan](PLAN.md) before computing the new arithmetic labels. We allowed the estimates to change more gradually, ran longer and tried carrying some of the last change forward.

On the original range, the old 411 false alarms fell to **two**, 14,550 and 15,288. All 1,852 prime powers were still detected. At 10,938 the score fell from 0.359664958 to 0.013416001. The genuine power $11^4=14{,}641$ stayed above the strict cutoff of 0.346573590. These are [results on familiar data with the original endpoint](evidence/prefix.tsv).

Here are the two intervals where the answers had yet to be computed. “Old” means twelve projected full steps. “New” means 96 projected half steps with momentum. The errors compare estimated weights with the arithmetic labels.

| Interval | Rule | Hits / powers | False alarms | Misses | Mean absolute error | First false alarm | Largest absolute error and position |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| 15,361–18,432 | Old | 320 / 321 | 810 | 1 | 0.816440302 | 15,362 | 15.243757976 at 17,388 |
| 15,361–18,432 | New | 321 / 321 | 60 | 0 | 0.072475041 | 15,730 | 5.854523941 at 18,048 |
| 18,433–20,480 | Old | 205 / 205 | 875 | 0 | 1.724355575 | 18,434 | 16.792049971 at 19,422 |
| 18,433–20,480 | New | 204 / 205 | 91 | 1 | 0.183935864 | 18,520 | 7.513978113 at 19,422 |

**Our prediction failed in the second interval.** Both intervals had fewer false alarms and lower mean absolute error. We also required no additional misses in each one. The first interval gained $2^{14}=16{,}384$. The second lost $3^9=19{,}683$. Pooling the intervals would hide the trade. The two rules each found 525 of 526 prime powers.

Of the 5,120 decisions, [1,539 old errors were corrected, 147 errors remained and five new errors appeared](evidence/changes.tsv). The two rules were both right 3,429 times. See [every remaining error through 20,480](evidence/failures.tsv), including the two on the familiar range.

## Which change helped?

Let $y$ be the observed readings. We use the [local response](../README.md#estimate-the-neighbors) with its diagonal set to zero to form $H$. Each entry of $Hz$ estimates how much that reading receives from its neighbors. Start with $z_{-1}=z_0=\max(y,0)$. For $r=0,\ldots,95$ use

$$
u_r=z_r+\frac{r}{r+3}(z_r-z_{r-1}),\qquad
z_{r+1}=\max\left(0,\frac{u_r+y-Hu_r}{2}\right).
$$

Each term in a round reads the same completed vector. A half step averages the extrapolated value with the value left after subtracting the neighbors. Setting negative estimates to zero is called projection. [The decoder](steps.om) sees the observations and the geometry. It does not get the factors, the key, a list of allowed weights or the number of positive answers.

| Method | On 15,361–20,480 | False alarms | Misses | Mean absolute error |
| ---: | --- | ---: | ---: | ---: |
| 0 | Raw observation | 2,057 | 1 | 1.972229188 |
| 1 | Twelve full steps | 1,685 | 1 | 1.179606411 |
| 2 | Twelve half steps | 1,154 | 2 | 0.858668252 |
| 3 | 96 half steps | 487 | 1 | 0.355420222 |
| 4 | 96 half steps with momentum | 151 | 1 | 0.117059370 |
| 5 | Same momentum, allow negative estimates | 1,788 | 36 | 6.643827282 |
| 6 | Same as 4, raise the heights by one and retain the weights | 1,932 | 521 | 2.493501063 |

Half steps alone actually raised false alarms from 411 to 767 on the original interval. The longer run helped. Against method 3, momentum reduced false alarms from 218 to 60 and from 269 to 91 on the two new intervals, with the same misses and lower mean absolute error in each. In the second interval its largest error grew from 7.474709199 to 7.513978113. Both methods 3 and 4 missed 19,683. The experiment measures these particular choices. It provides no convergence guarantee or optimal step size.

[All 35 rows](evidence/outcomes.tsv) include the worst error, first false alarm and miss, extreme scores and closest approach to the cutoff. Range 0 is 2–15,360. Ranges 1 and 2 are the two new intervals. Range 3 combines them, and 4 includes everything scored. These groups overlap. Zero in a position field indicates no such position.

## When a better fit gives the wrong answer

After scoring, we asked whether the missed power could be spotted from the mismatch between the readings and our local model. We used [the actual weights and the estimates separately](record.om). For a list $v$ the predicted reading is $v+Hv$. The inputs are whole lists, so a small error at one reading can conceal a large error in the weight assigned to that integer.

| At 19,683 | True list | Recovered list |
| --- | ---: | ---: |
| Weight at this integer | 1.098612289 | 0.000114925 |
| Predicted reading, tapered frequencies | 1.019736870 | 1.003611577 |
| Absolute error against 1.003107206 | 0.016629664 | **0.000504371** |
| Absolute error summed over 17 readings | 0.178847442 | **0.119095964** |
| Absolute error summed over 33 readings | **0.322651518** | 0.540756303 |
| Absolute error at the center with a sharp cutoff | **0.087127809** | 0.100637839 |

The [33-reading comparison](evidence/radius.tsv) is instructive. The estimates were closer at 20 individual sites. The true weights still won on total absolute error. At the center alone the ranking also reversed when we kept equal weights up to $C_n$ and omitted higher frequencies. For that rectangular window the local model omits the second sinc factor. The [same heights](../evidence/platt32.tsv) supply both measurements. The taper was the one used to fit the estimates.

A full right neighborhood of **known** weights is available through 20,352. Among 20,351 eligible integers, the primary method made 145 wrong decisions. At **128 of those 145** the estimate fit the tapered reading more closely. The other 17 favored the true weights. Across all eligible sites the true list gave the lower mean absolute error in that model, 0.003304649 against 0.004044780. [Counts](evidence/incidence.tsv) and [absolute errors](evidence/echo.tsv) answer different questions.

This diagnostic was selected after seeing a failure. It uses the arithmetic key, unlike the decoder. The local response omits distant interactions and is an approximation to a finite frequency sum. A low mismatch at a point cannot certify the answer there. The comparison gives no general test for choosing the right candidate on a new interval. Nor does this experiment establish an analytic result about the zeta function.

## Checks and scope

- [The original plan hash](plan.pin) precedes extension. Both [Linux](logs/Linux-frozen.pin) and [Apple](logs/Apple-frozen.pin) prediction lists were hashed before either new key was generated. The local times in these files are UTC. These are process records on public integers. They are neither external timestamps nor a blinded benchmark.
- [The original endpoint](evidence/original.tsv) reproduces every old raw reading and twelve-step score. We extended the context through 20,608, reserving the last 128 readings. [Changing the endpoint](evidence/context.tsv) changes 173 old-rule scores and 215 primary scores on the familiar interval. No decisions change for those two methods. Without projection, 327 decisions change.
- [The reversed raw sum](evidence/raw-comparison.tsv) differs by at most one billionth. A separate [reversal of neighbor order](evidence/order.tsv) uses differences of logarithms in place of log ratios. The latter uses the same input readings. It changes 976 primary scores by at most 64 billionths. None of the seven methods changes a vote in that second comparison. These are empirical checks on a binary64 calculation.
- [The evidence guide](EVIDENCE.md) specifies the native proof claims, hash checks and negative controls. Its [22 local theorems](Steps.om4cap) and the [bounded observation record](Recovery.om4cap) have different evidence levels. The observations end at 20,480.

## Replay

Follow the [parent tool setup](../REPLAY.md). Run these commands in this directory. Each writes a fresh directory under `build/`. Open the resulting `reading.html` for the offline guide.

```sh
make -s check
make -s replay
```

The first command rebuilds all eight units, checks the saved predictions, regenerates the arithmetic keys, tables, proofs and charts and runs the negative controls. The second also regenerates the extended observations and all prediction streams from the pinned parent data. For a full replay including the parent search, run `make native` from [character_measurements](../../README.md). All numerical results here come from native Omega on CPUs.

Drake Stapleton posed the question and requested Omega verification. OpenAI Codex designed and ran the comparisons, wrote the programs and proofs and prepared the guide.
