# Check the measurements and the proofs

The [results](README.md) use three different comparisons. First, two lists predicted readings at familiar points. Then a fixed procedure estimated weights on new integers. Finally, we changed which observations entered the right context. Keep these comparisons separate.

## Order of the evidence

All times are UTC on 14 December 2026. The pins are local dated SHA-256 lists. They allow byte comparisons on replay. Their dates are recorded by the hosts and have no independent timestamp authority.

| Commitment | Linux ARM64 | Apple Silicon | First subsequent operation |
| --- | --- | --- | --- |
| [Earlier and proposed readings](plan.pin) | [22:21:49](logs/Linux-frozen.pin) | [22:21:53](logs/Apple-frozen.pin) | [Higher search](logs/Apple-sweep.txt) at 22:22:33 |
| [Weights for 20,609–30,848](transfer.pin) | [22:36:07](logs/Linux-transfer.pin) | [22:51:07](logs/Apple-transfer.pin) | [New keys](logs/Apple-answer.txt) at 22:51:19 |
| [Weights at the new endpoints](endpoints.pin) with [amended guard](range.pin) | [23:04:34](logs/Linux-endpoints.pin) | [23:02:42](logs/Apple-endpoints.pin) | [Final grading](logs/Apple-last-grade.txt) at 23:04:41 |

The [boundary investigation](edge.pin) began after grading the transfer. Its results motivated the later [twelve comparisons](ENDPOINTS.md). The deterministic arithmetic target and previous failures were known. A [sieve and trial division](judge.om) agree through 30,848, and [the final check](EndAudit.om) extends this agreement through 32,512. The key rows give the integer, the prime base or zero, and the logarithmic weight in billionths. Both methods must reproduce every previous key. A replay starts with a public record, so it can check consistency and ordering of operations without recreating a blind experiment.

## Rebuild the observations

The [Makefile](Makefile) assembles the programs from these units, the [earlier decoder](../README.md), the [original numerical calculation](../../REPLAY.md) and pinned inputs. See [assembled unit hashes](assembled.sha256), [Linux executable hashes](linux.sha256), [inspection results](logs/Inspections.txt) and the [compiler and run logs](logs/). The Linux Omega MCP compiler has SHA-256 `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3`. Apple Silicon uses `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72`, target `a64macos` and ad hoc signing. Mathematical code, proof generation and the verifier are native Omega.

1. [Forecast](forecast.om) uses the earlier arithmetic and fitted weights. Columns of [list-P](evidence/list-P.tsv) and [list-R](evidence/list-R.tsv) match the first ten columns of [case](evidence/case.tsv). The earlier taper and both proposed predictions are frozen before the [higher search](logs/Linux-sweep.txt).
2. The search repeats the earlier critical-line method over 24 disjoint blocks numbered 28 through 51. The [candidate table](evidence/heights.tsv) stores height in billionths and the numerical residual field from the search. Critical-line pairing is assumed. The reference file enters only the separate comparison described below.
3. With $w(t)=\max(0,1-|t-40960|/12288)$ the higher reading is
   $$
   h_n=-\frac{2\pi\sqrt n}{12288}\sum_j w(t_j)\cos(t_j\log n).
   $$
   [Observe](observe.om) keeps positive totals and negative magnitudes separately. In [high-P](evidence/high-P.tsv), [upper-P](evidence/upper-P.tsv), [halo-P](evidence/halo-P.tsv) and [last-P](evidence/last-P.tsv) the columns are integer, two channel totals in trillionths, rounded reading and shifted reading in billionths. The corresponding R tables omit the two totals. They reverse accumulation, use compensated sums and compute the window differently. The shift changes the frequency in the cosine by one, preserving the original window weight.
4. [Lower rows](evidence/low-E.tsv) and [their continuation](evidence/last-E.tsv) retain the earlier E layout. They give the integer, window parameter, cap indicator, two channel totals, taper, rectangle and shift. The F rows retain only the integer and three observations. The two decoders share the primary lower observations. The reverse one reverses the matrix summation and uses the alternate higher readings. This tests numerical sensitivity within a common implementation.
5. [Mixture](mixture.om) averages the readings and response rows with the original half-window area and 12,288 as weights. It retains the old rule elsewhere. The [mixed](evidence/mixed-P.tsv), [transfer](evidence/transfer-P.tsv) and [extended](evidence/edge-P.tsv) rows give integer, lower-only estimate, combined estimate and shifted control. [Endpoint rows](evidence/endpoints-P.tsv) give integer and estimates without and with the higher band in the context. All estimates use billionths. The [schedule](evidence/schedule.tsv) gives block, first and last scored integer and end of context. Block zero checks a known answer.
6. The [score tables](evidence/outcomes.tsv) use range 0 for the full set and 1 and 2 for its two parts. On [familiar data](evidence/recovery.tsv), ranges 3, 4 and 5 denote the old errors, 33 positions and the center. Rules 0, 1 and 2 mean lower, combined and shifted. In the [boundary test](evidence/border-P.tsv) and [repeated tests](evidence/trials-P.tsv), rules 0 and 1 instead mean stop or extend the higher band. Ranges 1 through 12 in the repeated tests are individual blocks and 13 combines the original eleven. Zero in an index of the first error means none occurred.

The [first order check](evidence/order.tsv), [new intervals](evidence/transfer-order.tsv), [boundary check](evidence/edge-order.tsv) and [last twelve](evidence/endpoints-order.tsv) tabulate changed rounded values and changed decisions separately. In transfer, fields 11, 12 and 13 are the lower, combined and shifted estimates. In the last comparison, 11 and 12 are the short and extended estimates. The largest gap for the combined transfer was 34 billionths and for the final extended estimates it was 59 billionths. Neither changed a decision.

## Check the independent decimals

We used [David Platt’s data via LMFDB](https://www.lmfdb.org/zeros/zeta/Source) after the Linux search. The [download record](logs/Source.txt) identifies the exact 36,000 rows, including one preceding index and extra rows after the interval. With the [tool setup](../../REPLAY.md) in place, run from this directory on a machine with network access.

```sh
mkdir -p build
curl -fLsS 'https://www.lmfdb.org/zeros/zeta/list?N=33887&t=&limit=36000&download=yes' -o build/Platt
make -s references PLATT="$PWD/build/Platt"
```

This optional step first checks the file digest. Its [output](evidence/comparison.tsv) gives 34,291 candidates, 34,291 rounded matches, zero maximum rounded gap, zero first mismatch index, a largest conservative gap of 499,985 units of $10^{-15}$ against the supplied decimals and index 42,810 attaining it. The checker also tests the endpoints and rejects a changed index and a false first height. The agreement concerns the supplied sequence and precision. It cannot exclude zeros off the line. No reference decimals are needed for the numerical replay.

## Check the proofs separately

For natural numbers let $S=x+y$ and $W=ax+(a+1)y$. The [eight general lemmas](proofs/Probe.evp) show why the second count can distinguish two allocations with the same first count. Distributivity gives $W=aS+y$. Equality of the two counts therefore forces equality of $y$ by cancellation and then of $x$. This argument supplies a small exact model. The many-neighbor frequency response is an approximation.

| Omega Evidentia object | Declarations | Theorems | Locally added | Required root |
| --- | ---: | ---: | ---: | --- |
| [Bands](proofs/Bands.omev2) | 71 | [54](proofs/goals.txt) | 8 general and [16 numerical](proofs/Measures.evp) | `4b11071454a0f27f95c6f7c94ffe28b60ff761d6a7db5d657c2c2480ef93b35f` |
| [Counts](proofs/Counts.omev2) | 65 | [50](proofs/counts.txt) | [20 numerical](proofs/Recorded.evp) | `44d838079b15bca185fe601dda41345702ad7ca0d57a56225ad6a1ef37a89495` |

Each object reuses the same 30 theorems. The [measurement generator](certify.om) and [count generator](Totals.om) read the corresponding tables. The verifier requires the exact roots and no declared axioms. The host records the executable hashes separately because the kernel prints `kernel_sha256=UNAVAILABLE`. Four false conclusions must return 76. These objects certify identities about natural numbers, including saved decimal digits and counts. They provide no formal error bound on the zero search, the trigonometric evaluation or the iteration.

OM-4 gives tier 2 to [Bands](Bands.om4cap) and [Counts](Counts.om4cap). The four finite observations [Known](Known.om4cap), [Transfer](Transfer.om4cap), [Boundary](Boundary.om4cap) and [Twelve](Twelve.om4cap) have tier 1. Linux also re-encodes and verifies the six binary capsules. [Anchor](Anchor.om) checks the ordered lengths and digests of the components on both processors. The 10,768,468-byte stream has SHA-256 `9afb9ae2924fb5296897ff8f0a2fbecf4531db51a75903f61c87b36ae73cd5f7`. [Apple](logs/Apple-Anchor.txt) and [Linux](logs/Linux-Anchor.txt) rejected truncated, extra and reordered inputs.

## Retained failures and replay logs

- The [initial edge attempt](logs/First-band-edge.txt) required a full neighborhood at every mixed row. The extended rule uses the available neighbors in the last 128 unscored rows. The original behavior is a rejection test.
- [An interrupted Linux run](logs/Linux-next-interrupted.txt) is separate from the [completed run](logs/Linux-next.txt). The original endpoint limit failed in [both](logs/Apple-Bound.txt) [orders](logs/Linux-Bound.txt). The [amendment](RANGE.md) retains the failure and the successful earlier estimates. Full replay reproduces the failure and checks the two bounds against each other on all eleven completed blocks.
- The [first count generator](logs/FirstCounts/) repeated a block identity. Its successor checks a strict error comparison and corrects two labels. The [first proof replay](logs/Mac-proof-unavailable.txt) attempted to copy a later input before it was available. The first [quick replay](logs/Quick-original.txt) hit an unescaped Make variable. It never completed. The [earlier recipe and layout changes](logs/Initial-versions.txt) document the subsequent repair and display adjustment. The numerical units are unchanged.
- Both [Apple](logs/Apple-check.txt) and [Linux](logs/Linux-check.txt) checks include the independent decimal comparison. The [Apple full replay](logs/Apple-replay.txt) and [Linux full replay](logs/Linux-replay.txt) use only local inputs. The full runs began with the original display frame. The corrected quick replay and the distributed version use the revised small-screen layout. The reading data and the 10,768,468-byte stream agree. Machine-specific working directory prefixes have been removed from the logs.
